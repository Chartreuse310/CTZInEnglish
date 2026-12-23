const {Plugin, setIcon, ItemView, Notice, PluginSettingTab, Setting, parseYaml, getFrontMatterInfo, normalizePath} = require('obsidian')
const {revisionParagraph,linkedEdit,cloudWords, breakdown, labelsFor, matchWith, matchTargets, compare, taxonomy, sentences, regroup, saveReview, defaults, pairs, displayVersion, revisionPlan, parseEntry, stats, diff, plain, reading, habits, vocabulary} = (()=>{const module={};
const defaults = {
  folder: 'entries',
  original: 'Original', suggested: 'Suggested', published: 'Published', notes: 'What I learnt'
}
const pairs = [['original','suggested'], ['suggested','published'], ['original','published']]

function parseEntry(path, meta, body, config = defaults) {
  const sections = {}
  let key, fence
  const headings = Object.keys(defaults).filter(k => k !== 'folder')
  for (const line of body.split(/\r?\n/)) {
    const marker = line.match(/^ {0,3}(\x60{3,}|~{3,})/)
    if (fence) {
      if (marker && marker[1].startsWith(fence) && !line.slice(marker[0].length).trim()) fence = null
      continue
    }
    if (marker) { fence = marker[1]; continue }
    const heading = line.match(/^ {0,3}(#{1,6})(?:\s+|$)(.*)$/)
    if (heading) {
      const label = heading[2].replace(/\s+#+$/, '').trim().toLowerCase()
      key = heading[1] === '##' && headings.find(k => config[k].toLowerCase() === label)
      if (key) {
        if (key in sections) throw Error('Duplicate heading — ' + config[key])
        sections[key] = ''
      }
    } else if (key) sections[key] += line + '\n'
  }
  for (const k of headings) sections[k] = (sections[k] || '').trim()
  if (!sections.original) return null
  const written = String(meta.written || meta.date || path.split('/').pop().slice(0,10))
  const day = written.slice(0,10)
  if (!/^\d{4}-\d\d-\d\d$/.test(day) || isNaN(Date.parse(day)) ||
      new Date(day).toISOString().slice(0,10) !== day) throw Error('Set the written property to a valid date (YYYY-MM-DD).')
  const topics = [...new Set([].concat(meta.topics || [], meta.tags || []).map(t =>
    String(t).trim().replace(/^\[\[|\]\]$/g,'').replace(/^#/,'').trim()).filter(Boolean))]
  const language = String(meta.language || 'en-GB')
  return { review:reviewData(body), path, title: String(meta.title || path.split('/').pop().slice(0,-3)),
    topics, written, day, language,
    words: tokens(plain(sections.original), language).filter(x => x.isWordLike).length, ...sections }
}

// Ignore common formatting differences while keeping the original Markdown untouched.
function plain(text) {
  return text.replace(/\[([^\]]+)\]\([^)]+\)/g,'$1').replace(/\*+([^*\n]+)\*+/g,'$1')
    .replace(/\u00a0/g,' ').trim()
}
function tokens(text, lang, granularity = 'word') {
  let segmenter
  try { segmenter = new Intl.Segmenter(lang, {granularity}) }
  catch { segmenter = new Intl.Segmenter('en', {granularity}) }
  return [...segmenter.segment(text)]
}
function paragraphs(text, lang) {
  return plain(text).split(/\n\s*\n/).map(p =>
    tokens(p.replace(/\s+/g,' '),lang,'sentence').map(t => t.segment.trim()).filter(Boolean))
}

// Align by lexical overlap. A split or merge pays a small penalty so unrelated
// insertions do not displace the rest of the paragraph.
function align(left, right, lang) {
  const pa=paragraphs(left,lang),pb=paragraphs(right,lang)
  const a=pa.flat(),b=pb.flat()
  const owners=p=>p.flatMap((lines,i)=>lines.map(()=>i))
  const leftP=owners(pa),rightP=owners(pb)
  if ((a.length+1)*(b.length+1) > 60000) throw Error('These drafts are too long to compare. Split the entry into shorter parts.')
  function groups(lines) {
    return lines.map(line => {
      const words = tokens(line,lang).filter(x=>x.isWordLike).map(x=>x.segment.toLowerCase())
      return words.length ? words : [line]
    })
  }
  const x = groups(a), y = groups(b)
  const score = Array.from({length:a.length+1},()=>new Float64Array(b.length+1).fill(Infinity))
  const prev = score.map(row=>Array(row.length))
  score[0][0] = 0
  for (let i=0; i<=a.length; i++) for (let j=0; j<=b.length; j++) {
    for (const [m,n] of [[1,1],[0,1],[1,0],[1,2],[2,1]]) {
      if (i<m || j<n) continue
      let cost = .61
      if (m && n) {
        // Never absorb a new sentence into an otherwise identical neighbour.
        if (m===2 && a.slice(i-m,i).includes(b[j-1])) continue
        if (n===2 && b.slice(j-n,j).includes(a[i-1])) continue
        const u = x.slice(i-m,i).flat(), v = y.slice(j-n,j).flat()
        const counts = new Map()
        for (const word of u) counts.set(word, (counts.get(word)||0)+1)
        let matches = 0
        for (const word of v) if (counts.get(word)>0) {
          matches++
          counts.set(word,counts.get(word)-1)
        }
        const similarity=2*matches/(u.length+v.length)
        if(similarity<.34) continue
        if(m+n===3) {
          const parts=m===2?x.slice(i-m,i):y.slice(j-n,j)
          const single=m===2?v:u
          if(parts.some(part=>!part.some(word=>single.includes(word)))) continue
          if(m===2?leftP[i-2]!==leftP[i-1]:rightP[j-2]!==rightP[j-1]) continue
        }
        cost=1-similarity+(m+n-2)*.36
      }
      const total = score[i-m][j-n]+cost
      if (total < score[i][j]) {
        score[i][j] = total
        prev[i][j] = [m,n]
      }
    }
  }
  const rows = []
  let i=a.length, j=b.length
  while (i || j) {
    const [m,n] = prev[i][j]
    const before = a.slice(i-m,i).join(' '), after = b.slice(j-n,j).join(' ')
    rows.push({before, after, changed: before !== after, m, n})
    i-=m; j-=n
  }
  return rows.reverse()
}

// Longest common subsequence over words and punctuation, excluding whitespace.
function diff(before, after, lang) {
  const parts = s => tokens(s,lang).filter(t=>t.segment.trim())
  const a = parts(before), b = parts(after)
  if ((a.length+1)*(b.length+1)>500000) return [[[before,true]],[[after,true]]]
  const lengths = Array.from({length:a.length+1},()=>new Uint32Array(b.length+1))
  for(let i=a.length-1;i>=0;i--) for(let j=b.length-1;j>=0;j--)
    lengths[i][j] = a[i].segment===b[j].segment ? 1+lengths[i+1][j+1] :
      Math.max(lengths[i+1][j],lengths[i][j+1])
  let i=0,j=0
  while(i<a.length && j<b.length) {
    if(a[i].segment===b[j].segment) { a[i++].same=true; b[j++].same=true }
    else if (lengths[i+1][j]>=lengths[i][j+1]) i++
    else j++
  }
  function spans(text, list) {
    const result = []
    let end = 0
    for(const t of list) {
      const last = result.at(-1)
      if(last && last[1] === !t.same) last[0] += text.slice(end,t.index) + t.segment
      else {
        if (end<t.index) result.push([text.slice(end,t.index),false])
        result.push([t.segment,!t.same])
      }
      end = t.index+t.segment.length
    }
    if (end<text.length) result.push([text.slice(end),false])
    return result
  }
  return [spans(before,a),spans(after,b)]
}

function stats(entries, pair) {
  const days = new Map(), topics = new Map()
  let words=0, changed=0, total=0, compared=0, skipped=0
  for (const e of entries) {
    words += e.words
    days.set(e.day,(days.get(e.day)||0)+1)
    for(const t of e.topics) topics.set(t,(topics.get(t)||0)+1)
    if (!pair.every(k=>e[k])) continue
    let rows
    try { rows = compare(e,pair) } catch { skipped++; continue }
    compared++
    total += rows.length
    changed += rows.filter(r=>r.changed).length
  }
  return {days,topics,words,changed,total,compared,skipped}
}
const taxonomy={
  Language:['Grammar','Vocabulary','Collocation','Fluency','Tone'],
  Content:['Addition','Deletion','Clarification','Reconsideration'],
  Structure:['Split','Merge','Reorder','Transition']
}
function guess(r) {
  if(!r.m||!r.n) return ['Content',r.n?'Addition':'Deletion']
  if(r.m!==r.n) return ['Structure',r.m<r.n?'Split':'Merge']
  const words=s=>s.toLowerCase().match(/[\p{L}\p{N}]+/gu)||[]
  const a=words(r.before), b=words(r.after), pool=[...b]
  let shared=0
  for(const w of a) {
    const i=pool.indexOf(w)
    if(i>=0) {shared++;pool.splice(i,1)}
  }
  return shared*2 >= .65*(a.length+b.length)?['Language']:[]
}
const heading='## Revision annotations'
const fence='```draft-by-draft'
function reviewData(body) {
  const lines=body.split(/\r?\n/)
  const positions=lines.flatMap((s,i)=>s.trim()===heading?[i]:[])
  if(!positions.length) return {data:{}}
  const i=positions[0]
  if(positions.length===1 && lines[i]===heading && lines[i+1]==='' && lines[i+2]===fence && lines[i+4]==='```') {
    try {
      const data=JSON.parse(lines[i+3])
      if(data && data.constructor===Object) return {data,at:i+3}
    } catch {}
  }
  return {data:{},error:'Check the Revision annotations block in the note before saving.'}
}
function sentences(e,pair) {
  return pair.map(k=>paragraphs(e[k],e.language).flat())
}
// Fingerprint the ordered sentence boundaries as well as their contents.
function signature(lines) {
  let h=2166136261, k=5381
  for(const ch of JSON.stringify(lines)) {
    const c=ch.codePointAt(0)
    h=Math.imul(h^c,16777619)
    k=Math.imul(k,33)^c
  }
  return [h,k].join('/')
}
// Keep sentence fingerprints, never a second copy of the drafts.
const sentenceNormal=s=>s.toLowerCase().replace(/[\s\p{P}]+/gu,' ')
  .trim()
function mark(s) {
  const text=sentenceNormal(s)
  return [signature(text),text.length,[...text].reduce((n,c)=>n+c.codePointAt(0),0)]
}
function fingerprints(lines,groups) {
  const ids=rebuild(lines,groups).map(changeKey)
  return {signature:signature(lines),marks:lines.map(side=>side.map(mark)),
    keys:ids.map(id=>ids.indexOf(id)===ids.lastIndexOf(id)?id:null)}
}
// Verify a single letter edit by reconstructing candidates from the character
// sum and checking the old fingerprint. Limit work on long or unrelated edits.
function minor(old,s) {
  const [id,len,sum]=old, t=sentenceNormal(s), [key,n,total]=mark(s)
  if(id===key) return true
  if(Math.abs(n-len)>1||n>400||n<4) return false
  const delta=sum-total
  for(let i=0;i<=n;i++){
    const a=t.slice(0,i), b=t.slice(i+1)
    if(n>len){
      if(t.charCodeAt(i)===-delta && signature(a+b)===id) return true
    }else if(n===len && !delta){
      if(signature(a+t.slice(i,i+2).split('').reverse().join('')+t.slice(i+2))===id) return true
    }else{
      const c=String.fromCharCode(delta+(n<len?0:t.charCodeAt(i)))
      if(/[a-z]/.test(c)&&signature(a+c+(n<len?t.slice(i):b))===id) return true
    }
  }
  return false
}
function locations(old,lines) {
  const keys=lines.map(s=>mark(s)[0])
  const result=[]
  let start=0,end=old.length-1,last=keys.length-1
  while(start<=end && old[start][0]===keys[start]) {result[start]=start;start++}
  while(end>=start && last>=start && old[end][0]===keys[last]) result[end--]=last--
  const ids=old.map(m=>m[0])
  for(let i=start;i<=end;i++){
    const key=ids[i], j=keys.indexOf(key)
    if(j>=start&&j<=last&&keys.lastIndexOf(key)===j&&ids.lastIndexOf(key)===ids.indexOf(key)) result[i]=j
    else if(j<0 && end===last && minor(old[i],lines[i])) result[i]=i
  }
  return result
}
function recover(saved,lines,lang) {
  const old=saved.marks
  rebuild(old,saved.groups)
  const maps=old.map((side,i)=>locations(side,lines[i]))
  const rows=[]
  let x=0,y=0,i=0,j=0
  function gap(a,b){
    if(x===a&&y===b) return
    const left=lines[0].slice(x,a),right=lines[1].slice(y,b)
    const block=align(left.join('\n\n'),right.join('\n\n'),lang)
    const uncertain=left.length&&right.length&&block.some(r=>!r.m||!r.n)
    for(const r of block) rows.push(uncertain&&(!r.m||!r.n)?{...r,checkMatch:true}:r)
  }
  for(const [index,g] of saved.groups.entries()){
    const {m,n}=g
    const a=m?maps[0][i]:x,b=n?maps[1][j]:y
    const intact=(map,k,count,pos)=>Array.from({length:count},(_,h)=>map[k+h]===pos+h).every(Boolean)
    const keep=a>=x&&b>=y&&intact(maps[0],i,m,a)&&intact(maps[1],j,n,b)
    i+=m;j+=n
    if(!keep) continue
    gap(a,b)
    rows.push({...g,prior:saved.keys?.[index]})
    x=a+m;y=b+n
  }
  gap(lines[0].length,lines[1].length)
  const result=rebuild(lines,rows)
  rows.forEach((r,k)=>{
    if(r.checkMatch) result[k].checkMatch=true
    if(r.prior && result[k].changed && changeKey(result[k])!==r.prior)
      result[k].prior=r.prior
  })
  return result
}
function rebuild(lines,groups) {
  let i=0,j=0
  const rows=groups.map(({m,n,tags})=>{
    if(![m,n].every(x=>Number.isSafeInteger(x)&&x>=0)||!(m+n)||
       (tags!==undefined&&(!Array.isArray(tags)||!tags.every(t=>typeof t==='string'))))
      throw Error('Invalid review group')
    const before=lines[0].slice(i,i+m).join(' '),after=lines[1].slice(j,j+n).join(' ')
    i+=m;j+=n
    return {m,n,before,after,changed:before!==after,...(tags?{tags}:{})}
  })
  if(i!==lines[0].length||j!==lines[1].length) throw Error('Incomplete alignment')
  return rows
}
// A run of insertions and deletions has two independent sentence orders.
// Pair one from each side without crossing an already matched group.
function matchOptions(rows,i) {
  const r=rows[i]
  if(r.m && r.n) return []
  let first=i
  while(first && !(rows[first-1].m && rows[first-1].n)) first--
  const options=[]
  for(let j=first;j<rows.length;j++) {
    const other=rows[j]
    if(other.m && other.n) break
    if(Boolean(other.m)!==Boolean(r.m)) options.push(j)
  }
  return options
}
function matchTargets(rows,i,selected) {
  const choices=[i-1,i+1].filter(j=>rows[j])
  const matches=matchOptions(rows,i)
  const options=matches.filter(j=>!choices.includes(j))
  const target=choices.includes(selected)?selected:
    choices.filter(j=>matches.includes(j)).at(-1)??choices.at(-1)
  return {choices,options,target}
}
function matchWith(lines,rows,i,j) {
  if(!matchOptions(rows,i).includes(j)) throw Error('Unlink the existing match first.')
  const left=rows[i].m?i:j, right=i===left?j:i
  const start=Math.min(i,j), end=Math.max(i,j)
  const before=rows.slice(0,start), after=[]
  for(let k=start+1;k<end;k++) {
    const limit=rows[k].m?left:right
    if(k<limit) before.push(rows[k])
    else after.push(rows[k])
  }
  const group={m:rows[left].m,n:rows[right].n}
  return [rebuild(lines,[...before,group,...after,...rows.slice(end+1)]),before.length]
}
function regroup(lines,rows,index,action) {
  const next=rows.slice(), {m,n}=rows[index]
  if(action==='unlink') {
    next.splice(index,1,...Array.from({length:m+n},(_,i)=>i<m?{m:1,n:0}:{m:0,n:1}))
  } else {
    const other=rows[index+1]
    next.splice(index,2,{m:m+other.m,n:n+other.n})
  }
  return rebuild(lines,next)
}
// Share boundaries only. A different sentence, stale record or conflicting
// manual alignment keeps the two comparisons independent.
function sharedPair(e,pair) {
  if(pair[0]!=='original'||!e.suggested||!e.published) return null
  const other=pair[1]==='suggested'?pairs[2]:pairs[0]
  const lines=sentences(e,pair)
  if(JSON.stringify(lines[1])!==JSON.stringify(sentences(e,other)[1])) return null
  const data=e.review?.data??{}
  let shape
  for(const p of [pair,other]){
    const saved=data[p.join('-')]
    if(!saved) continue
    if(saved.signature!==signature(lines)) return null
    try {rebuild(lines,saved.groups)} catch {return null}
    const next=JSON.stringify(saved.groups.map(r=>[r.m,r.n]))
    if(shape && shape!==next) return null
    shape=next
  }
  return other
}

// Only an unchanged span can keep the companion comparison's own labels.
function spans(rows,fn) {
  let i=0,j=0
  return rows.map(row=>{
    const key=[i,j,row.m,row.n].join('/')
    i+=row.m;j+=row.n
    return fn(row,key)
  })
}
// Locate each group boundary by original and target sentence offsets.
function boundaries(rows) {
  const out=new Map([['0/0',0]])
  let i=0,j=0
  rows.forEach(({m,n},k)=>out.set((i+=m)+'/'+(j+=n),k+1))
  return out
}
const shapeOf=rows=>JSON.stringify(rows.map(r=>[r.m,r.n]))
function companion(e,pair) {
  if(pair[0]!=='original'||!e.suggested||!e.published) return null
  return pair[1]==='suggested'?pairs[2]:pairs[0]
}

// Transfer only edited spans with a continuous one-to-one bridge. Text and
// annotations always come from the receiving comparison.
function project(e,from,prior,edits,target) {
  const to=companion(e,from)
  if(!to || shapeOf(prior)===shapeOf(edits)) return target
  const bridge=compare(e,pairs[1])
  if(e.stale?.has('suggested-published')) return target
  const map=[]
  let left=0,right=0
  for(const row of bridge){
    const [m,n]=from[1]==='suggested'?[row.m,row.n]:[row.n,row.m]
    if(m===1 && n===1) map[left]=right
    left+=m;right+=n
  }
  const old=boundaries(prior),dest=boundaries(target),updates=[]
  let start=0,prev=0,i=0,j=0
  for(const [key,end] of boundaries(edits)){
    if(!end||!old.has(key)) continue
    const [x,y]=key.split('/').map(Number),stop=old.get(key)
    const next=edits.slice(start,end),before=prior.slice(prev,stop)
    const a=dest.get(i+'/'+map[j]),b=dest.get(x+'/'+(map[y-1]+1))
    if(y>j && a!=null && b>a && shapeOf(next)!==shapeOf(before)){
      let contiguous=true
      for(let k=j;k<y;k++) if(map[k]!==map[j]+k-j) contiguous=false
      const block=target.slice(a,b)
      if(contiguous && shapeOf(block)===shapeOf(before) && !block.some(r=>r.tags!==undefined))
        updates.push([a,b-a,next.map(({m,n})=>({m,n}))])
    }
    start=end;prev=stop;i=x;j=y
  }
  if(!updates.length) return target
  const result=target.slice()
  for(const [at,count,rows] of updates.reverse()) result.splice(at,count,...rows)
  return rebuild(sentences(e,to),result)
}

function localMatches(e,pair,rows) {
  const other=companion(e,pair)
  if(!other) return rows
  const saved=e.review?.data[other.join('-')]
  if(!saved) return rows
  const lines=sentences(e,other)
  if(saved.signature!==signature(lines)) return rows
  let edits
  try {edits=rebuild(lines,saved.groups)} catch {return rows}
  return project(e,other,align(e.original,e[other[1]],e.language),edits,rows)
}
function linkedEdit(e,pair,rows) {
  const peer=companion(e,pair)
  if(!peer || shapeOf(compare(e,pair))===shapeOf(rows)) return null
  if(sharedPair(e,pair)) return peer
  const target=compare(e,peer)
  if(e.stale?.has(pair.join('-')) || e.stale?.has(peer.join('-'))) return null
  return project(e,pair,compare(e,pair),rows,target)===target?null:peer
}
function saveReview(body,e,pair,rows,config=defaults) {
  const current=parseEntry(e.path,{written:e.written,language:e.language},body,config)
  const key=pair.join('-'), {data,at,error}=current?.review??reviewData(body)
  if(error) throw Error(error)
  if(!current||pair.some(k=>current[k]!==e[k])||
      JSON.stringify(data[key])!==JSON.stringify(e.review?.data[key]))
    throw Error('This draft changed. Refresh before saving.')
  const lines=sentences(e,pair)
  rebuild(lines,rows)
  const other=sharedPair(e,pair)
  if(other){
    const sibling=other.join('-')
    if(current[other[1]]!==e[other[1]] ||
       JSON.stringify(data[sibling])!==JSON.stringify(e.review?.data[sibling]))
      throw Error('The linked comparison changed. Refresh before saving.')
    if(data[sibling]){
      const tags=new Map(spans(data[sibling].groups,(r,id)=>[id,r.tags]))
      data[sibling].groups=spans(rows,({m,n},id)=>({m,n,tags:tags.get(id)}))
    }
  }
  const peer=companion(e,pair)
  if(peer && !other && shapeOf(rows)!==shapeOf(compare(e,pair))){
    const sibling=peer.join('-')
    if(current[peer[1]]!==e[peer[1]] || [sibling,'suggested-published'].some(k=>
       JSON.stringify(data[k])!==JSON.stringify(e.review?.data[k])))
      throw Error('The linked comparison changed. Refresh before saving.')
    const target=compare(e,peer)
    if(data[sibling] && !e.stale?.has(sibling) && !e.stale?.has(key)){
      const linked=project(e,pair,compare(e,pair),rows,target)
      if(linked!==target) data[sibling].groups=linked.map(({m,n,tags})=>({m,n,tags}))
    }
  }
  if(peer){
    const sibling=peer.join('-'), saved=data[sibling]
    if((other || shapeOf(rows)!==shapeOf(compare(e,pair))) && saved && JSON.stringify(saved.groups)!==JSON.stringify(e.review.data[sibling]?.groups))
      Object.assign(saved,fingerprints(sentences(e,peer),saved.groups))
  }
  const kept=feedbackIndex(rebuild(lines,rows))
  for(const r of compare(e,pair)) {
    if(!r.prior || !r.inference || !kept.get(changeKey(r))) continue
    const item=data.inferences?.find(f=>f.pair===key&&f.id===r.prior)
    if(item && !data.inferences.some(f=>f.pair===key&&f.id===changeKey(r))) item.id=changeKey(r)
  }
  data[key]={...fingerprints(lines,rows),groups:rows.map(({m,n,tags})=>({m,n,tags}))}
  return writeReview(body,{data,at})
}
function writeReview(body,{data,at}) {
  const json=JSON.stringify(data)
  const nl=body.includes('\r\n')?'\r\n':'\n'
  // Keep Markdown hard breaks on the last content line.
  const start=at===undefined?body.length:body.search(/^## Revision annotations\r?\n\r?\n```draft-by-draft\r?\n/m)
  const prefix=body.slice(0,start).replace(/(?:\r?\n[ \t]*)+$/, '')
  const block=[heading,'',fence,json,'```'].join(nl)
  const suffix=at===undefined?nl:body.slice(start).replace(/^## Revision annotations\r?\n\r?\n```draft-by-draft\r?\n[^\r\n]*\r?\n```/,'')
  return prefix+nl+nl+block+suffix
}

// Match only the first complete revision. Evidence is separate from user edits.
const changeKey=r=>signature([r.before,r.after])
function feedbackIndex(rows) {
  const index=new Map()
  for(const row of rows) if(row.changed) {
    const id=changeKey(row)
    index.set(id,index.has(id)?null:row)
  }
  return index
}
function validFeedback(item) {
  return item && typeof item.message==='string' && item.message.trim() && validExplanation(item)
}
function validExplanation(item) {
  return item &&
    typeof item.reason==='string' && item.reason.trim() && Array.isArray(item.tags) &&
    item.tags.length>0 && item.tags.every(tag=>typeof tag==='string' &&
      Object.entries(taxonomy).some(([name,types])=>name===tag ||
        (types.includes(tag)&&item.tags.includes(name))))
}
function importFeedback(body,e,items,config=defaults) {
  const current=parseEntry(e.path,{written:e.written,language:e.language},body,config)
  if(!current||!current.suggested||current.original!==e.original||current.suggested!==e.suggested)
    throw Error('Check the original and suggested drafts before importing feedback.')
  const {data,error}=current.review
  if(error) throw Error(error)
  const saved=data.feedback??[]
  if(!Array.isArray(saved)) throw Error('Check the saved feedback.')
  const index=feedbackIndex(compare(current,pairs[0]))
  const skipped=[]
  let added=0
  for(const item of items) {
    const id=changeKey(item), row=index.get(id)
    if(!validFeedback(item)||!row||row.before!==item.before||row.after!==item.after) {
      skipped.push('Invalid, ambiguous or unmatched change')
      continue
    }
    const old=saved.find(f=>f?.id===id)
    if(old) {
      if(old.reason!==item.reason||old.message!==item.message||JSON.stringify(old.tags)!==JSON.stringify(item.tags))
        skipped.push('Existing feedback differs')
      continue
    }
    saved.push({id,message:item.message,reason:item.reason,tags:[...new Set(item.tags)]})
    added++
  }
  data.feedback=saved
  return {body:added?writeReview(body,current.review):body,added,skipped}
}
// Retrospective interpretations never share the source field of quoted feedback.
function importInferences(body,e,items,config=defaults) {
  const current=parseEntry(e.path,{written:e.written,language:e.language},body,config)
  if(!current||pairs.flat().some(k=>current[k]!==e[k])) throw Error('Draft changed before inference.')
  const {data,error}=current.review
  if(error) throw Error(error)
  const saved=data.inferences??[]
  if(!Array.isArray(saved)) throw Error('Check saved inferences.')
  const skipped=[],indices=new Map()
  let added=0
  for(const item of items) {
    const pair=pairs.find(p=>p.join('-')===item.pair)
    if(!pair||!pair.every(k=>current[k])||!validExplanation(item)) {
      skipped.push('Invalid inference')
      continue
    }
    if(!indices.has(item.pair)) indices.set(item.pair,feedbackIndex(compare(current,pair)))
    const id=changeKey(item),row=indices.get(item.pair).get(id)
    if(!row||row.before!==item.before||row.after!==item.after||current.stale?.has(item.pair)) {
      skipped.push('Ambiguous, stale or unmatched change')
      continue
    }
    const prior=saved.find(x=>x?.pair===item.pair&&x.id===id)
    if(prior) {
      if(prior.reason!==item.reason||JSON.stringify(prior.tags)!==JSON.stringify(item.tags))
        skipped.push('Existing inference differs')
      continue
    }
    if(row.tags||row.feedback||guess(row).length) {
      skipped.push('Already classified or manually edited')
      continue
    }
    saved.push({pair:item.pair,id,tags:[...new Set(item.tags)],reason:item.reason})
    added++
  }
  data.inferences=saved
  return {body:added?writeReview(body,current.review):body,added,skipped}
}
function labelsFor(row) {
  return row.tags??row.feedback?.tags??row.inference?.tags??guess(row)
}
function breakdown(entries,pair) {
  const categories=new Map([...Object.keys(taxonomy),'Unclassified'].map(k=>[k,[]]))
  let total=0, compared=0, skipped=0, explained=0, manual=0, inferred=0
  for(const entry of entries) {
    if(!pair.every(k=>entry[k])) continue
    let rows
    try {rows=compare(entry,pair)} catch {skipped++;continue}
    compared++
    rows.forEach((row,i)=>{
      if(!row.changed) return
      total++
      if(row.feedback) explained++
      if(row.tags) manual++
      else if(row.inference&&!row.feedback) inferred++
      const tags=labelsFor(row)
      const keys=Object.keys(taxonomy).filter(name=>tags.includes(name))
      if(!keys.length) keys.push('Unclassified')
      for(const key of keys) categories.get(key).push({entry,row,number:i+1,tags})
    })
  }
  const classified=total-categories.get('Unclassified').length
  return {categories,total,compared,skipped,explained,manual,inferred,classified}
}

const cache = new WeakMap()
function compare(e,[a,b]) {
  if (!cache.has(e)) cache.set(e,{})
  const k = a+'-'+b
  const memo=cache.get(e)
  if(memo[k]) return memo[k]
  const rows=resolveRows(e,a,b,k)
  const feedback=e.review?.data.feedback
  if(k==='original-suggested' && Array.isArray(feedback)) {
    const index=feedbackIndex(rows)
    for(const item of feedback) {
      const row=index.get(item?.id)
      if(row && validFeedback(item)) row.feedback=item
    }
  }
  const inferences=e.review?.data.inferences
  if(Array.isArray(inferences)&&!e.stale?.has(k)) {
    const index=feedbackIndex(rows)
    // Only a verified minor edit may reuse an inference. Chat quotations
    // still require the exact original wording.
    for(const row of rows) if(row.prior && !index.has(row.prior) && index.get(changeKey(row))===row)
      index.set(row.prior,row)
    for(const item of inferences) {
      const row=index.get(item?.id)
      if(row && item.pair===k && validExplanation(item)) row.inference=item
    }
  }
  return memo[k]=rows
}
function resolveRows(e,a,b,k) {
  const saved=e.review?.data[k]
  if(saved) {
    const lines=sentences(e,[a,b])
    if(saved.signature===signature(lines)) {
      let rows
      try {rows=rebuild(lines,saved.groups)} catch {}
      if(rows) return localMatches(e,[a,b],rows)
    }
    if(saved.marks) {
      try {return recover(saved,lines,e.language)} catch { /* invalid snapshot */ }
    }
    ;(e.stale??=new Set()).add(k)
  }
  if(!saved && a==='original'){
    const other=sharedPair(e,[a,b])
    const source=other && e.review?.data[other.join('-')]
    if(source) return rebuild(sentences(e,[a,b]),source.groups.map(({m,n})=>({m,n})))
  }
  const auto=align(e[a],e[b],e.language)
  return saved?auto:localMatches(e,[a,b],auto)
}

// Keep sentence indices identical to those used by align(). Attach a deletion
// to its preceding paragraph, or to the start of the first paragraph.
function reading(e,pair) {
  const version=pair.at(-1)
  const blocks=plain(e[version]).split(/\n\s*\n/).map(text=>({text,edits:[]}))
  if(pair.length===1) return blocks
  const owners=paragraphs(e[version],e.language).flatMap((lines,i)=>lines.map(()=>i))
  let cursor=0
  for(const row of compare(e,pair)) {
    cursor+=row.n
    if(row.changed) blocks[owners[Math.max(0,cursor-1)]].edits.push(row)
  }
  return blocks
}

function displayVersion(e) {
  return e.published?'published':e.suggested?'suggested':'original'
}

// The reading copy is independent of the comparisons a reader opens.
// Map the first sentence of a statistics group into the displayed draft.
// For deletions, use the preceding sentence (or the first at the start).
function revisionParagraph(e,pair,row) {
  const rows=compare(e,pair)
  const at=rows.indexOf(row)
  if(at<0) return -1
  let index=rows.slice(0,at).reduce((n,r)=>n+r.n,0)
  if(!row.n) index=Math.max(0,index-1)
  const version=displayVersion(e)
  if(pair[1]!==version){
    let source=0,target=0
    for(const r of compare(e,pairs[1])){
      if(index<source+r.m){
        index=Math.max(0,target+Math.min(index-source,r.n-1))
        break
      }
      source+=r.m;target+=r.n
    }
  }
  return paragraphs(e[version],e.language).flatMap((lines,i)=>lines.map(()=>i))[index]??-1
}

function revisionPlan(e) {
  const groups=[]
  pairs.forEach((pair,index)=>{
    if(!pair.every(k=>e[k])) return
    try {
      const rows=[]
      compare(e,pair).forEach((row,i)=>{
        if(row.changed) rows.push({row,number:i+1})
      })
      groups.push({index,rows})
    } catch(error) {
      groups.push({index,rows:[],error:error.message})
    }
  })
  return {version:displayVersion(e),groups}
}

const oneDay=86400000
function habits(entries,today) {
  const days=new Map(), periods=[[],[],[],[],[]]
  let words=0
  for(const e of entries) {
    if(!days.has(e.day)) days.set(e.day,{day:e.day,words:0,entries:[]})
    const d=days.get(e.day)
    d.words+=e.words
    d.entries.push(e)
    words+=e.words
    const hour=Number(e.written.match(/[T ]([01]\d|2[0-3]):/)?.[1])
    periods[Number.isNaN(hour)?4:Math.floor(hour/6)].push(e)
  }
  const dates=[...days.keys()].sort()
  let previous,run=0,best=0
  for(const date of dates) {
    const time=Date.parse(date)
    run=time-previous===oneDay?run+1:1
    best=Math.max(best,run)
    previous=time
  }
  const recent=Array.from({length:28},(_,i)=>{
    const day=new Date(Date.parse(today)-(27-i)*oneDay).toISOString().slice(0,10)
    return days.get(day)||{day,words:0,entries:[]}
  })
  let streak=0
  for(let t=Date.parse(today);days.has(new Date(t).toISOString().slice(0,10));t-=oneDay) streak++
  return {days,dates:dates.reverse(),periods,words,best,streak,recent,
    average:entries.length?Math.round(words/entries.length):0}
}

function normal(s) {
  return s.normalize('NFKC').toLowerCase().replace(/[’‘]/g,"'")
}
// Preserve offsets while shielding dotted initials from platform-specific ICU rules.
// This runs only for vocabulary. Draft alignment keeps its original sentence indices.
function vocabularySegments(text,lang,granularity='word') {
  const masked=text.replace(/(?<![\p{L}\p{N}_])(?:[a-z]\.){2,}(?![\p{L}\p{N}_])/giu,
    abbreviation=>abbreviation.replaceAll('.','x'))
  return tokens(masked,lang,granularity)
    .filter(t=>granularity==='sentence'||t.isWordLike)
    .map(t=>text.slice(t.index,t.index+t.segment.length))
}
function forms(text,lang) {
  return vocabularySegments(plain(text).normalize('NFKC'),lang).map(normal)
}
function displayForm(word,variants) {
  if(/^i(?:'(?:m|d|ll|ve))?$/.test(word)) return 'I'+word.slice(1)
  if(/^(?:[a-z]\.){2,}$/.test(word)) {
    if(['e.g.','i.e.','a.m.','p.m.'].includes(word)) return word
    return word.toUpperCase()
  }
  if(/^\d+d$/.test(word)) return word.toUpperCase()
  // Preserve recurring or distinctive casing without capitalising sentence starters.
  const [form]=[...variants].sort((a,b)=>b[1]-a[1]||Number(b[0]===word)-Number(a[0]===word))[0]
  return /[A-Z]/.test(form) && (/^[A-Z0-9]+$/.test(form)||/[A-Z]/.test(form.slice(1)))?form:word
}
function cloudWords(words) {
  return words.filter(w=>!/[\p{Script=Han}]/u.test(w.word))
}
const lexical=new WeakMap()
function lex(e) {
  if(!lexical.has(e)) {
    const raw=vocabularySegments(plain(e.original).normalize('NFKC'),e.language)
    const list=raw.map(normal)
    const sentences=plain(e.original).split(/\n\s*\n/).flatMap(p=>
      vocabularySegments(p.replace(/\s+/g,' '),e.language,'sentence').map(s=>s.trim()))
    const examples=new Map()
    for(const s of sentences) for(const w of forms(s,e.language))
      if(!examples.has(w)) examples.set(w,s)
    lexical.set(e,{raw,list,examples,joined:' '+list.join(' ')+' ',
      published:' '+forms(e.published,e.language).join(' ')+' '})
  }
  return lexical.get(e)
}
function later(e,source) {
  if(e.day!==source.day) return e.day>source.day
  const time=x=>x.written.match(/[T ](\d\d:\d\d)/)?.[1]
  return Boolean(time(e)&&time(source)&&time(e)>time(source))
}
function vocabulary(entries) {
  const index=new Map(), phrases=new Map(), daily=new Map(), variants=new Map()
  let total=0
  const ordered=[...entries].sort((a,b)=>a.written.localeCompare(b.written))
  for(const e of ordered) {
    const {raw,list,examples,published}=lex(e)
    total+=list.length
    if(!daily.has(e.day)) daily.set(e.day,[])
    const counts=new Map()
    list.forEach((str,i)=>{
      counts.set(str,(counts.get(str)||0)+1)
      if(!variants.has(str)) variants.set(str,new Map())
      const spellings=variants.get(str)
      spellings.set(raw[i],(spellings.get(raw[i])||0)+1)
    })
    for(const [word,n] of counts) {
      if(!index.has(word)) {
        index.set(word,{word,count:0,first:e.day,sources:[]})
        daily.get(e.day).push(word)
      }
      const record=index.get(word)
      record.count+=n
      record.sources.push({e,n,sentence:examples.get(word)})
    }
    for(const line of e.notes.split('\n')) {
      const phrase=plain(line.replace(/^\s*(?:[-*+]|\d+\.)\s+/,'')).split(/\s+[—–]\s+/)[0].trim()
      const key=forms(phrase,e.language).join(' ')
      if(!key || phrases.has(key)) continue
      const match=' '+key+' '
      phrases.set(key,{phrase,source:e,adopted:published.includes(match),
        reused:ordered.filter(other=>later(other,e)&&lex(other).joined.includes(match))})
    }
  }
  for(const w of index.values()) w.display=displayForm(w.word,variants.get(w.word))
  return {total,daily,words:[...index.values()].sort((a,b)=>b.count-a.count||a.word.localeCompare(b.word)),
    phrases:[...phrases.values()]}
}
// A sync agent supplies meaning. The plugin checks sentence coverage and
// order, and never edits a saved comparison or moves existing evidence.
function prepareMatches({path,meta,body,config={}}) {
  const settings={...defaults,...config}
  const parse=text=>parseEntry(path,meta,text,settings)
  const entry=parse(body)
  if(!entry||entry.review.error) throw Error('Check the entry and review block.')
  const candidates=[], snapshots=new Map()
  for(const pair of pairs) {
    if(!pair.every(k=>entry[k])) continue
    const key=pair.join('-'), rows=compare(entry,pair)
    const locked=!!entry.review.data[key] || entry.stale?.has(key)
    const lines=sentences(entry,pair)
    snapshots.set(key,{pair,rows,lines,locked})
    let i=0,j=0
    const groups=rows.map(({m,n,before,after,changed},index)=>{
      const group={group:index+1,m,n,before,after,
        check:changed && (!m||!n||m!==n||/[\u3400-\u9fff]/u.test(before+after)),
        left:lines[0].slice(i,i+m),right:lines[1].slice(j,j+n)}
      i+=m;j+=n
      return group
    })
    if(groups.some(g=>g.check)) candidates.push({pair:key,locked,groups})
  }
  function apply(plans) {
    const data={...entry.review.data}
    let added=0
    const used=new Set()
    for(const {pair:key,groups} of plans) {
      if(!snapshots.has(key)||used.has(key)) throw Error('Unknown or duplicate comparison')
      used.add(key)
      const {lines,rows,locked}=snapshots.get(key)
      let i=0,j=0
      const next=groups.map(({left,right})=>{
        if(!Array.isArray(left)||!Array.isArray(right)||!(left.length+right.length)||
          left.some((s,k)=>s!==lines[0][i+k])||right.some((s,k)=>s!==lines[1][j+k]))
          throw Error('Sentence mismatch or reordering')
        i+=left.length;j+=right.length
        return {m:left.length,n:right.length}
      })
      rebuild(lines,next)
      if(shapeOf(rows)===shapeOf(next)) continue
      if(locked) throw Error('Preserve saved matches')
      data[key]={...fingerprints(lines,next),groups:next}
      added++
    }
    if(!added) return {body,added}
    const result=writeReview(body,{...entry.review,data})
    const check=parse(result)
    for(const k of ['original','suggested','published','notes'])
      if(check[k]!==entry[k]) throw Error('Unexpected text change')
    for(const [key,{pair,rows,locked}] of snapshots) {
      const now=compare(check,pair)
      if((locked&&shapeOf(now)!==shapeOf(rows)) ||
         (used.has(key)&&data[key]&&shapeOf(now)!==shapeOf(data[key].groups)))
        throw Error('Conflicting linked matches')
      const keep=new Set(spans(now,(_,id)=>id))
      if(spans(rows,(r,id)=>(r.tags||r.feedback||r.inference)&&!keep.has(id)).some(Boolean))
        throw Error('Preserve annotated groups')
    }
    return {body:result,added}
  }
  return {candidates,apply}
}

module.exports={prepareMatches,revisionParagraph,linkedEdit,sharedPair,cloudWords,matchTargets,importInferences,importFeedback,labelsFor,breakdown,matchWith,matchOptions,taxonomy,guess,regroup,sentences,saveReview,defaults,pairs,displayVersion,revisionPlan,parseEntry,align,diff,stats,compare,plain,reading,habits,vocabulary}

return module.exports})()
const gardenHtml = (()=>{const module={};
// Construct the public-facing document from an allowlist. No Markdown renderer,
// scripts, linked assets, private metadata, file names or unpublished versions.
const escape = s => s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;')
module.exports = function gardenHtml(entries) {
  const cards = entries.filter(e=>e.published.trim()).map((e,i)=>{
    const paragraphs = e.published.trim().split(/\n\s*\n/).map(p=>'<p>'+escape(p)+'</p>').join('')
    return '<article><div class="stamp">'+e.day+'   /   '+String(i+1).padStart(2,'0')+'</div>'+
      '<h2>'+escape(e.title)+'</h2>'+paragraphs+'</article>'
  })
  return [
    '<!doctype html><html lang="en"><meta charset="utf-8">',
    '<meta name="viewport" content="width=device-width,initial-scale=1">',
    '<meta http-equiv="Content-Security-Policy" content="default-src \'none\'; style-src \'unsafe-inline\'">',
    '<title>CTZInEnglish · A diary</title><style>',
    'body{margin:0;background:#f2f1e9;color:#24352b;font:18px/1.65 Georgia,serif}',
    'main{max-width:1180px;margin:auto;padding:clamp(18px,5vw,72px)}',
    'header{border-bottom:1px solid #9ea998;margin-bottom:32px;padding-bottom:18px}',
    'h1,h2{font-weight:400;letter-spacing:-.045em;line-height:1.1;text-wrap:balance}',
    'h1{font-size:clamp(39px,7vw,82px);margin:.25em 0}h1 i{color:#537354}',
    'h2{font-size:clamp(30px,4vw,45px);margin:.65em 0}p{white-space:pre-line;margin:1em 0}',
    '.stamp{font:12px/1.5 ui-monospace,monospace;color:#566c54;letter-spacing:.1em;white-space:pre-wrap}',
    'section{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,430px),1fr));gap:22px;align-items:start}',
    'article{background:#fffef8;overflow-wrap:anywhere;border:1px solid #d8dacc;padding:clamp(18px,4vw,53px);border-radius:4px}',
    'article:only-child{max-width:66ch;margin:auto}article p:last-child{margin-bottom:0}',
    '</style><main><header><div class="stamp">FIELD NOTES &nbsp; / &nbsp; A PERSONAL DIARY</div>',
    '<h1>CTZ<i>InEnglish</i></h1></header><section>',
    cards.join('') || '<p>No published entries yet.</p>',
    '</section></main></html>'
  ].join('\n')
}

return module.exports})()
const viewId = 'draft-by-draft'
const names = {original:'Original', suggested:'Suggested', published:'Published'}
const quantity = (n, singular, plural=singular+'s') => n+' '+(n===1?singular:plural)
const entryCount = n => quantity(n,'entry','entries')
const revisionCount = s => s.changed+' of '+quantity(s.total,'sentence group')+' changed'
const label = p => p.map(k=>names[k]).join(' → ')
const dateTime = () => {
  const now = new Date()
  return new Date(now.getTime()-now.getTimezoneOffset()*60000).toISOString().slice(0,16)
}
function el(parent, tag, cls, text) {
  const node = parent.createEl(tag,{cls})
  if(text !== undefined) node.textContent = text
  return node
}
function button(parent, text, action, cls='') {
  const b = el(parent,'button',cls,text)
  b.onclick = action
  return b
}
// Obsidian shows aria-label as a tooltip over the entire container.
function labelFrom(container,...labels) {
  const prefix='dbd-'+crypto.randomUUID()
  container.setAttribute('aria-labelledby',labels.map((node,i)=>{
    node.id=prefix+'-'+i
    return node.id
  }).join(' '))
}
const commonEnglish=new Set(('a an the i me my mine we us our ours you your yours he him his she her hers it its they them their theirs '+
  'this that these those and but or if so as than for of on in at by with from to into about out up '+
  'am is are was were be being been do does did have has had can could will would should may might must '+
  "not no there here what when where who which how why then just also very some all any more i'm i've i'll i'd it's don't didn't").split(' '))
const wideAt=1040
class Journal extends ItemView {
  constructor(leaf, plugin) {
    super(leaf)
    this.plugin = plugin
    this.page = 'garden'
    this.wordQuery = ''
    this.section = 'words'
    this.mode = 0
    this.onlyChanges = false
    this.topic = ''
    this.day = ''
    this.generation = 0
  }
  getViewType() { return viewId }
  getDisplayText() { return 'Draft by Draft' }
  getIcon() { return 'book-open-text' }
  async onOpen() {
    this.contentEl.addClass('dbd')
    this.observer=new ResizeObserver(()=>{
      const width=this.contentEl.clientWidth
      if(width && this.current && this.entries && (width>=wideAt)!==this.isWide)
        this.render(0)
    })
    this.observer.observe(this.contentEl)
    await this.refresh()
  }
  async onClose() { this.observer?.disconnect(); this.generation++ }
  async refresh() {
    const generation = ++this.generation
    const cfg = this.plugin.config
    const vault = this.app.vault
    const entries = [], errors = []
    const files = vault.getMarkdownFiles().filter(f=>f.path.startsWith(cfg.folder+'/'))
    for(const f of files) {
      if (generation !== this.generation) return
      try {
        const content = await vault.cachedRead(f)
        const info = getFrontMatterInfo(content)
        const meta = info.exists ? parseYaml(info.frontmatter) || {} : {}
        const entry = parseEntry(f.path,meta,content.slice(info.contentStart),cfg)
        if(entry) entries.push(entry)
      } catch (err) { errors.push(f.basename+' · '+err.message) }
    }
    if (generation !== this.generation) return
    // Keep the reader in place when Obsidian refreshes after a correction.
    const root=this.contentEl
    const positions=['.dbd-final','.dbd-side'].map(sel=>[sel,root.querySelector(sel)?.scrollTop])
    const opened=Array.from(root.querySelectorAll('.dbd-revision,.dbd-edit'),d=>d.open)
    this.entries = entries.sort((a,b)=>b.written.localeCompare(a.written)||a.path.localeCompare(b.path))
    this.errors = errors
    this.render()
    if(this.current) {
      root.querySelectorAll('.dbd-revision,.dbd-edit').forEach((d,i)=>{
        if(i<opened.length) d.open=opened[i]
      })
      for(const [sel,y] of positions) {
        const node=root.querySelector(sel)
        if(node && y!=null) node.scrollTop=y
      }
    }
  }
  switchPage(page) {
    this.page=page
    this.current=null
    this.render(0)
  }
  openEntry(e,mode,row) {
    // Keep the actual view so open word lists, pagination, and keyboard focus survive a round-trip.
    this.returnView={node:this.contentEl.firstElementChild,scroll:this.contentEl.scrollTop,
      entries:this.entries,focus:this.contentEl.ownerDocument.activeElement}
    this.current=e.path
    this.mode=mode ?? (e.published ? (e.suggested ? 1 : 2) : e.suggested ? 0 : -1)
    this.onlyChanges=false
    this.jumpRow=row
    this.render(0)
    this.jumpRow=null
    const root=this.contentEl
    const group=root.querySelector('.dbd-jump')
    if(!group) return root.querySelector('.dbd-nav button')?.focus({preventScroll:true})
    group.closest('details').open=true
    group.tabIndex=-1
    group.focus({preventScroll:true})
    const side=group.closest('.dbd-side')
    const pane=side||root
    pane.scrollTop+=group.getBoundingClientRect().top-pane.getBoundingClientRect().top-
      (side?.querySelector('.dbd-side-head')?.offsetHeight||0)-12
    if(side){
      const card=root.querySelector('.dbd-final')
      const index=revisionParagraph(e,pairs[mode],row)
      const paragraph=card.querySelectorAll('.dbd-prose')[index]
      if(paragraph){
        paragraph.addClass('dbd-jump')
        card.scrollTop+=paragraph.getBoundingClientRect().top-card.getBoundingClientRect().top-
          Math.max(16,(card.clientHeight-paragraph.offsetHeight)/2)
      }
    }
  }
  render(scroll=this.contentEl.scrollTop) {
    const root=this.contentEl
    this.adjustment=null
    root.empty()
    const page=el(root,'div','dbd-page')
    page.lang='en-GB'
    const current=this.entries.find(e=>e.path===this.current)
    if(this.returnView?.entries!==this.entries) this.returnView=null
    if(current) this.reader(page,current)
    else if(this.page==='preview') this.preview(page)
    else {
      this.current=null
      const bar=el(page,'nav','dbd-row dbd-nav')
      for(const [id,title,icon] of [['garden','Garden','sprout'],['words','Vocabulary','book-a'],['habits','Writing habits','chart-no-axes-column']]) {
        const b=button(bar,title,()=>this.switchPage(id),'dbd-tab')
        const symbol=el(b,'span','dbd-ico')
        setIcon(symbol,icon)
        b.prepend(symbol)
        pressed(b,this.page===id)
      }
      const tools=el(bar,'div','dbd-row dbd-tools')
      iconButton(tools,'refresh-cw','Refresh',()=>this.refresh())
      iconButton(tools,'eye','Preview published entries',()=>this.switchPage('preview'))
      button(tools,'+ New entry',()=>this.plugin.createEntry(),'dbd-write')
      for(const error of this.errors) el(page,'p','dbd-warn',error)
      const title=el(page,'header','dbd-title')
      const h=el(title,'h1','')
      if(this.page==='garden') {
        el(h,'span','','CTZ')
        el(h,'em','','InEnglish')
      } else h.textContent=this.page==='words'?'Vocabulary':'Writing habits'
      const count=el(title,'span','dbd-count')
      const counts=new Map()
      for(const e of this.entries) for(const t of e.topics) counts.set(t,(counts.get(t)||0)+1)
      if(!counts.has(this.topic)) this.topic=''
      const tags=el(page,'div','dbd-row dbd-tags')
      for(const [t,n] of [['',this.entries.length],...[...counts].sort((a,b)=>b[1]-a[1])]) {
        const b=button(tags,t||'All topics',()=>{
          this.topic=t===this.topic?'':t
          this.day=''
          this.render(0)
        },'dbd-tag')
        el(b,'small','',n)
        pressed(b,this.topic===t)
      }
      const entries=this.entries.filter(e=>!this.topic||e.topics.includes(this.topic))
      if(!entries.some(e=>e.day===this.day)) this.day=''
      const shown=this.page==='garden'&&this.day?entries.filter(e=>e.day===this.day).length:entries.length
      count.textContent=(shown===this.entries.length?'':shown+' of ')+entryCount(this.entries.length)
      if(!entries.length) el(page,'p','dbd-muted','Select “New entry” and write under “'+this.plugin.config.original+'” to see your first card here.')
      else if(this.page==='words') this.words(page,entries)
      else if(this.page==='habits') this.habits(page,entries)
      else this.cards(page,entries)
    }
    root.scrollTop=scroll
  }
  cards(page,entries) {
    if(this.day) button(page,this.day+'  ×',()=>{this.day='';this.render(0)},'dbd-tag dbd-date')
    const grid=el(page,'div','dbd-grid')
    for(const e of entries.filter(e=>!this.day||e.day===this.day)) {
      const version=displayVersion(e)
      const card=button(grid,'',()=>this.openEntry(e),'dbd-card')
      const meta=el(card,'span','dbd-card-top')
      el(meta,'span','dbd-stamp',stamp(e))
      specimen(card,e.title)
      const title=el(card,'strong','dbd-name',e.title)
      el(card,'span','dbd-excerpt',plain(e[version]).replace(/\s+/g,' '))
      const foot=el(card,'span','dbd-foot')
      el(foot,'span','dbd-subject',e.topics.join(' · ')||'—')
      labelFrom(card,title,el(foot,'span','dbd-state '+version,names[version]))
    }
  }
  reader(page,e) {
    page.addClass('dbd-reader')
    const actions=el(page,'div','dbd-row dbd-nav')
    const back=()=>{
      const saved=this.returnView
      this.returnView=null
      this.current=null
      if(!saved) return this.render(0)
      this.contentEl.replaceChildren(saved.node)
      this.contentEl.scrollTop=saved.scroll
      if(saved.node.contains(saved.focus)) saved.focus.focus({preventScroll:true})
    }
    button(actions,'← '+({garden:'Garden',words:'Vocabulary',habits:'Writing habits'})[this.page],back,'dbd-link')
    button(actions,'Edit note ↗',()=>this.app.workspace.openLinkText(e.path,'',true),'dbd-link dbd-tools')
    this.isWide=this.contentEl.clientWidth>=wideAt
    if(this.isWide) return this.wideReader(page,e)
    el(page,'div','dbd-stamp',stamp(e)+'   /   '+quantity(e.words,'word')+' in the original')
    el(page,'h1','',e.title)
    el(page,'div','dbd-subject',e.topics.join(' · '))
    const controls=el(page,'div','dbd-row dbd-versions')
    if(!pairs[this.mode]?.every(k=>e[k])) this.mode=-1
    for(const [i,pair] of [[-1,['original']],...pairs.entries()]) {
      if(!pair.every(k=>e[k])) continue
      pressed(button(controls,label(pair),()=>{
        this.mode=i;this.onlyChanges=false;this.render(0)
      },'dbd-tag'),this.mode===i)
    }
    const pair=pairs[this.mode]||['original']
    let blocks, unavailable=false
    try { blocks=reading(e,pair) }
    catch(err) {
      el(page,'p','dbd-warn',err.message+' Showing the full text only.')
      unavailable=true
      blocks=reading(e,[pair.at(-1)])
    }
    const changedBlocks=blocks.filter(b=>b.edits.length).length
    const n=blocks.reduce((sum,b)=>sum+b.edits.length,0)
    const sub=el(page,'div','dbd-row dbd-muted')
    let toggle
    const syncLabel=()=>{
      if(toggle) toggle.textContent=page.querySelector('.dbd-edit:not([open])')?'Expand all':'Collapse all'
    }
    el(sub,'span','',names[pair.at(-1)]+(pair.length>1?' · '+quantity(n,'change'):''))
    if(pair.length===2 && !unavailable) reviewWarning(page,e,pair)
    if(n) {
      button(sub,this.onlyChanges?'Show full text':'Changes only',()=>{this.onlyChanges=!this.onlyChanges;this.render(0)},'dbd-link dbd-tools')
      if(!this.onlyChanges&&changedBlocks>1) {
        toggle=button(sub,'Expand all',()=>{
          const list=[...page.querySelectorAll('.dbd-edit')]
          const open=list.some(d=>!d.open)
          for(const d of list) d.open=open
          syncLabel()
        },'dbd-link')
      }
    }
    const numbers=new Map((n?compare(e,pair):[]).map((r,i)=>[r,i+1]))
    let seen=0
    for(const block of blocks) {
      if(!this.onlyChanges||!n) el(page,'p','dbd-prose',block.text)
      if(!block.edits.length) continue
      const edits=el(page,'details','dbd-edit')
      edits.ontoggle=syncLabel
      edits.open=this.onlyChanges||!seen
      el(edits,'summary','',quantity(block.edits.length,'change')+' · '+label(pair))
      for(const row of block.edits) changeGroup(edits,e,pair,row,numbers.get(row),this)
      seen+=block.edits.length
    }
    if(e.notes) {
      heading(page,this.plugin.config.notes)
      el(page,'div','dbd-prose',e.notes)
    }
    button(page,'← Back',back,'dbd-link')
  }
  wideReader(page,e) {
    page.addClass('dbd-wide')
    const desk=el(page,'div','dbd-desk')
    const {version,groups}=revisionPlan(e)
    const card=el(desk,'article','dbd-final')
    card.tabIndex=0
    const meta=el(card,'div','dbd-card-meta')
    el(meta,'span','',stamp(e))
    const status=el(meta,'span','',names[version]+(version==='published'?'':' · No published version'))
    el(meta,'span','dbd-bloom').setAttribute('aria-hidden','true')
    const copy=el(card,'div','dbd-copy')
    labelFrom(card,status,el(copy,'h1','',e.title))
    for(const p of plain(e[version]).split(/\n\s*\n/)) el(copy,'p','dbd-prose',p)
    const footer=el(card,'footer','dbd-card-meta')
    el(footer,'span','',this.app.vault.getName())
    el(footer,'span','',e.topics.join('  ·  '))

    const side=el(desk,'aside','dbd-side')
    side.tabIndex=0
    const head=el(side,'div','dbd-side-head')
    labelFrom(side,el(head,'h2','dbd-heading','Revisions'))
    const tabs=el(head,'div','dbd-row')
    const panels=new Map()
    const addPanel=(key,title)=>{
      const b=button(tabs,title,()=>show(key),'dbd-tag')
      const panel=el(side,'div','dbd-panel')
      panels.set(key,{b,panel})
      return panel
    }
    const show=key=>{
      for(const [id,{b,panel}] of panels) {
        pressed(b,key===id)
        panel.hidden=key!==id
      }
      side.scrollTop=0
    }
    const history=addPanel('edits','Changes')
    if(!groups.length) el(history,'p','dbd-muted','Only the original is available. Add a suggested or published version to compare drafts.')
    const sections=[]
    for(const {index,rows,error} of groups) {
      const pair=pairs[index]
      const section=el(history,'details','dbd-revision')
      sections.push(section)
      section.open=index===this.mode
      const summary=el(section,'summary','')
      el(summary,'span','',label(pair))
      el(summary,'small','dbd-muted',error?'Comparison unavailable':quantity(rows.length,'change'))
      if(!error) reviewWarning(section,e,pair)
      if(error) el(section,'p','dbd-warn',error)
      else if(!rows.length) el(section,'p','dbd-muted','These versions are identical.')
      else rows.forEach(({row,number})=>changeGroup(section,e,pair,row,number,this))
    }
    if(sections.length>1) {
      const toggle=button(history,'Expand all',()=>{
        const open=sections.some(s=>!s.open)
        for(const section of sections) section.open=open
        sync()
      },'dbd-link dbd-all')
      history.prepend(toggle)
      const sync=()=>{toggle.textContent=sections.every(s=>s.open)?'Collapse all':'Expand all'}
      for(const section of sections) section.ontoggle=sync
    }
    for(const key of ['original','suggested']) {
      if(key===version||!e[key]) continue
      const panel=addPanel(key,names[key]+' text')
      for(const p of plain(e[key]).split(/\n\s*\n/)) el(panel,'p','dbd-prose',p)
    }
    if(e.notes) {
      const notes=el(side,'div','dbd-lessons')
      el(notes,'h3','',this.plugin.config.notes)
      el(notes,'div','dbd-prose',e.notes)
    }
    show(this.mode===-1&&panels.has('original')?'original':'edits')
  }
  source(parent,e,caption,mode,row) {
    const b=button(parent,'',()=>this.openEntry(e,mode,row),'dbd-source')
    el(b,'span','',e.title+' ↗')
    el(b,'small','dbd-muted',caption)
    return b
  }
  words(page,entries) {
    const {words,total,phrases,daily}=vocabulary(entries)
    const reused=phrases.filter(p=>p.reused.length)
    metrics(page,[[total,'Words in original drafts'],[words.length,'Distinct word forms'],[phrases.length,'Saved phrases'],[reused.length,'Phrases reused']])
    const tabs=el(page,'div','dbd-row dbd-modes')
    for(const [id,title] of [['words','Word frequency'],['new','First use by day'],['phrases','Phrase reuse']])
      pressed(button(tabs,title,()=>{this.section=id;this.render(0)},'dbd-tag'),this.section===id)
    const body=el(page,'div','')
    if(this.section==='phrases') {
      el(body,'p','dbd-muted','A phrase counts as reused when the same words appear together in a later original draft. Entries from the same day need timestamps to establish their order.')
      if(!phrases.length) el(body,'p','','Add one phrase per line under “'+this.plugin.config.notes+'” to start tracking it.')
      for(const p of phrases) {
        const row=el(body,'div','dbd-phrase')
        el(row,'strong','',p.phrase)
        this.source(row,p.source,'First saved · '+stamp(p.source)+(p.adopted?' · Also in the published version':''),p.adopted?2:undefined)
        if(!p.reused.length) el(row,'span','dbd-muted','Not reused yet')
        for(const e of p.reused) this.source(row,e,'Reused · '+stamp(e),-1)
      }
      return
    }
    const addWord=(parent,w)=>{
      const d=el(parent,'details','dbd-word')
      const s=el(d,'summary','')
      el(s,'strong','',w.display)
      el(s,'small','dbd-muted',quantity(w.count,'use')+' · '+entryCount(w.sources.length))
      d.ontoggle=()=>{
        if(!d.open||d.childElementCount>1) return
        for(const {e,n,sentence} of w.sources) {
          const ref=this.source(d,e,stamp(e)+' · '+quantity(n,'use'),-1)
          el(ref,'span','dbd-example',sentence)
        }
      }
    }
    const ratio=total?(words.length*100/total).toFixed(1)+'%':'—'
    const single=words.filter(w=>w.count===1).length
    el(body,'p','dbd-muted',total
      ? 'Distinct forms make up '+ratio+' of the word count. You used '+quantity(single,'form')+' just once. '+(this.section==='new'?'Expand a day to explore its words.':'Larger words appear more often. Select a word for counts and examples.')
      : 'No words to analyse in these drafts.')
    if(this.section==='new') {
      const byName=new Map(words.map(w=>[w.word,w]))
      for(const [day,list] of [...daily].reverse()) {
        const group=el(body,'details','dbd-day')
        el(group,'summary','',day+' · '+quantity(list.length,'new word form'))
        group.ontoggle=()=>{
          if(group.open&&group.childElementCount===1)
            for(const word of list) addWord(group,byName.get(word))
        }
      }
      return
    }
    const tools=el(body,'div','dbd-row')
    const input=el(tools,'input','dbd-search')
    input.type='search'
    input.placeholder='Search words…'
    input.setAttribute('aria-label','Search words in original drafts')
    input.value=this.wordQuery
    const once=button(tools,'Used once',()=>{
      this.single=!this.single
      pressed(once,!!this.single)
      draw()
    },'dbd-tag')
    pressed(once,!!this.single)
    const hide=button(tools,'Hide common English words',()=>{
      this.hideCommon=!this.hideCommon
      pressed(hide,this.hideCommon)
      draw()
    },'dbd-tag')
    pressed(hide,!!this.hideCommon)
    const visible=cloudWords(words)
    const cloud=el(body,'div','dbd-cloud')
    const draw=()=>{
      cloud.empty()
      const q=this.wordQuery.normalize('NFKC').toLowerCase().trim().replace(/’/g,"'")
      const filtered=visible.filter(w=>(!this.single||w.count===1)&&w.word.includes(q)
        &&(!this.hideCommon||!commonEnglish.has(w.word)))
      if(!filtered.length) {
        el(cloud,'p','dbd-muted','No matches. Try another search or clear the filters.')
        return
      }
      // Keep sizes stable while searching. The vocabulary index is frequency-sorted.
      const peak=visible[0].count
      let active, panel
      const close=()=>{
        if(!active) return
        active.setAttribute('aria-expanded','false')
        panel.remove()
        active=null
      }
      const show=(b,w)=>{
        const repeat=active===b
        close()
        if(repeat) return
        active=b
        b.setAttribute('aria-expanded','true')
        panel=el(cloud,'div','dbd-context')
        b.after(panel)
        const head=el(panel,'div','dbd-row')
        el(head,'strong','',w.display)
        el(head,'small','dbd-muted',quantity(w.count,'use')+' · '+entryCount(w.sources.length))
        button(head,'Close',()=>{close();b.focus({preventScroll:true})},'dbd-link dbd-tools')
        for(const {e,n,sentence} of w.sources) {
          const ref=this.source(panel,e,stamp(e)+' · '+quantity(n,'use'),-1)
          el(ref,'span','dbd-example',sentence)
        }
        panel.onkeydown=event=>{
          if(event.key==='Escape') { close();b.focus() }
        }
        if(b.isConnected) head.scrollIntoView({block:'nearest'})
      }
      let offset=0
      const batch=()=>{
        for(const w of filtered.slice(offset,offset+500)) {
          const b=button(cloud,w.display,()=>show(b,w),'dbd-cloud-word')
          b.style.setProperty('--weight',String(Math.log(w.count)/Math.log(Math.max(peak,2))))
          b.setAttribute('aria-expanded','false')
          b.setAttribute('aria-description',quantity(w.count,'use')+' in '+entryCount(w.sources.length))
          b.onkeydown=event=>{if(event.key==='Escape'&&active===b) close()}
        }
        offset+=500
        if(offset<filtered.length) {
          const more=button(cloud,'Show more · '+(filtered.length-offset)+' left',()=>{more.remove();batch()},'dbd-link')
        }
      }
      batch()
    }
    input.oninput=()=>{this.wordQuery=input.value;draw()}
    draw()
  }
  revisionTypes(page,entries) {
    heading(page,'Revision types')
    const picker=el(page,'div','dbd-row dbd-versions')
    const body=el(page,'div','dbd-breakdown')
    const tabs=pairs.map((p,i)=>button(picker,label(p),()=>show(i),'dbd-tag'))
    const show=i=>{
      this.typePair=i
      tabs.forEach((tab,j)=>pressed(tab,j===i))
      body.empty()
      const pair=pairs[i]
      const {categories,total,compared,skipped,explained,manual,inferred,classified}=breakdown(entries,pair)
      if(skipped) el(body,'p','dbd-warn','Skipped '+entryCount(skipped)+' due to length.')
      if(!total) {
        el(body,'p','dbd-muted',compared?'No changes in this comparison.':'No entries with both versions.')
        return
      }
      el(body,'p','dbd-muted',quantity(total,'changed group')+' across '+entryCount(compared)+
        ' · '+manual+' manually labelled'+' · '+inferred+' AI inferred'+(i===0?' · '+explained+' with feedback':''))
      const coverage=el(body,'div','dbd-coverage')
      el(coverage,'strong','','Classification coverage')
      const track=el(coverage,'div','dbd-track')
      el(track,'span','').style.width=(100*classified/total)+'%'
      el(coverage,'span','',classified+' / '+total+' · '+Math.round(100*classified/total)+'%')
      el(body,'small','dbd-muted','Revision composition · Share of classified groups')
      for(const [category,items] of categories) {
        if(!items.length&&category==='Unclassified') continue
        const section=el(body,items.length?'details':'div','dbd-period dbd-day')
        const line=el(section,items.length?'summary':'div','dbd-type-line')
        el(line,'strong','',category)
        const track=el(line,'div','dbd-track')
        const fraction=category==='Unclassified'?0:items.length/(classified||1)
        el(track,'span','').style.width=(100*fraction)+'%'
        if(category==='Unclassified') {
          track.remove()
          el(line,'span','',quantity(items.length,'group'))
        } else el(line,'span','',items.length+' · '+Math.round(100*fraction)+'%')
        if(!items.length) continue
        let loaded=false
        section.ontoggle=()=>{
          if(!section.open||loaded) return
          loaded=true
          const filters=el(section,'div','dbd-badges')
          const results=el(section,'div','dbd-samples')
          const types=taxonomy[category]||[]
          const choices=types.filter(t=>items.some(x=>x.tags.includes(t)))
          const draw=type=>{
            results.empty()
            for(const b of filters.children) pressed(b,b.dataset.type===type)
            const hits=type?items.filter(x=>x.tags.includes(type)):items
            let cursor=0
            const more=()=>{
              for(const {entry,row,number} of hits.slice(cursor,cursor+10)) {
                const sample=el(results,'article','dbd-sample')
                this.source(sample,entry,entry.day+' · Group '+number,i,row)
                const sides=diff(row.before,row.after,entry.language)
                for(const [j,parts] of sides.entries()) {
                  if(!parts.length) continue
                  const block=el(sample,'div','dbd-sample-version')
                  const single=!row.m||!row.n
                  el(block,'small','dbd-muted',names[pair[j]]+(single?(j?' · Added':' · Removed'):''))
                  const sentence=el(block,'div','dbd-example')
                  for(const [text,changed] of parts)
                    el(sentence,changed&&!single?(j?'ins':'del'):'span','',text)
                }
                feedbackNote(sample,row)
              }
              cursor+=10
              if(cursor<hits.length) {
                const next=button(results,'Show more',()=>{next.remove();more()},'dbd-link')
              }
            }
            more()
          }
          if(choices.length) for(const type of ['',...choices]) {
            const title=type?type+' · '+items.filter(x=>x.tags.includes(type)).length:'All'
            button(filters,title,()=>draw(type),'dbd-tag').dataset.type=type
          }
          draw('')
        }
      }
      el(body,'p','dbd-muted','Expand a category to see examples. A group can have several labels, so percentages may exceed 100% in total.')
    }
    show(this.typePair??0)
  }
  habits(page,entries) {
    const h=habits(entries,dateTime().slice(0,10))
    metrics(page,[[h.words,'Words in original drafts'],[h.average,'Words per entry'],[h.days.size,'Writing days'],[h.streak+' / '+h.best,'Streak in days · current / best']])
    const openDay=day=>{this.day=day;this.switchPage('garden')}
    this.revisionTypes(page,entries)
    heading(page,'Writing rhythm')
    const active=h.recent.filter(d=>d.entries.length)
    const recentWords=active.reduce((sum,d)=>sum+d.words,0)
    el(page,'p','dbd-muted',active.length
      ? 'Last 28 days · '+quantity(active.length,'writing day')+' · '+quantity(recentWords,'word')+'. Stronger green indicates more words. Select a day to see its entries.'
      : 'No entries in the last 28 days.')
    const rhythm=el(page,'div','dbd-calendar')
    const peak=Math.max(1,...active.map(d=>d.words))
    for(const d of h.recent) {
      const b=button(rhythm,d.day.slice(-2),()=>openDay(d.day),'dbd-dot')
      b.disabled=!d.entries.length
      b.title=d.day+' · '+entryCount(d.entries.length)+' · '+quantity(d.words,'word')
      b.setAttribute('aria-label',b.title)
      if(!b.disabled) b.style.setProperty('--amount',Math.round(100*d.words/peak)+'%')
    }
    const cols=el(page,'div','dbd-columns')
    const time=el(cols,'div',''), days=el(cols,'div','')
    heading(time,'Time of day')
    el(time,'p','dbd-muted','Expand a time slot to see what you wrote.')
    const refs=(parent,list)=>{
      for(const e of list) this.source(parent,e,stamp(e)+' · '+quantity(e.words,'word'))
    }
    h.periods.forEach((list,i)=>{
      if(i===4&&!list.length) return
      const group=el(time,'details','dbd-period')
      const summary=el(group,'summary','')
      el(summary,'span','',['00 – 06','06 – 12','12 – 18','18 – 24','Unknown'][i])
      const track=el(summary,'span','dbd-track')
      el(track,'span','').style.width=(100*list.length/entries.length)+'%'
      el(summary,'span','',entryCount(list.length))
      if(list.length) refs(group,list)
      else el(group,'small','dbd-muted','No entries in this time slot.')
    })
    heading(days,'Daily breakdown')
    el(days,'p','dbd-muted','Expand a date to see the time and word count for each entry.')
    for(const day of h.dates) {
      const d=h.days.get(day)
      const group=el(days,'details','dbd-day')
      const header=el(group,'summary','dbd-day-header')
      el(header,'span','',day+' · '+entryCount(d.entries.length)+' · '+quantity(d.words,'word'))
      group.open=day===h.dates[0]
      button(header,'View entries for this day →',event=>{
        event.preventDefault()
        event.stopPropagation()
        openDay(day)
      },'dbd-link dbd-day-action')
      refs(group,d.entries)
    }
    heading(page,'Revision history')
    el(page,'p','dbd-muted','Each comparison includes entries with both versions. A split or merged sentence counts as one group. Expand a comparison to see changes by entry.')
    pairs.forEach((p,i)=>{
      const s=stats(entries,p)
      const d=el(page,'details','dbd-day')
      el(d,'summary','',label(p)+'   ·   '+(s.total?revisionCount(s)+' · '+entryCount(s.compared):'No drafts to compare')+(s.skipped?' · Skipped '+entryCount(s.skipped)+' due to length':''))
      for(const e of entries) if(p.every(k=>e[k])) {
        const one=stats([e],p)
        this.source(d,e,one.skipped?'Too long to compare':revisionCount(one),i)
      }
    })
  }
  preview(page) {
    page.addClass('dbd-preview')
    const bar=el(page,'div','dbd-row dbd-nav')
    button(bar,'← Garden',()=>this.switchPage('garden'),'dbd-link')
    el(bar,'span','dbd-muted','Preview of selected published entries')
    const frame=el(page,'iframe','dbd-garden')
    frame.setAttribute('sandbox','')
    frame.title='CTZInEnglish'
    frame.srcdoc=gardenHtml(this.entries)
  }
}
function reviewWarning(parent,e,pair) {
  const warning=e.review.error||(e.stale?.has(pair.join('-'))&&'Older matches could not be restored. Use Adjust to review them.')
  if(warning) el(parent,'small','dbd-warn',warning)
}

function feedbackNote(parent,row) {
  const explanation=row.feedback??(row.tags?null:row.inference)
  if(!explanation) return
  const detail=el(parent,'details','dbd-feedback')
  el(detail,'summary','',row.feedback?'Why this change? · Chat feedback':'Possible reason · AI inference')
  el(detail,'div','',explanation.reason)
}
function reviewBar(item,view,e,pair,row) {
  if(row.checkMatch) el(item,'small','dbd-muted','Check this match with Adjust.')
  feedbackNote(item,row)
  const bar=el(item,'div','dbd-badges')
  for(const name of labelsFor(row)) {
    const chip=el(bar,'span','dbd-chip',name)
    chip.dataset.category=Object.keys(taxonomy).find(k=>k===name||taxonomy[k].includes(name))||''
  }
  const toggle=button(bar,'Adjust',()=>{
    if(toggle.getAttribute('aria-expanded')==='true') return view.adjustment.close()
    if(view.adjustment?.root.isConnected) {
      if(view.adjustment.dirty) {
        new Notice('Save or cancel the open adjustment first.')
        view.adjustment.root.scrollIntoView({block:'center'})
        return
      }
      view.adjustment.close()
    }
    view.adjustment=new Adjustment(view,e,pair,row,item,toggle)
  },'dbd-link dbd-adjust')
  toggle.setAttribute('aria-expanded','false')
  toggle.title='Change labels or fix the sentence match'
}

class Adjustment {
  constructor(view,e,pair,row,item,toggle) {
    this.view=view
    this.entry=e
    this.pair=pair
    this.lines=sentences(e,pair)
    this.initial=this.rows=compare(e,pair)
    this.index=this.rows.indexOf(row)
    this.history=[]
    this.toggle=toggle
    toggle.setAttribute('aria-expanded','true')
    toggle.textContent='Close'
    this.root=el(item,'div','dbd-adjustment')
    this.root.onkeydown=event=>{
      if(event.key==='Escape' && !this.saving) {event.stopPropagation();this.close()}
    }
    this.draw()
  }
  get dirty() {
    return this.rows.length!==this.initial.length || this.rows.some((r,i)=>{
      const old=this.initial[i]
      return r.m!==old.m || r.n!==old.n || JSON.stringify(r.tags)!==JSON.stringify(old.tags)
    })
  }
  close() {
    if(this.saving) return
    this.root.remove()
    this.toggle.hidden=false
    this.toggle.disabled=false
    this.toggle.setAttribute('aria-expanded','false')
    this.toggle.textContent='Adjust'
    this.toggle.focus({preventScroll:true})
    if(this.view.adjustment===this) this.view.adjustment=null
  }
  edit(next,index=this.index) {
    this.target=null
    this.history.push([this.rows,this.index])
    this.rows=next
    this.index=index
    this.draw()
  }
  draw() {
    const root=this.root, i=this.index, r=this.rows[i]
    const focus=root.ownerDocument.activeElement
    const restore=root.contains(focus)?focus.textContent:null
    root.empty()
    const tabs=el(root,'div','dbd-badges')
    for(const [title,matching] of [['Labels',false],['Sentence match',true]]) {
      const tab=button(tabs,title,()=>{this.matching=matching;this.draw()},'dbd-tab')
      pressed(tab,!!this.matching===matching)
    }
    const reshaped=this.rows.length!==this.initial.length ||
      this.rows.some((x,j)=>x.m!==this.initial[j].m || x.n!==this.initial[j].n)
    if(reshaped) this.preview(root,i,i)
    if(this.matching) {
      if(reshaped) {
        const more=el(root,'details','dbd-subtypes')
        el(more,'summary','','Adjust further')
        this.matches(more,i,r)
      } else this.matches(root,i,r)
    }
    else if(r.changed) this.labels(root,i,r)
    else el(root,'small','dbd-muted','Identical sentences need no labels.')
    const dirty=this.dirty
    this.toggle.disabled=dirty
    this.toggle.hidden=dirty
    if(dirty) {
      const stale=this.entry.stale?.has(this.pair.join('-'))
      if(stale) el(root,'p','dbd-muted','Saving replaces the previous labels and matches for this comparison.')
      const linked=linkedEdit(this.entry,this.pair,this.rows)
      if(linked) el(root,'p','dbd-muted','Matching passages also update in '+label(linked)+'. Labels stay separate.')
      const foot=el(root,'div','dbd-badges dbd-actions')
      button(foot,'Undo',()=>{
        const [rows,index]=this.history.pop()
        this.rows=rows;this.index=index;this.draw()
      },'dbd-link')
      button(foot,'Cancel',()=>this.close(),'dbd-link')
      button(foot,stale?'Replace saved changes':'Save changes',()=>this.save(),'dbd-write')
    }
    if(restore) {
      const next=Array.from(root.querySelectorAll('button')).find(b=>b.textContent===restore&&b.getClientRects().length)
      const destination=next||root.querySelector('.dbd-actions button')||root.querySelector('.dbd-tab[aria-pressed=true]')
      destination?.focus({preventScroll:true})
      if(reshaped && !next) root.querySelector('.dbd-actions')?.scrollIntoView({block:'nearest'})
    }
  }
  labels(root,i,r) {
    const selected=labelsFor(r)
    const setTags=tags=>this.edit(this.rows.map((x,j)=>j===i?{...x,tags}:x))
    const categories=el(root,'div','dbd-badges')
    for(const [category,types] of Object.entries(taxonomy)) {
      const active=selected.includes(category)
      const b=button(categories,category,()=>setTags(active?
        selected.filter(t=>t!==category&&!types.includes(t)):[...selected,category]),'dbd-tag')
      pressed(b,active)
      if(!active) continue
      const sub=el(root,'details','dbd-subtypes')
      sub.open=types.some(t=>selected.includes(t))||this.expanded===category
      el(sub,'summary','',category+' details')
      const group=el(sub,'div','dbd-badges')
      for(const type of types) {
        const chosen=selected.includes(type)
        const option=button(group,type,()=>{
          this.expanded=category
          setTags(chosen?selected.filter(t=>t!==type):[...selected,type])
        },'dbd-tag')
        pressed(option,chosen)
      }
    }
    if(r.tags) button(root,'Use automatic labels',()=>setTags(undefined),'dbd-link')
  }
  preview(root,start,end,active) {
    const panel=el(root,'div','dbd-pair-preview')
    const merged=start!==end
    const parts=this.rows.slice(start,end+1)
    const counts=['m','n'].map(key=>parts.reduce((n,row)=>n+row[key],0))
    const title=el(panel,'div','dbd-pair-heading')
    el(title,'strong','',merged?'After combining':'Unsaved match')
    el(title,'span','',names[this.pair[0]]+' '+counts[0]+' ↔ '+names[this.pair[1]]+' '+counts[1])
    for(const [side,key] of ['m','n'].entries()) {
      let pos=this.rows.slice(0,start).reduce((n,row)=>n+row[key],0)
      const block=el(panel,'div','dbd-pair-version')
      el(block,'strong','',names[this.pair[side]])
      if(!counts[side]) el(block,'span','dbd-muted','No sentence')
      for(let j=start;j<=end;j++) {
        for(let n=0;n<this.rows[j][key];n++) {
          const line=el(block,'div','dbd-pair-line')
          if(j===active) line.addClass('is-current')
          el(line,'small','',String(pos+1))
          el(line,'span','',this.lines[side][pos++])
        }
      }
    }
    return panel
  }
  matches(root,i,r) {
    const adjust=(index,action)=>this.edit(regroup(this.lines,this.rows,index,action),index)
    const tools=el(root,'div','dbd-badges')
    if(r.m+r.n>1) button(tools,'Separate sentences',()=>adjust(i,'unlink'),'dbd-tag')
    const {choices,options,target}=matchTargets(this.rows,i,this.target)
    if(options.length) {
      const select=el(root,'select','dbd-match')
      select.setAttribute('aria-label','Match with another sentence')
      el(select,'option','','Match with another group…').value=''
      for(const j of options) {
        const other=this.rows[j]
        el(select,'option','',other.before||other.after).value=String(j)
      }
      select.onchange=()=>{
        if(select.value) this.edit(...matchWith(this.lines,this.rows,i,Number(select.value)))
      }
    }
    if(!choices.length) return
    const direction=j=>j<i?'↑ Previous':'↓ Next'
    if(choices.length>1) {
      const picker=el(root,'div','dbd-badges')
      el(picker,'span','dbd-muted','Preview with')
      for(const j of choices)
        pressed(button(picker,direction(j),()=>{this.target=j;this.draw()},'dbd-tag'),j===target)
    }
    const start=Math.min(i,target)
    const panel=this.preview(root,start,Math.max(i,target),i)
    if(r.tags||this.rows[target].tags)
      el(panel,'small','dbd-muted','Combining resets custom labels on these two groups.')
    button(panel,target<i?'↑ Combine with previous':'↓ Combine with next',()=>adjust(start,'join'),'dbd-write dbd-combine')
  }
  async save() {
    if(this.saving) return
    this.saving=true
    this.root.inert=true
    try {
      const e=this.entry, vault=this.view.app.vault
      const file=vault.getAbstractFileByPath(e.path)
      if(!file) throw Error('Note moved. Refresh before saving.')
      await vault.process(file,text=>{
        const start=getFrontMatterInfo(text).contentStart
        return text.slice(0,start)+saveReview(text.slice(start),e,this.pair,this.rows,this.view.plugin.config)
      })
      this.saving=false
      this.close()
      new Notice('Changes saved')
    } catch(err) {this.saving=false;this.root.inert=false;new Notice(err.message)}
  }
}

function changeGroup(edits,e,pair,row,number,view) {
  const item=el(edits,'div','dbd-group')
  if(view.jumpRow===row && pair.join('-')===pairs[view.mode]?.join('-')) item.addClass('dbd-jump')
  const kind=!row.n?'Deletion':!row.m?'Addition':row.n>row.m?'Split':row.m>row.n?'Merge':'Rewrite'
  el(item,'small','dbd-stamp',number+' / '+(row.m>1||row.n>1?kind+' · '+row.m+' ↔ '+row.n:kind))
  diff(row.before,row.after,e.language).forEach((side,j)=>{
    const line=el(item,'div','dbd-line')
    el(line,'small','dbd-muted',names[pair[j]])
    const sentence=el(line,'div','',side.length?'':'—')
    for(const [text,changed] of side) el(sentence,changed?(j?'ins':'del'):'span','',text)
  })
  reviewBar(item,view,e,pair,row)
}
function iconButton(parent,icon,title,action) {
  const b=button(parent,'',action,'dbd-icon')
  setIcon(b,icon)
  b.setAttribute('aria-label',title)
  b.title=title
}
function pressed(b,value) { b.setAttribute('aria-pressed',String(value)) }
function heading(parent,title) { el(parent,'h2','dbd-heading',title) }
function stamp(e) { return e.day.replaceAll('-','.')+'  '+(e.written.slice(11,16)||'') }
function metrics(page,items) {
  const grid=el(page,'div','dbd-metrics')
  for(const [value,label] of items) {
    const cell=el(grid,'div','')
    el(cell,'strong','',value)
    el(cell,'div','dbd-muted',label)
  }
}

// Small botanical pen drawings seeded by title. All geometry is local.
function specimen(card,title) {
  const seed=Array.from(title).reduce((n,c)=>(31*n+c.codePointAt(0))>>>0,7)
  const svg=card.createSvg('svg',{cls:'dbd-botany',attr:{viewBox:'0 0 80 84','aria-hidden':'true'}})
  const variant=(seed^(seed>>>11))&3
  const draw=(tag,attr)=>svg.createSvg(tag,{attr})
  const path=(d,fill='none',width=1.25,transform='')=>draw('path',{d,fill,'stroke-width':width,transform})
  const flower=(x,y,n,r)=>{
    for(let i=0;i<n;i++) path('M0 0 Q-5 -7 0 -11 Q5 -8 0 0Z','var(--petal)',1,
      'translate('+x+' '+y+') rotate('+(i*360/n)+') scale('+r+')')
    draw('circle',{cx:x,cy:y,r:2.2*r,fill:'var(--pollen)'})
  }
  const leaf=(x,y,angle,size)=>{
    const t='translate('+x+' '+y+') rotate('+angle+') scale('+size+')'
    path('M0 0 Q-11 -8 0 -24 Q10 -10 0 0Z','var(--leaf)',1,t)
    path('M0 0 L0 -19 M0 -7 L-3 -11 M0 -11 L3 -15','none',.75,t)
  }
  card.dataset.ink=String((seed>>>5)%4)
  path('M30 80 Q28 52 46 24')
  leaf(31,66,-48,1.14)
  leaf(34,55,60,1.15)
  leaf(39,38,-50,.77)
  if(variant===0) {
    path('M33 61 Q44 40 61 37 M31 67 Q18 54 18 38')
    flower(47,20,11,1.34);flower(62,36,8,.72);flower(18,36,8,.7)
  } else if(variant===1) {
    path('M41 33 Q50 17 53 9 M31 70 Q48 61 61 56')
    for(let i=0;i<4;i++){
      leaf(43+i*3,30-i*6,60,.65-i*.07)
      leaf(43+i*3,30-i*6,-27,.57-i*.07)
    }
    leaf(56,58,81,.72)
  } else if(variant===2) {
    path('M32 62 Q27 33 18 26 M35 53 Q56 33 62 23')
    for(const [x,y] of [[45,24],[18,25],[62,22]]) {
      path('M-7 -9 Q-1 -5 0 -11 Q3 -6 7 -9 Q7 2 0 3 Q-6 2 -7 -9Z','var(--petal)',1.1,'translate('+x+' '+y+')')
    }
  } else {
    flower(46,20,6,1.56)
    path('M32 61 Q41 50 61 44')
    leaf(51,48,45,.78);leaf(32,58,-9,.65)
  }
}
class Settings extends PluginSettingTab {
  display() {
    const root=this.containerEl
    root.lang='en-GB'
    root.empty()
    const pending={...this.plugin.config}
    for (const key of Object.keys(defaults)) {
      new Setting(root).setName(key==='folder'?'Entry folder (relative to the vault root)':defaults[key]+' heading (H2)')
        .addText(t=>t.setValue(pending[key]).onChange(value=>pending[key]=value.trim()))
    }
    new Setting(root).addButton(b=>b.setButtonText('Save and refresh').setCta().onClick(async()=>{
      const titles=Object.keys(defaults).slice(1).map(k=>pending[k].toLowerCase())
      if (!pending.folder || pending.folder.split('/').some(p=>!p || p.startsWith('.')) ||
        titles.some(t=>!t || t.startsWith('#')) || new Set(titles).size!==titles.length)
        return new Notice('Enter a valid folder and four distinct headings without leading # marks.')
      pending.folder=normalizePath(pending.folder)
      await this.plugin.saveData(pending)
      this.plugin.config={...pending}
      this.plugin.update()
      new Notice('Settings saved.')
    }))
  }
}

module.exports = class DraftByDraft extends Plugin {
  async onload() {
    this.config={...defaults,...await this.loadData()}
    this.registerView(viewId,leaf=>new Journal(leaf,this))
    this.addSettingTab(new Settings(this.app,this))
    this.addCommand({id:'open',name:'Open writing review',callback:()=>this.open()})
    this.addCommand({id:'new',name:'New entry',callback:()=>this.createEntry()})
    this.addRibbonIcon('book-open-text','Draft by Draft',()=>this.open())
    const changed = (file,oldPath='')=>{
      const dir=this.config.folder
      if (![file.path,oldPath].some(p=>p===dir || p.startsWith(dir+'/') || dir.startsWith(p+'/'))) return
      clearTimeout(this.timer)
      this.timer=setTimeout(()=>this.update(),450)
    }
    for(const event of ['create','modify','rename','delete'])
      this.registerEvent(this.app.vault.on(event,changed))
    this.register(()=>clearTimeout(this.timer))
  }
  update() {
    for(const leaf of this.app.workspace.getLeavesOfType(viewId))
      if(leaf.view instanceof Journal) leaf.view.refresh()
  }
  async open() {
    const ws=this.app.workspace
    let leaf=ws.getLeavesOfType(viewId)[0]
    if(!leaf) {
      leaf=ws.getLeaf('tab')
      await leaf.setViewState({type:viewId,active:true})
    }
    await ws.revealLeaf(leaf)
  }
  async createEntry() {
    const {folder,original,suggested,published,notes}=this.config
    const time=dateTime(), day=time.slice(0,10)
    try {
      const vault=this.app.vault
      if(!vault.getAbstractFileByPath(folder)) await vault.createFolder(folder)
      const base=folder+'/'+day+'-diary'
      let path=base+'.md', i=1
      while(vault.getAbstractFileByPath(path)) path=base+'-'+(++i)+'.md'
      const data=['---','title: "Diary · '+time.replace('T',' ')+'"','aliases: []',
        'description: "English diary · '+day+'"','topics:','  - "[[Writing]]"',
        'created: '+time,'updated: '+time,'written: '+time,'language: en-GB','---','',
        ...[original,suggested,published,notes].map(h=>'## '+h+'\n\n')].join('\n')
      const f=await vault.create(path,data)
      await this.app.workspace.getLeaf('tab').openFile(f)
    } catch (err) { new Notice('Could not create entry · '+err.message) }
  }
}
