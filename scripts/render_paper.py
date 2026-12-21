#!/usr/bin/env python3
"""Rebuild this paper only. Requires Python 3.9+, pdfLaTeX and Poppler pdftocairo."""
import re, base64, html, tempfile, subprocess, concurrent.futures, sys
from pathlib import Path
from xml.etree import ElementTree as ET
P = Path(__file__).resolve().parents[1] / 'paper'
tex = (P/'main.tex').read_text(encoding='ascii')
title = re.search(r'\\title\{(.+)\}',tex)[1].replace('\\\\',' ')
author = re.search(r'\\author\{(.+)\}',tex)[1]
date = re.search(r'\\date\{(.+)\}',tex)[1]
src = tex.split(r'\maketitle')[1].split(r'\end{document}')[0].strip()
macros = {r'\Q':r'\mathbb{Q}',r'\Z':r'\mathbb{Z}',r'\C':r'\mathbb{C}',r'\F':r'\mathbb{F}',r'\ord':r'\operatorname{ord}',r'\finrank':r'\operatorname{finrank}'}
def expand(s):
    return re.sub(r'\\[A-Za-z]+', lambda m:macros.get(m[0],m[0]),s)
def run(cmd):
    a = subprocess.run(cmd,cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if a.returncode:
        raise RuntimeError(a.stdout.decode(errors='replace')[-1400:])
def latex(name):
    run(['pdflatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error',name+'.tex'])
def render(k):
    f = tmp / ('m%d.svg'%k)
    run(['pdftocairo','-svg','-f',str(k),'-l',str(k),'math.pdf',f.name])
    data=f.read_bytes()
    root=ET.fromstring(data)
    assert root.tag.endswith('svg') and b'<path' in data and b'<script' not in data
    assert not re.search(rb'href="(?!#)',data)
    return 'data:image/svg+xml;base64,'+base64.b64encode(data).decode()
def equations():
    # TeX writes a tightly cropped PDF page per formula. Record the depth
    # separately so inline math follows the surrounding text baseline.
    pairs = list(dict.fromkeys([(False,s) for s in re.findall(r'\$([^$\n]+)\$',src)] +
                        [(True,s.strip()) for s in re.findall(r'(?:\\\[|\\begin\{equation\}\\label\{[^}]+\})\n(.+?)\n(?:\\\]|\\end\{equation\})',src,re.S)]))
    a = [r"""\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,amssymb}
\newwrite\metrics
\begin{document}
\immediate\openout\metrics=metrics.txt
\pdfhorigin=0pt\pdfvorigin=0pt
\newcommand{\emit}[1]{%
\setbox0=\hbox{\kern1pt$#1$\kern1pt}%
\pdfpagewidth=\wd0\pdfpageheight=\dimexpr\ht0+\dp0+2pt\relax
\immediate\write\metrics{\the\wd0,\the\pdfpageheight,\the\dp0}%
\shipout\vbox{\kern1pt\box0\kern1pt}}
"""]
    for d,s in pairs:
        a.append(r'\emit{'+(r'\displaystyle ' if d else '')+expand(s)+'}')
    a.append(r'\immediate\closeout\metrics\end{document}')
    (tmp/'math.tex').write_text('\n'.join(a))
    latex('math')
    metrics=(tmp/'metrics.txt').read_text().splitlines()
    assert len(pairs)==len(metrics)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        for pair,dim,url in zip(pairs,metrics,pool.map(render,range(1,len(pairs)+1))):
            w,h,dep=(float(x[:-2])/10.95 for x in dim.split(','))
            style=f'width:{w:.4f}em;height:{h:.4f}em;vertical-align:{-dep-1/10.95:.4f}em'
            alt=html.escape(expand(pair[1]),quote=True)
            images[pair]=f'<img class="math" style="{style}" alt="{alt}" src="{url}">'
images={}
with tempfile.TemporaryDirectory() as folder:
    tmp=Path(folder)
    (tmp/'main.tex').write_text(tex,encoding='ascii')
    for i in range(3): latex('main')
    log=(tmp/'main.log').read_text(errors='replace')
    if re.search(r'Overfull|undefined (?:references|citations)|Label\(s\) may have changed|multiply defined',log):
        sys.exit('Resolve the TeX warnings first.')
    aux=(tmp/'main.aux').read_text()
    labels=dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]+)\}',aux))
    refs=dict(re.findall(r'\\bibcite\{([^}]+)\}\{([^}]+)\}',aux))
    assert len(refs)==7 and len(labels)==11
    equations()
def slug(x): return x.replace(':','-')
def link(label,dest,web):
    return f'<a href="{dest}">{label}</a>' if web else f'[{label}]({dest})'
def inl(s,web):
    keep=[]
    def slot(x):
        keep.append(x)
        return f'@@{len(keep)-1}@@'
    s=s.replace('-{}-','--')
    s=re.sub(r'\\href\{([^{}]+)\}\{([^{}]+)\}',lambda m:slot(link(m[2],m[1],web)),s)
    s=re.sub(r'\$([^$]+)\$',lambda m:slot(images[False,m[1]] if web else '$'+expand(m[1])+'$'),s)
    def mono(m):
        z=m[1].replace(r'\_','_').replace(r'\#','#')
        return slot('<code>'+html.escape(z)+'</code>' if web else chr(96)+z+chr(96))
    s=re.sub(r'\\id\{([^{}]+)\}',mono,s)
    def cite(m):
        out=[]
        for name in m[1].split(','):
            num=refs[name]
            out.append(link(num,'#ref-'+num,True) if web else link('ref. '+num,'#ref-'+num,False))
        return slot(('['+', '.join(out)+']') if web else ', '.join(out))
    def cross(m):
        num=labels[m[2]]
        return slot(link('('+num+')' if m[1]=='eqref' else num,'#'+slug(m[2]),web))
    s=re.sub(r'\\cite\{([^{}]+)\}',cite,s)
    s=re.sub(r'\\(eqref|ref)\{([^{}]+)\}',cross,s)
    s=s.replace('~',' ').replace('--','–').replace(r"B\'ezout","Bézout")
    if web:s=html.escape(s,quote=False)
    for cmd,tag,mk in [('emph','em','*'),('textbf','strong','**')]:
        s=re.sub(r'\\'+cmd+r'\{([^{}]+)\}',lambda m:('<'+tag+'>'+m[1]+'</'+tag+'>' if web else mk+m[1]+mk),s)
    if '\\' in s or '$' in s:raise ValueError(s)
    return re.sub(r'@@(\d+)@@',lambda m:keep[int(m[1])],s)
css="""
*{box-sizing:border-box}html{color-scheme:light;scroll-padding-top:1em}
body{margin:0;background:#fffefa;color:#202937;font:clamp(1.04rem,.96rem + .32vw,1.21rem)/1.61 Georgia,serif}
main{max-width:46em;padding:3.4em 1.3em 6em;margin:auto}header{border-top:4px solid #13565a;padding-top:1.8em}
h1,h2,h3{line-height:1.18;text-wrap:balance;letter-spacing:-.022em;font-weight:500;color:#13363d}
h1{font-size:clamp(2rem,1.4rem + 2.1vw,3.2rem);margin:0}h2{font-size:1.63em;margin:1.85em 0 .5em}
h3{font-size:1.27em;margin:1.6em 0 .4em}p{margin:.7em 0}
.byline,nav,caption,th,.statement>strong,.abstract>strong,.n{font:600 .82em/1.5 system-ui,sans-serif;color:#17585c}
.byline{margin:1.25em 0 2em}nav{border-block:1px solid #ced9d6;padding:1em 0;display:grid;gap:.38em;grid-template-columns:1fr 1fr}
a{color:#125d67;text-underline-offset:3px}nav a{text-decoration:none}a:hover{text-decoration:underline}
code{font: .86em ui-monospace,monospace;overflow-wrap:anywhere;color:#163f48}
.statement{background:#edf5f1;padding:1em 1.25em;margin:1.25em 0;border-left:3px solid #26796c}
.statement p:last-child{margin-bottom:0}.abstract{margin:1em 0 1.6em}.math{max-width:none}
.display{display:flex;align-items:center;gap:1em;overflow-x:auto;margin:1em 0;padding:.25em 0}
.display img{flex-shrink:0;margin:auto}.n{flex:none}table{width:100%;border-collapse:collapse;font-size:.89em}
th,td{padding:.42em .52em;border-bottom:1px solid #d5dedb;text-align:left}td:nth-child(2),th:nth-child(2){text-align:right;font-variant-numeric:tabular-nums}
th,tr:last-child{border-block:2px solid #436367}caption{padding:.9em;text-align:left}td code{overflow-wrap:normal}
.scroll{overflow-x:auto}ol{padding-left:1.6em;font-size:.94em}li{margin:.75em 0}li::marker{color:#17585c}
:target{outline:2px solid #9ab9b0;outline-offset:3px} @media(max-width:600px){main{padding:1.6em 1em 4em}nav{grid-template-columns:1fr}.statement{padding:.8em}}
@media print{body{font-size:11pt}main{padding:0}nav{display:none}h2,h3{break-after:avoid}.display,.statement,table,li{break-inside:avoid}.display img{max-width:94%;object-fit:contain}a{text-decoration:none}}
"""
def build(web):
    def inline(s):return inl(s,web)
    def anchor(x):return '<a id="'+slug(x)+'"></a>'
    out=[];toc=[];sec=sub=0
    emit=out.append
    lines=iter(src.splitlines())
    if web:
        emit('<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>'+title+'</title><style>'+css+'</style></head><body><main>')
        emit(f'<header><h1>{title}</h1><p class="byline">{author} &nbsp; / &nbsp; {date}</p></header>')
    else:emit(f'# {title}\n\n**{author}** · {date}')
    for s in lines:
        if not s or s in [r'\newpage',r'\clearpage']:continue
        if s==r'\begin{abstract}':emit('<section class="abstract"><strong>Abstract</strong>' if web else '## Abstract')
        elif s==r'\end{abstract}':
            if web:emit('</section>@@TOC@@')
        elif m:=re.fullmatch(r'\\(sub)?section\{(.+)\}',s):
            if m[1]:sub+=1;level=3;num=f'{sec}.{sub}'
            else:sec+=1;sub=0;level=2;num=str(sec);toc.append(link(num+' · '+m[2],'#s'+num,True))
            emit(f'<h{level} id="s{num}">{num} &nbsp; {m[2]}</h{level}>' if web else '#'*level+' '+num+' '+m[2])
        elif m:=re.fullmatch(r'\\begin\{(theorem|proposition)\}\[(.+)\]\\label\{(.+)\}',s):
            name=m[1].title()+' '+labels[m[3]]+' ('+m[2]+')'
            emit(f'<section class="statement" id="{slug(m[3])}"><strong>{name}</strong>' if web else anchor(m[3])+'\n\n**'+name+'.**')
        elif s in (r'\end{theorem}',r'\end{proposition}'):
            if web:emit('</section>')
        elif s.startswith(r'\begin{proof}'):
            name=inline(s.split('[',1)[1][:-1]) if '[' in s else 'Proof'
            emit(f'<div class="proof"><em>{name}.</em>' if web else '*'+name+'.*')
        elif s==r'\end{proof}':out[-1]+=' <span aria-label="End of proof">□</span></div>' if web else ' □'
        elif s==r'\[' or s.startswith(r'\begin{equation}'):
            key=s.split('label{')[-1][:-1] if 'label' in s else ''
            val=next(lines)
            assert next(lines)==(r'\end{equation}' if key else r'\]')
            if web:
                attr=f' id="{slug(key)}"' if key else ''
                tag=f'<span class="n">({labels[key]})</span>' if key else ''
                emit(f'<div class="display"{attr}>'+images[True,val]+tag+'</div>')
            else:
                if key:emit(anchor(key))
                emit(chr(96)*3+'math\n'+expand(val)+(r'\tag{'+labels[key]+'}' if key else '')+'\n'+chr(96)*3)
        elif s.startswith(r'\begin{table}'):
            rows=[]
            for row in lines:
                if row==r'\end{table}':break
                if row.startswith(r'\caption'):caption='Table '+labels['tab:modules']+'. '+row[9:-1]
                if ' & ' in row:rows.append([inline(x.strip()) for x in row[:-2].split(' & ')])
            assert len(rows)==20
            if web:
                emit('<div class="scroll" id="tab-modules"><table><caption>'+caption+'</caption>')
                for i,row in enumerate(rows):
                    td='td' if i else 'th'
                    emit('<tr>'+''.join(f'<{td}>{x}</{td}>' for x in row)+'</tr>')
                emit('</table></div>')
            else:
                emit(anchor('tab:modules')+'\n\n**'+caption+'**')
                rows.insert(1,['---','---:','---'])
                emit('\n'.join('| '+' | '.join(row)+' |' for row in rows))
        elif s.startswith(r'\begin{thebibliography}'):
            emit('<h2 id="references">References</h2><ol>' if web else '## References')
        elif s.startswith(r'\bibitem'):
            n=refs[s[9:-1]];body=inline(next(lines))
            emit(f'<li id="ref-{n}">{body}</li>' if web else anchor('ref-'+n)+f'\n\n**[{n}]** {body}')
        elif s==r'\end{thebibliography}':
            if web:emit('</ol></main></body></html>')
        else:emit('<p>'+inline(s)+'</p>' if web else inline(s))
    result=('\n' if web else '\n\n').join(out)+'\n'
    if web:result=result.replace('@@TOC@@','<nav aria-label="Contents">'+''.join(toc)+'<a href="#references">References</a></nav>')
    return result
outputs={'html':build(True),'md':build(False)}
for ext,data in outputs.items():
    (P/('congruent_paper.'+ext)).write_text(data,encoding='utf-8')
print('Rendered',len(images),'distinct formulas,',len(labels),'labels and',len(refs),'references.')
