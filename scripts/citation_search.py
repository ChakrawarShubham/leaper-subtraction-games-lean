"""Forward-citation search for Larsson-Saha-Yokoo (arXiv 2307.12458) and DET (arXiv 2602.14325) without API keys.
Sources: arXiv API (DOI lookup + topical sweep), OpenCitations COCI, Semantic Scholar (polite backoff).
Downloaded PDFs are treated as untrusted data (text-extracted with pdftotext and grepped only)."""
import json, re, subprocess, time, urllib.parse, urllib.request, xml.etree.ElementTree as ET, os
UA = {'User-Agent': 'research-citation-script/0.1'}
OUT = 'data/lit'
def get(url, tries=1, wait=0):
    for i in range(tries):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=60) as r:
                return r.read()
        except Exception as e:
            err = e
            if i + 1 < tries: time.sleep(wait * (i + 1))
    raise err
log = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); log.append(s)
NS = {'a': 'http://www.w3.org/2005/Atom', 'arxiv': 'http://arxiv.org/schemas/atom'}
# 1. DOI of LSY from arXiv metadata
x = ET.fromstring(get('http://export.arxiv.org/api/query?id_list=2307.12458'))
e = x.find('a:entry', NS); doi_el = e.find('arxiv:doi', NS)
lsy_doi = doi_el.text if doi_el is not None else None
say('LSY journal DOI:', lsy_doi, '| journal_ref:', getattr(e.find('arxiv:journal_ref', NS), 'text', None))
# 2. OpenCitations
results = {}
for name, doi in [('LSY', lsy_doi), ('LSY_arxiv', '10.48550/arXiv.2307.12458'), ('DET_arxiv', '10.48550/arXiv.2602.14325')]:
    if not doi: continue
    for url in [f'https://opencitations.net/index/api/v2/citations/doi:{doi}', f'https://opencitations.net/index/coci/api/v1/citations/{doi}']:
        try:
            data = json.loads(get(url, tries=2, wait=5))
            say(f'OpenCitations {name} via {url.split("/index/")[1][:12]}: {len(data)} citing records')
            results[f'oc_{name}'] = data
            for d in data: say('   citing:', d.get('citing'), d.get('creation'))
            break
        except Exception as ex:
            say(f'OpenCitations {name} failed at {url}: {ex}')
# 3. Semantic Scholar with backoff
for name, pid in [('LSY', 'arXiv:2307.12458'), ('DET', 'arXiv:2602.14325')]:
    url = f'https://api.semanticscholar.org/graph/v1/paper/{pid}/citations?fields=title,year,externalIds&limit=500'
    try:
        data = json.loads(get(url, tries=5, wait=20))
        cits = [(c['citingPaper'].get('year'), c['citingPaper'].get('title'), (c['citingPaper'].get('externalIds') or {}).get('ArXiv')) for c in data.get('data', [])]
        results[f's2_{name}'] = cits
        say(f'Semantic Scholar {name}: {len(cits)} citing papers')
        for c in cits: say('   ', c)
    except Exception as ex:
        say(f'Semantic Scholar {name} failed: {ex}')
# 4. arXiv topical sweep (2023+), then full-text grep for LSY citation and two-move nim-value content
queries = ['abs:"vector subtraction"', 'abs:"subtraction game" AND abs:dimension', 'abs:"subtraction games" AND abs:nim',
           'abs:"two-dimensional" AND abs:"subtraction"', 'abs:"subtraction" AND abs:"Grundy"']
seen = {}
for q in queries:
    url = 'http://export.arxiv.org/api/query?' + urllib.parse.urlencode({'search_query': q, 'max_results': 100, 'sortBy': 'submittedDate'})
    x = ET.fromstring(get(url, tries=3, wait=5)); time.sleep(3)
    for en in x.findall('a:entry', NS):
        aid = en.find('a:id', NS).text.split('/abs/')[-1]; year = int(en.find('a:published', NS).text[:4])
        if year >= 2023: seen[aid] = (year, ' '.join(en.find('a:title', NS).text.split()))
say(f'arXiv sweep: {len(seen)} candidate papers (2023+)')
hits = []
for aid, (year, title) in sorted(seen.items()):
    base = aid.split('v')[0] if re.match(r'^\d{4}\.\d{4,5}v\d+$', aid) else aid
    if base in ('2307.12458',): continue
    d = f'{OUT}/citing/{base.replace("/", "_")}'; os.makedirs(d, exist_ok=True)
    pdf, txt = f'{d}/p.pdf', f'{d}/p.txt'
    try:
        if not os.path.exists(txt):
            open(pdf, 'wb').write(get(f'https://arxiv.org/pdf/{base}', tries=2, wait=5)); time.sleep(3)
            subprocess.run(['pdftotext', pdf, txt], check=True, capture_output=True)
        t = open(txt, errors='ignore').read()
    except Exception as ex:
        say('  fetch failed', base, ex); continue
    cites_lsy = bool(re.search(r'Yokoo', t)) and bool(re.search(r'more than one dimension', t, re.I))
    twomove = len(re.findall(r'two[- ]move', t, re.I)); nimv = len(re.findall(r'nim[- ]value|Grundy value|Sprague', t, re.I))
    hits.append(dict(arxiv=base, year=year, title=title, cites_LSY=cites_lsy, two_move_mentions=twomove, nimvalue_mentions=nimv))
    say(f'  {base} {year} citesLSY={cites_lsy} two-move={twomove} nim-value={nimv} | {title[:90]}')
results['arxiv_sweep'] = hits
json.dump(results, open(f'{OUT}/citation_search.json', 'w'), indent=1)
open(f'{OUT}/citation_search.log', 'w').write('\n'.join(log))
say('DONE')
