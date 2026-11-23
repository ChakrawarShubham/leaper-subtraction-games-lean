"""Refined forward-citation pass (no API keys needed):
  1. Crossref -> journal DOI of Larsson-Saha-Yokoo -> OpenCitations citing records;
  2. full-text scan of the papers Semantic Scholar reported as citing LSY (+ DET as a known-positive control);
  3. arXiv sweep restricted to combinatorial-game papers since 2023, full-text scanned.
Downloaded PDFs are untrusted data: only converted with pdftotext and counted with regexes."""
import json, os, re, subprocess, time, urllib.parse, urllib.request
import xml.etree.ElementTree as ET

UA = {'User-Agent': 'research-citation-script/0.1'}


def get(url):
    with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=60) as r:
        return r.read()


def scan(aid):
    d = f'data/lit/citing/{aid}'
    os.makedirs(d, exist_ok=True)
    txt = f'{d}/p.txt'
    if not os.path.exists(txt):
        open(f'{d}/p.pdf', 'wb').write(get(f'https://arxiv.org/pdf/{aid}'))
        time.sleep(3)
        subprocess.run(['pdftotext', f'{d}/p.pdf', txt], check=True, capture_output=True)
    t = open(txt, errors='ignore').read()
    return dict(arxiv=aid,
                cites_LSY=('Yokoo' in t and bool(re.search(r'more\s+than\s+one\s+dimension', t, re.I))),
                two_move=len(re.findall(r'two[- ]move', t, re.I)),
                nim_value=len(re.findall(r'nim[- ]?value|Grundy|Sprague', t, re.I)),
                leaper=len(re.findall(r'leaper', t, re.I)))


out = {}
q = json.loads(get('https://api.crossref.org/works?' + urllib.parse.urlencode(
    {'query.bibliographic': 'Subtraction games in more than one dimension Larsson Saha Yokoo', 'rows': 3})))
for it in q['message']['items']:
    print('crossref:', it.get('DOI'), '|', (it.get('title') or [''])[0], '| cited-by-count', it.get('is-referenced-by-count'))
doi = next((it['DOI'] for it in q['message']['items']
            if 'more than one dimension' in ((it.get('title') or [''])[0]).lower()), None)
out['lsy_doi'] = doi
if doi:
    try:
        data = json.loads(get(f'https://opencitations.net/index/api/v2/citations/doi:{doi}'))
        print(f'OpenCitations (journal DOI {doi}): {len(data)} citing records')
        for d_ in data:
            print('   citing:', d_.get('citing'), d_.get('creation'))
        out['oc'] = data
    except Exception as e:
        print('OpenCitations failed:', e)

for aid in ['2606.01175', '2605.23213', '2602.14325']:
    try:
        r = scan(aid)
        print('scan:', r)
        out[aid] = r
    except Exception as e:
        print('scan failed', aid, e)

cands = {}
ns = {'a': 'http://www.w3.org/2005/Atom'}
for qq in ['abs:"vector subtraction"', 'abs:"subtraction game"', 'abs:"subtraction games"',
           'abs:"impartial" AND abs:"two-dimensional"', 'abs:"nim-values"', 'abs:"Sprague-Grundy" AND abs:"subtraction"']:
    x = ET.fromstring(get('http://export.arxiv.org/api/query?' + urllib.parse.urlencode(
        {'search_query': qq, 'max_results': 60, 'sortBy': 'submittedDate'})))
    time.sleep(3)
    for en in x.findall('a:entry', ns):
        aid = re.sub(r'v\d+$', '', en.find('a:id', ns).text.split('/abs/')[-1])
        yr = int(en.find('a:published', ns).text[:4])
        title = ' '.join(en.find('a:title', ns).text.split())
        summ = en.find('a:summary', ns).text.lower()
        if yr >= 2023 and ('game' in summ or 'game' in title.lower()):
            cands[aid] = (yr, title)
print(f'arXiv game-paper candidates since 2023: {len(cands)}')
res = []
for aid, (yr, title) in sorted(cands.items()):
    if aid == '2307.12458':
        continue
    try:
        r = scan(aid)
    except Exception as e:
        print('  fail', aid, e)
        continue
    r.update(year=yr, title=title)
    res.append(r)
    flag = '  <-- cites LSY' if r['cites_LSY'] else ''
    print(f"  {aid} {yr} two-move={r['two_move']:3d} nim/Grundy={r['nim_value']:3d} leaper={r['leaper']} | {title[:80]}{flag}")
out['sweep'] = res
json.dump(out, open('data/lit/citation_search2.json', 'w'), indent=1)
print('DONE')
