import sys, itertools, numpy as np
from collections import defaultdict
sys.path.insert(0,'experiments')
from three_fast import sg_fast
pairs=[(1,3),(1,4),(2,7),(3,10),(3,11),(2,6),(3,12),(4,13),(4,15),(1,5),(1,6),(2,11),(3,16),(1,7),(1,8),(2,15)]
T=defaultdict(lambda: defaultdict(lambda: defaultdict(int)))   # T[(m,k)][(g,gu,gv,gs)][g1]
for a,b in pairs:
    m=(b+a-1)//(2*a) if b%a else (b//a+1)//2
    N=900; c=b-a; w=(2*m*a+b,2*m*b+a); W=(2*m-1)*c; x0=2*m*a+b
    G=sg_fast([(a,b),(b,a),(a+b,a+b)],N,N).astype(int)
    for k in range(1,2*m+1):
        for d in range(-k*c,-(k-1)*c):
            for x in range(2*x0+k*c+(a+b), N-w[0]-1):
                y=x+d
                if y<2*x0 or y+w[1]>=N: continue
                key=(int(G[x,y]),int(G[x-a,y-b]),int(G[x-b,y-a]),int(G[x-a-b,y-a-b]))
                T[(m,k)][key][int(G[x+w[0],y+w[1]])]+=1
for (m,k) in sorted(T):
    t=T[(m,k)]; amb={key:dict(v) for key,v in t.items() if len(v)>1}
    ch={key:list(v)[0] for key,v in t.items() if len(v)==1 and list(v)[0]!=key[0]}
    print(f'm={m} sub-band k={k} (d in [-{k}c,-{k-1}c)): {len(t)} option patterns; ambiguous: {amb}; changes (g,gu,gv,gs)->g1: {dict(sorted(ch.items()))}')
