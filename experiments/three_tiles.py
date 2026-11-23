import sys, numpy as np
from collections import defaultdict
sys.path.insert(0,'experiments')
from three_fast import sg_fast
pairs=[(1,3),(1,4),(2,7),(3,10),(3,11),(2,6),(3,12),(4,13),(1,5),(1,6),(2,11),(3,16),(1,7),(1,8)]
T=defaultdict(lambda: defaultdict(int))
for a,b in pairs:
    m=(b+a-1)//(2*a) if b%a else (b//a+1)//2
    N=900; c=b-a; W=(2*m-1)*c; x0=2*m*a+b
    G=sg_fast([(a,b),(b,a),(a+b,a+b)],N,N).astype(int)
    for x in range(2*x0+(a+b), N):
        for d in list(range(0,W+2*c))+[W+5*c+3, W+9*c+1]:
            y=x+d
            if y>=N: continue
            k=min(d//c, 2*m) if d<W+2*c else 99
            key=(int(G[x,y]),int(G[x-a,y-b]),int(G[x-b,y-a]),int(G[x-a-b,y-a-b]))
            T[(m,k)][key]+=1
for (m,k) in sorted(T):
    print(f'm={m} above-diagonal sub-band k={k} (d in [{k}c,{k+1}c){", = far above" if k==99 else ""}): patterns (g;gu,gv,gs):', ' '.join(f'{p[0]};{p[1]}{p[2]}{p[3]}' for p in sorted(T[(m,k)])))
