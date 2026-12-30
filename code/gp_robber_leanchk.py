# Brute-force check of Lean lemma both_in_B_of_cover exactly as encoded (indices as naturals).
import itertools
def check(n,k):
    V=[('u',j) for j in range(n)]+[('v',j) for j in range(n)]
    def E(x,y):
        (a,i),(b,j)=x,y
        if a=='u' and b=='u': return j==i+1 or (i+1==n and j==0)
        if a=='u' and b=='v': return i==j
        if a=='v' and b=='u': return False
        return j==i+k or j+n==i+k
    def adj(x,y): return x!=y and (E(x,y) or E(y,x))
    def dom(x,y): return y==x or adj(x,y)
    def B(i,x):
        t,j=x
        if t=='u': return j in [i+1-n*(i+1>=n), (i+2)%n, (i-1)%n, (i-2)%n] or j==(i+1)%n
        return j in [(i+1)%n,(i-1)%n]
    bad=[]
    for i in range(n):
        ui=('u',i); un=('u',(i+1)%n); up=('u',(i-1)%n)
        for x in V:
            for y in V:
                if x==ui or y==ui: continue
                if all(dom(x,z) or dom(y,z) for z in (ui,un,up)) and not (B(i,x) and B(i,y)):
                    bad.append((i,x,y))
    return bad
for n in range(5,14):
    for k in range(2,(n+1)//2):
        if 2*k<n:
            b=check(n,k)
            if b: print(n,k,b[:3])
print('done')
