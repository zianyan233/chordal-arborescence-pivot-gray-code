"""Alternative audit: determinant counts, exact parent validation, shadow tracking."""
import random,sys
import itertools
from collections import Counter
sys.path.insert(0,'inspect')
import interval_pivot as piv
R = random.Random(261037783)
counter = Counter()
orig=piv.Engine.stream
def wrapped(self,first,forward):
    # Child transitions run within the engine's stack, not through this interface.
    if first != 0:
        counter['shadows'] += 1
        assert not forward
        counter['active']+=1
        assert counter['active']==1
    try:
        for item in orig(self,first,forward):
            if first: counter['hiddenEdits'] += 1
            yield item
    finally:
        if first: counter['active'] -= 1
piv.Engine.stream=wrapped

def count(n,edges):
    if n==1: return 1
    A=[[0]*n for _ in range(n)]
    for i,j in edges:
        A[i][j]-=1; A[j][i]-=1; A[i][i]+=1; A[j][j]+=1
    prev=1
    for k in range(n-2):
        if A[k][k]==0:return 0
        for i in range(k+1,n-1):
            for j in range(k+1,n-1):
                val=A[k][k]*A[i][j]-A[k][j]*A[i][k]
                assert val%prev==0
                A[i][j]=val//prev
        prev=A[k][k]
    return A[n-2][n-2]

def verify(n,edges,r):
    M=count(n,edges)
    if M > 22000: return
    R.shuffle(edges)
    adj=[set() for _ in range(n)]
    for i,j in edges:adj[i].add(j);adj[j].add(i)
    src=piv.Plan.from_edges(n,edges,r)
    if not M:
        assert list(src.output())==[]
        return
    before=counter['shadows']
    hidden=counter['hiddenEdits']
    counter['cases']+=1
    counter['maxK']=max(counter['maxK'],src.k)
    assert 2**src.k<=M
    ends=[]
    for b in [True,False]:
        walk=src.output(b)
        s=next(walk)
        a=list(s)
        def valid(i):
            # A one-parent edit can introduce a cycle only on the owner's new chain.
            for _ in range(n):
                if i==r:return True
                if a[i] not in adj[i]:return False
                i=a[i]
            return False
        assert a[r]==r and all(valid(j) for j in range(n))
        seen={s}
        for u,x,y in walk:
            assert u!=r and x!=y and a[u]==x
            a[u]=y
            assert valid(u) and tuple(a) not in seen
            seen.add(tuple(a))
        assert len(seen)==M
        ends.append((s,tuple(a)))
        counter['trees']+=M
    assert ends[0]==ends[1][::-1]
    assert counter['active']==0
    assert counter['shadows']-before==max(0,src.k-1)
    assert counter['hiddenEdits']-hidden<M

def extension(n):
    # Add vertices attached to a clique of size 1--4.
    cliques=[(0,)]
    edges=[]
    labels=list(range(n))
    R.shuffle(labels)
    for i in range(1,n):
        c=R.choice(cliques)
        d=R.choice([1,1,2,2,2,2,3,4]) if i<11 else 1
        c=tuple(R.sample(c,min(len(c),d)))
        for j in c: edges.append((labels[i],labels[j]))
        cliques.append(c+(i,))
    return edges

for n in [7,8,9,11,19,34]:
    for _ in range(36):
        e=extension(n)
        verify(n,e,R.randrange(n))
# Separator-dense triangular strips, and triangles joined by bridges.
for k in range(2,8):
    edge=[(i,j) for i in range(k+2) for j in range(i) if 0<i-j<=2]
    for r in (0,k//2,k+1):
        verify(k+2,edge[:],r)
    e=[(3*i,3*i+1) for i in range(k)]+[(3*i+1,3*i+2) for i in range(k)]
    e += [(3*i+2,3*i) for i in range(k)]+[(3*i+2,3*i+3) for i in range(k-1)]
    for r in (0,3*k//2,3*k-1):verify(3*k,e[:],r)
# Layer arity 2 with saturated 3(M-a)=M in a triangle orientation.
verify(3,[(0,1),(1,2),(2,0)],0)
verify(6,[(0,1),(1,2),(4,5)],0)
verify(1,[],0)
print(dict(sorted(counter.items())))
print('PASS')
