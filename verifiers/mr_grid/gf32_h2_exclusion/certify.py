"""UNSAT of a necessary clique relaxation. The geometry compiler is outside DRAT.
Usage: python3 certify.py /path/to/cadical /path/to/drat-trim
Prerequisite: create `raw_downloads/` in this directory and populate
`raw_downloads/edgesD.txt` for D = 3, 4, 5 (either by decompressing the archived
`edgesD.txt.gz` files or by running `census D 0 > raw_downloads/edgesD.txt`).
"""
from pathlib import Path
from collections import defaultdict
import gzip
import hashlib
import json
import subprocess
import sys

BASE=Path(__file__).resolve().parent
proofdir=BASE
def parse(path):
    graph=defaultdict(set)
    total=seeds=count=0
    with path.open() as f:
        for line in f:
            t,k,order,e=line.split()
            assert t=='g'
            k=int(k)
            seeds+=1
            total+=int(order)
            count+=int(e)
            for _ in range(int(e)):
                s,z=map(int,next(f).split())
                assert s<z
                graph[k,s].add((k,z))
                graph[k,z]
    return graph,total,seeds,count

def encode(path,dim):
    graph,total,seeds,count=parse(path)
    # An isolated candidate cannot occur in a clique of at least two.
    # Retain the (empty-neighborhood) 36 actual positions for q=8.
    if dim==3:
        assert len(graph)==0 and total==36
        for i in range(total):
            graph[0,i]
    vertices=sorted(graph)
    n=len(vertices)
    idx={v:i+1 for i,v in enumerate(vertices)}
    k=2 if dim==3 else 4
    def clauses():
        for layer in range(k):
            yield [layer*n+u for u in range(1,n+1)]
        for u in vertices:
            adj=sorted(idx[v] for v in graph[u])
            for i in range(k):
                for j in range(i+1,k):
                    yield [-(idx[u]+i*n)]+[x+n*j for x in adj]
    # Shared binary addresses enforce uniqueness within each layer. This
    # prevents different choices of vertex from satisfying different chords.
    bits=max(1,(n-1).bit_length())
    def unique():
        for j in range(k):
            for v in range(n):
                for b in range(bits):
                    bit=k*n+j*bits+b+1
                    yield [-(j*n+v+1),bit if v>>b&1 else -bit]
    nvars=k*(n+bits)
    nc=k+n*(k*(k-1)//2+k*bits)
    import itertools
    cnf=path.with_suffix('.cnf')
    with cnf.open('w') as stream:
        stream.write(f'p cnf {nvars} {nc}\n')
        for i,c in enumerate(itertools.chain(clauses(),unique()),1):
            stream.write(' '.join(map(str,c))+' 0\n')
        assert i==nc
    return cnf,dict(field=1<<dim,target=4 if dim==3 else (6 if dim==4 else 7),
        base=2 if dim<5 else 3,clique=k,branches=seeds,candidates=total,edges=count,kept=n,
        clauses=nc,variables=nvars,graph_sha256=sha(path),cnf_sha256=sha(cnf))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(d,solver,check):
    f=BASE/'raw_downloads'/f'edges{d}.txt'
    cnf,out=encode(f,d)
    drat=f.with_suffix('.drat')
    rc=subprocess.run([solver,'-q',str(cnf),str(drat)],capture_output=True)
    assert rc.returncode==20 and b'UNSATISFIABLE' in rc.stdout,rc
    trimmed=f.with_suffix('.cut')
    result=subprocess.run([check,str(cnf),str(drat),'-l',str(trimmed),'-C'],capture_output=True)
    assert result.returncode==0 and b's VERIFIED' in result.stdout,result.stdout[-500:]
    result=subprocess.run([check,str(cnf),str(trimmed)],capture_output=True)
    assert result.returncode==0 and b's VERIFIED' in result.stdout,result.stdout[-500:]
    out['drat_sha256']=sha(trimmed)
    out['verified']=True
    for src,dst in ((trimmed,drat),(f,f)):
        (proofdir/(dst.name+'.gz')).write_bytes(gzip.compress(src.read_bytes(),mtime=0))
    print(out,flush=True)
    return out

def replay(check):
    import tempfile
    for claim in json.loads((BASE/'drat.json').read_text()):
        d=claim['field'].bit_length()-1
        with tempfile.TemporaryDirectory() as td:
            f=Path(td)/f'edges{d}.txt'
            drat=f.with_suffix('.drat')
            for dst in (f,drat):
                dst.write_bytes(gzip.decompress((proofdir/(dst.name+'.gz')).read_bytes()))
            cnf,out=encode(f,d)
            assert claim==dict(out,drat_sha256=sha(drat),verified=True)
            result=subprocess.run([check,str(cnf),str(drat)],capture_output=True)
            assert result.returncode==0 and b's VERIFIED' in result.stdout,result.stdout[-500:]
            print('verified q =',1<<d,flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    if sys.argv[1]=='--replay':
        replay(sys.argv[2])
        sys.exit(0)
    proofdir.mkdir(exist_ok=True)
    report=[run(d,*sys.argv[1:]) for d in range(3,6)]
    (BASE/'drat.json').write_text(json.dumps(report,indent=2)+'\n')
