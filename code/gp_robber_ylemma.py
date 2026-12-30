# Check the single "Y-lemma" used by the Lean proof, for both families:
#  Y not in N[v_i], Y not in A_i, Y' in N[Y]  ==>  some t in {v_{i+k}, v_{i-k}} with
#  t not in N[Y'] and Y' not in B_t.
import sys
def run(mult,k):
    n=mult*k
    u=lambda j:('u',j%n); v=lambda j:('v',j%n)
    def N(x):
        t,j=x
        if t=='u': return {x,u(j-1),u(j+1),v(j)}
        return {x,u(j),v(j+k),v(j-k)}
    B=lambda i:{u(i-2),u(i-1),u(i+1),u(i+2),v(i-1),v(i+1)}
    A=(lambda i:{u(i-k),u(i+k)}) if mult==3 else (lambda i:{v(i+2*k),u(i+2*k)})
    V=[u(j) for j in range(n)]+[v(j) for j in range(n)]
    for i in range(n):
        for Y in V:
            if Y in N(v(i)) or Y in A(i): continue
            for Yp in N(Y):
                if not any(t not in N(Yp) and Yp not in B(t[1]) for t in (v(i+k),v(i-k))):
                    return (i,Y,Yp)
    return None
for mult in (3,4):
    print(mult,'k:',[k for k in range(2,41) if run(mult,k) is None][:6],'... fails at',[k for k in range(2,41) if run(mult,k)])
