"""Small dimensions for the delayed transfer theorem, using the previous
two-cutoff inequality in exact integer arithmetic."""
from math import lcm


def test_dimension(d,strict_first=False,equal_first=False):
    n = 2**d
    top = (n-1)//3
    s = lcm(*range(1,n+1))
    scale = s**3
    f = [0]
    for t in range(n):
        f.append(f[-1]+t.bit_count())
    profile = [d*j-2*f[j] for j in range(n+1)]
    entrance = [min([s]+[profile[l]*(s//l) for l in range(1,n+1-k)])
                for k in range(top+1)]
    menu = []
    for ell in range(1,17):
        for q in sorted({ell,2*ell-1},reverse=True):
            for m in (2,1):
                adj = [profile[t]-(m-1)*max(0,2*t-n//2) for t in range(top+1)]
                pay = [0]
                line = [[]]
                for j in range(1,top+1):
                    tau = min(ell,2*ell-j)*(s//ell) if j<=q else 0
                    bonus = min(s//q,max(0,s//j-s//ell))
                    reward = 2*f[j]*(s//j)
                    pay.append(tau*reward)
                    line.append([(reward-m*j*bonus-(adj[k+j]-adj[k])*(s//max(j,ell)))
                                 *s**2 for k in range(top+1-j)])
                menu.append((line,pay))
    count = 0
    stack = [((1,),1)]
    while stack:
        sizes,k = stack.pop()
        count += 1
        for j in range(sizes[-1],top-k+1):
            stack.append((sizes+(j,),k+j))
        t = len(sizes)
        parity = d*t % 2
        for line,pay in menu:
            raw = 0
            start = 0
            for j in sizes:
                raw += line[j][start]-entrance[k]*pay[j]
                start += j
            # Sign sum is congruent to d times the number of rows mod 2.
            val = 2*((raw-parity*scale)//(2*scale))+parity
            if equal_first:
                # Equal coefficients on every sign except the first.
                units = sizes.count(1)
                ordinary = (t==1 or units>=3 or (units==2 and not any(j%2 for j in sizes[2:])))
                if 2*val+t<=0 and (not ordinary or val+t<=d-9):
                    break
            elif d==6:
                # If the three-row score is zero, two columns agree by
                # intersection, as proved in the note.
                # For an ideal of the first section with distinct global
                # columns, nonempty active columns are distinct. A unique
                # singleton atom pairs all generators of the other rows.
                strong = (strict_first and (t==1 or sizes[1]==1)
                          and (sizes.count(1)!=2 or all(v%2==0 for v in sizes[2:])))
                if 3*val+4*t<=(-4 if strong else -2 if t!=3 else 0):
                    break
            elif 3*val+4*t<=6 and 2*val+t<=0:
                break
        else:
            raise ArithmeticError((d,sizes))
    if count!={6:2714,7:259891}[d]:
        raise ArithmeticError(count)
    print(d,'dimensions,',count,'lists checked')
