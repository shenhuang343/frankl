"""Density 1/18. Check all four tables, the small case and the final sums."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_bounds import EDGES, ROOT, check, verify_table

SPECS = {
    "P": ("4/3", 0,"1/3",0,".0275"),
    "Q": ("1/3", 0,"1/3",0,".0092"),
    "U": (1,     0,"1/3",0,".0185"),
    "B": (2,     0,"1/3",0,".0755")
}
LAMBDA = Q(7,6)
THRESHOLD = Q(31079,560000)


def six_cube():
    profile = [6*k-2*EDGES[k] for k in range(65)]
    count = 0
    queue = [((1,),1)]
    while queue:
        parts, size = queue.pop()
        count += 1
        for j in range(parts[-1],22-size):
            queue.append((parts+(j,),size+j))
        c = min([Q(1)] + [Q(profile[i],i) for i in range(1,65-size)])
        for ell in range(1,8):
            success = False
            for q in sorted({ell,2*ell-1}):
                for m in (1,2):
                    # Deltas of the exact adjusted profile, without dropping
                    # any negative defects or replacing the tail by a cap.
                    def adjusted(k):
                        return profile[k] - (m-1)*2*max(0,k-16)
                    upper = Q(0)
                    start = 0
                    for j in sorted(set(parts)):
                        n = parts.count(j)
                        end = start+j*n
                        paid = min(Q(1),2-Q(j,ell)) if j<=q else Q(0)
                        bonus = min(Q(1,q),max(0,Q(1,j)-Q(1,ell)))
                        upper += (1-c*paid)*Q(2*n*EDGES[j],j)-m*bonus*(end-start)
                        upper -= Q(adjusted(end)-adjusted(start),max(j,ell))
                        start = end
                    # Each term 2|x|-6 is even. Round the sum before
                    # adding the mass coefficient.
                    if 2*(upper//2)+Q(4*len(parts),3) <= 0:
                        success = True
                        break
                if success:
                    break
            if success:
                break
        else:
            raise ArithmeticError(parts)
    check(count==2714)
    print('Six-dimensional first section, all',count,'lists give score at most zero')


def correction(n):
    return sum((s-4)*pow(2,n-s,3) for s in range(5,n-1))


def arithmetic():
    P,Q2,U,B = (Q(x[-1]) for x in SPECS.values())
    total = P/2+Q2/4+U/8+B/16+Q(1,24)
    check(total==Q(31079,480000))
    check(total==LAMBDA*THRESHOLD and THRESHOLD<Q(1,18))
    check(7+1 < total*128)
    check(8+128*P+64*Q2+4 < total*256)
    for n in range(9,17):
        check(n+correction(n)>16)
    # For n >= 17 we only need R_n >= 0.
    check(correction(16)==80)
    for parity, expected in ((1,3601),(0,3588)):
        bound = (total*2**16-Q(80,3)-(2-parity)*(16-LAMBDA))/LAMBDA
        integral = 2*((bound-parity)//2)+parity
        check(integral==expected)
        print('16 points, parity',parity,'at most',integral,'rows including the empty set')
    print('Density coefficient',THRESHOLD,'< 1/18')


def main():
    leaves = sum(verify_table(ROOT/'sections'/(key+'.json'),spec)
                 for key,spec in SPECS.items())
    check(leaves==875)
    six_cube()
    arithmetic()
    print('PASS,',len(SPECS),'tables,',leaves,'leaves')


if __name__=='__main__':
    main()
