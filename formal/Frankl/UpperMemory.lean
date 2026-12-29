module

public import Frankl.ProjectedCaps

/-!
# High scores force many rows with all their supersets
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- E = n m - 2 w. The fields refer to dimensions at least five. -/
structure Wide (N m E x : ℝ) : Prop where
  four : E+4*m ≤ 2/3*N
  quarter : E+17/4*m ≤ 3/4*N
  half : E+9/2*m ≤ 5/6*N
  full : 2*m-7/15*N ≤ x

structure Tight (N m E : ℝ) : Prop where
  three : E+3*m ≤ 365/1000*N
  high : E+7/2*m ≤ 307/600*N

/-- The fields encode inequalities for the next use of the family as a lower face. -/
structure History (N m E x : ℝ) : Prop extends Tight N m E where
  quarter : E+13/4*m ≤ 4325/10000*N
  h5 : 496/1000*N < E+7/2*m → 11/100*N ≤ x
  h9 : x < 6/100*N → E+13/4*m ≤ 428/1000*N
  h9a : x < 6/100*N → 418/1000*N < E+13/4*m → 31/1000*N ≤ x
  h9b : x < 6/100*N → 425/1000*N < E+13/4*m → 45/1000*N ≤ x

structure Third (N m E x : ℝ) : Prop where
  a : 357/1000*N < E+3*m → 17/1000*N ≤ x
  b : 3616/10000*N < E+3*m → 23/1000*N ≤ x
  c : 364/1000*N < E+3*m → 27/1000*N ≤ x

variable {N h y x X a b T E : ℝ}

lemma narrow_three (p : Cross N h y x X) (d : Wide N a E x)
    (s : Tight N a E) (f : Caps N h y b T) :
    E+a-b-T+3*(a+b) ≤ 365/1000*(2*N) := by
  by_contra! w
  have t : 115/1000*N ≤ x := by linarith only [p.pos,w,d.full,s.three,f.q2]
  linarith only [w,p.pos,d.four,f.q2x (p.below t)]

lemma third_step (p : Cross N h y x X) (d : Wide N a E x)
    (s : Tight N a E) (f : Caps N h y b T) :
    Third (2*N) (a+b) (E+a-b-T) X := by
  constructor
  · intro w
    have k : 21/100*N ≤ h := by
      by_contra! r
      linarith only [p.pos,w,d.four,f.q2a r.le]
    have t : 85/1000*N ≤ x := by linarith only [p.pos,w,d.full,s.three,f.q2]
    linarith only [p.pos,p.outer (by norm_num) t k]
  · intro w
    have k : 23/100*N ≤ h := by
      by_contra! r
      linarith only [p.pos,w,d.four,f.q2b r.le]
    have t : 103/1000*N ≤ x := by linarith only [p.pos,w,d.full,s.three,f.q2]
    linarith only [p.pos,p.outer (by norm_num) t k]
  · intro w
    have k : 24/100*N ≤ h := by
      by_contra! r
      linarith only [p.pos,w,d.four,f.q2c r.le]
    have t : 113/1000*N ≤ x := by linarith only [p.pos,w,d.full,s.three,f.q2]
    linarith only [p.pos,p.outer (by norm_num) t k]

lemma history_step (p : Cross N h y x X) (d : Wide N a E x)
    (s : 73/100*N < E+17/4*a → Tight N a E) (f : Caps N h y b T)
    (g : Charges N h b T) (three : E+a-b-T+3*(a+b) ≤ 365/1000*(2*N)) :
    History (2*N) (a+b) (E+a-b-T) X := by
  have low (e : X < 6/100*(2*N)) := f.q9y (by linarith only [e,p.first])
  refine ⟨⟨three,?_⟩,?_,?_,?_,?_,?_⟩
  · linarith only [d.half,g.high]
  · linarith only [d.quarter,f.q9]
  · intro w
    by_contra! u
    linarith only [p.pos,w,d.half,f.h5 (by linarith only [p.first,u])]
  · intro e
    linarith only [d.quarter,low e]
  · intro e w
    have k : 27/100*N ≤ h := by
      by_contra! r
      linarith only [w,d.quarter,f.q9a r.le]
    have v : 73/100*N < E+17/4*a := by linarith only [w,low e]
    have t : 117/1000*N ≤ x := by linarith only [v,d.full,(s v).three,p.pos]
    linarith only [p.pos,p.outer (by norm_num) t k]
  intro e w
  have k : 30/100*N ≤ h := by
    by_contra! r
    linarith only [p.pos,w,d.quarter,f.q9b r.le]
  have v : 744/1000*N < E+17/4*a := by linarith only [w,low e]
  have t : 152/1000*N ≤ x := by
    linarith only [v,d.full,(s (by linarith only [v,p.pos])).high,p.pos]
  linarith only [p.pos,p.outer (by norm_num) t k]


lemma score_half (p : Cross N h y x X) (s : History N a E x)
    (f : Caps N h y b T) (g : Charges N h b T) :
    E+a-b-T+5/2*(a+b) ≤ 263/1000*(2*N) := by
  by_contra! w
  have v := s.h5 (by linarith only [w,g.base])
  linarith only [w,p.pos,s.high,f.h3x (p.below v)]

lemma score_quarter (p : Cross N h y x X) (s : History N a E x)
    (f : Caps N h y b T) :
    E+a-b-T+9/4*(a+b) ≤ 221/1000*(2*N) := by
  by_contra! w
  have v : x < 6/100*N := by
    by_contra! u
    linarith only [w,p.pos,s.quarter,f.q5x (p.below u)]
  have k := s.h9a v (by linarith only [w,f.q5])
  have d := s.h9b v (by linarith only [w,f.q5a (p.below k)])
  linarith only [w,s.h9 v,f.q5b (p.below d)]

lemma score_two (p : Cross N h y x X) (s : History N a E x)
    (q : Third N a E x) (f : Caps N h y b T) :
    E+a-b-T+2*(a+b) ≤ 3/16*(2*N) := by
  by_contra! w
  have k := q.a (by linarith only [w,f.q1])
  have v := q.b (by linarith only [w,f.q1a (p.below k)])
  have d := q.c (by linarith only [w,f.q1b (p.below v)])
  linarith only [w,s.three,f.q1c (p.below d)]

end Frankl.QuarterMean
