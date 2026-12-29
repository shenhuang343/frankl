module

public import Frankl.BlockCharts

/-!
# The loss on the lower face and two transitions
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Counts on the family before introducing the last two coordinates. -/
structure Origin (N p R x : ℝ) : Prop where
  size : 3*p ≤ N
  base : R+4*p < 2/3*N
  ratio : 2*p-7/15*N ≤ x
  gap : R+4*p+N/30 < 2/3*N ∨ R+4*p+19/240*N-x/2 < 2/3*N

lemma origin (cl : Joined P) (r : Reduces P) (a : P ⊆ V.powerset)
    (s : 5 ≤ #V) :
    Origin (2^#V) #P ((#V:ℝ)*#P-2*AverageGap.mass P) #(FullRows.inside V P) := by
  have e := DenseLimit.four cl r V s
  rw [inter_eq_left.mpr a] at e
  have q := FullRows.bound cl r a (by omega)
  have f : 30*(#P:ℝ) ≤ 7*2^#V+15*#(FullRows.inside V P) := by exact_mod_cast q.main
  refine ⟨e.1,e.2,by linarith only [f],?_⟩
  rcases lt_or_ge #V 6 with d|d
  · have t : #V = 5 := by omega
    have j := LevelGap.discrete cl r V
    rw [inter_eq_left.mpr a,t] at j
    rw [← CountAll.whole_weight,t]
    norm_num only [Nat.cast_ofNat]
    rcases lt_or_ge #P 9 with z|z
    · have u : (8:ℝ)*#P ≤ 2*(↑(∑ X ∈ P, #X):ℝ)+12 := by
        exact_mod_cast (show 8*#P ≤ 2*(∑ X ∈ P, #X)+12 from j.three)
      left
      linarith only [u,show (#P:ℝ) ≤ 8 by exact_mod_cast (show #P ≤ 8 by omega)]
    have u : (9:ℝ)*#P ≤ 2*(↑(∑ X ∈ P, #X):ℝ)+21 := by
      exact_mod_cast (show 9*#P ≤ 2*(∑ X ∈ P, #X)+21 from j.four)
    have w : (5:ℝ) ≤ #(FullRows.inside V P) := by exact_mod_cast many_inside cl r a t z
    right
    linarith only [u,w]
  rcases SharpGap.outset cl r a d with g|g
  · exact Or.inl (by linarith only [g])
  exact Or.inr (by linarith only [g,f])

structure Chain (N x h y a z b T d G : ℝ) : Prop where
  pos : 0 < N
  nx : 0 ≤ x
  link : DenseLimit.Pair N h y x a
  second : x+y ≤ z
  upper : y ≤ h
  bound : 3*h ≤ N
  firstCut : Within N h y x d G
  lastCut : Outside (2*N) a z b T

variable {N p R x h y a z b T d G L r : ℝ}

def Line (N p R b T d G L r : ℝ) : Prop :=
  R+(L+2)*p+((L-1)*b-T)+(L*d-G) < (L/3+r)*N

lemma minimum_x {B D t : ℝ}
    (u : Origin N p R x) (n : 0 < N) (bad : ¬ Line N p R b T d G L r)
    (q : (L-1)*b-T ≤ B*(2*N)) (j : L*d-G ≤ D*N)
    (l : 2 ≤ L)
    (c : 2*B+D-r ≤ 1/30+(L-2)*(1/10-t/2))
    (g : 2*B+D-r ≤ 19/240-t/2+(L-2)*(1/10-t/2)) : t*N ≤ x := by
  unfold Line at bad
  push Not at bad
  have a := mul_le_mul_of_nonneg_left u.ratio (sub_nonneg.mpr l)
  apply le_of_not_gt
  intro f
  have e := mul_le_mul_of_nonneg_left f.le (sub_nonneg.mpr l)
  rcases u.gap with w|w
  · linarith only [w,bad,q,j,mul_le_mul_of_nonneg_right c n.le,a,e]
  linarith only [w,bad,q,j,mul_le_mul_of_nonneg_right g n.le,a,e,f]

lemma resolve {B D : ℝ}
    (u : Origin N p R x) (n : 0 < N)
    (q : (L-1)*b-T ≤ B*(2*N)) (j : L*d-G ≤ D*N)
    (l : 2 ≤ L) (c : 2*B+D ≤ r) : Line N p R b T d G L r := by
  unfold Line
  linarith only [u.base,mul_le_mul_of_nonneg_left u.size (sub_nonneg.mpr l),q,j,
    mul_le_mul_of_nonneg_right c n.le]



lemma base_x {B D t : ℝ}
    (u : Origin N p R x) (n : 0 < N) (bad : ¬ Line N p R b T d G L r)
    (q : (L-1)*b-T ≤ B*(2*N)) (j : L*d-G ≤ D*N)
    (l : 2 ≤ L)
    (c : 2*B+D-r ≤ (L-2)*(1/10-t/2)) : t*N ≤ x := by
  unfold Line at bad
  push Not at bad
  have a := mul_le_mul_of_nonneg_left u.ratio (sub_nonneg.mpr l)
  apply le_of_not_gt
  intro f
  have e := mul_le_mul_of_nonneg_left f.le (sub_nonneg.mpr l)
  linarith only [u.base,bad,q,j,mul_le_mul_of_nonneg_right c n.le,a,e]

lemma Chain.deliver (s : Chain N x h y a z b T d G)
    {t u v w i j : ℝ} (m : t*N ≤ x) (n : u*N ≤ h) (o : v*N ≤ y)
    (tp : 0 ≤ t) (ps : w ≤ v ∨ w ≤ t*u)
    (one : 2*i ≤ w+t*u) (two : 2*j ≤ w+t) :
    i*(2*N) ≤ a ∧ j*(2*N) ≤ z := by
  have r := mul_le_mul_of_nonneg_left n tp
  have e : w*N ≤ y := by
    rcases ps with l|l
    · exact (mul_le_mul_of_nonneg_right l s.pos.le).trans o
    linarith only [s.link.one m,r,mul_le_mul_of_nonneg_right l s.pos.le]
  exact ⟨by linarith only [s.link.sum m,r,e,mul_le_mul_of_nonneg_right one s.pos.le],
    by linarith only [s.second,m,e,mul_le_mul_of_nonneg_right two s.pos.le]⟩


end Frankl.SmallBlocks
