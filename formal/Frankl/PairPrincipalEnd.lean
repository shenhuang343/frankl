module

public import Frankl.PairPrincipalArcs
public import Frankl.PairLargeDirection

/-!
# The principal test on the final interval
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma tight_margin (h : u ≤ 79/512) (l : 0 ≤ z) (e : z ≤ 1/128) :
    540*u ≤ (180-69*(79/256-u))*(u+81/256) +
      69*((u-z)^2+moment (2*u-z) (81/128-5*z)/4) := by
  unfold moment
  linarith only [sq_nonneg (79/512-u),mul_nonneg (sub_nonneg.mpr h) l,h,sq_nonneg z,e]

lemma narrow_bill (l : 39/256 ≤ u) (h : u ≤ 79/512)
    (c : u+81/256 ≤ s) (e : s ≤ 3*u+1/96)
    (z₀ : 0 ≤ z) (z₁ : z ≤ 1/128)
    (v : (u-z)^2+moment (2*u-z) (2*(s-u)-5*z)/4 ≤ T)
    (b : (180-69*(79/256-u))*s+69*T ≤ x) : 540*u ≤ x := by
  have j := lost (u:=2*u-z) (a:=81/128-5*z) (b:=2*(s-u)-5*z)
    (by linarith only [c]) (by linarith only [e,h,z₀])
  linarith only [tight_margin h z₀ z₁,j,b,v,c,
    mul_nonneg (show 0 ≤ u by linarith only [l]) (sub_nonneg.mpr c)]

lemma tight_bill (p : Admissible u s) (l : 39/256 ≤ u) (h : u ≤ 79/512)
    (e : s < 3*u+1/96) (n : 0 ≤ s) (g : moment u s ≤ T)
    (k : T ≤ d*s) (v : Division u s T d r y)
    (b : (180-69*(79/256-u))*s+69*T ≤ x) : 540*u ≤ x := by
  have a := force_tiny v l h p e (force_large l h e.le n g k)
  apply narrow_bill l h (last_eighth p l h) e.le (sub_nonneg.mpr v.bound) a _ b
  rw [sub_sub_cancel,show 2*u-(u-d)=u+d by ring]
  exact second_split v a

theorem final_bill (d : Cut V D)
    (l : 19/128 ≤ 1-QuarterFC.level V D) (h : 1-QuarterFC.level V D ≤ 79/512)
    (a : 135*rim V D ≤ x)
    (b : (180-69*(79/256-(1-QuarterFC.level V D)))*rim V D+69*square V D ≤ x) :
    540*(1-QuarterFC.level V D) ≤ x := by
  rcases le_total (1-QuarterFC.level V D) (39/256) with e|e
  · exact either_bill l h (moment_bound d) a b
      (.inl ⟨e,last_line d.profile (by linarith only [l]) e⟩)
  rcases le_or_gt (3*(1-QuarterFC.level V D)+1/96) (rim V D) with t|t
  · exact either_bill l h (moment_bound d) a b (.inr ⟨e,t⟩)
  have n : V.Nonempty := by
    rcases V.eq_empty_or_nonempty with rfl|w
    · rcases EdgeStability.tiny d.fit with rfl|rfl
      · norm_num [QuarterFC.level] at h
      norm_num [QuarterFC.level] at e
    exact w
  obtain ⟨i,hi,k⟩ := largest d n
  obtain ⟨r,y,v⟩ := divide d hi
  exact tight_bill d.profile e h t (total_pos d) (moment_bound d) k v b

end Frankl.PairClosure
