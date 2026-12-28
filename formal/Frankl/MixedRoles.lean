module

public import Frankl.SparseFailure

/-!
# A second low class when the first construction attains the whole budget
-/

@[expose] public section
namespace Frankl.SparseFailure
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


open Role
variable {r a h : ℕ} {g : α → Role}

def five {β : Type*} (S : Finset α) (g : α → Role) (U Y L W F : β) (i : α) : β :=
  if i ∈ S then assign g U Y W i else assign g U L F i

/-- The equation for all five values is equivalent to five neighbor counts.
Taking the five indicator vectors gives the counts separately. -/
structure Mixed (V S : Finset α) (P : CubeFamily α) (r a h : ℕ) (g : α → Role) : Prop where
  basic : Private V P r a g
  local_sum : ∀ i ∈ V, ∀ U Y L W F : ℝ,
    let d := (a:ℝ)+1
    let x := (a:ℝ)*h-1
    neighbours P (five S g U Y L W F) i =
      five S g ((d*h)*U+2*Y+(d-2)*L)
        ((x+1)*U+(a:ℝ)*Y+r*W) (x*U+((a:ℝ)+1)*L+r*F)
        (Y+((r:ℝ)-1)*W) (L+((r:ℝ)-1)*F) i

lemma mix_pos {U Y L W F : ℝ} (S : Finset α) (g : α → Role)
    (p : 0 < U) (q : 0 < Y) (t : 0 < L) (u : 0 < W) (v : 0 < F) (i : α) :
    0 < five S g U Y L W F i := by
  rw [five]
  split_ifs
  · exact value_pos g p q u _
  exact value_pos g p t v _

lemma mixed_margins (p : Params r a h) (b : Mixed V S P r a h g) (j : r = h+1)
    (hi : i ∈ V) (U Y L W F : ℝ) :
    neighbours P (five S g U Y L W F) i - den r * five S g U Y L W F i =
    five S g (2*Y+((a:ℝ)-1)*L-a*U)
      (a*(h:ℝ)*(U-Y)-h*Y+r*W)
      (((a:ℝ)*h-1)*(U-L)-h*L+r*F)
      (Y-r*(a:ℝ)*W) (L-r*(a:ℝ)*F) i := by
  rw [b.local_sum i hi,p.den_eq,j]
  by_cases k : i ∈ S <;> cases t : g i <;> simp only [five,k,assign,t,ite_true,
    ite_false,Nat.cast_add,Nat.cast_one] <;> ring


theorem mixed_incomplete [Infinite α] (v : V.Nonempty) (p : Params r a h)
    (u : Uniform P r) (b : Mixed V S P r a h g) (j : r = h+1)
    (y : 3 ≤ a) (f : P ⊆ V.powerset) : ¬FC V P := by
  let M := (a:ℝ)*h
  let k := (r:ℝ)+1
  have m : 0 < M := mul_pos p.apos (by exact_mod_cast p.pos)
  have n : 0 < k := by unfold k;positivity
  have t := p.apos
  let w := five S g ((((a:ℝ)+1)*M+1)*k) ((a*M+1)*k) (a*M*k) (1:ℝ) 1
  apply potential_incomplete v p u b.basic f (w:=w) (mix_pos S g (by positivity)
    (by positivity) (by positivity) one_pos one_pos)
  intro i hi s
  apply sub_neg.mp
  unfold w
  rw [mixed_margins p b j hi]
  have a1 : (3:ℝ) ≤ a := by exact_mod_cast y
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast p.pos
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have q1 : 2*((a*M+1)*k) + ((a:ℝ)-1)*(a*M*k) -
      a*((((a:ℝ)+1)*M+1)*k) < 0 := by
    linarith only [mul_neg_of_neg_of_pos (show (2:ℝ)-a < 0 by linarith only [a1]) n]
  have q2 : a*(h:ℝ)*(((((a:ℝ)+1)*M+1)*k)-((a*M+1)*k)) -
      h*((a*M+1)*k)+r*1 < 0 := by
    have d := mul_le_mul_of_nonneg_right h1 n.le
    unfold k at *
    linarith only [d]
  have q3 : ((a:ℝ)*h-1)*(((((a:ℝ)+1)*M+1)*k)-(a*M*k)) -
      h*(a*M*k)+r*1 < 0 := by
    unfold M k
    linarith
  cases t : g i
  · simpa only [five,assign,t,ite_self] using q1
  · rw [five]
    split_ifs <;> simp only [assign,t] <;> assumption
  exact (s t).elim


theorem mixed_passes (v : V.Nonempty) (p : Params r a h)
    (u : Uniform P r) (b : Mixed V S P r a h g) (j : r = h+1)
    (f : P ⊆ V.powerset) (l : SimpleLinks V P) : Pass V P := by
  let w := assign g ((a+1)*(r*a)) (a*(r*a)) a
  have az : 0 < a := by have := p.amin;omega
  have rz : 0 < r := by have := p.big;omega
  refine ⟨w, sum_pos ?_ v, ?_⟩
  · intro i _
    cases t : g i <;> simp [w,assign,t,az,rz]
  let G := (r:ℝ)*a
  let q := five S g (((a:ℝ)+1)*G) (a*G) (a*G) (a:ℝ) a
  have d : (fun i => (w i:ℝ)) = q := by
    funext i
    cases t : g i <;> simp [q,five,assign,t,w,G]
  have pos : 0 < G := mul_pos (by exact_mod_cast rz) p.apos
  have o : Original V P (fun i => (w i:ℝ)) := by
    rw [d,original_iff f l u rz (fun i => (mix_pos S g (by positivity) (by positivity)
      (by positivity) p.apos p.apos i).le)]
    intro i hi
    apply sub_nonneg.mp
    change 0 ≤ neighbours P q i - den r*q i
    unfold q
    rw [mixed_margins p b j hi]
    unfold G at *
    by_cases k : i ∈ S <;> cases t : g i <;> simp only [five,k,assign,t,ite_true,ite_false] <;>
      linarith only [pos]
  intro i hi
  have y := o i hi
  rw [← real_score] at y
  exact_mod_cast y

end Frankl.SparseFailure
