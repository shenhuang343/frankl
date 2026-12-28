module

public import Frankl.MixedRoles

/-!
# A positive solution with strict slack for the exceptional parameters
-/

@[expose] public section
namespace Frankl.SparseFailure
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ} {g : α → Role}
open Role

lemma five_pos {A R X C E : ℝ} (y : 3 ≤ A) (z : 0 < R) (u : 0 < X)
    (c : 0 < C) (e : 0 < E) :
    let Y := A*C+E
    let T := X*C+Y
    let V := (A+1)*(X+1)*T-2*Y
    let L := V-T
    0 < R*((A+1)*L+2*Y) ∧ 0 < R*A*V ∧ 0 < R*A*L ∧
      0 < V-2*X*E ∧ 0 < L-2*X*E := by
  let Y := A*C+E
  let T := X*C+Y
  let V := (A+1)*(X+1)*T-2*Y
  let L := V-T
  have ap : 0 < A := by linarith
  have ym : E < Y := lt_add_of_pos_left _ (mul_pos ap c)
  have tm : Y < T := lt_add_of_pos_left _ (mul_pos u c)
  have tn := e.trans (ym.trans tm)
  have k : 0 < (A+1)*(X+1)-3-2*X := by
    nlinarith only [y, u, mul_le_mul_of_nonneg_right y u.le]
  have m : 0 < L-2*X*E := by
    unfold L V
    linarith only [tm,mul_pos k tn,mul_lt_mul_of_pos_left (ym.trans tm) u]
  have v : 0 < V-2*X*E := by
    unfold L at m
    linarith only [m,tn]
  have vp : 0 < V := (by positivity : 0 < 2*X*E).trans (sub_pos.mp v)
  have lp : 0 < L := (by positivity : 0 < 2*X*E).trans (sub_pos.mp m)
  exact ⟨mul_pos z (add_pos (mul_pos (by positivity) lp)
    (mul_pos (by norm_num) (e.trans ym))),mul_pos (mul_pos z ap) vp,
    mul_pos (mul_pos z ap) lp,v,m⟩

lemma five_eq (A R H C E : ℝ) :
    let X := A*H-1
    let Y := A*C+E
    let T := X*C+Y
    let V := (A+1)*(X+1)*T-2*Y
    let L := V-T
    let U := R*((A+1)*L+2*Y)
    let J := R*A
    let W := V-2*X*E
    let F := L-2*X*E
    let B := 2*X*J
    2*(J*V)+(A-1)*(J*L)-A*U = B*C ∧
    A*H*(U-J*V)-H*(J*V)+R*W = B*C ∧
    X*(U-J*L)-H*(J*L)+R*F = B*C ∧
    J*V-R*A*W = B*E ∧ J*L-R*A*F = B*E := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring


theorem mixed_strict (v : V.Nonempty) (p : Params r a h) (u : Uniform P r)
    (b : Mixed V S P r a h g) (j : r = h+1) (y : 3 ≤ a)
    (f : P ⊆ V.powerset) (l : SimpleLinks V P) : Equalities V P := by
  let A : ℝ := a
  let R : ℝ := r
  let C := rhs r (a+1)
  let E := rhs r 1
  let X := A*h-1
  let Y := A*C+E
  let T := X*C+Y
  let Z := (A+1)*(X+1)*T-2*Y
  let L := Z-T
  let J := R*A
  let U := R*((A+1)*L+2*Y)
  let W := Z-2*X*E
  let F := L-2*X*E
  let q := five S g U (J*Z) (J*L) W F
  have a3 : 3 ≤ A := by unfold A;exact_mod_cast y
  have z : 0 < r := by have := p.big;omega
  have rp : 0 < R := by unfold R;exact_mod_cast z
  have xp : 0 < X := sub_pos.mpr (by
    have h1 : (1:ℝ) ≤ h := by exact_mod_cast p.pos
    exact lt_of_lt_of_le (by linarith only [a3] : (1:ℝ) < A)
      (le_mul_of_one_le_right p.apos.le h1))
  obtain ⟨t1,t2,t3,t4,t5⟩ := five_pos a3 rp xp (rhs_pos z (a+1)) (rhs_pos z 1)
  have wp : ∀ i, 0 < q i := mix_pos S g t1 t2 t3 t4 t5
  have bp : 0 < 2*X*J := mul_pos (mul_pos (by norm_num) xp) (mul_pos rp p.apos)
  have hq (i : α) (hi : i ∈ V) :
      neighbours P q i - den r*q i = 2*X*J*rhs r (deg P i) := by
    obtain ⟨v1,v2,v3,v4,v5⟩ := five_eq A R (h:ℝ) C E
    unfold q
    rw [mixed_margins p b j hi,b.basic.degree i hi]
    by_cases si : i ∈ S <;> cases e : g i <;> simp only [five,assign,si,e,ite_true,ite_false]
    · exact v1
    · exact v2
    · exact v4
    · exact v1
    · exact v3
    exact v5
  exact (equalities_of_system f l u z (fun i => (wp i).le)
    (sum_pos (fun i _ => wp i) v) bp.le hq).2 bp

theorem mixed_failures [Infinite α] (v : V.Nonempty) (p : Params r a h) (u : Uniform P r)
    (b : Mixed V S P r a h g) (j : r = h+1) (y : 3 ≤ a)
    (f : P ⊆ V.powerset) (l : SimpleLinks V P) :
    AtMost V P (a+1) ∧ Pass V P ∧ Equalities V P ∧ ¬FC V P := by
  refine ⟨?_,mixed_passes v p u b j f l,mixed_strict v p u b j y f l,
    mixed_incomplete v p u b j y f⟩
  intro i hi
  change deg P i ≤ a+1
  rw [b.basic.degree i hi]
  cases e : g i <;> simp [assign,e]

end Frankl.SparseFailure
