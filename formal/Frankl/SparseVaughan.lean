module

public import Frankl.SparseMorris

/-!
# Equalities at the degree threshold including the zero-slack case
-/

@[expose] public section
namespace Frankl.SparseFailure
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


open Role
variable {r a h : ℕ} {g : α → Role}

lemma Params.greal (p : Params r a h) :
    1 ≤ (r:ℝ)*a-((r:ℝ)-h-1) := by
  have y := p.upper
  have z := p.gpos
  have e : 1 ≤ (↑(r*a-(r-h-1)):ℝ) := by exact_mod_cast z
  rw [Nat.cast_sub (show r-h-1 ≤ r*a by omega),Nat.cast_sub (show 1 ≤ r-h by omega),
      Nat.cast_sub y.le,Nat.cast_mul,Nat.cast_one] at e
  exact e

lemma three_positive {A R B C E : ℝ} (p : 0 < A) (q : 1 ≤ B) (s : 1 ≤ R*A-(B-1))
    (c : 0 < C) (e : 0 < E) :
    let F := (R*A-1)*C+B*E
    let L := (R*A-(B-1))*F+B*(B-1)*E
    0 < (A+1)*L-(B-1)*C ∧ 0 < A*L ∧ 0 < A*F := by
  let F := (R*A-1)*C+B*E
  let L := (R*A-(B-1))*F+B*(B-1)*E
  have h := sub_nonneg.mpr q
  have y : 0 < B := zero_lt_one.trans_le q
  have f : (B-1)*C < F := by
    unfold F
    linarith only [mul_pos y e,mul_le_mul_of_nonneg_right s c.le]
  have t : 0 < F := lt_of_le_of_lt (mul_nonneg h c.le) f
  have m : F ≤ L := by
    unfold L
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left t.le s)
      (mul_nonneg (mul_nonneg y.le h) e.le)
  have n := t.trans_le m
  exact ⟨sub_pos.mpr ((f.trans_le m).trans (lt_mul_of_one_lt_left n (by linarith))),
    mul_pos p n,mul_pos p t⟩

lemma three_eq (A R H C E : ℝ) :
    let B := R-H
    let T := B-1
    let F := (R*A-1)*C+B*E
    let L := (R*A-T)*F+B*T*E
    let U := (A+1)*L-T*C
    B*((A+1)*(A*L)-A*U) = A*B*T*C ∧
    (A*H-1)*(U-A*L)-H*(A*L)+R*(A*F) = A*B*T*C ∧
    A*L-(R*A-T)*(A*F) = A*B*T*E := by
  dsimp
  constructor
  · ring
  constructor <;> ring


theorem vaughan_passes (v : V.Nonempty) (p : Params r a h) (u : Uniform P r)
    (b : Pattern V P r a h g) (f : P ⊆ V.powerset) (l : SimpleLinks V P) :
    Vaughan V P ∧ (h+1 < r → Equalities V P) := by
  let A : ℝ := a
  let R : ℝ := r
  let B := R-h
  let T := B-1
  let C := rhs r (a+1)
  let E := rhs r 1
  let F := (R*A-1)*C+B*E
  let L := (R*A-T)*F+B*T*E
  let U := (A+1)*L-T*C
  let q := assign g U (A*L) (A*F)
  have z : 0 < r := by have := p.big;omega
  have t : 0 ≤ T := p.shift
  have m : 1 ≤ B := sub_nonneg.mp t
  have y : 0 < B := zero_lt_one.trans_le m
  have x : 0 < A := p.apos
  obtain ⟨up,lp,fp⟩ := three_positive x m p.greal (rhs_pos z (a+1)) (rhs_pos z 1)
  have w : ∀ i, 0 < q i := value_pos g up lp fp
  have hq (i : α) (hi : i ∈ V) :
      neighbours P q i - den r*q i = A*B*T*rhs r (deg P i) := by
    obtain ⟨c,d,e⟩ := three_eq A R (h:ℝ) C E
    unfold q
    rw [margins p u b hi, b.degree i hi]
    cases s : g i
    · simp only [assign,s]
      exact c
    · simp only [assign,s]
      exact d
    simp only [assign,s]
    exact e
  obtain ⟨h1,h2⟩ := equalities_of_system f l u z (fun j => (w j).le)
    (sum_pos (fun i _ => w i) v) (mul_nonneg (mul_pos x y).le t) hq
  refine ⟨h1, fun j => h2 (mul_pos (mul_pos x y) ?_)⟩
  change 0 < (r:ℝ)-h-1
  have k : (h:ℝ)+1 < r := by exact_mod_cast j
  linarith only [k]

end Frankl.SparseFailure
