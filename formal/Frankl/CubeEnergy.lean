module

public import Frankl.FaceNetwork
public import Frankl.HalfProfile
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# First-order refinement of the cube energy bound
-/

@[expose] public section
namespace Frankl.DenseFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable section

variable (f : Finset α → ℝ)

def plusPart (i : α) (X : Finset α) := f (insert i X) + f X
def diffPart (i : α) (X : Finset α) := f (insert i X) - f X

def mass (V : Finset α) := ∑ X ∈ V.powerset, f X
def squares (V : Finset α) := ∑ X ∈ V.powerset, (f X)^2
def scatter (V : Finset α) := (2:ℝ)^#V * squares f V - mass f V ^ 2
def strain (V : Finset α) := (2:ℝ)^#V * ∑ j ∈ V, squares (diffPart f j) V
def linear (V : Finset α) := ∑ j ∈ V, (mass (diffPart f j) V)^2

lemma mass_split (u : i ∉ V) : mass f (insert i V) = mass (plusPart f i) V := by
  rw [mass,sum_powerset_insert u,mass]
  simp only [plusPart,sum_add_distrib]
  ring

lemma square_split (u : i ∉ V) :
    2 * squares f (insert i V) = squares (plusPart f i) V + squares (diffPart f i) V := by
  rw [squares,sum_powerset_insert u,squares,squares,← sum_add_distrib,
    ← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun X _ => by unfold plusPart diffPart; ring

lemma scatter_split (u : i ∉ V) :
    scatter f (insert i V) = scatter (plusPart f i) V + (2:ℝ)^#V * squares (diffPart f i) V := by
  rw [scatter,mass_split f u,card_insert_of_notMem u,pow_succ,mul_assoc,square_split f u,scatter]
  ring

lemma diff_mass (u : i ∉ V) : mass (diffPart f i) (insert i V) = mass (diffPart f i) V := by
  rw [mass,sum_powerset_insert u,mass]
  simp [diffPart]

lemma diff_squares (u : i ∉ V) :
    squares (diffPart f i) (insert i V) = squares (diffPart f i) V := by
  rw [squares,sum_powerset_insert u,squares]
  simp [diffPart]

lemma plus_comm (i j : α) : plusPart (diffPart f j) i = diffPart (plusPart f i) j := by
  funext X
  unfold plusPart diffPart
  rw [insert_comm]
  ring

lemma diff_comm (i j : α) : diffPart (diffPart f j) i = diffPart (diffPart f i) j := by
  funext X
  unfold diffPart
  rw [insert_comm]
  ring

lemma linear_split (u : i ∉ V) :
    linear f (insert i V) = linear (plusPart f i) V + mass (diffPart f i) V ^ 2 := by
  rw [linear,sum_insert u,diff_mass f u,add_comm,linear]
  exact congrArg (· + _) (sum_congr rfl fun j _ => by rw [mass_split _ u,plus_comm])

lemma strain_split (u : i ∉ V) :
    strain f (insert i V) = strain (plusPart f i) V + strain (diffPart f i) V +
      2 * (2:ℝ)^#V * squares (diffPart f i) V := by
  have t : 2 * ∑ j ∈ V, squares (diffPart f j) (insert i V) =
      (∑ j ∈ V, squares (diffPart (plusPart f i) j) V) +
       ∑ j ∈ V, squares (diffPart (diffPart f i) j) V := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [square_split _ u,plus_comm,diff_comm f i j]
  rw [strain,card_insert_of_notMem u,pow_succ,sum_insert u,diff_squares f u,
    mul_add,mul_assoc _ 2 (∑ j ∈ V, _),t,strain,strain]
  ring

end


theorem two_levels (V : Finset α) (f : Finset α → ℝ) :
    2 * scatter f V ≤ strain f V ∧ 4 * scatter f V ≤ strain f V + 2 * linear f V := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [strain,scatter,linear,squares,mass]
  | @insert i V u ih =>
    obtain ⟨l,r⟩ := ih (plusPart f i)
    have v := (ih (diffPart f i)).1
    have s : 0 ≤ strain (diffPart f i) V :=
      mul_nonneg (by positivity) (sum_nonneg fun j _ => sum_nonneg fun X _ => sq_nonneg _)
    rw [scatter] at v
    rw [scatter_split f u,strain_split f u,linear_split f u]
    constructor
    · linarith only [l,s]
    linarith only [r,v]

noncomputable def flag (A : CubeFamily α) (X : Finset α) : ℝ := if X ∈ A then 1 else 0

lemma moments (a : A ⊆ V.powerset) :
    mass (flag A) V = #A ∧ squares (flag A) V = #A := by
  simp only [mass,squares,flag,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr a,sum_const,nsmul_eq_mul,mul_one]
  exact ⟨trivial,trivial⟩

lemma edge_moments (a : A ⊆ V.powerset) (r : Rising V A) (hi : i ∈ V) :
    mass (diffPart (flag A) i) V = mark i A ∧
    squares (diffPart (flag A) i) V = mark i A := by
  have d (X : Finset α) : diffPart (flag A) i X = (enter A X i:ℝ) := by
    by_cases v : X ∈ A
    · simp [flag,diffPart,v,r X v i hi,enter]
    by_cases g : insert i X ∈ A <;> simp [flag,diffPart,enter,v,g]
  rw [← edges hi a r,mass,squares]
  exact ⟨sum_congr rfl fun X _ => d X, sum_congr rfl fun X _ => by
    rw [d,enter]
    split <;> norm_num⟩

lemma mark_nonneg (a : A ⊆ V.powerset) (r : Rising V A) (hi : i ∈ V) :
    0 ≤ mark i A := by
  rw [← edges hi a r]
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem second_moment (a : A ⊆ V.powerset) (r : Rising V A) :
    4 * ((2:ℝ)^#V - #A) * #A ≤
      (2:ℝ)^#V * (∑ i ∈ V, mark i A) + 2 * ∑ i ∈ V, (mark i A)^2 := by
  have u := (two_levels V (flag A)).2
  obtain ⟨m,s⟩ := moments a
  rw [scatter,m,s,strain,linear,
    sum_congr rfl (fun i hi => (edge_moments a r hi).2),
    sum_congr rfl (fun i hi => congrArg (· ^ 2) (edge_moments a r hi).1)] at u
  linarith only [u]

end Frankl.DenseFC
