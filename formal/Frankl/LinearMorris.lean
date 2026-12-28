module

public import Frankl.DisjointEvent

/-!
# Restricted sizes and scores on linear systems
-/

@[expose] public section
namespace Frankl.SparseFailure
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r : ℕ} {q : α → ℝ}

def deg (P : CubeFamily α) (i : α) := #(P.filter (i ∈ ·))

noncomputable def rhs (r d : ℕ) := den r*(2 * scale r ^ d - 1)

lemma link_apart (f : P ⊆ V.powerset) (l : SimpleLinks V P) (hi : i ∈ V) :
    Apart (link P i) := by
  intro X x Y y h
  refine disjoint_left.mpr fun j hx hy => h ?_
  have a := mem_powerset.mp (link_fit f i x) hx
  exact card_le_one.mp (l i hi j a) _ (mem_filter.mpr ⟨x,hx⟩) _ (mem_filter.mpr ⟨y,hy⟩)

lemma link_size (P : CubeFamily α) (i : α) : #(link P i) = deg P i := by
  rw [FactorCosts.link,card_image_of_injOn (erase_inj P i)]
  rfl

lemma size_and_score (f : P ⊆ V.powerset) (l : SimpleLinks V P) (hi : i ∈ V)
    (u : Uniform P r) (z : 0 < r) (q : α → ℝ) :
    den r * #(model V (event V P i)) = #(event V P i) * rhs r (deg P i) ∧
    den r * score V q (model V (event V P i)) =
      #(event V P i) * (neighbours P q i - den r*q i) := by
  obtain ⟨s,t⟩ := hit_values (link_fit f i) (link_apart f l hi)
    (fun _ y => size_on_link u y) z q
  rw [link_size,← link_hit] at s
  have m : (#(model V (event V P i)):ℝ) + #(event V P i) = 2^#V := by
    exact_mod_cast event_size hi P
  constructor
  · have g : (2:ℝ)^#V = (2:ℝ)^#(V.erase i)*2 := by
      rw [← pow_succ,card_erase_add_one hi]
    rw [g,← s] at m
    unfold rhs
    rw [eq_sub_of_add_eq m]
    ring
  rw [← link_hit,FactorCosts.link,sum_image (erase_inj P i)] at t
  rw [model_score (A:=event V P i) hi (filter_subset ..) (rising V P ∅ i),
    cost_eq (A:=event V P i) (filter_subset ..) (rising V P ∅ i)]
  rw [mul_sub,t,neighbours]
  ring

theorem original_iff (f : P ⊆ V.powerset) (l : SimpleLinks V P)
    (u : Uniform P r) (z : 0 < r) (w : 0 ≤ q) : Original V P q ↔
      ∀ i ∈ V, den r * q i ≤ neighbours P q i := by
  refine ⟨fun a i hi => local_energy f (fun _ _ => w _) a hi u z,?_⟩
  intro y i hi
  have g := (size_and_score f l hi u z q).2
  have k : 0 ≤ den r * score V q (model V (event V P i)) := by
    rw [g]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (y i hi))
  have a := nonneg_of_mul_nonneg_right k (dpos z)
  rw [score,sum_congr (rfl : V = V) (fun j hj => congrArg (q j * ·)
    (model_mark (event_fit hi P) hj))] at a
  exact a


lemma rhs_pos (z : 0 < r) (d : ℕ) : 0 < rhs r d := by
  have b : 1 < scale r := by
    rw [scale,lt_div_iff₀ (dpos z),one_mul,den]
    linarith
  exact mul_pos (dpos z) (by linarith only [one_le_pow₀ b.le (n:=d)])

lemma rhs_leaf (z : 0 < r) : rhs r 1 = den r+2 := by
  rw [rhs,pow_one,scale]
  have p := dpos z
  field_simp
  rw [den]
  ring

/-- Vaughan's budget may be attained. The older predicate records strict slack. -/
def Vaughan (V : Finset α) (P : CubeFamily α) : Prop :=
  ∃ y : α → ℝ, 0 ≤ y ∧ ∑ j ∈ V, y j ≤ 1 ∧ ∀ i ∈ V,
    let B := model V (event V P i)
    ∑ j ∈ V, y j * (#(B.filter (j ∈ ·)):ℝ) = (#B:ℝ)/2

theorem equalities_of_system (f : P ⊆ V.powerset) (l : SimpleLinks V P)
    (u : Uniform P r) (z : 0 < r) (w : 0 ≤ q) (m : 0 < ∑ i ∈ V, q i) {a : ℝ}
    (p : 0 ≤ a) (h : ∀ i ∈ V, neighbours P q i - den r*q i = a*rhs r (deg P i)) :
    Vaughan V P ∧ (0 < a → Equalities V P) := by
  let R := a + ∑ i ∈ V, q i
  have v : 0 < R := add_pos_of_nonneg_of_pos p m
  have b (i : α) : 0 ≤ q i/R := div_nonneg (w _) v.le
  have y (i : α) (hi : i ∈ V) :
      let B := model V (event V P i)
      ∑ j ∈ V, (q j/R) * (#(B.filter (j ∈ ·)):ℝ) = (#B:ℝ)/2 := by
    let B := model V (event V P i)
    obtain ⟨k,e⟩ := size_and_score f l hi u z q
    rw [h _ hi,mul_left_comm,← k,mul_left_comm] at e
    have g : score V q B = a*#B := mul_left_cancel₀ (dpos z).ne' e
    simp only [score,mark_eq,mul_sub,sum_sub_distrib,← sum_mul] at g
    have f2 : ∑ j ∈ V, q j * (2 * (#(B.filter (j ∈ ·)):ℝ)) =
        2 * ∑ j ∈ V, q j * (#(B.filter (j ∈ ·)):ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [f2] at g
    change ∑ j ∈ V, (q j/R) * (#(B.filter (j ∈ ·)):ℝ) = (#B:ℝ)/2
    simp only [div_mul_eq_mul_div,← sum_div]
    rw [div_eq_iff v.ne']
    unfold R
    linarith only [g]
  refine ⟨⟨_,b,?_,y⟩,fun j => ⟨_,b,?_,y⟩⟩
  · rw [← sum_div,div_le_iff₀ v,one_mul]
    exact le_add_of_nonneg_left p
  rw [← sum_div,div_lt_iff₀ v,one_mul]
  exact lt_add_of_pos_left _ j

end Frankl.SparseFailure
