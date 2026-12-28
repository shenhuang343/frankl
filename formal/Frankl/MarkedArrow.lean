module

public import Frankl.MarkedEntry

/-!
# Paying only with positions reached by a selected label

At a destination where i was selected, all arrows can be used and
the grouped inequality applies. Otherwise a single arrow needs to pay
only twice its selected extras. In that case the injection adjoining
arbitrary extras pays for it separately.
-/
@[expose] public section
noncomputable section
namespace Frankl.LabelFlow
open Finset
open Classes (w Matches Small)
variable {α : Type*} [DecidableEq α] {A : CubeFamily α} {B : α → CubeFamily α}
variable {D : Finset α → Finset α} {X Z y V : Finset α} {i : α}

def supply (V : Finset α) (A : CubeFamily α) (D : Finset α → Finset α) (X : Finset α) :=
  (V \ X).filter fun i => ∃ Z ∈ A, insert i X ∈ gens A Z ∧ ¬ D Z ⊆ X

def unit (V : Finset α) (A : CubeFamily α) (D : Finset α → Finset α) (i : α)
    (X : Finset α) : ℝ := if i ∈ supply V A D X then 1 else 0

lemma scale (A : CubeFamily α) (Z X : Finset α) : 0 ≤ sizeRatio A Z X := by
  unfold sizeRatio
  positivity

lemma covered (iv : i ∈ V) (z : Z ∈ A) (a : X ∈ arrows A Z i) (active : ¬ D Z ⊆ X) :
    unit V A D i X = 1 := by
  obtain ⟨_,n,t⟩ := mem_arrows.mp a
  exact ite_eq_left (mem_filter.mpr ⟨mem_sdiff.mpr ⟨iv,n⟩,Z,z,t,active⟩)

lemma one_arrow (z : Z ∈ A) (a : X ∈ arrows A Z i) :
    (2*(#(extras D i X Z):ℝ))*sizeRatio A Z X ≤ 1 := by
  have p : (0:ℝ) < #(gens A Z) := by exact_mod_cast gen_pos A Z
  have small : #(extras D i X Z) ≤ #(extra i X Z) := card_le_card inter_subset_right
  have q := (Nat.mul_le_mul_left 2 small).trans (twice_le_power _)
  have b := (Nat.mul_le_mul_left #(gens A X) q).trans
    ((arrow_count z a).trans (card_filter_le _ _))
  rw [Nat.mul_comm] at b
  rw [sizeRatio, ← mul_div_assoc,div_le_iff₀ p,one_mul]
  exact_mod_cast b

lemma selected (c : Closed A) (iv : i ∈ V) (d : Marks A D) (z : Z ∈ A) (on : i ∈ D Z) :
    ∑ X ∈ arrows A Z i, payment A D i X Z ≤ ∑ X ∈ arrows A Z i, unit V A D i X := by
  have p := arrows_pay c z (d.1 _ z on) 0
  have group : ∑ X ∈ arrows A Z i, 2*(#(extra i X Z):ℝ)*sizeRatio A Z X ≤
      ∑ X ∈ arrows A Z i, (1-sizeRatio A Z X) := by simpa [tau,drop] using p
  have use (X) (a : X ∈ arrows A Z i) : unit V A D i X = 1 :=
    covered iv z a fun sub => (mem_arrows.mp a).2.1 (sub on)
  have comp (X) (_ : X ∈ arrows A Z i) :
      payment A D i X Z ≤ sizeRatio A Z X + 2*(#(extra i X Z):ℝ)*sizeRatio A Z X := by
    rw [payment,ite_eq_left on,add_mul,one_mul]
    have t : #(extras D i X Z) ≤ #(extra i X Z) := card_le_card inter_subset_right
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t) (by norm_num)) (scale ..))
  refine (sum_le_sum comp).trans ?_
  rw [sum_congr rfl use,sum_add_distrib]
  rw [sum_sub_distrib] at group
  linarith

lemma unselected (iv : i ∈ V) (z : Z ∈ A) (off : i ∉ D Z) :
    ∑ X ∈ arrows A Z i, payment A D i X Z ≤ ∑ X ∈ arrows A Z i, unit V A D i X := by
  refine sum_le_sum fun X a => ?_
  rw [payment,ite_eq_right off,zero_add]
  by_cases u : D Z ⊆ X
  · have e : extras D i X Z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨b,t⟩ := mem_inter.mp hj
      exact (mem_sdiff.mp t).2 (mem_insert_of_mem (u b))
    simp only [e, card_empty,Nat.cast_zero,mul_zero,zero_mul,unit]
    split <;> norm_num
  rw [covered iv z a u]
  exact one_arrow z a

theorem can_pay (c : Closed A) (iv : i ∈ V) (d : Marks A D) (z : Z ∈ A) :
    ∑ X ∈ arrows A Z i, payment A D i X Z ≤ ∑ X ∈ arrows A Z i, unit V A D i X := by
  by_cases on : i ∈ D Z
  · exact selected c iv d z on
  exact unselected iv z on

theorem by_source (m : Matches V A B) (d : Marks A D) (h : A ⊆ V.powerset)
    (x : X ∈ A) (i : α) :
    ∑ y ∈ gens A X, cost V A B D i y =
      ∑ Z ∈ A, if X ∈ arrows A Z i then payment A D i X Z else 0 := by
  by_cases a : ∃ Z ∈ A, X ∈ arrows A Z i
  · obtain ⟨Z,z,u⟩ := a
    rw [amount m d h z u,sum_eq_single_of_mem Z z,ite_eq_left u]
    exact fun Y b ne => ite_eq_right fun r =>
      ne (gen_unique b z (mem_arrows.mp r).2.2 (mem_arrows.mp u).2.2)
  rw [sum_eq_zero (s:=A) (fun Z z => ite_eq_right (fun t => a ⟨Z,z,t⟩) :
    ∀ Z ∈ A, (if X ∈ arrows A Z i then payment A D i X Z else 0) = 0)]
  apply sum_eq_zero
  intro y g
  by_cases hi : i ∈ X
  · exact stays m d h x g hi
  apply outside
  apply Classes.absent
  rintro ⟨Z,z,u⟩
  exact a ⟨Z,z,(arrow_image_iff z x g hi).mpr u⟩

lemma once (A : CubeFamily α) (V : Finset α) (D : Finset α → Finset α) (i : α)
    (X : Finset α) :
    (∑ Z ∈ A, if X ∈ arrows A Z i then unit V A D i X else 0) ≤ unit V A D i X := by
  by_cases a : ∃ Z ∈ A, X ∈ arrows A Z i
  · obtain ⟨Z,z,u⟩ := a
    rw [sum_eq_single_of_mem Z z,ite_eq_left u]
    exact fun Y b ne => ite_eq_right fun r =>
      ne (gen_unique b z (mem_arrows.mp r).2.2 (mem_arrows.mp u).2.2)
  rw [sum_eq_zero (fun Z z => ite_eq_right (fun t => a ⟨Z,z,t⟩))]
  unfold unit
  split <;> norm_num

lemma regroup (A : CubeFamily α) (i : α) (f : Finset α → Finset α → ℝ) :
    (∑ X ∈ A, ∑ Z ∈ A, if X ∈ arrows A Z i then f X Z else 0) =
      ∑ Z ∈ A, ∑ X ∈ arrows A Z i, f X Z := by
  rw [sum_comm]
  refine sum_congr rfl fun Z _ => ?_
  have sub : arrows A Z i ⊆ A := filter_subset _ _
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]

theorem bound (c : Closed A) (m : Matches V A B) (d : Marks A D)
    (h : A ⊆ V.powerset) (iv : i ∈ V) :
    ∑ y ∈ V.powerset, cost V A B D i y ≤ ∑ X ∈ A, unit V A D i X := by
  have vanish_off (y) (u : ¬ ∃ X ∈ A, y ∈ gens A X) : cost V A B D i y = 0 :=
    outside (le_antisymm ((Classes.decreases c y i).trans (Classes.absent u).le) (Classes.nonneg ..))
  rw [Classes.by_class h _ vanish_off, sum_congr (rfl : A = A) (fun _ x => by_source m d h x i),
    regroup]
  refine (sum_le_sum fun _ z => can_pay c iv d z).trans ?_
  rw [← regroup A i (fun X _ => unit V A D i X)]
  exact sum_le_sum fun _ _ => once ..

theorem count (c : Closed A) (m : Matches V A B) (d : Marks A D) (s : Active V A B D)
    (h : A ⊆ V.powerset) :
    ∑ X ∈ A, #(D X) ≤ ∑ X ∈ A, #(supply V A D X) := by
  have le := (demand_le c m d s h).trans (sum_le_sum fun _ iv => bound c m d h iv)
  have tally (X) (_ : X ∈ A) : ∑ i ∈ V, unit V A D i X = (#(supply V A D X):ℝ) := by
    have sub : supply V A D X ⊆ V := (filter_subset _ _).trans sdiff_subset
    rw [show (∑ i ∈ V, unit V A D i X) = _ from Classes.count_mem sub 1,mul_one]
  rw [sum_comm (s:=V),sum_congr rfl tally] at le
  exact_mod_cast le

end Frankl.LabelFlow
