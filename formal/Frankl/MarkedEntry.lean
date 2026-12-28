module

public import Frankl.MarkedWeight

/-!
# Bounding selected demand by directed entries

Within each class the generators already containing a label are
accounted for by a direct transition or by a second copy of an omission.
-/
@[expose] public section
noncomputable section
namespace Frankl.LabelFlow
open Finset
open Classes (w Matches Small)
variable {α : Type*} [DecidableEq α] {A : CubeFamily α} {B : α → CubeFamily α}
variable {D : Finset α → Finset α} {X Z y V : Finset α} {i j : α}

def cost (V : Finset α) (A : CubeFamily α) (B : α → CubeFamily α)
    (D : Finset α → Finset α) (i : α) (y : Finset α) :=
  self A D B i y + 2 * ∑ j ∈ V, (enter (B j) y i:ℝ) * pay A D j (insert i y)

def Active (V : Finset α) (A : CubeFamily α) (B : α → CubeFamily α)
    (D : Finset α → Finset α) : Prop :=
  ∀ j ∈ V, (∃ Z ∈ A, j ∈ D Z) →
    ∃ R ⊆ V, Rising R (B j ∩ R.powerset) ∧ 3*#(B j ∩ R.powerset) ≤ 2*2^#R ∧
      ∀ y ∈ B j, ∀ Z ∈ A, y ⊆ Z → j ∈ D Z → y ⊆ R

lemma active_of_small (s : Small V B) (A : CubeFamily α) (D : Finset α → Finset α) :
    Active V A B D := by
  intro j hj _
  obtain ⟨sub,rise,sz⟩ := s j hj
  refine ⟨V.erase j,erase_subset ..,?_,?_,fun _ y _ _ _ _ => mem_powerset.mp (sub y)⟩
  · rwa [inter_eq_left.mpr sub]
  rwa [inter_eq_left.mpr sub]

theorem per_label (c : Closed A) (s : Active V A B D) (hj : j ∈ V) :
    (∑ y ∈ V.powerset, rem A D B j y) ≤
      ∑ i ∈ V, ∑ y ∈ V.powerset, (enter (B j) y i:ℝ) * pay A D j (insert i y) := by
  by_cases act : ∃ Z ∈ A, j ∈ D Z
  case neg =>
    have z (y) : pay A D j y = 0 :=
      ite_eq_right fun ⟨Z,x,_,a⟩ => act ⟨Z,x,a⟩
    simp [rem,z]
  obtain ⟨R,rv,rise,size,inside⟩ := s j hj act
  have h : R.powerset ⊆ V.powerset :=
    fun _ hy => mem_powerset.mpr ((mem_powerset.mp hy).trans rv)
  have a := StopProfile.entry inter_subset_right rise size (pay A D j)
    (fun y _ => pay_nonneg A D j y) (fun y _ i _ => dec c D j y i)
  have off (y) (_ : y ∈ V.powerset) (t : y ∉ R.powerset) : rem A D B j y = 0 := by
    unfold rem
    split
    · rename_i b
      exact ite_eq_right fun ⟨Z,z,u,v⟩ => t (mem_powerset.mpr (inside _ b _ z u v))
    rfl
  have same (y) (t : y ∈ R.powerset) :
      (if y ∈ B j ∩ R.powerset then pay A D j y else 0) = rem A D B j y := by
    simp [rem,t]
  rw [sum_congr (rfl : R.powerset = R.powerset) same,sum_subset h off,
    sum_comm (s:=R.powerset)] at a
  have p (i : α) (y : Finset α) : 0 ≤ (enter (B j) y i:ℝ) * pay A D j (insert i y) :=
    mul_nonneg (Nat.cast_nonneg _) (pay_nonneg ..)
  refine a.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg rv
    fun i _ _ => sum_nonneg fun y _ => p i y))
  refine sum_le_sum fun i hi => le_trans ?_
    (sum_le_sum_of_subset_of_nonneg h fun y _ _ => p i y)
  apply le_of_eq
  refine sum_congr rfl fun y hy => ?_
  have t := mem_powerset.mpr (insert_subset_iff.mpr ⟨hi,mem_powerset.mp hy⟩)
  simp [enter,hy,t]

theorem demand_le (c : Closed A) (m : Matches V A B) (d : Marks A D) (s : Active V A B D)
    (h : A ⊆ V.powerset) :
    ∑ X ∈ A, (#(D X):ℝ) ≤ ∑ i ∈ V, ∑ y ∈ V.powerset, cost V A B D i y := by
  rw [demand m d h, sum_congr (rfl : V = V) (fun _ hj => split c m d hj)]
  simp only [cost,sum_add_distrib,← mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sum_le_sum fun _ hj => per_label c s hj).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def extras (D : Finset α → Finset α) (i : α) (X Z : Finset α) :=
  D Z ∩ extra i X Z

def payment (A : CubeFamily α) (D : Finset α → Finset α) (i : α) (X Z : Finset α) : ℝ :=
  ((if i ∈ D Z then 1 else 0) + 2 * #(extras D i X Z)) * sizeRatio A Z X

lemma marked_entry (m : Matches V A B) (d : Marks A D) (h : A ⊆ V.powerset)
    (x : X ∈ A) (g : y ∈ gens A X) (z : Z ∈ A) (u : insert i y ∈ gens A Z) :
    (∑ j ∈ V, (enter (B j) y i:ℝ) * pay A D j (insert i y)) =
      #(extras D i X Z) * w A (insert i y) := by
  have sub : extras D i X Z ⊆ V := inter_subset_left.trans ((d.1 _ z).trans (mem_powerset.mp (h z)))
  rw [← Classes.count_mem sub]
  refine sum_congr rfl fun j hj => ?_
  have gy : j ∈ y → j ∈ X := fun a => (mem_gens.mp g).1 a
  have e : y ∉ B j ∧ insert i y ∈ B j ↔ j ∈ extra i X Z := by
    simp only [m j hj X x y g, m j hj Z z _ u, extra, mem_sdiff, mem_insert]
    tauto
  by_cases b : j ∈ extra i X Z
  · simp [enter,e,b,extras,price d z u (mem_sdiff.mp b).1]
  simp [enter,e,b,extras]

lemma outside (n : w A (insert i y) = 0) : cost V A B D i y = 0 := by
  simp [cost,self,vanish n]

lemma stays (m : Matches V A B) (d : Marks A D) (h : A ⊆ V.powerset)
    (x : X ∈ A) (g : y ∈ gens A X) (hi : i ∈ X) : cost V A B D i y = 0 := by
  have iv := mem_powerset.mp (h x) hi
  simp [cost,self_eq m iv x g,hi,marked_entry m d h x g x (Classes.same g hi),extras,extra]

lemma amount (m : Matches V A B) (d : Marks A D) (h : A ⊆ V.powerset)
    (z : Z ∈ A) (a : X ∈ arrows A Z i) :
    ∑ y ∈ gens A X, cost V A B D i y = payment A D i X Z := by
  obtain ⟨x,hi,t⟩ := mem_arrows.mp a
  have iz := (insert_subset_iff.mp (mem_gens.mp t).1).1
  have iv := mem_powerset.mp (h z) iz
  have local_cost (y) (g : y ∈ gens A X) : cost V A B D i y =
      ((if i ∈ D Z then 1 else 0) + 2 * #(extras D i X Z)) * (1/(#(gens A Z):ℝ)) := by
    have u := (arrow_image_iff z x g hi).mp a
    rw [cost,self_eq m iv x g,ite_eq_left hi,marked_entry m d h x g z u,
      price d z u iz,Classes.value z u]
    split <;> ring
  rw [sum_congr rfl local_cost,sum_const,nsmul_eq_mul,payment,sizeRatio]
  ring

end Frankl.LabelFlow
