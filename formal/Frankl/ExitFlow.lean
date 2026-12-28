module

public import Frankl.ClassWeights

/-!
# Charging entries while retaining exits

A family of events records the coordinates added in passing from a
generator to its closure. Summing first over each generator class and
then over destinations counts an exit once and pays for all entries.
-/
@[expose] public section
noncomputable section
namespace Frankl.Classes
open Finset

variable {α : Type*} [DecidableEq α] {A : CubeFamily α} {B : α → CubeFamily α}
variable {X Z y V : Finset α} {i : α}

def Matches (V : Finset α) (A : CubeFamily α) (B : α → CubeFamily α) : Prop :=
  ∀ j ∈ V, ∀ X ∈ A, ∀ y ∈ gens A X, y ∈ B j ↔ j ∈ X \ y

def early (V : Finset α) (A : CubeFamily α) (B : α → CubeFamily α)
    (y : Finset α) (i : α) : ℝ :=
  ∑ j ∈ V, (enter (B j) y i:ℝ) * w A (insert i y)

def resid (V : Finset α) (A : CubeFamily α) (B : α → CubeFamily α)
    (y : Finset α) (i : α) : ℝ :=
  w A y - w A (insert i y) - 2*early V A B y i

def loss (A : CubeFamily α) (X : Finset α) (i : α) : ℝ :=
  if ∃ Z ∈ A, insert i X ⊆ Z then 0 else 1

def profit (A : CubeFamily α) (i : α) (X Z : Finset α) : ℝ :=
  if X ∈ arrows A Z i then 1-sizeRatio A Z X-2*#(extra i X Z)*sizeRatio A Z X else 0

theorem mass (x : X ∈ A) : ∑ y ∈ gens A X, w A y = 1 := by
  have vp : (0:ℝ) < #(gens A X) := by exact_mod_cast gen_pos A X
  calc
    _ = ∑ _y ∈ gens A X, 1/(#(gens A X):ℝ) :=
      sum_congr rfl fun _ g => value x g
    _ = _ := by rw [sum_const,nsmul_eq_mul]; field_simp

lemma entering (m : Matches V A B) (h : A ⊆ V.powerset)
    (x : X ∈ A) (g : y ∈ gens A X) (z : Z ∈ A) (u : insert i y ∈ gens A Z) :
    early V A B y i = #(extra i X Z) * w A (insert i y) := by
  have sub : extra i X Z ⊆ V := sdiff_subset.trans (mem_powerset.mp (h z))
  rw [← count_mem sub]
  refine sum_congr rfl fun j hj => ?_
  have gy : j ∈ y → j ∈ X := fun a => (mem_gens.mp g).1 a
  have e : y ∉ B j ∧ insert i y ∈ B j ↔ j ∈ extra i X Z := by
    simp only [m j hj X x y g, m j hj Z z _ u, extra, mem_sdiff, mem_insert]
    tauto
  simp only [enter,e]
  split <;> simp

lemma unsupported (c : Closed A) (u : ¬ ∃ X ∈ A, y ∈ gens A X) :
    resid V A B y i = 0 := by
  have t : ¬ ∃ Z ∈ A, insert i y ∈ gens A Z := by
    rintro ⟨Z,z,g⟩
    exact u (c.gen_exists ⟨Z,z,(insert_subset_iff.mp (mem_gens.mp g).1).2⟩)
  simp [resid,early,absent u,absent t]

lemma stationary (m : Matches V A B) (h : A ⊆ V.powerset)
    (x : X ∈ A) (g : y ∈ gens A X) (hi : i ∈ X) :
    resid V A B y i = 0 := by
  have a := same g hi
  simp [resid,entering m h x g x a,extra,insert_eq_of_mem hi,value x g,value x a]

lemma exterior (x : X ∈ A) (g : y ∈ gens A X) (hi : i ∉ X)
    (out : ¬ ∃ Z ∈ A, insert i X ⊆ Z) :
    resid V A B y i = w A y := by
  have t : ¬ ∃ Z ∈ A, insert i y ∈ gens A Z := by
    rintro ⟨Z,z,a⟩
    have b := (arrow_image_iff z x g hi).mpr a
    exact out ⟨Z,z,(mem_gens.mp (mem_arrows.mp b).2.2).1⟩
  simp [resid,early,absent t]

lemma arrow_sum (m : Matches V A B) (h : A ⊆ V.powerset)
    (z : Z ∈ A) (a : X ∈ arrows A Z i) :
    ∑ y ∈ gens A X, resid V A B y i = ∑ D ∈ A, profit A i X D := by
  obtain ⟨x,hi,t⟩ := mem_arrows.mp a
  have each (y) (g : y ∈ gens A X) :
      resid V A B y i = w A y - (1+2*#(extra i X Z))*(1/(#(gens A Z):ℝ)) := by
    have b := (arrow_image_iff z x g hi).mp a
    rw [resid,entering m h x g z b,value z b]
    ring
  have only (D) (d : D ∈ A) (ne : D ≠ Z) : profit A i X D = 0 :=
    ite_eq_right fun u => ne (gen_unique d z (mem_arrows.mp u).2.2 t)
  rw [sum_eq_single_of_mem Z z only, sum_congr rfl each, sum_sub_distrib,
    mass x,sum_const,nsmul_eq_mul,profit,ite_eq_left a,sizeRatio]
  ring

theorem class_flow (c : Closed A) (m : Matches V A B) (h : A ⊆ V.powerset)
    (x : X ∈ A) (i : α) :
    ∑ y ∈ gens A X, resid V A B y i = loss A X i + ∑ Z ∈ A, profit A i X Z := by
  by_cases hi : i ∈ X
  · have e : ∃ Z ∈ A, insert i X ⊆ Z := ⟨X,x,by rw [insert_eq_of_mem hi]⟩
    have p (Z) (_ : Z ∈ A) : profit A i X Z = 0 :=
      ite_eq_right fun a => (mem_arrows.mp a).2.1 hi
    rw [sum_eq_zero (fun _ g => stationary m h x g hi),loss,ite_eq_left e,sum_eq_zero p,add_zero]
  by_cases out : ∃ Z ∈ A, insert i X ⊆ Z
  · obtain ⟨Z,z,g⟩ := c.gen_exists out
    rw [loss,ite_eq_left out,zero_add]
    exact arrow_sum m h z (mem_arrows.mpr ⟨x,hi,g⟩)
  have p (Z) (z : Z ∈ A) : profit A i X Z = 0 :=
    ite_eq_right fun a => out ⟨Z,z,(mem_gens.mp (mem_arrows.mp a).2.2).1⟩
  rw [loss,ite_eq_right out,sum_eq_zero p,add_zero]
  exact (sum_congr rfl fun _ g => exterior x g hi out).trans (mass x)

theorem destination (c : Closed A) (z : Z ∈ A) (i : α) :
    0 ≤ ∑ X ∈ A, profit A i X Z := by
  by_cases hi : i ∈ Z
  · have p := arrows_pay c z hi 0
    simp only [profit,← sum_filter]
    have sub : arrows A Z i ⊆ A := filter_subset _ _
    rw [filter_mem_eq_inter,inter_eq_right.mpr sub]
    rw [sum_sub_distrib,sub_nonneg]
    simpa [drop,tau] using p
  have zero (X) (_ : X ∈ A) : profit A i X Z = 0 := by
    apply ite_eq_right
    intro a
    exact hi ((insert_subset_iff.mp (mem_gens.mp (mem_arrows.mp a).2.2).1).1)
  exact le_of_eq (sum_eq_zero zero).symm

theorem direction (c : Closed A) (m : Matches V A B) (h : A ⊆ V.powerset) (i : α) :
    ∑ X ∈ A, loss A X i ≤ ∑ y ∈ V.powerset, resid V A B y i := by
  rw [by_class h _ fun _ u => unsupported c u]
  rw [sum_congr (rfl : A = A) (fun _ x => class_flow c m h x i)]
  rw [sum_add_distrib,le_add_iff_nonneg_right,sum_comm]
  exact sum_nonneg fun _ z => destination c z i

end Frankl.Classes
