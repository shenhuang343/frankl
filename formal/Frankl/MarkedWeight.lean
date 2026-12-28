module

public import Frankl.DirectMatch

/-!
# Selecting coordinates in generator classes

Work on complements of rows. A selected label j at Z stays selected
at every subrow X that still contains j. Restrict the usual class
weight to generators lying below some row where j was selected.
-/
@[expose] public section
noncomputable section
namespace Frankl.LabelFlow
open Finset
open Classes (w Matches Small)

variable {α : Type*} [DecidableEq α] {A : CubeFamily α} {B : α → CubeFamily α}
variable {D : Finset α → Finset α} {X Z y V : Finset α} {i j : α}

def Marks (A : CubeFamily α) (D : Finset α → Finset α) : Prop :=
  (∀ Z ∈ A, D Z ⊆ Z) ∧
  ∀ X ∈ A, ∀ Z ∈ A, X ⊆ Z → X ∩ D Z ⊆ D X

def pay (A : CubeFamily α) (D : Finset α → Finset α) (j : α) (y : Finset α) : ℝ :=
  if ∃ Z ∈ A, y ⊆ Z ∧ j ∈ D Z then w A y else 0

lemma pay_nonneg (A : CubeFamily α) (D : Finset α → Finset α) (j : α) (y : Finset α) :
    0 ≤ pay A D j y := by
  unfold pay
  split <;> [exact Classes.nonneg _ _; exact le_rfl]

lemma pay_le (A : CubeFamily α) (D : Finset α → Finset α) (j : α) (y : Finset α) :
    pay A D j y ≤ w A y := by
  unfold pay
  split <;> [exact le_rfl; exact Classes.nonneg _ _]

lemma dec (c : Closed A) (D : Finset α → Finset α) (j : α) (y : Finset α) (i : α) :
    pay A D j (insert i y) ≤ pay A D j y := by
  by_cases a : ∃ Z ∈ A, insert i y ⊆ Z ∧ j ∈ D Z
  · obtain ⟨Z,z,u,v⟩ := a
    have b : ∃ Z ∈ A, y ⊆ Z ∧ j ∈ D Z := ⟨Z,z,(insert_subset_iff.mp u).2,v⟩
    refine (pay_le ..).trans ?_
    rw [pay,ite_eq_left b]
    exact Classes.decreases c _ _
  rw [pay,ite_eq_right a]
  exact pay_nonneg ..

lemma price (d : Marks A D) (x : X ∈ A) (g : y ∈ gens A X) (t : j ∈ X) :
    pay A D j y = if j ∈ D X then w A y else 0 := by
  obtain ⟨inc,cl⟩ := mem_gens.mp g
  have e : (∃ Z ∈ A, y ⊆ Z ∧ j ∈ D Z) ↔ j ∈ D X := by
    constructor
    · rintro ⟨Z,z,a,b⟩
      exact d.2 _ x _ z (cl Z z a) (mem_inter.mpr ⟨t,b⟩)
    exact fun u => ⟨X,x,inc,u⟩
  simp only [pay,e]

def seen (A : CubeFamily α) (D : Finset α → Finset α) (j : α) (y : Finset α) :=
  if j ∈ y then pay A D j y else 0

def rem (A : CubeFamily α) (D : Finset α → Finset α) (B : α → CubeFamily α)
    (j : α) (y : Finset α) := if y ∈ B j then pay A D j y else 0

def self (A : CubeFamily α) (D : Finset α → Finset α) (B : α → CubeFamily α)
    (j : α) (y : Finset α) :=
  if j ∉ y ∧ y ∉ B j then pay A D j (insert j y) else 0

lemma vanish (u : w A y = 0) (D : Finset α → Finset α) (j : α) : pay A D j y = 0 :=
  le_antisymm ((pay_le ..).trans u.le) (pay_nonneg ..)

lemma self_eq (m : Matches V A B) (hj : j ∈ V) (x : X ∈ A) (g : y ∈ gens A X) :
    self A D B j y = if j ∉ X then pay A D j (insert j y) else 0 := by
  have u : j ∈ y → j ∈ X := fun k => (mem_gens.mp g).1 k
  have e : j ∉ y ∧ y ∉ B j ↔ j ∉ X := by
    simp only [m j hj X x y g,mem_sdiff]
    tauto
  simp only [self,e]

lemma local_split (c : Closed A) (m : Matches V A B) (d : Marks A D)
    (hj : j ∈ V) (y : Finset α) :
    seen A D j (insert j y) = seen A D j y + rem A D B j y + self A D B j y := by
  by_cases u : ∃ X ∈ A, y ∈ gens A X
  · obtain ⟨X,x,g⟩ := u
    rw [self_eq m hj x g]
    by_cases t : j ∈ X
    · have a : pay A D j (insert j y) = pay A D j y := by
        have b := Classes.same g t
        rw [price d x b t,price d x g t,Classes.value x b,Classes.value x g]
      by_cases q : j ∈ y <;> simp [seen,rem,m j hj X x y g,t,q,a]
    have q : j ∉ y := fun v => t ((mem_gens.mp g).1 v)
    simp [seen,rem,m j hj X x y g,t,q]
  have z := Classes.absent u
  have t := le_antisymm ((Classes.decreases c y j).trans z.le) (Classes.nonneg ..)
  simp [seen,rem,self,vanish z,vanish t]

theorem split (c : Closed A) (m : Matches V A B) (d : Marks A D) (hj : j ∈ V) :
    (∑ y ∈ V.powerset, (seen A D j y + rem A D B j y)) =
      (∑ y ∈ V.powerset, self A D B j y) + 2*(∑ y ∈ V.powerset, rem A D B j y) := by
  have eq := Classes.high_face hj (seen A D j)
  have keep (y) : (if j ∈ y then seen A D j y else 0) = seen A D j y := by
    by_cases b : j ∈ y <;> simp [b,seen]
  simp_rw [keep,local_split c m d hj,sum_add_distrib] at eq
  rw [sum_add_distrib]
  linarith

lemma one (m : Matches V A B) (d : Marks A D) (hj : j ∈ V)
    (x : X ∈ A) (g : y ∈ gens A X) :
    seen A D j y + rem A D B j y = if j ∈ D X then w A y else 0 := by
  by_cases u : j ∈ X
  · by_cases b : j ∈ y <;> simp [seen,rem,price d x g u,m j hj X x y g,b,u]
  have n : j ∉ D X := fun a => u (d.1 _ x a)
  have b : j ∉ y := fun a => u ((mem_gens.mp g).1 a)
  simp [seen,rem,m j hj X x y g,b,n,u]

theorem demand (m : Matches V A B) (d : Marks A D) (h : A ⊆ V.powerset) :
    ∑ X ∈ A, (#(D X):ℝ) =
      ∑ j ∈ V, ∑ y ∈ V.powerset, (seen A D j y + rem A D B j y) := by
  rw [sum_comm]
  symm
  refine (Classes.by_class h _ ?_).trans ?_
  · intro y u
    simp [seen,rem,vanish (Classes.absent u)]
  refine sum_congr rfl fun X x => ?_
  have sub := (d.1 _ x).trans (mem_powerset.mp (h x))
  calc
    _ = ∑ y ∈ gens A X, (#(D X):ℝ)*w A y :=
      sum_congr rfl fun y g => (sum_congr rfl fun _ hj => one m d hj x g).trans
        (Classes.count_mem sub _)
    _ = _ := by rw [← mul_sum,Classes.mass x,mul_one]

end Frankl.LabelFlow
