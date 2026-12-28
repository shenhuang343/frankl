module

public import Frankl.CutWeights

/-!
# Arbitrary truncation in the generator transfer for one direction
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

noncomputable section

variable {E : α → CubeFamily α} {t : ℝ}

def receipt (V : Finset α) (A : CubeFamily α) (E : α → CubeFamily α)
    (t : ℝ) (y : Finset α) (i : α) : ℝ :=
  ∑ j ∈ V, (enter (E j) y i:ℝ) * paid A t (insert i y)

def net (V : Finset α) (A : CubeFamily α) (E : α → CubeFamily α)
    (t : ℝ) (y : Finset α) (i : α) : ℝ :=
  cut A t y - cut A t (insert i y) - 2*receipt V A E t y i

def credit (A : CubeFamily α) (t : ℝ) (i : α) (X Z : Finset α) : ℝ :=
  if X ∈ arrows A Z i then
    drop (sizeRatio A Z X) (t*#(gens A Z)) -
      2*(#(extra i X Z):ℝ)*sizeRatio A Z X*tau (t*#(gens A Z))
  else 0

lemma incoming (m : Matches V A E) (h : A ⊆ V.powerset)
    (x : X ∈ A) (g : Y ∈ gens A X) (z : Z ∈ A) (u : insert i Y ∈ gens A Z) (t : ℝ) :
    receipt V A E t Y i = #(extra i X Z) * paid A t (insert i Y) := by
  have sub : extra i X Z ⊆ V := sdiff_subset.trans (mem_powerset.mp (h z))
  rw [← count_mem sub]
  refine sum_congr rfl fun j hj => ?_
  have gy : j ∈ Y → j ∈ X := fun a => (mem_gens.mp g).1 a
  have e : Y ∉ E j ∧ insert i Y ∈ E j ↔ j ∈ extra i X Z := by
    simp only [m j hj X x Y g,m j hj Z z _ u,extra,mem_sdiff,mem_insert]
    tauto
  simp only [enter,e]
  split <;> simp

lemma off_support (c : Closed A) (ht : 0 ≤ t) (u : ¬ ∃ X ∈ A, Y ∈ gens A X) :
    net V A E t Y i = 0 := by
  have v : ¬ ∃ Z ∈ A, insert i Y ∈ gens A Z := by
    rintro ⟨Z,z,g⟩
    exact u (c.gen_exists ⟨Z,z,(insert_subset_iff.mp (mem_gens.mp g).1).2⟩)
  simp [net,receipt,cut_zero ht (absent u),cut_zero ht (absent v),paid_zero t (absent v)]

lemma staying (m : Matches V A E) (h : A ⊆ V.powerset)
    (x : X ∈ A) (g : Y ∈ gens A X) (hi : i ∈ X) (t : ℝ) :
    net V A E t Y i = 0 := by
  have a := same g hi
  rw [net,incoming m h x g x a,cut,cut,value x g,value x a]
  simp [extra,insert_eq_of_mem hi]

lemma leaving (ht : 0 ≤ t) (x : X ∈ A) (g : Y ∈ gens A X) (hi : i ∉ X)
    (out : ¬ ∃ Z ∈ A, insert i X ⊆ Z) :
    0 ≤ net V A E t Y i := by
  have v : ¬ ∃ Z ∈ A, insert i Y ∈ gens A Z := by
    rintro ⟨Z,z,a⟩
    have b := (arrow_image_iff z x g hi).mpr a
    exact out ⟨Z,z,(mem_gens.mp (mem_arrows.mp b).2.2).1⟩
  simp only [net,receipt,cut_zero ht (absent v),paid_zero t (absent v),mul_zero,
    sum_const_zero,sub_zero]
  exact le_max_right ..

lemma group_value (m : Matches V A E) (h : A ⊆ V.powerset) (t : ℝ)
    (z : Z ∈ A) (a : X ∈ arrows A Z i) :
    ∑ Y ∈ gens A X, net V A E t Y i = ∑ D ∈ A, credit A t i X D := by
  obtain ⟨x,hi,r⟩ := mem_arrows.mp a
  have each (Y) (g : Y ∈ gens A X) :
      net V A E t Y i = max (1-t*#(gens A X)) 0 / #(gens A X) -
        max (1-t*#(gens A Z)) 0 / #(gens A Z) -
        2*(#(extra i X Z)*(tau (t*#(gens A Z)) / #(gens A Z))) := by
    have b := (arrow_image_iff z x g hi).mp a
    rw [net,incoming m h x g z b,cut_value x g,cut_value z b,paid_value z b]
  have only (D) (d : D ∈ A) (ne : D ≠ Z) : credit A t i X D = 0 :=
    ite_eq_right fun u => ne (gen_unique d z (mem_arrows.mp u).2.2 r)
  have p : 0 < (#(gens A X):ℝ) := by exact_mod_cast gen_pos A X
  have q : 0 < (#(gens A Z):ℝ) := by exact_mod_cast gen_pos A Z
  rw [sum_eq_single_of_mem Z z only,sum_congr rfl each,sum_const,nsmul_eq_mul,credit,
    ite_eq_left a,drop,sizeRatio,
    show t*(#(gens A Z):ℝ)*(#(gens A X)/#(gens A Z)) = t*#(gens A X) by field_simp]
  field_simp

lemma outgoing (c : Closed A) (m : Matches V A E) (h : A ⊆ V.powerset) (ht : 0 ≤ t)
    (x : X ∈ A) (i : α) :
    ∑ Z ∈ A, credit A t i X Z ≤ ∑ Y ∈ gens A X, net V A E t Y i := by
  by_cases hi : i ∈ X
  · have p (Z) (_ : Z ∈ A) : credit A t i X Z = 0 :=
      ite_eq_right fun a => (mem_arrows.mp a).2.1 hi
    rw [sum_eq_zero (fun _ g => staying m h x g hi t),sum_eq_zero p]
  by_cases out : ∃ Z ∈ A, insert i X ⊆ Z
  · obtain ⟨Z,z,g⟩ := c.gen_exists out
    exact (group_value m h t z (mem_arrows.mpr ⟨x,hi,g⟩)).ge
  have p (Z) (z : Z ∈ A) : credit A t i X Z = 0 :=
    ite_eq_right fun a => out ⟨Z,z,(mem_gens.mp (mem_arrows.mp a).2.2).1⟩
  rw [sum_eq_zero p]
  exact sum_nonneg fun _ g => leaving ht x g hi out

lemma at_target (c : Closed A) (t : ℝ) (z : Z ∈ A) (i : α) :
    0 ≤ ∑ X ∈ A, credit A t i X Z := by
  by_cases hi : i ∈ Z
  · have p := arrows_pay c z hi (t*#(gens A Z))
    simp only [credit,← sum_filter]
    have sub : arrows A Z i ⊆ A := filter_subset _ _
    rw [filter_mem_eq_inter,inter_eq_right.mpr sub,sum_sub_distrib,sub_nonneg]
    exact p
  have zero (X) (_ : X ∈ A) : credit A t i X Z = 0 := by
    apply ite_eq_right
    intro a
    exact hi ((insert_subset_iff.mp (mem_gens.mp (mem_arrows.mp a).2.2).1).1)
  exact le_of_eq (sum_eq_zero zero).symm

theorem cut_direction (c : Closed A) (m : Matches V A E) (h : A ⊆ V.powerset)
    (ht : 0 ≤ t) (i : α) : 0 ≤ ∑ Y ∈ V.powerset, net V A E t Y i := by
  rw [by_class h _ fun _ u => off_support c ht u]
  refine le_trans ?_ (sum_le_sum fun _ x => outgoing c m h ht x i)
  rw [sum_comm]
  exact sum_nonneg fun _ z => at_target c t z i

end

end Frankl.Truncation
