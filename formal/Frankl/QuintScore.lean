module

public import Frankl.QuintCharge

/-!
# Summing price bounds while keeping a specified column
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {q : α → ℝ} {w : ℕ} {a b : ℝ}

noncomputable def slack (D : CubeFamily α) (q : α → ℝ) (a b : ℝ) (i : α) :=
  (q i - (a+b*mark i D))*mark i D

lemma sum_slack (V : Finset α) (D : CubeFamily α) (q : α → ℝ) (a b : ℝ) :
    ∑ i ∈ V, slack D q a b i =
      score V q D - a*total V D - b*second V D := by
  rw [score,FinerFC.total,second,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold slack;ring

lemma Tariff.gain (t : Tariff V D A w q) (hi : i ∈ V)
    (x : 0 < mark i D → a+b*mark i D ≤ q i) : 0 ≤ slack D q a b i := by
  rcases (t.pos i hi).eq_or_lt with u|u
  · simp [slack,← u]
  exact mul_nonneg (sub_nonneg.mpr (x u)) u.le

lemma Tariff.all (t : Tariff V D A w q)
    (x : ∀ j ∈ V, 0 < mark j D → a+b*mark j D ≤ q j) :
    a*total V D + b*second V D ≤ score V q D := by
  have b := sum_nonneg (s:=V) fun j hj => t.gain hj (x j hj)
  rw [sum_slack] at b
  linarith only [b]

lemma Tariff.spot (t : Tariff V D A w q) (hi : i ∈ V)
    (x : ∀ j ∈ V, i ≠ j → 0 < mark j D → a+b*mark j D ≤ q j) :
    a*total V D + b*second V D + (q i - (a+b*mark i D))*mark i D ≤ score V q D := by
  have z := sum_nonneg (s:=V.erase i) fun j hj => t.gain (mem_of_mem_erase hj)
    (x j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm)
  have c := sum_slack V D q a b
  rw [← add_sum_erase _ _ hi] at c
  unfold slack at z c
  linarith only [z,c]

lemma Tariff.fixed (t : Tariff V D A w q) (hi : i ∈ V)
    (x : ∀ j ∈ V, i ≠ j → 0 < mark j D → a ≤ q j) :
    a*total V D + (q i - a)*mark i D ≤ score V q D := by
  simpa using t.spot (a:=a) (b:=0) hi (by simpa using x)

lemma Tariff.plain (t : Tariff V D A w q) :
    6*total V D ≤ score V q D := by
  have z := t.all (a:=6) (b:=0) (fun j hj _ => by simpa using t.floor j hj)
  simpa using z

lemma Tariff.six (t : Tariff V D A w q) (hi : i ∈ V) :
    6*total V D + (q i - 6)*mark i D ≤ score V q D :=
  t.fixed hi (fun j hj _ _ => t.floor j hj)

lemma Tariff.curve (t : Tariff V D A w q) :
    (8 - (#D:ℝ)/2)*total V D + second V D/2 ≤ score V q D := by
  have u := t.all (a:=8-(#D:ℝ)/2) (b:=1/2)
    (fun j hj _ => by linarith only [t.base j hj])
  linarith only [u]

lemma Tariff.steady (t : Tariff V D A w q) (h : ∀ i ∈ V, #A ≤ credit V A D i) :
    (9 - (#D:ℝ)/2)*total V D + second V D/2 ≤ score V q D := by
  have u := t.all (a:=9-(#D:ℝ)/2) (b:=1/2)
    (fun j hj _ => by linarith only [t.full hj (h j hj)])
  linarith only [u]

lemma Tariff.off (t : Tariff V D A w q) (hi : i ∈ V)
    (h : ∀ j ∈ V, i ≠ j → #A ≤ credit V A D j) :
    (9 - (#D:ℝ)/2)*total V D + second V D/2 - mark i D ≤ score V q D := by
  have u := t.spot (a:=9-(#D:ℝ)/2) (b:=1/2) hi
    (fun j hj e _ => by linarith only [t.full hj (h j hj e)])
  have a := mul_le_mul_of_nonneg_right (t.base i hi) (t.pos i hi)
  linarith only [u,a]

lemma Tariff.two (t : Tariff V D A w q) (hi : i ∈ V) (hj : j ∈ V) (e : i ≠ j) :
    q i * mark i D + q j * mark j D ≤ score V q D := by
  have z : {i,j} ⊆ V := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun k => q k * mark k D) z
    (fun k hk _ => mul_nonneg (le_trans (by norm_num) (t.floor k hk)) (t.pos k hk))
  simpa [score,e] using a

end Frankl.EndpointFC
