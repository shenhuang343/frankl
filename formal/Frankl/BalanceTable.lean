module

public import Frankl.TemplateBudget

/-!
# Converting a table of local sizes and balances into tests
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι : Type*} {I : Finset ι} {v : ι → Finset α} {b : ι → CubeFamily α}
  {n m k l r : ℕ}

structure Table (n l : ℕ) where
  a : ℕ
  base : Fin l → ℤ
  size : Fin n → ℕ
  row : Fin n → Fin l → ℤ
  den : ℕ

variable {A' : Table n l} {c u : Fin n → ℕ}

structure Matches (I : Finset ι) (v : ι → Finset α) (b : ι → CubeFamily α)
    (A' : Table n l) (t : ι → Fin n → CubeFamily α) : Prop where
  fits : ∀ i ∈ I, ListOn (v i) (b i) (t i)
  ground : ∀ i ∈ I, #(v i) = l
  base : ∀ i ∈ I, #(b i) = A'.a
  tests : ∀ i ∈ I, ∀ w, #(t i w) = A'.size w
  col : ∀ i ∈ I, ∀ j ∈ v i, ∃ z : Fin l,
    mark j (b i) = A'.base z ∧ ∀ w, mark j (t i w) = A'.row w z

noncomputable def slotEquiv (h : ∑ j, c j = m) : Fin m ≃ (Σ j, Fin (c j)) :=
  Fintype.equivOfCardEq (show Fintype.card (Fin m) =
    Fintype.card (Σ j, Fin (c j)) by simp [Fintype.card_sigma,h])

noncomputable def slot (h : ∑ j, c j = m) (i : Fin m) := (slotEquiv h i).1

lemma slot_sum (h : ∑ j, c j = m) (f : Fin n → ℝ) :
    ∑ i, f (slot h i) = ∑ j, (c j:ℝ)*f j := by
  unfold slot
  generalize slotEquiv h = e
  rw [Equiv.sum_comp e (fun x => f x.1),Fintype.sum_sigma]
  simp

lemma slot_prod (h : ∑ j, c j = m) (f : Fin n → ℕ) :
    ∏ i, f (slot h i) = ∏ j, (f j)^(c j) := by
  unfold slot
  generalize slotEquiv h = e
  rw [Equiv.prod_comp e (fun x => f x.1),Fintype.prod_sigma]
  simp

def Table.mass (A : Table n l) (c : Fin n → ℕ) := ∏ i, A.size i ^ c i

def Table.total (A : Table n l) (c : Fin n → ℕ) (j : Fin l) : ℤ :=
  ∑ i, (c i:ℤ) * (A.den / A.size i : ℕ) * A.row i j

def Table.synchronous (A : Table n l) (c : Fin n → ℕ) (m : ℕ) (j : Fin l) : ℤ :=
  (A.a:ℤ)^(m-1)*max 0 (A.base j) +
  ∑ i, (c i:ℤ)*(A.size i:ℤ)^(m-1)*A.row i j

variable {t : ι → Fin n → CubeFamily α}

lemma Matches.charge (p : Matches I v b A' t)
    (z : ∀ i, (A'.den / A'.size i)*A'.size i = A'.den)
    {j : α} {i : ι} (hi : i ∈ I) {w : Fin l} (x : ∀ k, mark j (t i k) = A'.row k w)
    (h : ∑ j, c j = m) :
    (A'.den:ℝ) * (∑ q, relative j (t i (slot h q))) = A'.total c w := by
  rw [slot_sum h (fun k => relative j (t i k)),mul_sum,Table.total,Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  have y : 0 < (A'.size k:ℝ) := by rw [← p.tests i hi];exact_mod_cast (p.fits i hi).positive k
  have e : (↑(A'.den / A'.size k):ℝ)*A'.size k = A'.den := by exact_mod_cast z k
  rw [relative,p.tests i hi,x]
  simp only [Int.cast_mul,Int.cast_natCast]
  rw [← e]
  field_simp


lemma Matches.power (p : Matches I v b A' t)
    (h : ∀ j, A'.synchronous c m j < 0) :
    Power I v b m (∑ i, c i) := by
  let f := slot (show ∑ i, c i = ∑ i, c i from rfl)
  refine ⟨fun i => (t i) ∘ f,A'.size ∘ f,A'.a,
    fun i hi => (p.fits i hi).reindex f,p.base,fun i hi u => p.tests i hi (f u),?_⟩
  intro i hi j hj
  obtain ⟨z,g,x⟩ := p.col i hi j hj
  have r := h z
  have r0 : (↑(A'.synchronous c m z):ℝ) < 0 := by exact_mod_cast r
  simp only [Function.comp_apply,g,x]
  rw [slot_sum rfl (fun u => (A'.size u:ℝ)^(m-1)*(A'.row u z:ℝ))]
  simp only [Table.synchronous,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_max,Int.cast_zero,Int.cast_sum,mul_assoc] at r0
  exact r0

lemma Matches.rotation (p : Matches I v b A' t)
    (d : 0 < A'.den) (z : ∀ i, (A'.den / A'.size i)*A'.size i = A'.den)
    (h : ∑ j, c j = m) (r : A'.den*A'.a^m ≤ A'.mass c)
    (l : ∀ j, A'.total c j ≤ -1) : Rotation I v b m := by
  refine ⟨fun i => (t i) ∘ slot h,A'.size ∘ slot h,A'.a,A'.den,
    fun i hi => (p.fits i hi).reindex _,p.base,fun i hi u => p.tests i hi (slot h u),d,?_,?_⟩
  · simpa only [Function.comp_apply,slot_prod h] using
      r.trans_eq (slot_prod h A'.size).symm
  intro i hi j hj
  obtain ⟨w,_,y⟩ := p.col i hi j hj
  simp only [Function.comp_apply]
  rw [show (A'.den:ℝ) * (∑ q, relative j (t i (slot h q))) = A'.total c w from p.charge z hi y h]
  exact_mod_cast l w


lemma Matches.pair (p : Matches I v b A' t)
    (d : 0 < A'.den) (z : ∀ i, (A'.den / A'.size i)*A'.size i = A'.den)
    (h : ∑ j, c j = m) (k : ∑ j, u j = m)
    (l : ∀ j, (A'.mass c:ℤ)*A'.total c j + (A'.mass u:ℤ)*A'.total u j ≤
      -(A'.den:ℤ)*(A'.a:ℤ)^m) : Pair I v b m := by
  refine ⟨fun i => (t i) ∘ slot h,fun i => (t i) ∘ slot k,A'.size ∘ slot h,A'.size ∘ slot k,A'.a,
    fun i hi => (p.fits i hi).reindex _,fun i hi => (p.fits i hi).reindex _,p.base,
    fun i hi u => p.tests i hi (slot h u),fun i hi w => p.tests i hi (slot k w),?_⟩
  intro i hi j hj
  obtain ⟨w,_,y⟩ := p.col i hi j hj
  have f : (A'.mass c:ℝ)*A'.total c w + (A'.mass u:ℝ)*A'.total u w ≤
      -(A'.den:ℝ)*(A'.a:ℝ)^m := by exact_mod_cast l w
  rw [← p.charge z hi y h,← p.charge z hi y k] at f
  simp only [Function.comp_apply]
  rw [slot_prod h A'.size,slot_prod k A'.size]
  apply le_of_mul_le_mul_left _ (show 0 < (A'.den:ℝ) by exact_mod_cast d)
  unfold Table.mass at f
  linarith only [f]

end Frankl.RepeatedBlocks
