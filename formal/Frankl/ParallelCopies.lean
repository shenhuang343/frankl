module

public import Frankl.ShortRotations

/-!
# Synchronous tests for bounded numbers of components
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι : Type*} {I : Finset ι} {v : ι → Finset α} {b : ι → CubeFamily α}
  {n m k : ℕ}

def Power (I : Finset ι) (v : ι → Finset α) (b : ι → CubeFamily α) (m k : ℕ) :=
  ∃ (t : ι → Fin k → CubeFamily α) (s : Fin k → ℕ) (a : ℕ),
    (∀ i ∈ I, ListOn (v i) (b i) (t i)) ∧
    (∀ i ∈ I, #(b i) = a) ∧ (∀ i ∈ I, ∀ w, #(t i w) = s w) ∧
    ∀ i ∈ I, ∀ j ∈ v i, (a:ℝ)^(m-1)*max 0 (mark j (b i)) +
      (∑ w, (s w:ℝ)^(m-1)*mark j (t i w)) < 0

lemma zero_cover (I : Finset ι) (v : ι → Finset α) (b : ι → CubeFamily α) (k : ℕ) :
    Cover I v b 0 k := by
  intro S _ h
  simp only [card_eq_zero.mp h,biUnion_empty]
  exact ⟨Fin 0,inferInstance,_,_,by simp,empty_subset _,unit_list _,by simp [Wins]⟩

lemma scale_term {x y : ℝ} {a : ℕ} (e : x*(a:ℝ)=↑(a^m)*y)
    (u : 0 < a) (p : 0 < m) : x = (a:ℝ)^(m-1)*y := by
  apply mul_right_cancel₀ (show (a:ℝ) ≠ 0 by positivity)
  rw [e,mul_right_comm,← pow_succ,Nat.sub_add_cancel p,Nat.cast_pow]

theorem Power.apply (t : Power I v b m k) (d : (I : Set ι).PairwiseDisjoint v) :
    Cover I v b m k := by
  by_cases u : m = 0
  · subst m
    exact zero_cover I v b k
  have h : 0 < m := Nat.pos_of_ne_zero u
  intro S o e
  obtain ⟨t,s,a,p,q,z,r⟩ := t
  have p' : ∀ i ∈ S, ListOn (v i) (b i) (t i) := fun i hi => p i (o hi)
  obtain ⟨B,R,g⟩ := product_lists (fun _ hi _ hj => d (o hi) (o hj)) p'
  have a0 : #B = a^m := by
    rw [g.size,← e]
    exact (prod_congr rfl (fun i l => q i (o l))).trans (prod_const _)
  have s0 (w) : #(R w) = (s w)^m := by
    rw [g.sizes,← e]
    exact (prod_congr rfl (fun i l => z i (o l) w)).trans (prod_const _)
  refine ⟨Fin k,inferInstance,B,R,by simp,?_,g.listed,?_⟩
  · intro X x
    obtain ⟨i,c,l⟩ := mem_biUnion.mp x
    exact g.includes i c l
  intro j hj
  obtain ⟨i,y,f⟩ := mem_biUnion.mp hj
  have j0 := p' i y
  have a1 := g.baseMark i y j f
  rw [a0,q i (o y)] at a1
  have t1 : 0 < a := by rw [← q i (o y)];exact card_pos.mpr ⟨_,j0.empty⟩
  have s1 (w) : mark j (R w) = (s w:ℝ)^(m-1)*mark j (t i w) := by
    have s2 := g.testMark w i y j f
    rw [s0,z i (o y)] at s2
    exact scale_term s2 (by rw [← z i (o y)];exact j0.positive w) h
  rw [scale_term a1 t1 h]
  simp only [s1]
  have b0 : 0 ≤ (a:ℝ)^(m-1) := by positivity
  have w := r i (o y) j f
  exact ⟨by linarith only [w,mul_nonneg b0 (le_max_left 0 (mark j (b i)))],
    by linarith only [w,mul_le_mul_of_nonneg_left (le_max_right 0 (mark j (b i))) b0]⟩

end Frankl.RepeatedBlocks
