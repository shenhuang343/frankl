module

public import Frankl.RotationCounts

/-!
# Using one rotation simultaneously on any number of equal groups
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β γ : Type} [Fintype β] [Fintype γ] [AddGroup β]
  {ι : Type*} {I S' : Finset ι} {v : ι → Finset α} {b : ι → CubeFamily α}
  {t : ι → β → CubeFamily α} {s : β → ℕ} {a D h m k : ℕ}

lemma grid (e : #I = Fintype.card γ * Fintype.card β) (s : β → ℕ) :
    ∃ f : ι → β, ∀ w, (∏ i ∈ I, s (f i + w)) = (∏ j, s j)^Fintype.card γ := by
  classical
  let u := Fintype.equivOfCardEq (show Fintype.card ↥I = Fintype.card (γ × β) by
    rw [Fintype.card_coe,Fintype.card_prod,e])
  let f (i : ι) := if z : i ∈ I then (u ⟨i,z⟩).2 else 0
  refine ⟨f,fun w => ?_⟩
  rw [← prod_attach I (fun i => s (f i+w))]
  have y := Fintype.prod_equiv u (fun i => s (f i.val+w)) (fun x => s (x.2+w))
    (by intro i;simp [f])
  change (∏ i : ↥I, s (f i.val+w)) = _
  rw [y,Fintype.prod_prod_type]
  have r : (∏ j, s (j+w)) = ∏ j, s j := Equiv.prod_comp (Equiv.addRight w) s
  simp only [r,prod_const,card_univ]

lemma multiply_bound (d : D*a^k ≤ h) (m : ℕ) (p : 0 < m) :
    D*a^(m*k) ≤ h^m := by
  rw [mul_comm m,pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left d m)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow p.ne' D)

lemma relative_bound {x : ℝ} (p : 0 < D) (d : D*a ≤ h)
    (x0 : (D:ℝ)*x ≤ -1) : (h:ℝ)*x ≤ -(a:ℝ) := by
  have r : (D:ℝ)*a ≤ h := by exact_mod_cast d
  have u : 0 < (D:ℝ) := by exact_mod_cast p
  apply le_of_mul_le_mul_left _ u
  linarith only [r,mul_le_mul_of_nonneg_left x0 (Nat.cast_nonneg h)]


theorem use_grid (e : #I = Fintype.card γ * Fintype.card β)
    (d : (I : Set ι).PairwiseDisjoint v)
    (p : ∀ i ∈ I, ListOn (v i) (b i) (t i))
    (z : ∀ i ∈ I, #(b i) = a) (y : ∀ i ∈ I, ∀ u, #(t i u) = s u)
    (u : 0 < D) (l : D*a^Fintype.card β ≤ ∏ j, s j)
    (r : ∀ i ∈ I, ∀ j ∈ v i, (D:ℝ)*(∑ w, relative j (t i w)) ≤ -1) :
    Fits (I.biUnion v) (I.biUnion b) (Fintype.card β) := by
  obtain ⟨f,x⟩ := grid e s
  let h (i : ι) := t i ∘ (fun w => f i + w)
  have k : ∀ i ∈ I, ListOn (v i) (b i) (h i) := fun i o => (p i o).reindex _
  obtain ⟨B,R,g⟩ := product_lists d k
  have h0 (w : β) : (∏ i ∈ I, #(h i w)) = (∏ j, s j)^Fintype.card γ := by
    rw [← x w]
    exact prod_congr rfl fun i l => y i l _
  refine ⟨β,inferInstance,B,R,le_rfl,?_,g.listed,equal_size g k h0 fun i o j w => ?_⟩
  · intro X a
    obtain ⟨i,c,v⟩ := mem_biUnion.mp a
    exact g.includes i c v
  have h1 : #B = a^(Fintype.card γ*Fintype.card β) := by
    rw [g.size,← e]
    exact (prod_congr rfl (fun i l => z i l)).trans (prod_const _)
  have h2 : 0 < Fintype.card γ := by
    have q := card_pos.mpr (show I.Nonempty from ⟨i,o⟩)
    rw [e] at q
    exact Nat.pos_of_mul_pos_right q
  have h3 : (∑ w, relative j (h i w)) = ∑ w, relative j (t i w) :=
    Equiv.sum_comp (Equiv.addLeft (f i)) (fun w => relative j (t i w))
  rw [h1,h3]
  exact relative_bound u (multiply_bound l _ h2) (r i o j w)

end Frankl.RepeatedBlocks
