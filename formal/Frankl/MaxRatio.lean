module

public import Frankl.FullPrice

/-!
# Propagation of equality at a maximal ratio
-/

@[expose] public section
namespace Frankl.Critical
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {w q : α → ℝ} {r : ℕ} {c : ℝ}

def Connected (V : Finset α) (P : CubeFamily α) :=
  ∀ S ⊆ V, S.Nonempty → (∀ i ∈ S, ∀ X ∈ P, i ∈ X → X ⊆ S) → V ⊆ S

lemma at_edge (f : P ⊆ V.powerset) (u : Uniform P r) (z : 0 < r)
    (g : ∀ j ∈ V, 0 < w j) (b : H ⊆ P) (a : H ⊆ W.powerset)
    (m : ∀ j ∈ W, q j ≤ c*w j) (d : 0 < c)
    (s : neighbours P w i = ((2:ℝ)^r-1)*w i)
    (h : ((2:ℝ)^r-1)*q i ≤ neighbours H q i) (t : q i = c*w i)
    (x : X ∈ P) (ix : i ∈ X) :
    X ∈ H ∧ ∀ j ∈ X, q j = c*w j := by
  let L := P.filter (i ∈ ·)
  let left (Y : Finset α) := if Y ∈ H then ∑ j ∈ Y.erase i, q j else 0
  let right (Y : Finset α) := c*∑ j ∈ Y.erase i, w j
  have pos (Y : Finset α) (y : Y ∈ L) : 0 < right Y := by
    obtain ⟨p,l⟩ := mem_filter.mp y
    refine mul_pos d (sum_pos (fun j hj => g _ (mem_powerset.mp (f p) (mem_of_mem_erase hj)))
      (card_pos.mp ?_))
    rwa [card_erase_of_mem l,u Y p,Nat.add_sub_cancel]
  have local_le (Y : Finset α) (y : Y ∈ H) :
      ∀ j ∈ Y.erase i, q j ≤ c*w j :=
    fun _ hj => m _ (mem_powerset.mp (a y) (mem_of_mem_erase hj))
  have le (Y : Finset α) (y : Y ∈ L) : left Y ≤ right Y := by
    by_cases p : Y ∈ H
    · dsimp [left,right]
      rw [ite_eq_left p,mul_sum]
      exact sum_le_sum (local_le _ p)
    simpa [left,p] using (pos _ y).le
  have e : L.filter (· ∈ H) = H.filter (i ∈ ·) := by
    ext Y
    simp only [L,mem_filter]
    exact ⟨fun l => ⟨l.2,l.1.2⟩,fun l => ⟨⟨b l.1,l.2⟩,l.1⟩⟩
  have r1 : (∑ Y ∈ L, left Y) = neighbours H q i := by
    unfold left
    rw [← sum_filter,e]
    rfl
  have r2 : (∑ Y ∈ L, right Y) = c*neighbours P w i := by
    unfold right
    rw [← mul_sum]
    rfl
  have eq : (∑ Y ∈ L, left Y) = ∑ Y ∈ L, right Y := by
    refine le_antisymm (sum_le_sum le) ?_
    rw [r1,r2,s]
    rw [t] at h
    linarith only [h]
  have y : X ∈ L := mem_filter.mpr ⟨x,ix⟩
  have v := (sum_eq_sum_iff_of_le le).mp eq X y
  have k : X ∈ H := by
    by_contra o
    exact (pos _ y).ne (by simpa [left,o] using v)
  refine ⟨k,fun j hj => ?_⟩
  by_cases p : j = i
  · exact p ▸ t
  dsimp [left,right] at v
  rw [ite_eq_left k,mul_sum] at v
  exact (sum_eq_sum_iff_of_le (local_le X k)).mp v _ (mem_erase.mpr ⟨p,hj⟩)


theorem equality_forces_all (f : P ⊆ V.powerset) (u : Uniform P r) (z : 0 < r)
    (g : ∀ j ∈ V, 0 < w j) (s : Tight V P r w) (o : Connected V P)
    (b : H ⊆ P) (a : H ⊆ W.powerset) (e : W ⊆ V)
    (n : 0 < ∑ j ∈ W, q j) (p : ∀ j ∈ W, 0 ≤ q j) (l : Original W H q) :
    H = P ∧ W = V ∧ ∃ c : ℝ, 0 < c ∧ ∀ j ∈ V, q j = c*w j := by
  have h : ∃ i ∈ W, 0 < q i := by
    by_contra! k
    exact n.not_ge (sum_nonpos k)
  obtain ⟨i,hi,pi⟩ := h
  obtain ⟨j,hj,hc⟩ := exists_max_image W (fun k => q k / w k) ⟨i,hi⟩
  let c := q j / w j
  have d : 0 < c := (div_pos pi (g _ (e hi))).trans_le (hc _ hi)
  have m : ∀ k ∈ W, q k ≤ c*w k :=
    fun k hk => (div_le_iff₀ (g k (e hk))).mp (hc _ hk)
  let S := W.filter fun k => q k = c*w k
  have na : S.Nonempty :=
    ⟨j,mem_filter.mpr ⟨hj,(div_mul_cancel₀ _ (g _ (e hj)).ne').symm⟩⟩
  have step : ∀ i ∈ S, ∀ X ∈ P, i ∈ X → X ∈ H ∧ X ⊆ S := by
    intro k y X x r
    obtain ⟨yk,ek⟩ := mem_filter.mp y
    have t := local_energy a p l yk (fun Y aY => u Y (b aY)) z
    obtain ⟨ah,eq⟩ := at_edge f u z g b a m d (s _ (e yk)) t ek x r
    exact ⟨ah,fun v hv => mem_filter.mpr ⟨mem_powerset.mp (a ah) hv,eq _ hv⟩⟩
  have rev := o S ((filter_subset _ _).trans e) na (fun k y X x r => (step _ y _ x r).2)
  refine ⟨Subset.antisymm b ?_,Subset.antisymm e (rev.trans (filter_subset _ _)),
    c,d,fun k hk => (mem_filter.mp (rev hk)).2⟩
  intro X x
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < #X by rw [u _ x]; omega)
  exact (step _ (rev (mem_powerset.mp (f x) hk)) X x hk).1

end Frankl.Critical
