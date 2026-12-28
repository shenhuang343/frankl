module

public import Frankl.CubeBoundary

/-!
# Origin-containing subcubes for downsets
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights AverageGap UnionImage

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma ideal_overlap (a : IsIdeal V H) (S W : Finset α) :
    #(H ∩ tile V S W) ≤ #(H ∩ S.powerset) := by
  apply card_le_card_of_injOn (fun X => X ∩ S)
  · intro X x
    exact mem_inter.mpr ⟨(a X (mem_inter.mp x).1).2 _ inter_subset_left,
      mem_powerset.mpr inter_subset_right⟩
  intro X x Y y e
  have p := tile_mem.mp (mem_inter.mp x).2
  have q := tile_mem.mp (mem_inter.mp y).2
  change X ∩ S = Y ∩ S at e
  ext i
  by_cases b : i ∈ S
  · simpa [b] using (show i ∈ X ∩ S ↔ i ∈ Y ∩ S by rw [e])
  by_cases u : i ∈ V
  · exact (p.2 i u b).trans (q.2 i u b).symm
  exact iff_of_false (fun k => u (p.1 k)) (fun k => u (q.1 k))

lemma straighten (a : IsIdeal V H) (s : S ⊆ V) (W : Finset α) :
    dist H S.powerset ≤ dist H (tile V S W) := by
  have x := dist_balance H S.powerset
  have y := dist_balance H (tile V S W)
  rw [card_powerset] at x
  rw [tile_size s W] at y
  have := ideal_overlap a S W
  omega

lemma ideal_arcs (h : IsIdeal V H) : arcs H = 2 * (∑ X ∈ H, #X) := by
  induction V using Finset.induction_on generalizing H with
  | empty =>
    have s : H ⊆ (∅:Finset α).powerset := fun _ x => mem_powerset.mpr (h _ x).1
    rcases tiny s with rfl|rfl <;> simp [arcs_zero,arcs_one]
  | @insert i V hi ih =>
    have p : face₀ V H ⊆ V.powerset := filter_subset ..
    have q : face₁ i V H ⊆ V.powerset := filter_subset ..
    have sub : H ⊆ (insert i V).powerset := fun _ x => mem_powerset.mpr (h _ x).1
    have e : ∑ X ∈ face₁ i V H, #(insert i X) =
        (∑ X ∈ face₁ i V H, #X)+#(face₁ i V H) := by
      calc
        _ = ∑ X ∈ face₁ i V H, (#X+1) :=
          sum_congr rfl fun _ u => card_insert_of_notMem (off hi q u)
        _ = _ := by simp [sum_add_distrib]
    conv_lhs => rw [split hi sub,stack_arcs hi p q,ih h.low,ih h.high,inter_eq_right.mpr h.nested]
    rw [h.sum_split hi card,e]
    omega

theorem ideal_excess (h : IsIdeal V H) : excess H = defect H := by
  unfold excess defect mass
  rw [ideal_arcs h]
  push_cast
  rfl

lemma ideal_level {d : ℕ} (a : IsIdeal V H) (m : #H = 2^d) (e : 2*excess H < #H) :
    ∃ S ⊆ V, #S = d ∧ 3*dist H S.powerset < 2*#H := by
  have h : H ⊆ V.powerset := fun _ x => mem_powerset.mpr (a _ x).1
  have k : 2*arcs H+#H > 2*(d*#H) := by
    rw [power_excess m] at e
    exact_mod_cast (show 2*(arcs H:ℝ)+#H > 2*(↑d*(#H:ℝ)) by linarith)
  obtain ⟨_,⟨S,s,W,rfl⟩,w,c⟩ := same_dimension h m k
  rw [tile_size s W,m] at w
  have g := straighten a s W
  have z := (which_power (r:=#S) (d:=d) (by omega) (by omega))
  have q := (which_power (r:=d) (d:=#S) (by omega) (by omega))
  exact ⟨S,s,by omega,by omega⟩


theorem cover_cost {d : ℕ} (a : IsIdeal V H) (m : #H = 2^d) (e : 2*excess H < #H) :
    ∃ S ⊆ V, #S = d ∧ 2*(#(S.powerset \ H):ℝ) ≤ excess H := by
  obtain ⟨S,s,rfl,z⟩ := ideal_level a m e
  let k := #(S.powerset \ H)
  have p := card_sdiff_add_card_inter H S.powerset
  have q := card_sdiff_add_card_inter S.powerset H
  rw [inter_comm,card_powerset] at q
  unfold dist at z
  have c : #(H \ S.powerset)=k := by unfold k; omega
  have u : #(H ∩ S.powerset)=2^#S-k := by unfold k; omega
  have w : 3*k ≤ 2^#S := by unfold k; omega
  have v := internal_external (A:=H) (V:=V)
    (fun _ x => mem_powerset.mpr (a _ x).1) (show Box V S.powerset from ⟨S,s,∅,(tile_zero _ _ s).symm⟩)
  rw [u,c] at v
  have b := (StopProfile.simultaneous #S k).1 w
  have f := F_complement #S k (by omega)
  have g := StopProfile.full_cube #S
  have l : arcs H + 2*k ≤ #H*#S := by rw [m,mul_comm (2^#S)]; omega
  refine ⟨S,s,rfl,?_⟩
  rw [power_excess m,le_sub_iff_add_le,add_comm]
  exact_mod_cast l

end Frankl.EdgeStability
