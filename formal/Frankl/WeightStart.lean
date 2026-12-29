module

public import Frankl.MeanModels

/-!
# A short-count reduction using the eleven-sixths bound
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability Frankl.Finite

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma short_impossible {m n w : ℕ} (hi : 31 ≤ m) (lo : m < 39)
    (p : 2*n+(m-(m-1)/2) ≤ 2*((m-1)/2)+2) (b : w ≤ n*((m-1)/2))
    (q : m^(3*m)*2^(11*m) < 2^(6*w)) : False := by
  rcases (show m=31 ∨ m=32 ∨ m=33 ∨ m=34 ∨ m=35 ∨ m=36 ∨ m=37 ∨ m=38 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*w ≤ 720 by
        norm_num at p b;omega)).trans (by decide +kernel))) q
  · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*w ≤ 630 by
        norm_num at p b;omega)).trans (by decide +kernel))) q
  · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*w ≤ 768 by
        norm_num at p b;omega)).trans (by decide +kernel))) q
  · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*w ≤ 768 by
        norm_num at p b;omega)).trans (by decide +kernel))) q
  · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*w ≤ 918 by
        norm_num at p b;omega)).trans (by decide +kernel))) q
  · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*w ≤ 816 by
        norm_num at p b;omega)).trans (by decide +kernel))) q
  · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*w ≤ 972 by
        norm_num at p b;omega)).trans (by decide +kernel))) q
  · exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*w ≤ 972 by
        norm_num at p b;omega)).trans (by decide +kernel))) q

theorem start (rule : SignedGap.Inputs α) {P : CubeFamily α} (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) : 39 ≤ #P := by
  have big := short_columns cl r m
  obtain ⟨S,v,s⟩ := top_row cl (by omega)
  obtain ⟨V,g,sep,t,Q,e,fit,c,d⟩ := thin_support cl r s
  have b := thin_width c d (by omega) fit
  obtain ⟨i,a,p⟩ := column_peak (card_pos.mp (show 0 < #V by omega)) sep
  have w : degree P i + #(avoid P i) = #P :=
    card_filter_add_card_filter_not (s:=P) (fun X => i ∈ X)
  have f : 0 < degree P i := card_pos.mpr ⟨S,mem_filter.mpr ⟨v,g a⟩⟩
  have h := r i
  have l : Joined (avoid P i) := by
    intro X x Y y
    obtain ⟨k,t⟩ := mem_filter.mp x
    obtain ⟨j,h⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨cl _ k _ j,fun a => (mem_union.mp a).elim t h⟩
  by_contra! small
  have o : ¬ Strict (avoid P i) := by
    intro bad
    have z : ∃ X ∈ avoid P i, X.Nonempty := by
      by_contra! z
      have sub : avoid P i ⊆ {∅} := by
        intro X x
        exact mem_singleton.mpr (z X x)
      have := card_le_card sub
      rw [card_singleton] at this
      omega
    have l39 := start rule l bad (five l bad z)
    omega
  unfold Strict at o
  push Not at o
  obtain ⟨k,u⟩ := o
  have x : 0 < degree (avoid P i) k := by omega
  obtain ⟨X,y⟩ := card_pos.mp x
  obtain ⟨z,jx⟩ := mem_filter.mp y
  obtain ⟨j,jv,tj,q⟩ := peak_above sep t (mem_powerset.mp (s (mem_filter.mp z).1) jx)
  have yj : col (avoid P i) k ⊆ col (avoid P i) j := by
    intro Y y
    obtain ⟨z,w⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨z,(mem_filter.mp (tj (mem_filter.mpr ⟨(mem_filter.mp z).1,w⟩))).2⟩
  have xy : degree (avoid P i) k ≤ degree (avoid P i) j := card_le_card yj
  have z1 := thin_cap cl r m v g sep a jv p q
  have z2 := r j
  have q0 := AdjacentGap.exact_bound rule c d (by omega)
  let M := ∑ X ∈ Q, #X
  change #Q^(3*#Q)*2^(11*#Q) < 2^(6*M) at q0
  rw [e] at q0
  have bound : M ≤ #V*((#P-1)/2) := total_cap d fit (by omega)
  exact short_impossible big small (by omega) bound q0
termination_by #P
decreasing_by omega

end Frankl.WeightedGap
