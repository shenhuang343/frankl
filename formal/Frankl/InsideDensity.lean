module

public import Frankl.StopRanks
public import Frankl.RelativeRows

/-!
# Internal density on every subground of a strict counterexample
-/

@[expose] public section
namespace Frankl.AverageGap
open Finset LocalWeights SixTail WeakBias StoppedFibre

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def Strict (P : CubeFamily α) := ∀ i, 2 * degree P i < #P

def Sparse (P : CubeFamily α) :=
  ∀ V, 2 ≤ #V → 3 * #(P ∩ V.powerset) ≤ 2^#V

theorem fails_stop (h : Joined P) (r : Strict P) (v : V.Nonempty) :
    ¬ Stops (P ∩ V.powerset) V := by
  intro s
  obtain ⟨i,hi⟩ := v
  have f := frequent (w := fun _ => 1) h inter_subset_left inter_subset_right
    (fun _ _ => by decide) ⟨i,hi,by decide⟩
  have ok : ∀ H ⊆ V.powerset, Stable (P ∩ V.powerset) H →
      0 ≤ ∑ X ∈ H, charge V (fun _ => 1) X := by
    intro H sub st
    rw [sum_congr rfl (fun X x => (identity_bill (mem_powerset.mp (sub x))).symm)]
    exact (sum_nonneg (fun _ _ => Int.natCast_nonneg _)).trans (StopRanks.exit_sum s sub st)
  obtain ⟨j,_,b⟩ := f ok
  exact (r j).not_ge b

lemma remove (h : Joined P) (r : Strict P) (v : V.Nonempty) :
    ∃ i ∈ V, ∃ k : ℕ, 6*k < 2^#V ∧
      #(P ∩ V.powerset) ≤ #(P ∩ (V.erase i).powerset) + k := by
  have t := fails_stop h r v
  unfold Stops at t
  push Not at t
  obtain ⟨i,u,g⟩ := t
  refine ⟨i,u,_,g,?_⟩
  apply le_trans (card_le_card ?_) (card_union_le _ _)
  intro X hx
  obtain ⟨p,w⟩ := mem_inter.mp hx
  by_cases b : i ∈ X
  · exact mem_union_right _ (mem_filter.mpr ⟨w,X,hx,b,Subset.rfl⟩)
  exact mem_union_left _ (mem_inter.mpr ⟨p,mem_powerset.mpr
    (fun a ha => mem_erase.mpr ⟨fun e => b (e ▸ ha),mem_powerset.mp w ha⟩)⟩)

theorem inside_card (h : Joined P) (r : Strict P) (V : Finset α) :
    3 * #(P ∩ V.powerset) ≤ max 3 (2^#V) := by
  by_cases v : V.Nonempty
  · obtain ⟨i,hi,k,kb,b⟩ := remove h r v
    have t := inside_card h r (V.erase i)
    have c : 2^#V = 2^#(V.erase i)*2 := by
      rw [← pow_succ, card_erase_add_one hi]
    omega
  have b := card_le_card (inter_subset_right (s₁ := P) (s₂ := V.powerset))
  rw [card_powerset,show #V = 0 by simp [not_nonempty_iff_eq_empty.mp v],pow_zero] at b
  omega
termination_by #V
decreasing_by exact card_erase_lt_of_mem hi

theorem sparse (h : Joined P) (r : Strict P) : Sparse P := by
  intro V v
  have k : 2^2 ≤ 2^#V := Nat.pow_le_pow_right (by decide) v
  simpa only [max_eq_right (show 3 ≤ 2^#V by omega)] using inside_card h r V



theorem five (h : Joined P) (r : Strict P) (z : ∃ X ∈ P, X.Nonempty) : 5 ≤ #P := by
  by_contra! k
  have single (X Y) (x : X ∈ P) (y : Y ∈ P) (n : X.Nonempty) : X = X ∪ Y := by
    obtain ⟨i,hi⟩ := n
    have c : degree P i ≤ 1 := by have := r i; omega
    exact card_le_one.mp c _ (mem_filter.mpr ⟨x,hi⟩)
      _ (mem_filter.mpr ⟨h _ x _ y,mem_union_left _ hi⟩)
  obtain ⟨X,x,n⟩ := z
  have sub : P ⊆ {X,∅} := by
    intro Y y
    by_cases u : Y.Nonempty
    · have e := single Y X y x u
      rw [union_comm,← single X Y x y n] at e
      simp [e]
    simp [not_nonempty_iff_eq_empty.mp u]
  have d := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at d
  obtain ⟨i,hi⟩ := n
  have p : 0 < degree P i := card_pos.mpr ⟨X,mem_filter.mpr ⟨x,hi⟩⟩
  have := r i
  omega

end Frankl.AverageGap
