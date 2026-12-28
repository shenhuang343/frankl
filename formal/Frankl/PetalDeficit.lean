module

public import Frankl.RegularThreshold
public import Frankl.CompleteTest

/-!
# Strict local inequalities at all vertices of a non-FC linear system
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q y c : α → ℝ} {r : ℕ}

def absent (V : Finset α) (H : CubeFamily α) (i : α) :=
  (V.erase i).powerset.filter fun Y => V \ Y ∉ H

lemma growing (f : Simple V P i H) {Y : Finset α} (x : X ∈ H)
    (u : X ⊆ Y) (v : Y ⊆ V) (h : i ∈ X) : Y ∈ H := by
  have a : Y \ X ∈ H := f.full (mem_powerset.mpr
    (subset_erase.mpr ⟨sdiff_subset.trans v,fun t => (mem_sdiff.mp t).2 h⟩))
  simpa only [union_sdiff_of_subset u] using f.closed _ x _ a

lemma absent_rises (f : Simple V P i H) (h : i ∈ V) :
    Rising (V.erase i) (absent V H i) := by
  intro Y x j y
  obtain ⟨a,b⟩ := mem_filter.mp x
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset y (mem_powerset.mp a)),fun z =>
    b (growing f z (sdiff_subset_sdiff Subset.rfl (subset_insert ..)) sdiff_subset ?_)⟩
  exact mem_sdiff.mpr ⟨h,by simp [Ne.symm (mem_erase.mp y).1,
    (subset_erase.mp (mem_powerset.mp a)).2]⟩

lemma absent_event (f : Simple V P i H) : absent V H i ⊆ event V P i := by
  intro Y x
  obtain ⟨a,b⟩ := mem_filter.mp x
  refine mem_filter.mpr ⟨a,?_⟩
  rintro ⟨X,u,y,d⟩
  rw [union_empty] at u
  have v := mem_powerset.mp (f.fit (f.includes u))
  exact b (growing f (f.includes u)
    (fun j z => mem_sdiff.mpr ⟨v z,disjoint_left.mp d.symm z⟩) sdiff_subset y)

lemma absent_model (f : Simple V P i H) : model V (absent V H i) = H := by
  have p : absent V H i ⊆ V.powerset := fun _ x => mem_powerset.mpr
    ((mem_powerset.mp (mem_filter.mp x).1).trans (erase_subset ..))
  ext X
  rw [mem_model p]
  constructor
  · rintro ⟨v,y⟩
    by_cases x : i ∈ X
    · by_contra z
      apply y
      exact mem_filter.mpr ⟨mem_powerset.mpr
        (subset_erase.mpr ⟨sdiff_subset,fun t => (mem_sdiff.mp t).2 x⟩),
        by rwa [Finset.sdiff_sdiff_eq_self v]⟩
    exact f.full (mem_powerset.mpr (subset_erase.mpr ⟨v,x⟩))
  intro x
  have v := mem_powerset.mp (f.fit x)
  exact ⟨v,fun a => (mem_filter.mp a).2 (by rwa [Finset.sdiff_sdiff_eq_self v])⟩

lemma defeats (f : Simple V P i H) (h : i ∈ V) (z : score V q H < 0) :
    ¬ SingleFace.Pays (V.erase i) q (q i) (event V P i) := by
  rw [← absent_model f,model_score h (show absent V H i ⊆ (V.erase i).powerset from
    filter_subset ..) (absent_rises f h), sub_neg] at z
  exact fun b => z.not_ge (b _ (absent_event f) (absent_rises f h))



lemma one_choice (q : α → ℝ) (X : Finset α) :
    ∃ Y : Finset α, X.Nonempty → Y ⊆ X ∧ Y.Nonempty ∧
      ∀ Z ⊆ X, Z.Nonempty → FactorCosts.price q Y ≤ FactorCosts.price q Z := by
  by_cases h : X.Nonempty
  · obtain ⟨g,a⟩ := choice_price (P:={X}) q (by simp [ne_empty_iff_nonempty.mpr h |>.symm])
    exact ⟨g X, fun _ => a _ (mem_singleton_self _)⟩
  exact ⟨∅, fun x => (h x).elim⟩

noncomputable def petal (q : α → ℝ) (X : Finset α) :=
  Classical.choose (one_choice q X)

noncomputable def rate (q : α → ℝ) (X : Finset α) :=
  FactorCosts.price q (petal q X)

lemma optimal (q : α → ℝ) (n : X.Nonempty) : petal q X ⊆ X ∧ (petal q X).Nonempty ∧
    ∀ Z ⊆ X, Z.Nonempty → rate q X ≤ FactorCosts.price q Z :=
  Classical.choose_spec (one_choice q X) n

lemma deficit (p : P ⊆ V.powerset) (w : 0 ≤ q)
    (l : ∀ j ∈ V.erase i, #((link P i).filter (j ∈ ·)) ≤ 1)
    (f : ¬ SingleFace.Pays (V.erase i) q (q i) (event V P i)) :
    (∑ X ∈ P with i ∈ X, rate q (X.erase i)) < q i := by
  by_contra! b
  apply f
  rw [link_hit]
  refine FactorCosts.share (link_fit p i) (fun _ => q) (rate q) (fun _ _ => w)
    (fun _ _ => price_nonneg w _) ?_ (full_budget l w) ?_
  · exact fun _ _ _ a x => (optimal q (x.mono a)).2.2 _ a x
  rwa [FactorCosts.link,sum_image (erase_inj P i)]

theorem simultaneous (p : P ⊆ V.powerset) (v : V.Nonempty) (l : SimpleLinks V P)
    (f : ¬ FC V P) :
    ∃ y : α → ℝ, 0 ≤ y ∧ (∀ i ∈ V, 0 < y i) ∧
      ∀ i ∈ V, (∑ X ∈ P with i ∈ X, rate y (X.erase i)) < y i := by
  obtain ⟨y,u,d,a,z⟩ := alternative p v (fun k => f (certificate_suffices p k))
  have w : 0 ≤ y := u.1.1
  have s (i : α) (h : i ∈ V) :
      (∑ X ∈ P with i ∈ X, rate y (X.erase i)) < y i := by
    obtain ⟨H,g,b⟩ := z i h
    exact deficit p w (l i h) (defeats g h (b.trans_lt (neg_neg_of_pos a)))
  exact ⟨y,w,fun i h => lt_of_le_of_lt (sum_nonneg fun _ _ => price_nonneg w _) (s i h),s⟩


end Frankl.DegreeBound
