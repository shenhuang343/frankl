module

public import Frankl.FaceExtensions

/-!
# Choosing one lower face for each marked element
-/

@[expose] public section
namespace Frankl.SingleFace
open Finset LocalWeights StopEvents Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ}

structure Simple (V : Finset α) (P : CubeFamily α) (i : α) (H : CubeFamily α) : Prop where
  fit : H ⊆ V.powerset
  closed : Joined H
  includes : P ⊆ H
  full : (V.erase i).powerset ⊆ H

lemma Simple.others (h : Simple V P i H) (hj : j ∈ V) (d : j ≠ i) : 0 ≤ mark j H := by
  have e : {j} ∈ H := h.full (mem_powerset.mpr (singleton_subset_iff.mpr (mem_erase.mpr ⟨d,hj⟩)))
  have l : H.filter (j ∉ ·) ⊆ (H.filter (j ∈ ·)).image (fun Y => Y.erase j) := by
    intro X x
    obtain ⟨u,v⟩ := mem_filter.mp x
    have z : insert j X ∈ H := by simpa using h.closed _ e _ u
    exact mem_image.mpr ⟨insert j X,mem_filter.mpr ⟨z,mem_insert_self ..⟩,erase_insert v⟩
  have f := (card_le_card l).trans card_image_le
  have g := card_filter_add_card_filter_not (s:=H) (fun X => j ∈ X)
  rw [mark_eq,sub_nonneg]
  exact_mod_cast (show #H ≤ 2*#(H.filter (j ∈ ·)) by omega)

lemma mark_min (a : H ⊆ V.powerset) (i : α) :
    -(2:ℝ)^#V ≤ mark i H := by
  have h := card_le_card a
  rw [card_powerset] at h
  rw [mark_eq]
  linarith only [show (#H:ℝ) ≤ 2^#V by exact_mod_cast h,
    show (0:ℝ) ≤ #(H.filter (i ∈ ·)) by positivity]

open scoped Classical in
noncomputable def tests (V : Finset α) (P : CubeFamily α) :=
  V.powerset.powerset.filter (fun H => ∃ i ∈ V, Simple V P i H)

lemma mem_tests : H ∈ tests V P ↔ ∃ i ∈ V, Simple V P i H := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_powerset.mpr (by obtain ⟨_,_,a⟩ := h;exact a.fit),h⟩⟩

lemma in_tests (p : P ⊆ V.powerset) (v : V.Nonempty) : (tests V P).Nonempty := by
  obtain ⟨i,h⟩ := v
  refine ⟨V.powerset,mem_tests.mpr ⟨i,h,Subset.rfl,?_,p,?_⟩⟩
  · exact fun _ u _ w => mem_powerset.mpr (union_subset (mem_powerset.mp u) (mem_powerset.mp w))
  exact fun _ x => mem_powerset.mpr ((mem_powerset.mp x).trans (erase_subset ..))

lemma lower_iff : LowerTest V P q ↔ ∀ H ∈ tests V P, 0 ≤ score V q H := by
  constructor
  · intro f H h
    obtain ⟨i,hi,b⟩ := mem_tests.mp h
    exact f _ b.fit b.closed b.includes ⟨i,hi,b.full⟩
  rintro f H h c s ⟨i,hi,e⟩
  exact f _ (mem_tests.mpr ⟨i,hi,h,c,s,e⟩)

def simplex (V : Finset α) : Set (α → ℝ) :=
  Set.Icc 0 1 ∩ {q | ∑ i ∈ V, q i = 1}

omit [DecidableEq α] in
lemma simplex_compact (V : Finset α) : IsCompact (simplex V) :=
  isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)

lemma simplex_nonempty (v : V.Nonempty) : (simplex V).Nonempty := by
  obtain ⟨i,h⟩ := v
  refine ⟨fun j => if i = j then 1 else 0,⟨fun j => ?_,fun j => ?_⟩,?_⟩
  · change 0 ≤ (if i = j then (1:ℝ) else 0)
    split <;> norm_num
  · change (if i = j then (1:ℝ) else 0) ≤ 1
    split <;> norm_num
  simp [h]

theorem best (p : P ⊆ V.powerset) (v : V.Nonempty) :
    ∃ q ∈ simplex V, ∃ t : ℝ, (∀ H ∈ tests V P, t ≤ score V q H) ∧
      ∀ w ∈ simplex V, ∃ H ∈ tests V P, score V w H ≤ t := by
  have e := in_tests p v
  let f : CubeFamily α → (α → ℝ) → ℝ := fun H u => score V u H
  have c : Continuous ((tests V P).inf' e f) :=
    Continuous.finset_inf' e fun H _ => continuous_finsetSum _
      fun i _ => (continuous_apply i).mul continuous_const
  obtain ⟨u,h,w⟩ := (simplex_compact V).exists_isMaxOn (simplex_nonempty v) c.continuousOn
  refine ⟨u,h,(tests V P).inf' e f u,?_,?_⟩
  · intro H a
    rw [Finset.inf'_apply]
    exact Finset.inf'_le (fun H => f H u) a
  intro g a
  have b : (tests V P).inf' e f g ≤ (tests V P).inf' e f u := w a
  rw [Finset.inf'_apply (b:=g)] at b
  obtain ⟨H,m,d⟩ := exists_mem_eq_inf' e (fun H => f H g)
  rw [d] at b
  exact ⟨H,m,b⟩

end Frankl.SingleFace
