module

public import Frankl.QuarterFour
public import Frankl.BlockProduct

/-!
# Four residual traces and an exact product decomposition
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


theorem EndFamily.shape (t : EndFamily V H) : Residual V (H ∩ V.powerset) := by
  have h := four_left t.enough t.closed t.low t.none
  rcases (show #V≤3 ∨ #V=4 by omega) with n|n
  · exact t.small n
  by_cases u : ∃ X ⊆ V, X ∈ H ∧ #X=2
  · obtain ⟨X,x,a,b⟩ := u
    exact t.pairs n x a b
  exact t.triples n u

lemma residual_condition (n : 2 ≤ #V) (d : Enough V H) (c : Joined H)
    (r : AtMostHalf V H) : EndFamily (rest V H) H :=
  ⟨enough_drop d (free_sub V H) (free_delete c r),c,enough_empty n d c r,
    r.mono sdiff_subset,no_single V H⟩

lemma internal_product (c : Joined H) (r : AtMostHalf V H) :
    H ∩ V.powerset = box (H ∩ (rest V H).powerset) (free V H).powerset := by
  ext X
  constructor
  · intro x
    obtain ⟨b,y⟩ := mem_inter.mp x
    have p : X \ free V H ∈ H ∩ (rest V H).powerset :=
      mem_inter.mpr ⟨free_delete c r _ b,
        mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp y) Subset.rfl)⟩
    have q : X ∩ free V H ∈ (free V H).powerset := mem_powerset.mpr inter_subset_right
    simpa using box_intro p q
  intro x
  obtain ⟨Y,y,Z,z,rfl⟩ := box_elim x
  obtain ⟨b,u⟩ := mem_inter.mp y
  have t := mem_powerset.mp u
  have v := mem_powerset.mp z
  have f : Y \ free V H = Y := sdiff_eq_self_of_disjoint
    (disjoint_left.mpr fun _ e => (mem_sdiff.mp (t e)).2)
  refine mem_inter.mpr ⟨?_,mem_powerset.mpr
    (union_subset (t.trans sdiff_subset) (v.trans (free_sub V H)))⟩
  simpa only [f] using free_product c r b v

theorem trace_product (n : 2 ≤ #V) (d : 2^#V ≤ 4*#(H ∩ V.powerset)) (c : Joined H)
    (r : AtMostHalf V H) :
    ∅ ∈ H ∧ #(rest V H) ≤ 4 ∧ Residual (rest V H) (H ∩ (rest V H).powerset) ∧
    H ∩ V.powerset = box (H ∩ (rest V H).powerset) (free V H).powerset ∧
    (∀ X ∈ H, ∀ Y ⊆ free V H, (X \ free V H) ∪ Y ∈ H) := by
  obtain ⟨e,f,u⟩ := EndpointFC.free_structure n d c r
  exact ⟨e,f,(residual_condition n d c r).shape,internal_product c r,u⟩

theorem strict_product_gap (n : 2 ≤ #V) (d : 2^#V ≤ 4*#(H ∩ V.powerset))
    (c : Joined H) (u : ¬ Residual (rest V H) (H ∩ (rest V H).powerset)) :
    ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  by_contra! r
  exact u (residual_condition n d c r).shape

end Frankl.EndpointFC
