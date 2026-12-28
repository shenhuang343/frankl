module

public import Frankl.TableCriteria

/-!
# Reconstructing a test table directly from the prescribed generators
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n l : ℕ}

def unions (P : CubeFamily α) := P.powerset.image (fun R => R.biUnion id)

lemma has_empty (P : CubeFamily α) : ∅ ∈ unions P :=
  mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),by simp⟩

lemma subset_unions (P : CubeFamily α) : P ⊆ unions P :=
  fun X x => mem_image.mpr ⟨{X},mem_powerset.mpr (singleton_subset_iff.mpr x),by simp⟩

lemma joins_unions (P : CubeFamily α) : Joined (unions P) := by
  intro X x Y y
  obtain ⟨B,u,rfl⟩ := mem_image.mp x
  obtain ⟨C,w,rfl⟩ := mem_image.mp y
  exact mem_image.mpr ⟨B ∪ C,mem_powerset.mpr (union_subset (mem_powerset.mp u)
    (mem_powerset.mp w)),union_biUnion⟩

def usual (P : CubeFamily (Fin l)) (w : Fin n) :=
  if h : w.val < l then univ.powerset.filter (fun X : Finset (Fin l) =>
    (⟨w.val,h⟩ : Fin l) ∉ X ∨ ∃ Y ∈ P, (⟨w.val,h⟩ : Fin l) ∈ Y ∧ Y ⊆ X)
  else (univ : Finset (Fin l)).powerset

lemma usual_sub (P : CubeFamily (Fin l)) (w : Fin n) : unions P ⊆ usual P w := by
  intro X x
  rw [usual]
  split
  · refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ X),or_iff_not_imp_left.mpr ?_⟩
    intro u
    obtain ⟨R,h,rfl⟩ := mem_image.mp x
    obtain ⟨Y,y,m⟩ := mem_biUnion.mp (not_not.mp u)
    exact ⟨Y,mem_powerset.mp h y,m,fun _ k => mem_biUnion.mpr ⟨Y,y,k⟩⟩
  exact mem_powerset.mpr (subset_univ X)

lemma usual_list (P : CubeFamily (Fin l)) (n : ℕ) :
    ListOn univ (unions P) (fun w : Fin n => usual P w) := by
  refine ⟨fun X _ => mem_powerset.mpr (subset_univ X),joins_unions _,has_empty _,
    fun _ X _ => mem_powerset.mpr (subset_univ X),fun w => ?_,usual_sub P⟩
  rw [usual]
  split
  next h =>
    let i : Fin l := ⟨w.val,h⟩
    have f := mem_univ i
    have a : P ⊆ univ.powerset := fun X _ => mem_powerset.mpr (subset_univ X)
    have q := (canonical f a).closed
    rw [Restricted.ordinary f a] at q
    exact q
  exact fun _ x _ y => mem_powerset.mpr (subset_univ _)

def countMark (X : CubeFamily α) (i : α) : ℤ := 2*(#(X.filter (i ∈ ·)):ℤ) - #X

abbrev reads (L : Table n l) (P : CubeFamily (Fin l)) :=
  #(unions P) = L.a ∧ (∀ j, countMark (unions P) j = L.base j) ∧
    ∀ w, #(usual P w) = L.size w ∧ ∀ j, countMark (usual P w) j = L.row w j

end Frankl.RepeatedBlocks
