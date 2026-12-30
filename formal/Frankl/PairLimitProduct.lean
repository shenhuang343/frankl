module

public import Frankl.PairLimitClass

/-!
# Multiplying each face row by the choices on one fresh coordinate
-/

@[expose] public section
namespace Frankl.PairLimits
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {n k b j r : ℕ} {s t u : ℝ}

theorem Pure.double (h : Pure n k) : Pure (n+1) (k*2) := by
  obtain ⟨V,p,q,A,rfl,op,oq,pq,a,c,rfl,g⟩ := h
  obtain ⟨i,hi⟩ := (insert p (insert q V)).exists_notMem
  have d : Disjoint (insert p (insert q V)) {i} := disjoint_singleton_right.mpr hi
  have e : Disjoint V {i} := d.mono_left ((subset_insert ..).trans (subset_insert ..))
  have s : together p q (box A ({i} : Finset ℕ).powerset) ⊆ box (together p q A) ({i} : Finset ℕ).powerset := by
    intro X x
    obtain ⟨Y,y,rfl⟩ := together_mem.mp x
    obtain ⟨S,z,T,t,rfl⟩ := box_elim y
    have m := box_intro (together_mem.mpr ⟨S,z,rfl⟩ : insert p (insert q S) ∈ together p q A) t
    rwa [insert_union,insert_union] at m
  have o : ∅ ∉ together p q A := by
    intro y
    obtain ⟨_,_,r⟩ := together_mem.mp y
    simp at r
  have b : p ∉ V ∪ {i} := by simp at hi; simp [op,Ne.symm hi.1]
  have t : q ∉ V ∪ {i} := by simp at hi; simp [oq,Ne.symm hi.2.1]
  refine ⟨V ∪ {i},p,q,box A ({i} : Finset ℕ).powerset,?_,b,t,pq,box_fit a Subset.rfl,
    box_closed c (cube_joined _),?_,?_⟩
  · rw [card_union_of_disjoint e,card_singleton]
  · rw [box_card e a Subset.rfl,card_powerset,card_singleton,pow_one]
  intro u
  apply g
  apply Restricted.hitting d (insert_nonempty ..) (together_fit p q a) o s
  rwa [insert_union,insert_union]

lemma starting (n : ℕ) : Pure n 0 := by
  have f : ¬ FC (insert (n+1) (insert n (range n))) (∅ : CubeFamily ℕ) := by
    intro h
    have j : Joined ({∅} : CubeFamily ℕ) := by
      intro X x Y y
      simp at x y
      simp [x,y]
    obtain ⟨i,_,e⟩ := h _ j (empty_subset _)
    rw [filter_singleton] at e
    simp at e
  refine ⟨range n,n+1,n,∅,card_range _,by simp,notMem_range_self,by omega,
    empty_subset _,fun _ x => False.elim (notMem_empty _ x),rfl,?_⟩
  simpa [together,fixedAt] using f

end Frankl.PairLimits
