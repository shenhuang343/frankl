module

public import Frankl.SplitLayers

/-!
# The form forced by equality for every number of marked blocks
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma restrict_twice (u : U ∈ C) (d : U ≠ W) (H : CubeFamily α) :
    absent (absent H U) (supportOf ((C.erase U).erase W)) =
      absent H (supportOf (C.erase W)) := by
  have a := mem_erase.mpr ⟨d,u⟩
  have e : supportOf (C.erase W) = U ∪ supportOf ((C.erase U).erase W) := by
    rw [erase_right_comm,← support_insert,insert_erase a]
  rw [e]
  ext X
  simp only [absent,mem_filter,disjoint_union_right,and_assoc]

def core (C H : CubeFamily α) (R : Finset α) :=
  absent H (supportOf (C.erase R))

lemma System.restrict_eq {R : Finset α} (h : System C H i j)
    (k : #H = 18*2^#C) (r : R ∈ C) (v : separates H R) :
    System {R} (core C H R) i j ∧ #(core C H R) = 36 := by
  induction C using Finset.strongInductionOn generalizing H with
  | _ C ih =>
    by_cases g : ∀ U ∈ C, separates H U
    · have a := h.unique_split k
      have t := eq_singleton_iff_unique_mem.mpr
        ⟨r,fun _ u => a.unique ⟨u,g _ u⟩ ⟨r,v⟩⟩
      subst C
      have l : core {R} H R = H := by
        ext
        simp [core,absent,supportOf]
      rw [l]
      rw [card_singleton] at k
      exact ⟨h,k⟩
    push Not at g
    obtain ⟨U,u,n⟩ := g
    have d : R ≠ U := fun e => n (e ▸ v)
    have z := (h.move u).parts (h.nonempty u) (fun X x => by_contra fun t => n ⟨X,x,t⟩)
    rw [← card_erase_add_one u,pow_succ',z.1] at k
    have f := ih _ (erase_ssubset u) (h.remove u n) (by omega) (mem_erase.mpr ⟨d,r⟩)
      (separates_remove v (h.move u) (h.apart _ u _ r d.symm))
    unfold core at f
    rw [restrict_twice u d.symm] at f
    exact f

theorem System.equality (h : System C H i j) (k : #H = 18*2^#C) :
    ∃ R ∈ C, separates H R ∧
      (∀ U ∈ C, U ≠ R → ∀ X ∈ H, intact X U) ∧
      ∃ a b Y Z, R = ({a,b} : Finset α) ∧ a ≠ b ∧
        ¬ Y ⊆ Z ∧ ¬ Z ⊆ Y ∧
        let J := core C H R
        let F := absent J R
        #J = 36 ∧ #F = 12 ∧
        TwoTraces F (side J a b) (side J b a) i j Y Z ∧ Y ∪ Z = outside F {i,j} := by
  obtain ⟨R,⟨r,w⟩,u⟩ := h.unique_split k
  refine ⟨R,r,w,fun U t d X x => by_contra fun n => d (u _ ⟨t,X,x,n⟩),?_⟩
  obtain ⟨s,f⟩ := h.restrict_eq k r w
  obtain ⟨l,m,e⟩ := h.shape _ r
  subst R
  obtain ⟨a,b,g,p,c⟩ := s.exact_pieces
  have v : #(absent (core C H {l,m}) {l,m}) + #(side (core C H {l,m}) b a) = 18 := by omega
  have n : NoInnerSplit (absent (core C H {l,m}) {l,m}) i j :=
    fun _ x y => s.inside _ (mem_filter.mp x).1 (y.trans subset_union_left)
      _ (mem_insert_self ..)
  obtain ⟨Y,Z,t⟩ := p.traces n v
  have q : a ≠ b := by
    intro eq
    rw [eq] at p
    exact p.diff rfl
  exact ⟨a,b,Y,Z,g,q,(t.incomparable p).1,(t.incomparable p).2,
    f,(p.rigidity v).2,t,t.union p⟩


end Frankl.SharpRay
