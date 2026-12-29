module

public import Frankl.FreshMinimum

/-!
# An equality case splits exactly one auxiliary block
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma UpperCube.in_rest (b : UpperCube V H) (n : (outside H V).Nonempty) :
    layerAt V (outside H V) ⊆ H \ (H ∩ V.powerset) := by
  intro X x
  obtain ⟨Y,y,Z,z,rfl⟩ := box_elim x
  rw [mem_singleton.mp y]
  refine mem_sdiff.mpr ⟨b _ (mem_powerset.mp z),fun w => ?_⟩
  have p := mem_powerset.mp (mem_inter.mp w).2
  obtain ⟨l,u⟩ := n
  exact disjoint_left.mp (outside_disjoint H V) u (p (mem_union_left _ u))

theorem Split.strict (h : Split C H i j) (g : 2 ≤ #C) :
    18*2^#C < #H := by
  by_contra n
  have a : 4 ≤ (2:ℕ)^#C := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) g
  have b : 16*2^#C ≤ (2:ℕ)^#(board C i j) := by
    rw [h.board_size,show 2+2*#C = 2+#C+#C by omega,pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (by norm_num;omega)
  have d := outside_disjoint H (board C i j)
  have u := inter_subset_left (s₁:=H) (s₂:=(board C i j).powerset)
  have e := eq_of_subset_of_card_le ((h.full g).in_rest h.outside_nonempty) (by
    rw [layer_count d,card_sdiff_of_subset u]
    have := h.two_base
    omega)
  have r := bias_sub u i
  have s := bias_sub u j
  have v : i ∈ board C i j := mem_union_left _ (mem_insert_self ..)
  have w : j ∈ board C i j := mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  rw [← e,layer_zero d v,h.base_bias,h.first] at r
  rw [← e,layer_zero d w,h.second] at s
  have t : 0 < (2:ℤ)^#C := by positivity
  omega

lemma separates_remove (v : separates H W) (u : SwapBlock H U) (d : Disjoint U W) :
    separates (absent H U) W := by
  obtain ⟨X,x,n⟩ := v
  refine ⟨_,u.disjoint x,fun h => n ?_⟩
  rcases h with a|a
  · exact Or.inl (disjoint_left.mpr fun l y z => disjoint_left.mp a
      (mem_sdiff.mpr ⟨y,disjoint_left.mp d.symm z⟩) z)
  exact Or.inr (a.trans sdiff_subset)

lemma separates_back (u : separates (absent H U) W) : separates H W := by
  obtain ⟨X,x,n⟩ := u
  exact ⟨X,(mem_filter.mp x).1,n⟩

theorem System.unique_split (h : System C H i j) (k : #H = 18*2^#C) :
    ∃! U, U ∈ C ∧ separates H U := by
  induction C using Finset.strongInductionOn generalizing H with
  | _ C ih =>
    by_cases g : ∀ U ∈ C, separates H U
    · have a := card_pos.mpr h.has_block
      have b : #C = 1 := by
        by_contra n
        have := (Split.mk h g).strict (by omega)
        omega
      obtain ⟨U,rfl⟩ := card_eq_one.mp b
      exact ⟨U,⟨mem_singleton_self _,g _ (mem_singleton_self _)⟩,fun _ y => mem_singleton.mp y.1⟩
    push Not at g
    obtain ⟨U,u,n⟩ := g
    have r := (h.move u).parts (h.nonempty u) (fun X x => by_contra fun t => n ⟨X,x,t⟩)
    rw [← card_erase_add_one u,pow_succ',r.1] at k
    obtain ⟨Y,⟨a,b⟩,w⟩ := ih _ (erase_ssubset u) (h.remove u n) (by omega)
    refine ⟨Y,⟨(mem_erase.mp a).2,separates_back b⟩,fun Z z => w Z ?_⟩
    have e : Z ≠ U := fun v => n (v ▸ z.2)
    exact ⟨mem_erase.mpr ⟨e,z.1⟩,separates_remove z.2 (h.move u) (h.apart _ u _ z.1 e.symm)⟩


end Frankl.SharpRay
