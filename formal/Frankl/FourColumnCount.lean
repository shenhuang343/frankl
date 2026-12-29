module

public import Frankl.LastTwo

/-!
# The sharp bound on four marked columns
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma Pieces.finish (p : Pieces K A B i j) (z : bias B j = 0)
    (a : X ∈ A) (n : X ∉ B) (v : ¬ intact X {i,j})
    (f : #({X,X ∪ {i,j}} : CubeFamily α) = 2)
    (y : bias A j = bias {X,X ∪ {i,j}} j) : 4 ≤ #(middle K B i j) := by
  by_contra e
  have b := p.include_three a n
  have t := eq_of_subset_of_card_le b (by
    rw [card_insert_of_notMem (missing_two v),f]; omega)
  have u : j ∉ X \ {i,j} := fun r =>
    (mem_sdiff.mp r).2 (mem_insert_of_mem (mem_singleton_self _))
  have q := p.zero
  rw [p.mid_bias,z,← t,← singleton_union,
    bias_union (disjoint_singleton_left.mpr (missing_two v)),missing_bias u,← y] at q
  omega

lemma Pieces.six_case (p : Pieces K A B i j) (b : #B = 6) : 4 ≤ #(middle K B i j) := by
  let U := ({i,j} : Finset α)
  let Z := outside K U
  let F := layerAt U Z
  have d : Disjoint Z U := outside_disjoint ..
  have u : U.Nonempty := ⟨i,mem_insert_self ..⟩
  have t : #(A \ F) = 2 := by
    rw [card_sdiff_of_subset p.fourA,p.equal,b,layer_pair_size p.ne]
  have v : #(B \ F) = 2 := by
    rw [card_sdiff_of_subset p.fourB,b,layer_pair_size p.ne]
  have w := p.secondSwap.sdiff d
  have a₁ : bias A i = bias (A \ F) i := by
    rw [bias_sub p.fourA,layer_zero d (mem_insert_self ..),zero_add]
  have a₂ : bias A j = bias (A \ F) j := by
    rw [bias_sub p.fourA,layer_zero d (mem_insert_of_mem (mem_singleton_self _)),zero_add]
  have x := p.gap
  rw [a₁,a₂] at x
  obtain ⟨X,s,r⟩ := size_two_shape t x (cut_down p.addA d)
  have y : X ∈ A \ F := by rw [r];exact mem_insert_self ..
  obtain ⟨k,l⟩ := mem_sdiff.mp y
  have o : X ∉ B := fun g => s (w.intact_at_two u v (mem_sdiff.mpr ⟨g,l⟩))
  have j' : j ∈ U := mem_insert_of_mem (mem_singleton_self _)
  have z : bias B j = 0 := by
    rw [bias_sub p.fourB,layer_zero d j',w.two u v j',zero_add]
  exact p.finish z k o s (r ▸ t) (r ▸ a₂)

theorem Pieces.bound (p : Pieces K A B i j) : 18 ≤ #K + #B := by
  have v := p.extra
  have w := p.six
  by_cases e : #B = 6
  · have u := p.six_case e
    have := p.mid_card
    omega
  omega

theorem one_auxiliary {a b : α} (h : System {({a,b} : Finset α)} H i j) : 36 ≤ #H := by
  obtain ⟨_,_,_,p,e⟩ := h.pieces
  have := p.bound
  omega


end Frankl.SharpRay
