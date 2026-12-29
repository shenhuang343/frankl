module

public import Frankl.EvenTransfer

/-!
# Factorization forced by balanced singleton columns
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {z y : α → ℤ}

def OnGrid (V : Finset α) (P : CubeFamily α) (z : α → ℤ) :=
  ∃ w : ℤ, ∀ i ∈ rest V P, ∃ r : ℤ, z i = factor V P * (2*r+w)

lemma OnGrid.sub (a : OnGrid V P z) (b : OnGrid V P y) :
    OnGrid V P (fun i => z i - y i) := by
  obtain ⟨w,e⟩ := a
  obtain ⟨v,t⟩ := b
  refine ⟨w-v,fun i hi => ?_⟩
  obtain ⟨r,p⟩ := e i hi
  obtain ⟨s,q⟩ := t i hi
  exact ⟨r-s,by dsimp only;rw [p,q];ring⟩

lemma OnGrid.mul (a : OnGrid V P z) (k : ℤ) : OnGrid V P (fun i => k*z i) := by
  obtain ⟨w,e⟩ := a
  refine ⟨k*w,fun i hi => ?_⟩
  obtain ⟨r,p⟩ := e i hi
  exact ⟨k*r,by dsimp only;rw [p];ring⟩

lemma singleton_product (c : Joined H) (a : ∀ i ∈ S, ({i} : Finset α) ∈ H)
    (r : AtMostHalf S H) :
    ∃ B : CubeFamily α, H = box B S.powerset ∧ ∀ X ∈ B, Disjoint X S := by
  let B := H.filter (fun X => Disjoint X S)
  refine ⟨B,Subset.antisymm ?_ ?_,fun _ x => (mem_filter.mp x).2⟩
  · intro X x
    have u : X \ S ∈ B :=
      mem_filter.mpr ⟨(EqualFaces.independent c r a x Subset.rfl).1,disjoint_sdiff.symm⟩
    have t := box_intro u (mem_powerset.mpr (inter_subset_right (s₁:=X) (s₂:=S)))
    rwa [sdiff_union_inter] at t
  intro X x
  obtain ⟨Y,t,Z,g,rfl⟩ := box_elim x
  exact (EqualFaces.independent c r a (mem_filter.mp t).1 (mem_powerset.mp g)).2

lemma singleton_factor (c : Joined H) (a : ∀ i ∈ S, ({i} : Finset α) ∈ H)
    (r : AtMostHalf S H) :
    ∃ B : CubeFamily α, #H = #B*2^#S ∧ ∀ i ∉ S, bias H i = 2^#S*bias B i := by
  obtain ⟨B,e,t⟩ := singleton_product c a r
  let W := B.biUnion id
  have f : B ⊆ W.powerset :=
    fun X x => mem_powerset.mpr fun l u => mem_biUnion.mpr ⟨X,x,u⟩
  have d : Disjoint W S := by
    apply disjoint_left.mpr
    intro l u v
    obtain ⟨X,x,p⟩ := mem_biUnion.mp u
    exact disjoint_left.mp (t X x) p v
  refine ⟨B,by rw [e,box_card d f Subset.rfl,card_powerset],fun i hi => ?_⟩
  have g : Disjoint (insert i W) S := disjoint_insert_left.mpr ⟨hi,d⟩
  have b := f.trans (powerset_mono.mpr (subset_insert i W))
  rw [e,box_bias g b Subset.rfl (mem_insert_self ..),card_powerset]
  push_cast
  rfl

lemma grid_required (h : Attains V P z) (v : ∀ i ∈ free V P, z i = 0) :
    OnGrid V P z := by
  obtain ⟨H,c,e,g⟩ := h
  have a : ∀ i ∈ free V P, ({i} : Finset α) ∈ H :=
    fun i hi => (show P ⊆ H from e ▸ inter_subset_left) (mem_filter.mp hi).2
  have r : AtMostHalf (free V P) H := by
    intro i hi
    have b := (g i (mem_filter.mp hi).1).trans (v i hi)
    unfold bias at b
    omega
  obtain ⟨B,_,t⟩ := singleton_factor c a r
  refine ⟨-(#B:ℤ),fun i hi => ⟨#(B.filter (i ∈ ·)),?_⟩⟩
  rw [← g i (mem_sdiff.mp hi).1,t i (mem_sdiff.mp hi).2,factor,bias,sub_eq_add_neg]

lemma base_grid (h : Eligible V P) : OnGrid V P (bias P) :=
  grid_required ⟨P,h.closed,inter_eq_left.mpr h.fit,fun _ _ => rfl⟩
    (fun _ u => (neutral_base h).vanish u)


end Frankl.NeutralFC
