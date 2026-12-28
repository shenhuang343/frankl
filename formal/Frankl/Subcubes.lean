module

public import Frankl.CubeStack

/-!
# Subcubes with arbitrary fixed bits
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def tile (V S W : Finset α) : CubeFamily α :=
  V.powerset.filter fun X => ∀ j ∈ V, j ∉ S → (j ∈ X ↔ j ∈ W)

def Box (V : Finset α) (A : CubeFamily α) :=
  ∃ S ⊆ V, ∃ W : Finset α, A = tile V S W

lemma tile_mem : X ∈ tile V S W ↔ X ⊆ V ∧ ∀ j ∈ V, j ∉ S → (j ∈ X ↔ j ∈ W) := by
  simp only [tile,mem_filter,mem_powerset]

lemma tile_sub (S W : Finset α) : tile V S W ⊆ V.powerset := filter_subset ..

lemma Box.sub (b : Box V A) : A ⊆ V.powerset := by
  obtain ⟨S,_,W,rfl⟩ := b
  exact tile_sub S W

lemma tile_zero (V S : Finset α) (s : S ⊆ V) : tile V S ∅ = S.powerset := by
  ext X
  rw [tile_mem,mem_powerset]
  constructor
  · rintro ⟨p,q⟩ i u
    by_contra n
    exact notMem_empty _ ((q _ (p u) n).mp u)
  intro p
  exact ⟨p.trans s,fun _ _ n => iff_of_false (fun m => n (p m)) (notMem_empty _)⟩

lemma box_zero (V : Finset α) : Box V {∅} :=
  ⟨∅,empty_subset _,∅,by simp [tile_zero V ∅ (empty_subset V)]⟩

lemma tile_size (s : S ⊆ V) (W : Finset α) : #(tile V S W) = 2^#S := by
  rw [← card_powerset]
  symm
  apply card_bij (fun X _ => X ∪ ((V \ S) ∩ W))
  · intro X x
    refine tile_mem.mpr ⟨union_subset ((mem_powerset.mp x).trans s)
      (inter_subset_left.trans sdiff_subset),?_⟩
    intro j v n
    have k : j ∉ X := fun h => n (mem_powerset.mp x h)
    simp [v,n,k]
  · intro X x Y y e
    ext j
    by_cases u : j ∈ S
    · simpa [u] using (show j ∈ X ∪ ((V \ S) ∩ W) ↔ j ∈ Y ∪ ((V \ S) ∩ W) by rw [e])
    exact iff_of_false (fun p => u (mem_powerset.mp x p)) (fun p => u (mem_powerset.mp y p))
  intro X x
  obtain ⟨u,e⟩ := tile_mem.mp x
  refine ⟨X ∩ S,mem_powerset.mpr inter_subset_right,?_⟩
  ext j
  by_cases v : j ∈ V
  · by_cases p : j ∈ S
    · simp [p]
    simp [p,v,e j v p]
  have w : j ∉ X := fun h => v (u h)
  simp [w,v]

lemma low_tile (hi : i ∉ V) (S W : Finset α) :
    face₀ V (tile (insert i V) S W) =
      if i ∈ S ∨ i ∉ W then tile V S W else ∅ := by
  ext X
  rw [mem_face₀,tile_mem]
  by_cases u : X ⊆ V
  · have n : i ∉ X := fun x => hi (u x)
    have p := u.trans (subset_insert i V)
    simp only [u,p,true_and,forall_mem_insert,n,false_iff]
    split
    · simp only [tile_mem,u]
      tauto
    simp_all
  split <;> simp [u,tile_mem]

lemma high_tile (hi : i ∉ V) (S W : Finset α) :
    face₁ i V (tile (insert i V) S W) =
      if i ∈ S ∨ i ∈ W then tile V S W else ∅ := by
  ext X
  rw [mem_face₁,tile_mem]
  by_cases u : X ⊆ V
  · have e : (∀ j ∈ V, j ∉ S → (j ∈ insert i X ↔ j ∈ W)) ↔
        (∀ j ∈ V, j ∉ S → (j ∈ X ↔ j ∈ W)) := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro v
      have t : j ≠ i := fun l => hi (l ▸ v)
      simp [t]
    simp only [u,insert_subset_insert i u,true_and,forall_mem_insert,mem_insert_self,true_iff,e]
    split
    · simp only [tile_mem,u]
      tauto
    simp_all
  split <;> simp [u,tile_mem]


lemma tile_congr {T : Finset α} (t : ∀ j ∈ V, j ∈ S ↔ j ∈ T)
    (w : ∀ j ∈ V, j ∈ W ↔ j ∈ U) : tile V S W = tile V T U := by
  ext X
  simp only [tile_mem]
  refine and_congr Iff.rfl ?_
  apply forall_congr'
  intro j
  apply forall_congr'
  intro v
  rw [t j v,w j v]

theorem box_stack (hi : i ∉ V) (b : Box V A) :
    Box (insert i V) (stack i A ∅) ∧ Box (insert i V) (stack i ∅ A) ∧
      Box (insert i V) (stack i A A) := by
  obtain ⟨S,s,W,rfl⟩ := b
  have n : i ∉ S := fun x => hi (s x)
  have v (j : α) (u : j ∈ V) : j ≠ i := fun l => hi (l ▸ u)
  refine ⟨⟨S,s.trans (subset_insert ..),W.erase i,?_⟩,
    ⟨S,s.trans (subset_insert ..),insert i W,?_⟩,
    ⟨insert i S,insert_subset_insert i s,W,?_⟩⟩
  · have e : tile V S (W.erase i) = tile V S W :=
      tile_congr (fun _ _ => Iff.rfl) (fun j u => by simp [v j u])
    conv_rhs => rw [split hi (tile_sub _ _),low_tile hi,high_tile hi]
    simp [e,n]
  · have e : tile V S (insert i W) = tile V S W :=
      tile_congr (fun _ _ => Iff.rfl) (fun j u => by simp [v j u])
    conv_rhs => rw [split hi (tile_sub _ _),low_tile hi,high_tile hi]
    simp [e,n]
  · have e : tile V (insert i S) W = tile V S W :=
      tile_congr (fun j u => by simp [v j u]) (fun _ _ => Iff.rfl)
    conv_rhs => rw [split hi (tile_sub _ _),low_tile hi,high_tile hi]
    simp [e]

theorem cheapest (V : Finset α) (A : CubeFamily α) :
    ∃ C, Box V C ∧ ∀ H, Box V H → dist A C ≤ dist A H := by
  classical
  let all := V.powerset.powerset.filter (Box V)
  have b : ∀ H, Box V H → H ∈ all :=
    fun _ h => mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩
  obtain ⟨C,c,l⟩ := exists_min_image all (dist A) ⟨_,b _ (box_zero V)⟩
  exact ⟨C,(mem_filter.mp c).2,fun _ h => l _ (b _ h)⟩

end Frankl.EdgeStability
