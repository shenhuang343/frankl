module

public import Frankl.OverlapPlan

/-!
# A complete description of all equality cases
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α}

lemma Pattern.recover (r : Pattern e H Z) (v : (X,B) ∈ blocks Z (group e H Z)) :
    part e H X = B := by
  rcases mem_blocks.mp v with ⟨d,f⟩|⟨d,f⟩|⟨_,x⟩
  · rw [d,f,r.base]
  · rw [d,f,r.full]
  exact group_eq x

lemma Pattern.locate (r : Pattern e H Z) (x : X ∈ tags e H) :
    (X,part e H X) ∈ blocks Z (group e H Z) := by
  by_cases u : X = ∅
  · rw [u,r.base]
    exact base_block ..
  by_cases v : X = Z
  · rw [v,r.full]
    exact top_block ..
  have h := mem_others.mpr ⟨v,u,x⟩
  exact regular_block Z (r.shape X h) (mem_group.mpr ⟨h,rfl⟩)

theorem Pattern.reconstruct (r : Pattern e H Z) : H = pack e Z (group e H Z) := by
  ext X
  rw [mem_pack]
  constructor
  · intro x
    obtain ⟨Y,y,T,t,a⟩ := split_member e x
    exact ⟨_,_,r.locate y,_,t,a⟩
  rintro ⟨Y,B,b,T,t,rfl⟩
  exact from_part (e:=e) (by rwa [r.recover b])

theorem classify : Extremal e H k ↔ ∃ Z g, Disjoint Z (points e) ∧ Layout Z g k ∧
    H = pack e Z g := by
  constructor
  · intro r
    obtain ⟨Z,p⟩ := r.full
    exact ⟨Z,_,tag_disjoint (cube_active p),r.layout p,(r.pattern p).reconstruct⟩
  rintro ⟨_,_,s,r,rfl⟩
  exact r.attains s

lemma Extremal.triples (r : Extremal e H k) : Triples e H :=
  ⟨exact_in r.base (mem_relabel.mpr (by decide)),exact_in r.base (mem_relabel.mpr (by decide))⟩

theorem sharp_classification (h : 0 < k) :
    (Joined H ∧ Triples e H ∧ Deficit e H k ∧ #H = 82 + 55*k) ↔
      ∃ Z g, Disjoint Z (points e) ∧ Layout Z g k ∧ H = pack e Z g := by
  rw [← classify]
  exact ⟨fun v => at_minimum v.1 v.2.1 v.2.2.1 h v.2.2.2,
    fun r => ⟨r.closed,r.triples,r.limit,r.size⟩⟩


end Frankl.TwoTriples
