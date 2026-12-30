module

public import Frankl.OverlapUnpack

/-!
# Every admissible layout gives an equality case
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α}

lemma Layout.base (r : Layout Z g k) (s : Disjoint Z (points e)) :
    part e (pack e Z g) ∅ = core := r.unpack s (base_block ..)

lemma Layout.full (r : Layout Z g k) (s : Disjoint Z (points e)) :
    part e (pack e Z g) Z = cube := r.unpack s (top_block ..)

lemma Layout.ordinary (r : Layout Z g k) (s : Disjoint Z (points e))
    (x : X ∈ others e (pack e Z g) Z) :
    choices (part e (pack e Z g) X) ∧ X ∈ g (part e (pack e Z g) X) := by
  obtain ⟨u,v,w⟩ := mem_others.mp x
  obtain ⟨B,b⟩ := r.exists_block s w
  rw [r.unpack s b]
  exact ((mem_blocks.mp b).resolve_left (fun y => v y.1)).resolve_left (fun y => u y.1)

lemma Layout.pattern (r : Layout Z g k) (s : Disjoint Z (points e)) :
    Pattern e (pack e Z g) Z := ⟨r.base s,r.full s,fun _ x => (r.ordinary s x).1⟩

lemma Layout.group_eq (r : Layout Z g k) (s : Disjoint Z (points e)) (b : choices B) :
    group e (pack e Z g) Z B = g B := by
  ext X
  rw [mem_group]
  constructor
  · rintro ⟨x,h⟩
    exact h ▸ (r.ordinary s x).2
  intro x
  have d := r.unpack s (regular_block Z b x)
  have y := r.valid _ b
  have z : X ∈ tags e (pack e Z g) := active_part.mpr ⟨∅,by rw [d];exact b.empty⟩
  exact ⟨mem_others.mpr ⟨fun u => y.upper (u ▸ x),fun u => y.lower (u ▸ x),z⟩,d⟩

lemma Layout.counts (r : Layout Z g k) (s : Disjoint Z (points e)) :
    Counts e (pack e Z g) Z k := by
  have h (B) (b : choices B) : #(group e (pack e Z g) Z B) = runs k B := by
    rw [r.group_eq s b,r.count B b]
  refine ⟨?_,?_,?_⟩
  · simpa [runs] using h middle (.inl rfl)
  · simpa [runs,show wingL ≠ middle by decide] using h wingL (.inr (.inl rfl))
  simpa [runs,show wingR ≠ middle by decide] using h wingR (.inr (.inr rfl))

theorem Layout.attains (r : Layout Z g k) (s : Disjoint Z (points e)) :
    Extremal e (pack e Z g) k := (r.pattern s).extremal (r.counts s) (r.joined e)


end Frankl.TwoTriples
