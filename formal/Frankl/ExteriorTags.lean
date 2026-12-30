module

public import Frankl.ExteriorMiddle

/-!
# Converting a frequency bound into bounds on outside tags
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

lemma decode (h : On A U n t) (s : U ⊆ Z) :
    project U (insert Z (encode Z U A)) = A := by
  ext X
  constructor
  · intro x
    obtain ⟨Y,y,rfl⟩ := mem_image.mp x
    rcases mem_insert.mp y with rfl|y
    · rw [inter_eq_right.mpr s]
      exact h.top
    obtain ⟨T,u,rfl⟩ := mem_image.mp y
    have v := mem_of_mem_erase u
    rw [on_block Z (mem_powerset.mp (h.fit v))]
    exact v
  intro x
  by_cases w : X = U
  · exact mem_image.mpr ⟨Z,mem_insert_self ..,(inter_eq_right.mpr s).trans w.symm⟩
  exact mem_image.mpr ⟨_,mem_insert_of_mem (mem_image.mpr ⟨X,mem_erase.mpr ⟨w,x⟩,rfl⟩),
    on_block Z (mem_powerset.mp (h.fit x))⟩

structure Suitable (Z U : Finset α) (A : CubeFamily α) (k t c : ℕ) : Prop extends Varies Z U A where
  enough : ∀ i ∈ U, 10*(k+2) ≤ c*holes A i + 10*t

lemma encode_bound (h : On A U n t) (s : U ⊆ Z) (v : #U < #Z) :
    Varies Z U (encode Z U A) ∧ #(encode Z U A) = n-1 ∧
    ∀ i ∈ U, n ≤ holes (encode Z U A) i + t := by
  obtain ⟨a,b⟩ := encode_valid s v h.fit h.closed h.top
  refine ⟨a,b.trans (by rw [h.size]),?_⟩
  intro j u
  have d := tag_holes a s u
  rw [decode h s] at d
  have p := split A j
  have q := h.bound j
  have y := h.size
  omega

lemma wing_tags (h : On A U (k+2) t) (s : U ⊆ Z) (v : #U < #Z) :
    Suitable Z U (encode Z U A) k t 10 ∧ #(encode Z U A) = k+1 := by
  obtain ⟨a,b,d⟩ := encode_bound h s v
  exact ⟨⟨a,fun i u => by have := d i u;omega⟩,by omega⟩

lemma middle_tags (h : On A U (5*k+7) (middle_cap k t)) (s : U ⊆ Z) (v : #U < #Z) :
    Suitable Z U (encode Z U A) k t 7 ∧ #(encode Z U A) = 5*k+6 := by
  obtain ⟨a,b,d⟩ := encode_bound h s v
  refine ⟨⟨a,?_⟩,by omega⟩
  intro i u
  have q := d i u
  unfold middle_cap at q
  omega


end Frankl.Exterior
