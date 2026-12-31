module

public import Frankl.ThirtyOneFaces

/-!
# Counts for the price of each column on a tested face
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

lemma PairOfFaces.charge (p : P ⊆ V.powerset) (hi : i ∈ V) (v : PairOfFaces V P i A C)
    (j : α) (ne : fee V P j ≠ 23/24) (D : CubeFamily α) :
    (7*((#(col A j):ℝ)+#(col C j))+17*((#(coverAt (V.erase i) A j):ℝ)+
        #(coverAt (V.erase i) A j \ D)+#(other V P i D j)))/12 ≤
      (fee V P j-1/48)*2^#(V.erase i) := by
  have a := (Nat.cast_le (α:=ℝ)).mpr (v.occurrences p hi j)
  have b := (Nat.cast_le (α:=ℝ)).mpr (v.closures hi j D)
  push_cast at a b
  have z : fee V P j = (7*fraction V P j+17*upperPart V P j)/12+1/48 :=
    (min_choice _ _).resolve_left ne
  rw [z,add_sub_cancel_right,fraction,upperPart,size_erase hi]
  field_simp
  linarith only [a,b]

lemma Sample.gives (p : Sample V P) (hi : i ∈ V)
    (d : lifted V P i ⊆ D) (r : Rising (V.erase i) D) (f : D ⊆ (V.erase i).powerset) :
    let A := face₀ (V.erase i) P
    let C := face₁ i (V.erase i) P
    Counts (V.erase i) A C D (lifted V P i) (coverAt (V.erase i) A)
      (other V P i D) (fee V P) (fee V P i) := by
  have v : PairOfFaces V P i (face₀ (V.erase i) P) (face₁ i (V.erase i) P) :=
    ⟨Subset.rfl,Subset.rfl⟩
  dsimp only
  refine ⟨v.lower p hi,v.upper p.fit hi d r,f,p.count hi,?_,p.own hi,min_le_left ..,
    fun _ y => p.floor (mem_of_mem_erase y),fun j _ y => v.charge p.fit hi j y D⟩
  rw [face_one p.fit hi]
  have b : (31:ℝ)*2^#(V.erase i) ≤ 128*#(col P i) := by exact_mod_cast p.column hi
  linarith only [b]


end Frankl.NearQuarter
