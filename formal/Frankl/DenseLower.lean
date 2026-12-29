module

public import Frankl.DenseUpper

/-!
# Growing the lower face while retaining a fixed element
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r t b : ℕ} {D L : CubeFamily ℕ} {u : ℕ}

lemma keep (a : ∀ X ∈ A, j ∈ X) (b : ∀ X ∈ B, j ∈ X) (i : α) :
    ∀ X ∈ stack i A B, j ∈ X := by
  intro X x
  rcases mem_union.mp x with z|z
  · exact a X z
  obtain ⟨Y,y,rfl⟩ := mem_image.mp z
  exact mem_insert_of_mem (b Y y)

lemma fixed_product (h : Model (range r) D) (e : ∀ X ∈ D, u ∈ X) (t : ℕ) :
    ∃ P Q : CubeFamily ℕ, ProductData r t #D P Q ∧ (∀ X ∈ P, u ∈ X) ∧
      ∀ X ∈ Q, u ∈ X := by
  induction t with
  | zero => exact ⟨D,∅,start h,e,by simp⟩
  | succ t ih =>
    obtain ⟨P,Q,d,p,q⟩ := ih
    exact ⟨_,_,grow d,keep p p _,keep q p _⟩

lemma fixed_model (v : Even t) :
    ∃ D : CubeFamily ℕ, Model (range (t+2)) D ∧ ∀ X ∈ D, t+1 ∈ X := by
  obtain ⟨k,q⟩ := v
  obtain ⟨P,h⟩ := any_model k (range t) (by rw [card_range];omega)
  rw [range_add_one,range_add_one]
  refine ⟨_,h.extend (by simp) (by simp),?_⟩
  intro X x
  obtain ⟨Y,_,rfl⟩ := mem_image.mp ((mem_union.mp x).resolve_left (notMem_empty _))
  exact mem_insert_self ..

lemma lower_stats (d : ProductData (t+2) t b D L) (g : 3*b+1=2^(t+2))
    (e : ∀ X ∈ L, t+1 ∈ X) {j : ℕ} (f : j ∉ range (t+2+t)) :
    let V := insert j (range (t+2+t))
    let A := stack j L L
    Good V A ∧ (∀ X ∈ A, t+1 ∈ X) ∧
      3*#A+10*2^t = 8*2^(2*t)+2 ∧
      3*(2*AverageGap.mass A-(2*(t:ℝ)+3)*#A)+2*t = 6*#A + 8*t*2^t := by
  have l := d.2.1
  have z : Good (range (t+2+t)) L :=
    ⟨l.1,l.closed,d.2.2.2.1,fun q => notMem_empty _ (e _ q)⟩
  refine ⟨z.free f,keep e e j,?_⟩
  obtain ⟨_,_,_,_,p,c,_,_,w⟩ := d
  rw [stack_size f l.1 l.1,mass_stack f l.1 l.1]
  have k : 3*b+1=4*2^t := by rw [g,pow_add];ring
  constructor
  · rw [two_mul,pow_add]
    nlinarith only [p,c,k,congrArg (fun z => z*2^t) k]
  have q : 3*(b:ℝ)+1=4*2^t := by exact_mod_cast k
  push_cast at w ⊢
  linarith only [w,congrArg (fun z => z*(t:ℝ)) q]

end Frankl.DenseLimit
