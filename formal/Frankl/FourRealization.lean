module

public import Frankl.CyclicComponent

/-!
# Connected linear systems with prescribed local counts at arbitrary scale
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

structure Realization (q : Index) (V : Finset α) (P : CubeFamily α) where
  mark : α → Cell
  kind : Finset α → Cell
  points : ∀ x ∈ V, Profile (P.filter (x ∈ ·)) kind
    (q.deg (mark x)) (q.t (mark x)) (q.w (mark x))
  edges : ∀ X ∈ P, Profile X mark q.k (q.h+digit (kind X).1) (q.h+digit (kind X).2)
  inhabited : V.Nonempty
  fit : P ⊆ V.powerset
  connected : Connected V P
  linear : SimpleLinks V P

variable {q : Index}

set_option synthInstance.maxSize 4096 in
theorem Realization.exists (a : Good q) (m : ℕ) [NeZero m] :
    ∃ (α : Type) (_ : DecidableEq α) (_ : Infinite α) (V : Finset α) (P : CubeFamily α),
      m ≤ #V ∧ Nonempty (Realization q V P) := by
  obtain ⟨p⟩ := a.pattern
  obtain ⟨x⟩ := a.point_exists
  let _ : Nonempty (Labels q.n) := ⟨x⟩
  let U := Place (Labels q.n) (Positions q.count) m
  have n : ((p.system m).biUnion id).Nonempty := ⟨_,p.used a x 0⟩
  obtain ⟨V,b,v,z,c⟩ := component n
  refine ⟨U,inferInstance,inferInstance,V,part (p.system m) V,p.large a b z v,
    ⟨⟨fun y => p.mark y.1,p.label,?_,?_,v,part_fit ..,c,
      p.linear _ (filter_subset ..)⟩⟩⟩
  · intro i hi
    rw [z.same hi]
    obtain ⟨y,g,l⟩ := i
    have h : l=0 := p.on_ground (b hi)
    subst l
    exact p.point_profile a y g
  intro X hx
  exact p.line_profile a (mem_filter.mp hx).1

omit [DecidableEq α] in
lemma Profile.affine_sum {f : α → Cell} {d t w : ℝ} (p : Profile X f d t w)
    (b c e : ℝ) :
    (∑ i ∈ X, (b+c*digit (f i).1+e*digit (f i).2))=d*b+c*t+e*w := by
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,
    p.first,p.second,p.size]

lemma Realization.uniform (u : Realization q V P) {r : ℕ}
    (g : q.k = (r:ℝ)+1) : Uniform P r := by
  intro X hx
  exact_mod_cast ((u.edges X hx).size.trans g)

end Frankl.FourLevels
