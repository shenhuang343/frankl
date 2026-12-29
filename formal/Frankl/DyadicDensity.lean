module

public import Frankl.DenseProfile

/-!
# Exact mean size infima at and above the specified densities
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


theorem near (k m : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ (V : Finset ℕ) (P : CubeFamily ℕ), Good V P ∧ 2 ≤ #P ∧ m < #P ∧
      (#P:ℝ) = density k*2^#V ∧ (∃ i, #P < 2*degree P i) ∧
      ClassAverage.gap P < shape (1/density k)+ε := by
  obtain ⟨p,h⟩ := exists_nat_gt (max ((m:ℝ)+k+6) (2/ε))
  obtain ⟨q,z⟩ := max_lt_iff.mp h
  have f : m+k+6 < p := by exact_mod_cast q
  let t := 2*p
  let r := t-k
  have a : t=k+r := by unfold r t;omega
  have l : 4 ≤ t := by unfold t;omega
  have b : t+6 ≤ 2*r := by unfold r t;omega
  obtain ⟨V,P,g⟩ := exact_examples a b (even_two_mul p)
  have u := (g.plenty a).2
  have x : m < t := by unfold t;omega
  refine ⟨V,P,g.toGood,by omega,x.trans_le u,g.fraction a,g.frequent,?_⟩
  have y : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have v : 2/ε < t := z.trans_le (by exact_mod_cast (show p ≤ t by unfold t;omega))
  have s : 2*(t:ℝ)/2^t ≤ 2/t := by
    rw [div_le_div_iff₀ (by positivity) y]
    linarith only [spare l]
  have w : (2:ℝ)/t < ε :=
    (div_lt_iff₀ y).mpr (by rw [mul_comm];exact (div_lt_iff₀ e).mp v)
  linarith only [g.rate a l,s,w]

/-- With exact = true, the size must be exactly the stated fraction of the cube.
Otherwise this fraction serves as a lower bound. -/
def values (k m : ℕ) (exact : Bool) : Set ℝ :=
  {z | ∃ (V : Finset ℕ) (P : CubeFamily ℕ), P ⊆ V.powerset ∧ Joined P ∧ Reduces P ∧
    2 ≤ #P ∧ m ≤ #P ∧ density k*2^#V ≤ #P ∧
    (exact = true → (#P:ℝ) = density k*2^#V) ∧ ClassAverage.gap P = z}

theorem sharp (k m : ℕ) (exact : Bool) :
    IsGLB (values k m exact) (shape (1/density k)) ∧
      shape (1/density k) ∉ values k m exact := by
  have f (x) (p : x ∈ values k m exact) : shape (1/density k) < x := by
    obtain ⟨V,P,g,c,r,a,_,d,_,rfl⟩ := p
    exact strict_lower c r g a k d
  refine ⟨⟨fun x h => (f x h).le,?_⟩,fun h => lt_irrefl _ (f _ h)⟩
  intro x g
  by_contra! t
  obtain ⟨V,P,h,u,l,d,_,w⟩ := near k m (sub_pos.mpr t)
  have z := g (show ClassAverage.gap P ∈ values k m exact from
    ⟨V,P,h.fit,h.closed,h.pass,u,l.le,d.ge,fun _ => d,rfl⟩)
  linarith only [z,w]

theorem optimal (k m : ℕ) (exact : Bool) :
    sInf (values k m exact) = 2-1/(3*density k)+lg (1/density k)/2 := by
  rw [(sharp k m exact).1.sInf_eq,shape]
  ring

theorem five_sixteenths (m : ℕ) (exact : Bool) :
    sInf (values 0 m exact) = 14/15+lg (16/5)/2 := by
  rw [optimal,density_first,show (1:ℝ)/(5/16) = 16/5 by norm_num]
  ring

end Frankl.DenseLimit
