module

public import Frankl.DenseError

/-!
# The infimum for sufficiently dense families passing the internal test
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


theorem sequence (m : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ (V : Finset ℕ) (P : CubeFamily ℕ), Good V P ∧ 6 ≤ #V ∧
      (2:ℝ)^#V ≤ 37/10*#P ∧ (#P:ℝ) < 5/16*2^#V ∧ m < #P ∧
      (∃ i, #P < 2*degree P i) ∧ ClassAverage.gap P < target/2+ε := by
  obtain ⟨k,h⟩ := exists_nat_gt (max ((m:ℝ)+4) (1/ε))
  obtain ⟨g,f⟩ := max_lt_iff.mp h
  let t := 2*k
  have z : m+4 < k := by exact_mod_cast g
  have s : 4 ≤ t := by unfold t;omega
  have p : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have a : 1/ε < t := f.trans_le (by exact_mod_cast (show k ≤ t by unfold t;omega))
  have v : (t:ℝ)/2^t ≤ 1/t := by
    rw [div_le_div_iff₀ (by positivity) p]
    linarith only [spare s]
  have y : (1:ℝ)/t < ε :=
    (div_lt_iff₀ p).mpr (by rw [mul_comm];exact (div_lt_iff₀ e).mp a)
  obtain ⟨V,P,d⟩ := examples (even_two_mul k)
  obtain ⟨l,w,b⟩ := d.parameters s
  have u := d.dim
  refine ⟨V,P,d.toGood,by omega,w,b,?_,d.frequent s,?_⟩
  · unfold t at *
    omega
  linarith only [d.rate s,v,y]

def denseValues (m : ℕ) : Set ℝ :=
  {z | ∃ (V : Finset ℕ) (P : CubeFamily ℕ), P ⊆ V.powerset ∧ Joined P ∧ Reduces P ∧
    6 ≤ #V ∧ (2:ℝ)^#V ≤ 37/10*#P ∧ m ≤ #P ∧ ClassAverage.gap P = z}

theorem ceiling (m : ℕ) {x : ℝ} (g : x ∈ lowerBounds (denseValues m)) :
    x ≤ target/2 := by
  by_contra! t
  obtain ⟨V,P,p,s,k,_,u,_,a⟩ := sequence m (sub_pos.mpr t)
  have e := g (show ClassAverage.gap P ∈ denseValues m from
    ⟨V,P,p.fit,p.closed,p.pass,s,k,u.le,rfl⟩)
  linarith only [a,e]

theorem dense_glb (rule : SmallFirst ℕ) (m : ℕ) :
    IsGLB (denseValues m) (target/2) := by
  refine ⟨?_,fun _ => ceiling m⟩
  rintro _ ⟨V,P,p,c,r,s,k,_,rfl⟩
  exact (first_band rule c r p s k).le

theorem dense_infimum (rule : SmallFirst ℕ) (m : ℕ) :
    sInf (denseValues m) = 14/15+lg (16/5)/2 := by
  rw [(dense_glb rule m).sInf_eq,target]
  ring

end Frankl.DenseLimit
