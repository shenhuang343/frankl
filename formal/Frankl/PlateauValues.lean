module

public import Frankl.GapPlateau

/-!
# Sharp constants across whole intervals of minimum densities
-/

@[expose] public section
namespace Frankl.SharpGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def rangeValues (m : ℕ) (x : ℝ) : Set ℝ :=
  {z | ∃ (V : Finset ℕ) (P : CubeFamily ℕ), P ⊆ V.powerset ∧ Joined P ∧ Reduces P ∧
    10 ≤ #P ∧ m ≤ #P ∧ x*2^#V ≤ #P ∧ ClassAverage.gap P = z}

variable {x : ℝ}

theorem best (k m : ℕ) (a : threshold k ≤ x) (b : x ≤ density k) :
    IsGLB (rangeValues m x) (shape (1/density k)) ∧
      shape (1/density k) ∉ rangeValues m x := by
  have h (z) (q : z ∈ rangeValues m x) : shape (1/density k) < z := by
    obtain ⟨V,P,p,c,r,u,_,v,rfl⟩ := q
    have d := counts c r V (by rwa [inter_eq_left.mpr p])
    exact SharpGap.plateau c r p d k
      ((mul_le_mul_of_nonneg_right a (by positivity)).trans v)
  refine ⟨⟨fun z l => (h z l).le,?_⟩,fun e => lt_irrefl _ (h _ e)⟩
  intro z l
  by_contra! f
  obtain ⟨V,P,g,_,u,v,_,w⟩ := near k (m+10) (sub_pos.mpr f)
  have t := l (show ClassAverage.gap P ∈ rangeValues m x from
    ⟨V,P,g.fit,g.closed,g.pass,by omega,by omega,
      v.symm ▸ (mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 2^#V by positivity)),rfl⟩)
  linarith only [w,t]

theorem plateaus (k m : ℕ) (a : threshold k ≤ x) (b : x ≤ density k) :
    sInf (rangeValues m x) = 2-1/(3*density k)+lg (1/density k)/2 := by
  rw [(best k m a b).1.sInf_eq,shape]
  ring

theorem first_plateau (m : ℕ) (a : 10/37 ≤ x) (b : x ≤ 5/16) :
    sInf (rangeValues m x) = 14/15+lg (16/5)/2 := by
  have e := plateaus 0 m a (by rwa [density_first])
  rw [density_first,show (1:ℝ)/(5/16) = 16/5 by norm_num] at e
  linarith only [e]

theorem first_band (cl : Joined P) (r : Reduces P) (a : P ⊆ V.powerset) (s : 6 ≤ #V)
    (hi : (2:ℝ)^#V ≤ 37/10*#P) : DenseLimit.target/2 < ClassAverage.gap P := by
  have u := SharpGap.plateau cl r a s 0 (by rw [threshold];linarith only [hi])
  rw [shape,density_first,show (1:ℝ)/(5/16) = 16/5 by norm_num] at u
  unfold DenseLimit.target
  linarith only [u]

theorem improved (m : ℕ) :
    sInf (denseValues m) = 14/15+lg (16/5)/2 := by
  have h : IsGLB (denseValues m) (DenseLimit.target/2) := by
    refine ⟨?_,fun _ => ceiling m⟩
    rintro _ ⟨V,P,p,c,r,s,k,_,rfl⟩
    exact (SharpGap.first_band c r p s k).le
  rw [h.sInf_eq,DenseLimit.target]
  ring


end Frankl.SharpGap
