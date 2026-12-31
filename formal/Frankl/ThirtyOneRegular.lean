module

public import Frankl.ThirtyOneAssign

/-!
# Regular and pair bounds with a capped price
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

variable (p : Allocated V j g q L B₀ μ A₀ U₀ h d e s T x m l)
include p

lemma Allocated.main_change : A₀ j = B₀ j ∨ A₀ j ≤ -(5/64) := by
  by_cases y : q j = 23/24
  · exact Or.inr (p.closed y)
  rw [p.main,ite_eq_right y]
  rcases max_choice (-(17/96)) (B₀ j) with e|e
  · right
    rw [e]
    norm_num
  exact Or.inl e

lemma Allocated.change (hi : i ∈ V) : A₀ i ≤ L i ∨ A₀ i ≤ -(5/64) := by
  by_cases a : i = j
  · subst i
    exact p.main_change.imp_left (fun e => e.le.trans (p.rebate _ hi))
  have o := mem_erase.mpr ⟨a,hi⟩
  by_cases y : q i = 23/24
  · exact Or.inr (by linarith only [(p.tail o y).1])
  left
  rw [p.other i o,ite_eq_right y]
  exact p.rebate i hi

lemma Allocated.z_bound (hi : i ∈ V) : A₀ i ≤ 31/64-h+m := by
  rcases p.change hi with a|a
  · exact a.trans (p.mass i hi)
  linarith only [a,p.small]

lemma Allocated.full_series : Series V A₀ 4 (h-m-15/64) :=
  original_series p.series (by linarith only [p.rich]) (by ring)
    (fun _ t => p.z_bound t) (fun _ t => p.change t)

lemma Allocated.r_bound (hi : i ∈ V) : A₀ i ≤ h-m-15/64 :=
  p.full_series.one (by decide) hi

theorem Allocated.regular : Regular V A₀ h (m-1/64) := by
  have a : h-(m-1/64)-1/4 = h-m-15/64 := by ring
  have b : 1/2-h+(m-1/64) = 31/64-h+m := by ring
  exact ⟨by rw [a]; exact p.full_series,by rw [b]; exact fun _ y => p.z_bound y,
    by linarith only [p.rich],by rw [b]; exact p.small⟩

theorem Allocated.lower_pair (hi : i ∈ V.erase j) :
    A₀ j+A₀ i ≤ -29*(31/64-h+m)/18 + 65/288 + 17*(h-(d+g i)/2)/12 := by
  have o := p.base.pairwise i hi
  have a := p.base.largest i (mem_of_mem_erase hi)
  have b := p.base.drange.2.1
  by_cases u : q i = 23/24
  · obtain ⟨e,y|y⟩ := p.tail hi u <;>
      linarith only [p.r_bound p.here,e,y,p.rich,a,b]
  have v := p.r_bound (mem_of_mem_erase hi)
  rw [p.other i hi,ite_eq_right u] at v ⊢
  rw [p.main]
  by_cases x : q j = 23/24
  · rw [ite_eq_left x]
    rcases max_choice (-(17/96)) (d-29/64) with z|z <;>
      rw [z] <;> linarith only [o,a,b,p.rich,v]
  rw [ite_eq_right x]
  rcases max_choice (-(17/96)) (B₀ j) with z|z
  · rw [z]
    linarith only [a,b,p.rich,v]
  rw [z]
  exact p.paired i hi


end Frankl.NearQuarter
