module

public import Frankl.ThirtyOneCenter

/-!
# Using the attained second largest direction and both section profiles
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC PairFC PairGrid PairLimit PairClosure

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}

structure Shape (V : Finset α) (j : α) (g : α → ℝ) (h d e s T : ℝ)
    : Prop extends Peak V j g d e s where
  base : Geometry V j g h d (min d (1/2-d)) s T
  attained : ∃ i ∈ V.erase j, g i = e
  harris : ∀ r : ℝ, r = max h (1-h)-d →
    5*h*(1-h)+d*d+r*(2*e-r) ≤ s+4*T
  side : (s+d)/4-h*(1-h) ≤ s/2+T-2*h*(1-h) ∧
    s/2-5*h*(1-h)/4+d*d/4-3*(s-d)/20-(s-d)*(s-d)/30 ≤ s/2+T-2*h*(1-h)
  center : ∃ x y, Admissible (h-d) x ∧ Admissible (h+d) y ∧
    s = d+(x+y)/2 ∧ (11/24 ≤ h+d → h+d ≤ 13/24 → min (5/8) (3/2-4*d) ≤ y)

theorem find_shape (p : Cut V D) (n : 6 ≤ #V) :
    ∃ j d e, Shape V j (QuarterFC.direction V D) (QuarterFC.level V D)
      d e (rim V D) (square V D) := by
  obtain ⟨j,d,b,s,T,a⟩ := find_geometry p.fit p.rises n
  have h := a.here
  have c := a.cut
  have q := a.full.symm.trans (entries V D)
  have z := a.second.symm.trans (entries_sq V D)
  have r := a.head
  subst b s T d
  obtain ⟨i,o,f⟩ := exists_max_image (V.erase j) (QuarterFC.direction V D)
    (card_pos.mp (by rw [card_erase_of_mem h]; omega))
  refine ⟨j,_,_,⟨n,h,rfl,a.pos _ (mem_of_mem_erase o),a.pos,f,a.full⟩,a,⟨i,o,rfl⟩,
    ?_,side_energies p h,cut_sides p h n a.largest⟩
  rintro _ rfl
  exact two_energy p h o

variable (p : Shape V j g h d e s T)
include p

lemma Shape.ranges : e ≤ d ∧ d+e ≤ 1/2 ∧ e ≤ s-d := by
  obtain ⟨i,o,rfl⟩ := p.attained
  refine ⟨p.base.largest _ (mem_of_mem_erase o),p.base.pairwise i o,?_⟩
  rw [← p.rest_weight.total]
  exact single_le_sum p.rest_weight.pos o

lemma Shape.squares : d*d+e*e ≤ T ∧ T ≤ d*d+(s-d)*e := by
  obtain ⟨i,o,rfl⟩ := p.attained
  have r := p.base.second.symm
  rw [← sum_erase_add _ _ p.here,p.head] at r
  rw [r,sq d,add_comm _ (d*d)]
  constructor
  · have v := single_le_sum (s:=V.erase j) (f:=fun i => (g i)^2) (fun i _ => sq_nonneg _) o
    linarith only [v]
  apply add_le_add_right
  rw [← p.rest_weight.total,sum_mul]
  exact sum_le_sum fun k hk => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (p.rest k hk) (p.rest_weight.pos _ hk)


end Frankl.NearQuarter
