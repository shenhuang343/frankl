module

public import Frankl.SliceCosts

/-!
# The minimum incoming capacity per vertex is additive on products
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {s t u : ℝ}

/-- A cut rate attained by a nonempty increasing subfamily. -/
structure Minimum (V : Finset α) (A : CubeFamily α) (q : α → ℝ) (s : ℝ) : Prop where
  pays : SingleFace.Pays V q s A
  attained : ∃ H ⊆ A, Rising V H ∧ H.Nonempty ∧ score V q H = s * #H

theorem exists_minimum (a : A ⊆ V.powerset) (p : Rising V A) (b : A.Nonempty) (q : α → ℝ) :
    ∃ s : ℝ, Minimum V A q s := by
  classical
  let L := A.powerset.filter fun H => Rising V H ∧ H.Nonempty
  have z : A ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,p,b⟩
  obtain ⟨H,h,k⟩ := exists_min_image L (fun H => score V q H / #H) ⟨A,z⟩
  obtain ⟨x,y,r⟩ := mem_filter.mp h
  have g : (0:ℝ) < #H := by exact_mod_cast card_pos.mpr r
  refine ⟨_,?_,H,mem_powerset.mp x,y,r,(div_mul_cancel₀ _ g.ne').symm⟩
  intro K u v
  rw [cost_eq (u.trans a) v]
  by_cases t : K.Nonempty
  · have l := k K (mem_filter.mpr ⟨mem_powerset.mpr u,v,t⟩)
    exact (le_div_iff₀ (by exact_mod_cast card_pos.mpr t : (0:ℝ) < #K)).mp l
  rw [not_nonempty_iff_eq_empty.mp t]
  simp [score,mark]

theorem Minimum.bound (m : Minimum V A q s) (a : A ⊆ V.powerset) :
    SingleFace.Pays V q t A ↔ t ≤ s := by
  constructor
  · intro p
    obtain ⟨H,h,r,f,k⟩ := m.attained
    have y := p H h r
    rw [cost_eq (h.trans a) r,k] at y
    exact le_of_mul_le_mul_right y (by exact_mod_cast card_pos.mpr f : (0:ℝ) < #H)
  exact fun e H h r => (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)).trans (m.pays H h r)

theorem product_minimum (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset)
    (p : Minimum V A q s) (o : Minimum W B q t) :
    Minimum (V ∪ W) (box A B) q (s+t) := by
  obtain ⟨H,h,r,⟨X,x⟩,k⟩ := p.attained
  obtain ⟨K,l,f,⟨Y,y⟩,g⟩ := o.attained
  refine ⟨sum_pays d a b p.pays o.pays,box H K,sub_box h l,product_rising r f,
    ⟨X ∪ Y,box_intro x y⟩,?_⟩
  rw [box_score d (h.trans a) (l.trans b),k,g,box_card d (h.trans a) (l.trans b),Nat.cast_mul]
  ring

theorem split_route (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset)
    (p : Rising V A) (o : Rising W B) (f : A.Nonempty) (g : B.Nonempty) (w : 0 ≤ q) :
    Route (V ∪ W) q u (box A B) ↔
      ∃ s t : ℝ, Route V q s A ∧ Route W q t B ∧ u ≤ s+t := by
  simp only [route_iff w (box_fit a b) (product_rising p o),route_iff w a p,route_iff w b o]
  obtain ⟨s,y⟩ := exists_minimum a p f q
  obtain ⟨t,z⟩ := exists_minimum b o g q
  rw [(product_minimum d a b y z).bound (box_fit a b)]
  constructor
  · exact fun h => ⟨s,t,y.pays,z.pays,h⟩
  rintro ⟨_,_,j,k,l⟩
  exact l.trans (add_le_add ((y.bound a).mp j) ((z.bound b).mp k))

end Frankl.FactorCosts
