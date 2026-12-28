module

public import Frankl.ShadowLift

/-!
# A sequence of products passing the internal shadow test
-/

@[expose] public section
namespace Frankl.Avoidance
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability SixTail StoppedFibre

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Increasing families already force each active coordinate to be abundant. -/
theorem half (h : High V P) (u : i ∈ V) :
    #P ≤ 2*#(P.filter fun X => i ∈ X) := by
  let D := P.filter fun X => i ∈ X
  have c : P ⊆ D ∪ D.image (fun X => X.erase i) := by
    intro X x
    by_cases t : i ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨x,t⟩)
    have v : insert i X ∈ P := h.2 _ x _ (insert_subset u (mem_powerset.mp (h.1 x)))
      (subset_insert ..)
    exact mem_union_right _ (mem_image.mpr
      ⟨insert i X,mem_filter.mpr ⟨v,mem_insert_self ..⟩,erase_insert t⟩)
  rw [two_mul]
  exact (card_le_card c).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem density (h : High V P) (r : Reduces P) (v : V.Nonempty) :
    3*#P < 2^#V := by
  obtain ⟨i,u,k⟩ := (usable P).mp r V v
  have d := half h u
  have c : (P.filter fun X => i ∈ X) ⊆ upper P V i := by
    intro X x
    obtain ⟨y,z⟩ := mem_filter.mp x
    exact mem_filter.mpr ⟨h.1 y,X,y,z,Subset.rfl⟩
  have g := card_le_card c
  omega

theorem strict_increasing (h : High V P) (r : Reduces P) (v : V.Nonempty)
    (p : 0 < #P) : thirdRate < gap P := by
  apply ClassAverage.strict h.1 h.closed _ p
  rw [h.full]
  exact (density h r v).le

def ProductData (r t b : ℕ) (P Q : CubeFamily ℕ) : Prop :=
  High (range (r+t)) P ∧ High (range (r+t)) Q ∧ Q ⊆ P ∧ Reduces Q ∧
  #P = 2^t*b ∧ #Q+b = #P ∧ 3*#P < 2^(r+t) ∧
  2*mass P = (r+t+2:ℝ)*#P ∧ 2*mass Q = (r+t+2:ℝ)*#Q+t*b

variable {r t b : ℕ} {D L : CubeFamily ℕ}

lemma start (h : Model (range r) D) : ProductData r 0 (#D) D ∅ := by
  obtain ⟨p,x,y⟩ := h
  rw [card_range] at x y
  exact ⟨p,empty_high _,empty_subset _,reduce_empty,by simp,by simp,by rw [Nat.add_zero]; omega,
    by simpa using y,by simp [mass]⟩



lemma grow (h : ProductData r t b D L) :
    ProductData r (t+1) b (stack (r+t) D D) (stack (r+t) L D) := by
  obtain ⟨p,q,s,k,d,l,u,e,f⟩ := h
  have hi : r+t ∉ range (r+t) := by simp
  have g := High.build hi p p Subset.rfl
  have v := High.build hi q p s
  rw [← range_add_one,add_assoc] at g v
  have o := adjoin hi q.1 p.1 k (by rwa [p.full,card_range])
  refine ⟨g,v,union_subset_union s Subset.rfl,o,?_,?_,?_,?_,?_⟩
  · rw [stack_size hi p.1 p.1,d,pow_succ]
    ring
  · rw [stack_size hi p.1 p.1,stack_size hi q.1 p.1]
    omega
  · rw [stack_size hi p.1 p.1,← add_assoc,pow_succ]
    omega
  · rw [mass_stack hi p.1 p.1,stack_size hi p.1 p.1]
    push_cast
    linarith only [e]
  rw [mass_stack hi q.1 p.1,stack_size hi q.1 p.1]
  have eq : (#L:ℝ)+b = #D := by exact_mod_cast l
  push_cast
  linarith only [e,f,eq]

theorem products (h : Model (range r) D) (t : ℕ) :
    ∃ P Q : CubeFamily ℕ, ProductData r t (#D) P Q := by
  induction t with
  | zero => exact ⟨_,_,start h⟩
  | succ t ih =>
    obtain ⟨P,Q,g⟩ := ih
    exact ⟨_,_,grow g⟩


end Frankl.Avoidance
