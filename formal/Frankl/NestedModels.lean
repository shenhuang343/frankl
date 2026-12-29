module

public import Frankl.FillUpper

/-!
# Two nested increasing families with prescribed sizes and equal mean excess
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Segment (W : Finset α) (E : CubeFamily α) (r : ℕ) : Prop where
  high : High W E
  count : 3*#E+2^(2*r)=2^#W
  sum : 2*AverageGap.mass E = (#W+2:ℝ)*#E

variable {E D : CubeFamily α} {r k : ℕ}

lemma Segment.extend (h : Segment V E r) (hi : i ∉ V) (hj : j ∉ insert i V) :
    Segment (insert j (insert i V)) (stack j ∅ (stack i E V.powerset)) r := by
  obtain ⟨p,v,e⟩ := h
  have a := High.build hi p (all_high V) p.1
  have b := stack_size hi p.1 (all_high V).1
  rw [card_powerset] at b
  refine ⟨High.build hj (empty_high _) a (empty_subset _),?_,?_⟩
  · rw [stack_size hj (empty_high _).1 a.1,b,card_empty,card_insert_of_notMem hj,
      card_insert_of_notMem hi,pow_succ,pow_succ]
    omega
  rw [mass_stack hj (empty_high _).1 a.1,stack_size hj (empty_high _).1 a.1,b,
    mass_stack hi p.1 (all_high V).1,card_empty,card_powerset,card_insert_of_notMem hj,
    card_insert_of_notMem hi,show AverageGap.mass (∅ : CubeFamily α) = 0 by
      simp [AverageGap.mass]]
  push_cast
  linarith only [e,mass_full V]

theorem nested_models (k r : ℕ) (W : Finset α) (p : #W=2*(k+r)) :
    ∃ D E, Model W D ∧ Segment W E r ∧ E ⊆ D := by
  induction k generalizing W with
  | zero =>
    rw [zero_add] at p
    obtain ⟨D,d⟩ := any_model r W p
    exact ⟨D,∅,d,⟨empty_high _,by simp [p],by simp [AverageGap.mass]⟩,empty_subset _⟩
  | succ k ih =>
    obtain ⟨j,w⟩ := card_pos.mp (show 0 < #W by omega)
    have e := card_erase_add_one w
    obtain ⟨i,v⟩ := card_pos.mp (show 0 < #(W.erase j) by omega)
    have t := card_erase_add_one v
    let V := (W.erase j).erase i
    obtain ⟨D,E,d,a,m⟩ := ih V (by unfold V;omega)
    have u : j ∉ insert i V := by
      unfold V
      rw [insert_erase v]
      exact notMem_erase j W
    have g := d.extend (notMem_erase i _) u
    have h := a.extend (notMem_erase i _) u
    have eq : insert j (insert i V) = W := by unfold V; rw [insert_erase v,insert_erase w]
    rw [eq] at g h
    exact ⟨_,_,g,h,union_subset_union Subset.rfl
      (image_mono (insert j) (union_subset_union m Subset.rfl))⟩


variable {x u : α}

def inset (W : Finset α) (j u x : α) (D E : CubeFamily α) :=
  capFamily W j u x (stack j D E)

lemma cut_full (d : High W D) (e : High W E) :
    inset W j u x D E ⊆ (insert x (insert u (insert j W))).powerset := by
  have a := FullRows.support j d.1 e.1
  exact FullRows.support _ (empty_subset _) (FullRows.support _ a Subset.rfl)

lemma cut_stable (d : High W D) (e : High W E)
    (p : A ⊆ (insert x (insert u (insert j W))).powerset) (h : x ≠ u)
    (m : ∀ X ∈ A, u ∈ X) : Stable A (inset W j u x D E) := by
  have a := FullRows.support j d.1 e.1
  have g := FullRows.joined j d.closed (show Stable D E from
    ⟨e.closed,fun Y y Z z => e.2 _ y _ (union_subset (mem_powerset.mp (e.1 y))
      (mem_powerset.mp (d.1 z))) subset_union_left⟩)
  have c : Joined (stack u (stack j D E) (insert j W).powerset) := by
    refine FullRows.joined u g ⟨(all_high _).closed,?_⟩
    exact fun Y y Z z => (all_high _).closed Y y Z (a z)
  refine ⟨FullRows.joined x (empty_high W).closed
    ⟨c,fun _ _ Y y => False.elim (notMem_empty Y y)⟩,?_⟩
  intro Y y X z
  have l : x ∈ Y := by
    obtain ⟨Z,_,rfl⟩ := mem_image.mp ((mem_union.mp y).resolve_left (notMem_empty _))
    exact mem_insert_self ..
  exact cap_upper h (union_subset (mem_powerset.mp (cut_full d e y)) (mem_powerset.mp (p z)))
    (mem_union_left _ l) (mem_union_right _ (m X z))

lemma cut_small (d : Model W D) (e : E ⊆ D) (hj : j ∉ W) (hu : u ∉ insert j W)
    (hx : x ∉ insert u (insert j W)) :
    3*#(cone (insert x (insert u (insert j W))) (inset W j u x D E))
      < 2^#(insert x (insert u (insert j W))) := by
  have h : inset W j u x D E ⊆ inset W j u x D D :=
    union_subset_union Subset.rfl (image_mono (insert x)
      (union_subset_union (union_subset_union Subset.rfl (image_mono (insert j) e)) Subset.rfl))
  have p := High.build hj d.1 d.1 Subset.rfl
  have g := High.build hu p (all_high _) p.1
  have q := High.build hx (empty_high _) g (empty_subset _)
  have f : cone (insert x (insert u (insert j W))) (inset W j u x D E)
      ⊆ inset W j u x D D := by
    intro Y y
    obtain ⟨s,Z,z,r⟩ := mem_cone.mp y
    exact q.2 Z (h z) Y s r
  have b := card_le_card f
  unfold inset capFamily at b ⊢
  rw [stack_size hx (empty_subset _) g.1,stack_size hu p.1 Subset.rfl,
    stack_size hj d.1.1 d.1.1,card_empty,card_powerset,card_insert_of_notMem hj,pow_succ] at b
  rw [card_insert_of_notMem hx,card_insert_of_notMem hu,card_insert_of_notMem hj,
    pow_succ,pow_succ,pow_succ]
  have z := d.2.1
  omega


lemma cut_counts (p : Model W D) (e : Segment W E r) (hj : j ∉ W) (hu : u ∉ insert j W)
    (hx : x ∉ insert u (insert j W)) :
    let B := inset W j u x D E
    3*#B+2^(2*r)+1 = 8*2^#W ∧
    3*(2*AverageGap.mass B-((#W:ℝ)+3)*#B)+3*2^(2*r)+1 = 16*2^#W := by
  have a := FullRows.support j p.1.1 e.high.1
  have z := mass_full (insert j W)
  rw [card_insert_of_notMem hj,pow_succ] at z
  have g := FullRows.support u a Subset.rfl
  dsimp only [inset,capFamily]
  rw [stack_size hx (empty_subset _) g,mass_stack hx (empty_subset _) g,
    stack_size hu a Subset.rfl,mass_stack hu a Subset.rfl,stack_size hj p.1.1 e.high.1,
    mass_stack hj p.1.1 e.high.1,card_powerset,card_insert_of_notMem hj,pow_succ,card_empty,
    show AverageGap.mass (∅ : CubeFamily α) = 0 by simp [AverageGap.mass]]
  have t := p.2.1
  have v := e.count
  constructor
  · omega
  have c : 3*(#D:ℝ)+1=2^#W := by exact_mod_cast t
  have q : 3*(#E:ℝ)+2^(2*r)=2^#W := by exact_mod_cast v
  push_cast at z ⊢
  linarith only [c,q,p.2.2,e.sum,z]

end Frankl.DenseLimit
