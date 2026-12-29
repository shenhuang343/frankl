module

public import Frankl.DenseGap
public import Frankl.FreeDirection

/-!
# The nonincreasing upper face and its exact shadow
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


theorem any_model (k : ℕ) (V : Finset α) (p : #V = 2*k) :
    ∃ P : CubeFamily α, Model V P := by
  induction k generalizing V with
  | zero => exact ⟨∅,empty_high V,by simp [p],by simp [AverageGap.mass]⟩
  | succ k ih =>
    obtain ⟨j,w⟩ := card_pos.mp (show 0 < #V by omega)
    have e := card_erase_add_one w
    obtain ⟨i,v⟩ := card_pos.mp (show 0 < #(V.erase j) by omega)
    have t := card_erase_add_one v
    obtain ⟨P,h⟩ := ih ((V.erase j).erase i) (by omega)
    have u : j ∉ insert i ((V.erase j).erase i) := by
      rw [insert_erase v]
      exact notMem_erase j V
    have g := h.extend (notMem_erase i _) u
    rw [insert_erase v,insert_erase w] at g
    exact ⟨_,g⟩

variable {x u : α} {D : CubeFamily α}

def capFamily (W : Finset α) (j u x : α) (D : CubeFamily α) :=
  stack x ∅ (stack u D (insert j W).powerset)

lemma cap_full (d : D ⊆ W.powerset) :
    capFamily W j u x D ⊆ (insert x (insert u (insert j W))).powerset := by
  have a : D ⊆ (insert j W).powerset :=
    d.trans (powerset_mono.mpr (subset_insert ..))
  exact FullRows.support _ (empty_subset _) (FullRows.support _ a Subset.rfl)

lemma cap_closed (p : High W D) : Joined (capFamily W j u x D) := by
  have a : D ⊆ (insert j W).powerset :=
    p.1.trans (powerset_mono.mpr (subset_insert ..))
  have c : Joined (stack u D (insert j W).powerset) := by
    refine FullRows.joined u p.closed ⟨(all_high _).closed,?_⟩
    exact fun Y y Z z => (all_high _).closed Y y Z (a z)
  exact FullRows.joined x (empty_high W).closed
    ⟨c,fun _ _ Y y => False.elim (notMem_empty Y y)⟩

lemma cap_upper (h : x ≠ u) (d : Y ⊆ insert x (insert u (insert j W))) (e : x ∈ Y) (f : u ∈ Y) :
    Y ∈ capFamily W j u x D := by
  have m : Y.erase x ⊆ insert u (insert j W) :=
    fun i h => (mem_insert.mp (d (mem_of_mem_erase h))).resolve_left (ne_of_mem_erase h)
  have k : u ∈ Y.erase x := mem_erase.mpr ⟨Ne.symm h,f⟩
  refine mem_union_right _ (mem_image.mpr ⟨_,?_,insert_erase e⟩)
  refine mem_union_right _ (mem_image.mpr ⟨_,mem_powerset.mpr ?_,insert_erase k⟩)
  exact fun i q => (mem_insert.mp (m (mem_of_mem_erase q))).resolve_left (ne_of_mem_erase q)

lemma cap_stable (p : High W D) (f : A ⊆ (insert x (insert u (insert j W))).powerset)
    (h : x ≠ u) (m : ∀ X ∈ A, u ∈ X) : Stable A (capFamily W j u x D) := by
  refine ⟨cap_closed p,?_⟩
  intro Y y X z
  have e : x ∈ Y := by
    obtain ⟨Z,_,rfl⟩ := mem_image.mp ((mem_union.mp y).resolve_left (notMem_empty _))
    exact mem_insert_self ..
  exact cap_upper h (union_subset (mem_powerset.mp (cap_full p.1 y)) (mem_powerset.mp (f z)))
    (mem_union_left _ e) (mem_union_right _ (m X z))


lemma cap_hull (p : High W D) (hj : j ∉ W) (hu : u ∉ insert j W)
    (hx : x ∉ insert u (insert j W)) :
    cone (insert x (insert u (insert j W))) (capFamily W j u x D)
      ⊆ capFamily W j u x (stack j D D) := by
  have d := High.build hj p p Subset.rfl
  have h := High.build hu d (all_high _) d.1
  have q := High.build hx (empty_high _) h (empty_subset _)
  intro Y y
  obtain ⟨s,Z,z,v⟩ := mem_cone.mp y
  refine q.2 Z ?_ Y s v
  exact union_subset_union Subset.rfl (image_mono (insert x) (union_subset_union
    (show D ⊆ stack j D D from subset_union_left) Subset.rfl)) z

lemma cap_small (p : Model W D) (hj : j ∉ W) (hu : u ∉ insert j W)
    (hx : x ∉ insert u (insert j W)) :
    3*#(cone (insert x (insert u (insert j W))) (capFamily W j u x D))
      < 2^#(insert x (insert u (insert j W))) := by
  have f := card_le_card (cap_hull p.1 hj hu hx)
  have d := High.build hj p.1 p.1 Subset.rfl
  have h := High.build hu d (all_high _) d.1
  unfold capFamily at f ⊢
  rw [stack_size hx (empty_subset _) h.1,stack_size hu d.1 Subset.rfl,
    stack_size hj p.1.1 p.1.1,card_empty,card_powerset,card_insert_of_notMem hj,pow_succ] at f
  rw [card_insert_of_notMem hx,card_insert_of_notMem hu,card_insert_of_notMem hj,
    pow_succ,pow_succ,pow_succ]
  have z := p.2.1
  omega

lemma cap_counts (p : Model W D) (hj : j ∉ W) (hu : u ∉ insert j W)
    (hx : x ∉ insert u (insert j W)) :
    let B := capFamily W j u x D
    3*#B+1 = 7*2^#W ∧
    3*(2*AverageGap.mass B-((#W:ℝ)+3)*#B)+1 = 13*2^#W := by
  have a : D ⊆ (insert j W).powerset :=
    p.1.1.trans (powerset_mono.mpr (subset_insert ..))
  have z := mass_full (insert j W)
  rw [card_insert_of_notMem hj,pow_succ] at z
  have g := FullRows.support u a Subset.rfl
  dsimp only [capFamily]
  rw [stack_size hx (empty_subset _) g,mass_stack hx (empty_subset _) g,
    stack_size hu a Subset.rfl,mass_stack hu a Subset.rfl,
    card_powerset,card_insert_of_notMem hj,pow_succ,card_empty,
    show AverageGap.mass (∅ : CubeFamily α) = 0 by simp [AverageGap.mass]]
  have t := p.2.1
  constructor
  · omega
  have e : 3*(#D:ℝ)+1=2^#W := by exact_mod_cast t
  push_cast at z ⊢
  linarith only [e,p.2.2,z]

end Frankl.DenseLimit
