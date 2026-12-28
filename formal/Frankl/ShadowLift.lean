module

public import Frankl.FullCriterion

/-!
# Propagation of a large shadow to greater grounds
-/

@[expose] public section
namespace Frankl.Avoidance
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability SixTail StoppedFibre

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma restrict_upper (P : CubeFamily α) (S : Finset α) (i : α) :
    upper (P ∩ S.powerset) S i = upper P S i := by
  ext Y
  simp only [SixTail.upper,mem_filter,mem_inter,mem_powerset]
  constructor
  · rintro ⟨h,X,⟨x,_⟩,e,d⟩
    exact ⟨h,X,x,e,d⟩
  rintro ⟨h,X,x,e,d⟩
  exact ⟨h,X,⟨x,d.trans h⟩,e,d⟩

lemma usable (P : CubeFamily α) :
    Reduces P ↔ ∀ S : Finset α, S.Nonempty → ∃ i ∈ S, 6*#(upper P S i) < 2^#S := by
  simp only [Reduces,Stops,restrict_upper]
  push Not
  rfl

lemma double_upper (P : CubeFamily α) (i : α) (h : j ∉ S) :
    2*#(upper P S i) ≤ #(upper P (insert j S) i) := by
  have a : upper P S i ⊆ S.powerset := filter_subset ..
  rw [two_mul,← stack_size h a a]
  apply card_le_card
  intro Y y
  rcases mem_union.mp y with t|t
  · obtain ⟨z,f⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp z).trans (subset_insert ..)),f⟩
  obtain ⟨Z,z,rfl⟩ := mem_image.mp t
  obtain ⟨s,X,x,e,d⟩ := mem_filter.mp z
  exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_insert _ (mem_powerset.mp s)),X,x,e,
    d.trans (subset_insert ..)⟩

theorem propagate (d : S ⊆ V) (h : 2^#S ≤ 6*#(upper P S i)) :
    2^#V ≤ 6*#(upper P V i) := by
  obtain ⟨T,rfl⟩ : ∃ T, V = T ∪ S := ⟨V,(union_eq_left.mpr d).symm⟩
  clear d
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert j T hj ih =>
    rw [insert_union]
    by_cases e : j ∈ T ∪ S
    · rw [insert_eq_of_mem e]
      exact ih
    rw [card_insert_of_notMem e,pow_succ]
    have b := double_upper P i e
    omega



theorem ceiling (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    #(upper (stack i A B) (insert i V) i) ≤ #(cone V B) := by
  apply le_trans _ (card_image_le (f:=insert i) (s:=cone V B))
  apply card_le_card
  intro Y y
  obtain ⟨s,X,x,u,d⟩ := mem_filter.mp y
  obtain ⟨Z,z,rfl⟩ := mem_image.mp ((mem_union.mp x).resolve_left fun v => off hi a v u)
  refine mem_image.mpr ⟨Y.erase i,mem_cone.mpr ⟨?_,Z,z,?_⟩,insert_erase (d u)⟩
  · intro j v
    exact (mem_insert.mp (mem_powerset.mp s (mem_of_mem_erase v))).resolve_left (ne_of_mem_erase v)
  intro j v
  have w := d (mem_insert_of_mem v)
  refine mem_erase.mpr ⟨?_,w⟩
  intro g
  subst j
  exact off hi b z v

lemma reduce_empty : Reduces (∅ : CubeFamily α) := by
  rw [usable]
  rintro S ⟨i,hi⟩
  exact ⟨i,hi,by simp [SixTail.upper]⟩



lemma no_support (e : j ∉ V) (a : A ⊆ V.powerset) (S : Finset α) :
    6*#(upper A S j) < 2^#S := by
  have t : upper A S j = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro h
    obtain ⟨X,x,u,_⟩ := active.mp h
    exact off e a x u
  simp [t]

theorem adjoin (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (r : Reduces A) (k : 3*#(cone V B) < 2^#V) : Reduces (stack i A B) := by
  rw [usable] at *
  intro S s
  by_cases hit : i ∈ S
  · by_cases fit : S ⊆ insert i V
    · refine ⟨i,hit,?_⟩
      by_contra! f
      have d := propagate fit f
      rw [card_insert_of_notMem hi,pow_succ] at d
      have v := ceiling hi a b
      omega
    obtain ⟨j,u,w⟩ := not_subset.mp fit
    refine ⟨j,u,no_support w ?_ S⟩
    intro X x
    rcases mem_union.mp x with t|t
    · exact mem_powerset.mpr ((mem_powerset.mp (a t)).trans (subset_insert ..))
    obtain ⟨Z,z,rfl⟩ := mem_image.mp t
    exact mem_powerset.mpr (insert_subset_insert i (mem_powerset.mp (b z)))
  obtain ⟨j,v,l⟩ := r S s
  refine ⟨j,v,lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card ?_)) l⟩
  intro Y y
  obtain ⟨u,X,x,w,d⟩ := mem_filter.mp y
  refine mem_filter.mpr ⟨u,X,(mem_union.mp x).resolve_right ?_,w,d⟩
  intro g
  obtain ⟨Z,_,rfl⟩ := mem_image.mp g
  exact hit (mem_powerset.mp u (d (mem_insert_self ..)))

/-- A small upper face and a reducible lower face suffice. At least one
such decomposition exists whenever all subgrounds pass the test. -/
theorem recursion (p : P ⊆ V.powerset) (v : V.Nonempty) :
    Reduces P ↔ ∃ i ∈ V, Reduces (P ∩ (V.erase i).powerset) ∧
      3*#(cone (V.erase i) (face₁ i (V.erase i) P)) < 2^#(V.erase i) := by
  constructor
  · intro h
    obtain ⟨i,f,d⟩ := pick h v
    exact ⟨i,f,MinimumShadow.downward h inter_subset_left,d⟩
  rintro ⟨i,f,h,d⟩
  have g := adjoin (notMem_erase i V) inter_subset_right
    (show face₁ i (V.erase i) P ⊆ (V.erase i).powerset from
      fun _ t => mem_powerset.mpr (mem_face₁.mp t).1) h d
  rw [← stack_identity P (notMem_erase i V),insert_erase f,inter_eq_left.mpr p] at g
  exact g


end Frankl.Avoidance
