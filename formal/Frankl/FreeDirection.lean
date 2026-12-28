module

public import Frankl.InsideBound

/-!
# Adding an unrestricted coordinate when the empty row is absent
-/

@[expose] public section
namespace Frankl.FullRows
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation Avoidance SixTail

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma upper_compare (hi : i ∉ V) (a : A ⊆ V.powerset)
    (h : i ∉ S) (v : j ∈ S) :
    #(SixTail.upper (stack i A A) (insert i S) j) ≤ 2*#(SixTail.upper A S j) := by
  have d : SixTail.upper A S j ⊆ S.powerset := filter_subset ..
  rw [two_mul,← stack_size h d d]
  apply card_le_card
  intro Y y
  obtain ⟨u,X,x,m,t⟩ := mem_filter.mp y
  have f : Y.erase i ⊆ S := fun k w =>
    (mem_insert.mp (mem_powerset.mp u (mem_of_mem_erase w))).resolve_left (ne_of_mem_erase w)
  have l : ∀ Z ∈ A, Z ⊆ Y → Z ⊆ Y.erase i := by
    intro Z z p k w
    exact mem_erase.mpr ⟨fun e => off hi a z (e ▸ w),p w⟩
  have b : Y.erase i ∈ SixTail.upper A S j := by
    refine mem_filter.mpr ⟨mem_powerset.mpr f,?_⟩
    rcases mem_union.mp x with q|q
    · exact ⟨X,q,m,l _ q t⟩
    obtain ⟨Z,z,rfl⟩ := mem_image.mp q
    exact ⟨Z,z,(mem_insert.mp m).resolve_left fun e => h (e ▸ v),l _ z ((subset_insert ..).trans t)⟩
  by_cases p : i ∈ Y
  · exact mem_union_right _ (mem_image.mpr ⟨_,b,insert_erase p⟩)
  rw [erase_eq_of_notMem p] at b
  exact mem_union_left _ b

theorem free (hi : i ∉ V) (a : A ⊆ V.powerset) (r : Reduces A)
    (e : ∅ ∉ A) : Reduces (stack i A A) := by
  rw [usable] at *
  intro S s
  by_cases f : i ∈ S
  · have q := notMem_erase i S
    rcases eq_empty_or_nonempty (S.erase i) with u|u
    · refine ⟨i,f,?_⟩
      have b : SixTail.upper (stack i A A) S i = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        intro t
        obtain ⟨X,x,g,w⟩ := active.mp t
        obtain ⟨Z,z,rfl⟩ := mem_image.mp
          ((mem_union.mp x).resolve_left fun m => off hi a m g)
        have d : Z ⊆ S.erase i := fun k p =>
          mem_erase.mpr ⟨fun eq => off hi a z (eq ▸ p),w (mem_insert_of_mem p)⟩
        rw [u,subset_empty] at d
        exact e (d ▸ z)
      simp [b]
    obtain ⟨j,v,k⟩ := r _ u
    refine ⟨j,mem_of_mem_erase v,?_⟩
    have m := upper_compare hi a q v
    rw [insert_erase f] at m
    rw [← card_erase_add_one f,pow_succ]
    omega
  obtain ⟨j,v,k⟩ := r _ s
  refine ⟨j,v,lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card ?_)) k⟩
  intro Y y
  obtain ⟨u,X,x,w,d⟩ := mem_filter.mp y
  refine mem_filter.mpr ⟨u,X,(mem_union.mp x).resolve_right ?_,w,d⟩
  intro g
  obtain ⟨Z,_,rfl⟩ := mem_image.mp g
  exact f (mem_powerset.mp u (d (mem_insert_self ..)))

lemma support (i : α) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    stack i A B ⊆ (insert i V).powerset := by
  intro X x
  rcases mem_union.mp x with h|h
  · exact mem_powerset.mpr ((mem_powerset.mp (a h)).trans (subset_insert ..))
  obtain ⟨Y,y,rfl⟩ := mem_image.mp h
  exact mem_powerset.mpr (insert_subset_insert i (mem_powerset.mp (b y)))

lemma joined (i : α) (c : Joined A) (s : Stable A B) : Joined (stack i A B) := by
  intro X x Y y
  rcases mem_union.mp x with u|u <;> rcases mem_union.mp y with v|v
  · exact mem_union_left _ (c _ u _ v)
  · obtain ⟨Z,z,rfl⟩ := mem_image.mp v
    exact mem_union_right _ (mem_image.mpr ⟨Z ∪ X,s.2 _ z _ u,by rw [union_comm,union_insert]⟩)
  · obtain ⟨Z,z,rfl⟩ := mem_image.mp u
    exact mem_union_right _ (mem_image.mpr ⟨Z ∪ Y,s.2 _ z _ v,by rw [insert_union]⟩)
  obtain ⟨Z,z,rfl⟩ := mem_image.mp u
  obtain ⟨W,w,rfl⟩ := mem_image.mp v
  exact mem_union_right _ (mem_image.mpr ⟨Z ∪ W,s.1 _ z _ w,by rw [insert_union,union_insert,insert_idem]⟩)

lemma nonempty_row (i : α) (B : CubeFamily α) (e : ∅ ∉ A) : ∅ ∉ stack i A B := by
  intro t
  obtain ⟨X,_,q⟩ := mem_image.mp ((mem_union.mp t).resolve_left e)
  exact (insert_nonempty i X).ne_empty q

structure Good (V : Finset α) (P : CubeFamily α) : Prop where
  fit : P ⊆ V.powerset
  closed : Joined P
  pass : Reduces P
  omit_empty : ∅ ∉ P

theorem Good.free (a : Good V A) (hi : i ∉ V) : Good (insert i V) (stack i A A) :=
  ⟨support _ a.fit a.fit,joined i a.closed ⟨a.closed,a.closed⟩,
   FullRows.free hi a.fit a.pass a.omit_empty,nonempty_row _ _ a.omit_empty⟩

theorem Good.adjoin (a : Good V A) (hi : i ∉ V) (b : High V B) (h : 3*#B < 2^#V) :
    Good (insert i V) (stack i A B) :=
  ⟨support _ a.fit b.1,joined i a.closed ⟨b.closed, fun X x Y y =>
     b.2 _ x _ (union_subset (mem_powerset.mp (b.1 x)) (mem_powerset.mp (a.fit y))) subset_union_left⟩,
   Avoidance.adjoin hi a.fit b.1 a.pass (by rwa [b.full]),nonempty_row _ _ a.omit_empty⟩

end Frankl.FullRows
