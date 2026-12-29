module

public import Frankl.NineFifths
public import Frankl.Support

/-!
# A lower bound for the number of rows using distinct columns
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap Frankl.Finite

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma thin_support (cl : Joined P) (r : Strict P) (s : P ⊆ S.powerset) :
    ∃ V ⊆ S, Set.InjOn (col P) ↑V ∧ V.image (col P) = S.image (col P) ∧ ∃ Q : CubeFamily α, #Q = #P ∧
      Q ⊆ V.powerset ∧ Joined Q ∧ Strict Q := by
  have u : Set.SurjOn (col P) (↑S) ↑(S.image (col P)) := by
    intro C c
    obtain ⟨i,w,t⟩ := mem_image.mp c
    exact ⟨i,w,t⟩
  obtain ⟨V,g,sep,t⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ u
  let f := fun X : Finset α => X ∩ V
  have mem {X : Finset α} (x : X ∈ P) {i j : α} (e : col P i = col P j) :
      i ∈ X ↔ j ∈ X := by
    simpa [col,x] using (show X ∈ col P i ↔ X ∈ col P j by rw [e])
  have inj : Set.InjOn f ↑P := by
    intro X x Y y e
    ext i
    by_cases a : i ∈ S
    · have m : col P i ∈ V.image (col P) := t.symm ▸ mem_image_of_mem _ a
      obtain ⟨j,b,d⟩ := mem_image.mp m
      rw [← mem x d,← mem y d]
      simpa [f,b] using (show j ∈ f X ↔ j ∈ f Y by rw [e])
    have h := fun Z (z : Z ∈ P) (h : i ∈ Z) => a (mem_powerset.mp (s z) h)
    exact iff_of_false (h X x) (h Y y)
  have size := card_image_of_injOn inj
  refine ⟨V,g,sep,t,P.image f,size,?_,?_,?_⟩
  · intro X x
    obtain ⟨Y,_,rfl⟩ := mem_image.mp x
    exact mem_powerset.mpr inter_subset_right
  · intro X x Y y
    obtain ⟨A,a,rfl⟩ := mem_image.mp x
    obtain ⟨B,b,rfl⟩ := mem_image.mp y
    exact mem_image.mpr ⟨A ∪ B,cl _ a _ b,union_inter_distrib_right ..⟩
  intro i
  have k : {X ∈ P.image f | i ∈ X} ⊆ (col P i).image f := by
    intro X x
    obtain ⟨z,w⟩ := mem_filter.mp x
    obtain ⟨Y,y,rfl⟩ := mem_image.mp z
    exact mem_image_of_mem _ (mem_filter.mpr ⟨y,(mem_inter.mp w).1⟩)
  rw [size]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((card_le_card k).trans card_image_le)) (r i)

lemma thin_width (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) (s : P ⊆ V.powerset) :
    9 ≤ #P ∧ 8 ≤ #V ∨ 3 ≤ #V ∧ #P ≤ 8 := by
  rcases le_or_gt 9 #P with h|h
  · refine .inl ⟨h,?_⟩
    have t := nine_rows cl r h
    have u := total_cap (k:=(#P-1)/2) r s (by omega)
    by_contra! l
    have a := Nat.mul_le_mul_right ((#P-1)/2) (show #V ≤ 7 by omega)
    omega
  refine .inr ⟨?_,by omega⟩
  by_contra! z
  have u := card_le_card s
  rw [card_powerset] at u
  have l := Nat.pow_le_pow_right (n:=2) (by decide) (show #V ≤ 2 by omega)
  omega



lemma max_avoid (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) (i : α) :
    ∃ X ∈ P, i ∉ X ∧ ∀ Y ∈ P, i ∉ Y → Y ⊆ X := by
  have a : Joined (avoid P i) := by
    intro X x Y y
    obtain ⟨k,t⟩ := mem_filter.mp x
    obtain ⟨j,f⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨cl _ k _ j,fun a => (mem_union.mp a).elim t f⟩
  have b : degree P i + #(avoid P i) = #P := card_filter_add_card_filter_not (s:=P) (fun X => i ∈ X)
  obtain ⟨X,x,d⟩ := top_row a (by have := r i; omega)
  obtain ⟨t,f⟩ := mem_filter.mp x
  exact ⟨X,t,f,fun _ y w => mem_powerset.mp (d (mem_filter.mpr ⟨y,w⟩))⟩

lemma thin_cap (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) (v : S ∈ P)
    (s : V ⊆ S) (sep : Set.InjOn (col P) ↑V) (a : i ∈ V) (b : j ∈ V)
    (p : ∀ u ∈ V, col P i ⊆ col P u → i = u)
    (q : ∀ u ∈ V, col P j ⊆ col P u → j = u) :
    #V + degree (avoid P i) j ≤ degree P j + 1 := by
  choose C hc no sub using max_avoid cl r m
  have imp {u t : α} (h : t ∉ C u) : col P t ⊆ col P u := by
    intro X x
    obtain ⟨w,y⟩ := mem_filter.mp x
    exact mem_filter.mpr ⟨w,not_not.mp (fun z => h (sub u X w z y))⟩
  have g : Set.InjOn C ↑(V.erase j) := by
    intro k w l z e
    exact sep (mem_of_mem_erase w) (mem_of_mem_erase z)
      (Subset.antisymm (imp (by rw [← e];exact no k)) (imp (by rw [e];exact no l)))
  let T := insert S ((V.erase j).image C)
  have f : S ∉ (V.erase j).image C := by
    intro u
    obtain ⟨k,w,e⟩ := mem_image.mp u
    exact no k (e.symm ▸ s (mem_of_mem_erase w))
  have ct : #T = #V := by
    unfold T
    rw [card_insert_of_notMem f,card_image_of_injOn g,card_erase_add_one b]
  have u : T ∪ col (avoid P i) j ⊆ col P j := by
    intro X x
    rcases mem_union.mp x with e|e
    · rcases mem_insert.mp e with l|l
      · rw [l]
        exact mem_filter.mpr ⟨v,s b⟩
      obtain ⟨k,w,rfl⟩ := mem_image.mp l
      exact mem_filter.mpr ⟨hc k,not_not.mp fun z =>
        (mem_erase.mp w).1 (q k (mem_of_mem_erase w) (imp z)).symm⟩
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp e).1).1,(mem_filter.mp e).2⟩
  have t : T ∩ col (avoid P i) j ⊆ {C i} := by
    intro X x
    obtain ⟨d,y⟩ := mem_inter.mp x
    have z := (mem_filter.mp (mem_filter.mp y).1).2
    rcases mem_insert.mp d with l|l
    · exact (z (l.symm ▸ s a)).elim
    obtain ⟨k,w,rfl⟩ := mem_image.mp l
    exact mem_singleton.mpr (congrArg C (p k (mem_of_mem_erase w) (imp z)).symm)
  have e := card_union_add_card_inter T (col (avoid P i) j)
  rw [ct] at e
  have y := card_le_card t
  rw [card_singleton] at y
  change #V + #(col (avoid P i) j) ≤ #(col P j)+1
  have := card_le_card u
  omega



lemma column_peak (v : V.Nonempty) (sep : Set.InjOn (col P) ↑V) :
    ∃ i ∈ V, ∀ u ∈ V, col P i ⊆ col P u → i = u := by
  obtain ⟨i,a,h⟩ := exists_max_image V (degree P) v
  exact ⟨i,a,fun u b t => sep a b (eq_of_subset_of_card_le t (h u b))⟩

lemma peak_above (sep : Set.InjOn (col P) ↑V) (t : V.image (col P) = S.image (col P))
    {k : α} (w : k ∈ S) :
    ∃ j ∈ V, col P k ⊆ col P j ∧ ∀ u ∈ V, col P j ⊆ col P u → j = u := by
  have a : col P k ∈ V.image (col P) := t.symm ▸ mem_image_of_mem _ w
  obtain ⟨l,b,e⟩ := mem_image.mp a
  let T := {j ∈ V | col P k ⊆ col P j}
  have y : T.Nonempty := ⟨l,mem_filter.mpr ⟨b,e.symm.subset⟩⟩
  obtain ⟨j,d,z⟩ := column_peak y (sep.mono (show (↑T : Set α) ⊆ ↑V from coe_subset.mpr (filter_subset ..)))
  obtain ⟨p,q⟩ := mem_filter.mp d
  exact ⟨j,p,q,fun u r s => z u (mem_filter.mpr ⟨r,q.trans s⟩) s⟩

theorem short_columns {P : CubeFamily α} (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) : 31 ≤ #P := by
  obtain ⟨S,v,s⟩ := top_row cl (by omega)
  obtain ⟨V,g,sep,t,Q,e,u,c,d⟩ := thin_support cl r s
  have b := thin_width c d (by omega) u
  obtain ⟨i,a,p⟩ := column_peak (card_pos.mp (show 0 < #V by omega)) sep
  have w : degree P i + #(avoid P i) = #P :=
    card_filter_add_card_filter_not (s:=P) (fun X => i ∈ X)
  have f : 0 < degree P i := card_pos.mpr ⟨S,mem_filter.mpr ⟨v,g a⟩⟩
  have h := r i
  have l : Joined (avoid P i) := by
    intro X x Y y
    obtain ⟨k,t⟩ := mem_filter.mp x
    obtain ⟨j,h⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨cl _ k _ j,fun a => (mem_union.mp a).elim t h⟩
  by_contra! small
  have o : ¬ Strict (avoid P i) := by
    intro bad
    have z : ∃ X ∈ avoid P i, X.Nonempty := by
      by_contra! z
      have sub : avoid P i ⊆ {∅} := by
        intro X x
        exact mem_singleton.mpr (z X x)
      have := card_le_card sub
      rw [card_singleton] at this
      omega
    have l31 := short_columns l bad (five l bad z)
    omega
  unfold Strict at o
  push Not at o
  obtain ⟨k,u⟩ := o
  have x : 0 < degree (avoid P i) k := by omega
  obtain ⟨X,y⟩ := card_pos.mp x
  obtain ⟨z,jx⟩ := mem_filter.mp y
  obtain ⟨j,jv,tj,q⟩ := peak_above sep t (mem_powerset.mp (s (mem_filter.mp z).1) jx)
  have yj : col (avoid P i) k ⊆ col (avoid P i) j := by
    intro Y y
    obtain ⟨z,w⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨z,(mem_filter.mp (tj (mem_filter.mpr ⟨(mem_filter.mp z).1,w⟩))).2⟩
  have xy : degree (avoid P i) k ≤ degree (avoid P i) j := card_le_card yj
  have z1 := thin_cap cl r m v g sep a jv p q
  have z2 := r j
  omega
termination_by #P
decreasing_by omega


end Frankl.AdjacentGap
