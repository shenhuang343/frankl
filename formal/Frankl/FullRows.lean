module

public import Frankl.MeanCriterion
public import Frankl.ShadowBarrier

/-!
# Rows with all their supersets present
-/

@[expose] public section
namespace Frankl.FullRows
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def inside (V : Finset α) (P : CubeFamily α) : CubeFamily α :=
  V.powerset.filter fun X => ∀ Y ∈ V.powerset, X ⊆ Y → Y ∈ P

lemma mem_inside : X ∈ inside V P ↔ X ⊆ V ∧ ∀ Y ⊆ V, X ⊆ Y → Y ∈ P := by
  simp only [inside,mem_filter,mem_powerset]

lemma sub : inside V P ⊆ P := by
  intro X h
  obtain ⟨u,v⟩ := mem_inside.mp h
  exact v X u Subset.rfl

lemma high (V : Finset α) (P : CubeFamily α) : High V (inside V P) := by
  refine ⟨filter_subset ..,?_⟩
  intro X x Y y d
  exact mem_inside.mpr ⟨y, fun Z z v => (mem_inside.mp x).2 Z z (d.trans v)⟩

lemma complete (p : High V P) : inside V P = P := by
  exact Subset.antisymm sub fun X x => mem_inside.mpr ⟨mem_powerset.mp (p.1 x),p.2 _ x⟩

lemma missing (b : B ⊆ V.powerset) (c : Joined B)
    (x : X ∈ B) (h : X ∉ inside V B) : ∃ i ∈ V, insert i X ∉ B := by
  by_contra! a
  apply h
  refine mem_inside.mpr ⟨mem_powerset.mp (b x),?_⟩
  have ext (Y : Finset α) (y : Y ⊆ V) : X ∪ Y ∈ B := by
    induction Y using Finset.induction_on with
    | empty => simpa using x
    | @insert i Y _ ih =>
      have t := c _ (a i (y (mem_insert_self ..))) _
        (ih ((subset_insert ..).trans y))
      simpa only [insert_union,union_insert,union_self,← union_assoc] using t
  intro Y y d
  simpa only [union_eq_right.mpr d] using ext Y y

def lastRow (B : CubeFamily α) (Y : Finset α) :=
  (B.filter (· ⊆ Y)).biUnion id

lemma recover (c : Joined B) (x : X ∈ B) (a : insert i X ∉ B) :
    lastRow B (insert i X) = X := by
  apply Subset.antisymm
  · intro j e
    obtain ⟨Y,y,f⟩ := mem_biUnion.mp e
    obtain ⟨o,d⟩ := mem_filter.mp y
    rcases mem_insert.mp (d f) with g|g
    · subst j
      have h : Y ∪ X = insert i X := Subset.antisymm (union_subset d (subset_insert ..))
        (insert_subset (mem_union_left _ f) subset_union_right)
      exact False.elim (a (h ▸ c _ o _ x))
    exact g
  intro j e
  exact mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨x,subset_insert ..⟩,e⟩

theorem doubles (b : B ⊆ V.powerset) (c : Joined B) :
    2*#B ≤ #(cone V B)+#(inside V B) := by
  have d : B ⊆ cone V B := fun X x =>
    mem_cone.mpr ⟨mem_powerset.mp (b x),X,x,Subset.rfl⟩
  have q : B \ inside V B ⊆ (cone V B \ B).image (lastRow B) := by
    intro X e
    obtain ⟨x,h⟩ := mem_sdiff.mp e
    obtain ⟨i,p,u⟩ := missing b c x h
    exact mem_image.mpr ⟨insert i X,mem_sdiff.mpr ⟨mem_cone.mpr
      ⟨insert_subset p (mem_powerset.mp (b x)),X,x,subset_insert ..⟩,u⟩,recover c x u⟩
  have t := (card_le_card q).trans card_image_le
  rw [card_sdiff_of_subset sub,card_sdiff_of_subset d] at t
  have := card_le_card d
  omega


/-- Intersecting the increasing part of A with the cone of B gives
exactly the lower face of the increasing part of the stack. -/
theorem bridge (s : Stable A B) :
    inside V A ∩ cone V B = inside V A ∩ inside V B := by
  apply Subset.antisymm
  · intro X x
    obtain ⟨a,b⟩ := mem_inter.mp x
    obtain ⟨d,Y,y,u⟩ := mem_cone.mp b
    refine mem_inter.mpr ⟨a,mem_inside.mpr ⟨d,?_⟩⟩
    intro Z z t
    have e := s.2 _ y _ ((mem_inside.mp a).2 Z z t)
    rwa [union_eq_right.mpr (u.trans t)] at e
  intro X x
  obtain ⟨a,b⟩ := mem_inter.mp x
  exact mem_inter.mpr ⟨a,mem_cone.mpr ⟨(mem_inside.mp b).1,X,sub b,Subset.rfl⟩⟩

lemma stack_lower (hi : i ∉ V) (d : X ⊆ V) :
    X ∈ stack i A B ↔ X ∈ A := by
  refine ⟨fun x => (mem_union.mp x).resolve_right ?_,mem_union_left _⟩
  intro y
  obtain ⟨Y,_,rfl⟩ := mem_image.mp y
  exact hi (d (mem_insert_self ..))

lemma stack_upper (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (hi : i ∉ V) (d : X ⊆ V) :
    insert i X ∈ stack i A B ↔ X ∈ B := by
  refine ⟨fun x => ?_,fun x => mem_union_right _ (mem_image_of_mem _ x)⟩
  obtain ⟨Y,y,e⟩ := mem_image.mp
    ((mem_union.mp x).resolve_left fun q => off hi a q (mem_insert_self ..))
  have eq : Y = X := lift_inj hi (Subset.rfl : V.powerset ⊆ V.powerset)
    (b y) (mem_powerset.mpr d) e
  exact eq ▸ y

theorem stacked (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (hi : i ∉ V) :
    inside (insert i V) (stack i A B) =
      stack i (inside V A ∩ inside V B) (inside V B) := by
  have pa := high V A
  have pb := high V B
  have g : High V (inside V A ∩ inside V B) := by
    refine ⟨inter_subset_left.trans pa.1,fun X x Y y t => mem_inter.mpr ?_⟩
    exact ⟨pa.2 _ (mem_inter.mp x).1 _ y t,pb.2 _ (mem_inter.mp x).2 _ y t⟩
  have d := High.build hi g pb inter_subset_right
  apply Subset.antisymm
  · intro X x
    obtain ⟨u,t⟩ := mem_inside.mp x
    apply mem_union.mpr
    by_cases f : i ∈ X
    · have q : X.erase i ⊆ V := fun j w =>
        (mem_insert.mp (u (mem_of_mem_erase w))).resolve_left (ne_of_mem_erase w)
      refine .inr (mem_image.mpr ⟨_,mem_inside.mpr ⟨q,?_⟩,insert_erase f⟩)
      intro Y y z
      apply (stack_upper a b hi y).mp
      apply t _ (insert_subset_insert i y)
      simpa only [insert_erase f] using insert_subset_insert i z
    have q : X ⊆ V := fun _ v => (mem_insert.mp (u v)).resolve_left (fun e => f (e ▸ v))
    exact .inl (mem_inter.mpr ⟨mem_inside.mpr ⟨q,fun Y y z =>
      (stack_lower hi y).mp (t _ (y.trans (subset_insert ..)) z)⟩,
      mem_inside.mpr ⟨q,fun Y y z => (stack_upper a b hi y).mp
        (t _ (insert_subset_insert i y) (z.trans (subset_insert ..)))⟩⟩)
  intro X x
  refine mem_inside.mpr ⟨mem_powerset.mp (d.1 x),fun Y y t => ?_⟩
  rcases mem_union.mp (d.2 _ x _ y t) with f|f
  · exact mem_union_left _ (sub (mem_inter.mp f).1)
  obtain ⟨Z,z,rfl⟩ := mem_image.mp f
  exact mem_union_right _ (mem_image_of_mem _ (sub z))

theorem correlation (b : B ⊆ V.powerset) :
    #(inside V A)*#(cone V B) ≤ #(inside V A ∩ cone V B)*2^#V := by
  apply UnionImage.product (high V A).1 (inter_subset_left.trans (high V A).1)
  intro X x Y y
  have d := union_subset ((mem_inside.mp x).1) (mem_powerset.mp (b y))
  exact mem_inter.mpr ⟨(high V A).2 _ x _ d subset_union_left,
    mem_cone.mpr ⟨d,Y,y,subset_union_right⟩⟩

theorem joint (s : Stable A B) (b : B ⊆ V.powerset) :
    #(inside V A)*#(cone V B) ≤ #(inside V B)*2^#V := by
  have q := correlation (A:=A) b
  rw [bridge s] at q
  exact q.trans (Nat.mul_le_mul_right _ (card_le_card inter_subset_right))

end Frankl.FullRows
