module

public import Frankl.Fibre
public import Frankl.LocalWeights

/-!
# A lower bound for a family of pairwise unions
-/

@[expose] public section
namespace Frankl.UnionImage
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def cone (V : Finset α) (B : CubeFamily α) :=
  V.powerset.filter fun X => ∃ Y ∈ B, Y ⊆ X

@[simp] theorem mem_cone : X ∈ cone V B ↔ X ⊆ V ∧ ∃ Y ∈ B, Y ⊆ X := by
  simp only [cone, mem_filter, mem_powerset]

theorem cone_mono (h : A ⊆ B) : cone V A ⊆ cone V B := by
  intro X hX
  obtain ⟨s,Y,b,t⟩ := mem_cone.mp hX
  exact mem_cone.mpr ⟨s,Y,h b,t⟩

lemma faces (h : A ⊆ (insert i V).powerset) (hi : i ∉ V) :
    #A = #(face₀ V A) + #(face₁ i V A) := by
  have eq : A = face₀ V A ∪ (face₁ i V A).image (insert i) := by
    ext X
    rw [mem_union, mem_image]
    constructor
    · intro hX
      have sub := mem_powerset.mp (h hX)
      by_cases hit : i ∈ X
      · refine Or.inr ⟨X.erase i, mem_face₁.mpr ⟨?_, ?_⟩, insert_erase hit⟩
        · intro a ha
          exact (mem_insert.mp (sub (mem_of_mem_erase ha))).resolve_left (ne_of_mem_erase ha)
        · rwa [insert_erase hit]
      · exact Or.inl (mem_face₀.mpr ⟨fun a ha =>
          (mem_insert.mp (sub ha)).resolve_left (fun e => hit (e ▸ ha)), hX⟩)
    · rintro (x|⟨Y,y,rfl⟩)
      · exact (mem_face₀.mp x).2
      · exact (mem_face₁.mp y).2
  have dis : Disjoint (face₀ V A) ((face₁ i V A).image (insert i)) := by
    apply disjoint_left.mpr
    intro X a b
    obtain ⟨Y,_,rfl⟩ := mem_image.mp b
    exact hi ((mem_face₀.mp a).1 (mem_insert_self ..))
  have inj : Set.InjOn (insert i) (↑(face₁ i V A) : Set (Finset α)) := by
    intro X a Y b e
    have ex : i ∉ X := fun k => hi ((mem_face₁.mp a).1 k)
    have ey : i ∉ Y := fun k => hi ((mem_face₁.mp b).1 k)
    simpa only [erase_insert ex, erase_insert ey] using
      congrArg (fun z : Finset α => z.erase i) e
  conv_lhs => rw [eq]
  rw [card_union_of_disjoint dis,card_image_of_injOn inj]

lemma expand : X ∈ face₀ V B ∪ face₁ i V B ↔
    X ⊆ V ∧ (X ∈ B ∨ insert i X ∈ B) := by
  simp only [mem_union,mem_face₀,mem_face₁,and_or_left]

theorem cone_faces (hi : i ∉ V) :
    #(cone (insert i V) B) = #(cone V (face₀ V B)) +
      #(cone V (face₀ V B ∪ face₁ i V B)) := by
  have split := faces (A:=cone (insert i V) B) (filter_subset ..) hi
  have low : face₀ V (cone (insert i V) B) = cone V (face₀ V B) := by
    ext X
    rw [mem_face₀,mem_cone,mem_cone]
    constructor
    · rintro ⟨s,_,Y,y,u⟩
      exact ⟨s,Y,mem_face₀.mpr ⟨u.trans s,y⟩,u⟩
    · rintro ⟨s,Y,y,u⟩
      exact ⟨s,s.trans (subset_insert ..),Y,(mem_face₀.mp y).2,u⟩
  have high : face₁ i V (cone (insert i V) B) = cone V (face₀ V B ∪ face₁ i V B) := by
    ext X
    rw [mem_face₁,mem_cone,mem_cone]
    constructor
    · rintro ⟨s,_,Y,y,u⟩
      have e : Y.erase i ⊆ X := fun _ h =>
        (mem_insert.mp (u (mem_of_mem_erase h))).resolve_left (ne_of_mem_erase h)
      refine ⟨s,Y.erase i,expand.mpr ⟨e.trans s,?_⟩,e⟩
      by_cases a : i ∈ Y
      · exact Or.inr (by rwa [insert_erase a])
      · exact Or.inl (by rwa [erase_eq_of_notMem a])
    · rintro ⟨s,Y,y,u⟩
      refine ⟨s,insert_subset_insert i s,?_⟩
      rcases (expand.mp y).2 with v | v
      · exact ⟨Y,v,u.trans (subset_insert ..)⟩
      · exact ⟨insert i Y,v,insert_subset_insert i u⟩
  rwa [low,high] at split


def Covers (A B C : CubeFamily α) := ∀ X ∈ A, ∀ Y ∈ B, X ∪ Y ∈ C

lemma lower (h : Covers A B C) :
    Covers (face₀ V A ∩ face₁ i V A) (face₀ V B) (face₀ V C ∩ face₁ i V C) := by
  intro X x Y y
  obtain ⟨a,b⟩ := mem_inter.mp x
  obtain ⟨s,v⟩ := mem_face₀.mp a
  obtain ⟨t,w⟩ := mem_face₀.mp y
  refine mem_inter.mpr ⟨mem_face₀.mpr ⟨union_subset s t,h _ v _ w⟩,
    mem_face₁.mpr ⟨union_subset s t,?_⟩⟩
  simpa only [insert_union] using h _ (mem_face₁.mp b).2 _ w

lemma upper (h : Covers A B C) :
    Covers (face₀ V A ∪ face₁ i V A) (face₀ V B ∪ face₁ i V B)
      (face₀ V C ∪ face₁ i V C) := by
  intro X x Y y
  obtain ⟨s,v⟩ := expand.mp x
  obtain ⟨t,w⟩ := expand.mp y
  refine expand.mpr ⟨union_subset s t,?_⟩
  rcases v with v|v <;> rcases w with w|w
  · exact Or.inl (h _ v _ w)
  · exact Or.inr (by simpa only [union_insert] using h _ v _ w)
  · exact Or.inr (by simpa only [insert_union] using h _ v _ w)
  · exact Or.inr (by simpa only [insert_union,union_insert,insert_idem] using h _ v _ w)

lemma product_step {a b c d r s t : ℕ} (a₀ : a ≤ b) (c₀ : c ≤ d)
    (lo : a*c ≤ r*t) (hi : b*d ≤ s*t) :
    (a+b)*(c+d) ≤ (r+s)*(t*2) := by
  have q := Nat.mul_le_mul a₀ (Nat.sub_le d c)
  have l := Nat.mul_le_mul_right (d-c) a₀
  rw [Nat.mul_sub, Nat.mul_sub] at l
  have u := Nat.mul_le_mul_left a c₀
  have v := Nat.mul_le_mul_left b c₀
  nlinarith

/-- No closure hypotheses are needed for the union image inequality. -/
theorem product (a : A ⊆ V.powerset) (c : C ⊆ V.powerset) (h : Covers A B C) :
    #A * #(cone V B) ≤ #C * 2^#V := by
  induction V using Finset.induction_on generalizing A B C with
  | empty =>
    have ea : #A ≤ 1 := by simpa using card_le_card a
    have eb : #(cone (∅ : Finset α) B) ≤ 1 := by
      simpa using card_le_card (show cone (∅ : Finset α) B ⊆
        (∅ : Finset α).powerset from filter_subset ..)
    by_cases na : A.Nonempty
    · by_cases nb : (cone (∅ : Finset α) B).Nonempty
      · obtain ⟨X,x⟩ := na
        obtain ⟨Y,y⟩ := nb
        obtain ⟨_,Z,z,_⟩ := mem_cone.mp y
        have cc := card_pos.mpr (show C.Nonempty from ⟨X ∪ Z,h _ x _ z⟩)
        simpa using (Nat.mul_le_mul ea eb).trans (by simpa using cc)
      · simp [not_nonempty_iff_eq_empty.mp nb]
    · simp [not_nonempty_iff_eq_empty.mp na]
  | @insert i V hi ih =>
    have le (D : CubeFamily α) : face₀ V D ∩ face₁ i V D ⊆ V.powerset :=
      inter_subset_left.trans (filter_subset ..)
    have ge (D : CubeFamily α) : face₀ V D ∪ face₁ i V D ⊆ V.powerset :=
      union_subset (filter_subset ..) (filter_subset ..)
    have x := ih (le A) (le C) (lower h)
    have y := ih (ge A) (ge C) (upper h)
    have m := card_le_card (show face₀ V A ∩ face₁ i V A ⊆ face₀ V A ∪ face₁ i V A
      from inter_subset_left.trans subset_union_left)
    have p := product_step m (card_le_card (cone_mono subset_union_left)) x y
    rw [add_comm, card_union_add_card_inter, add_comm (_ ∩ _ : CubeFamily α).card,
      card_union_add_card_inter] at p
    rw [faces a hi,cone_faces hi,faces c hi,card_insert_of_notMem hi,pow_succ]
    exact p

theorem stable (h : Stable Q P) (a : Q ⊆ V.powerset) (b : P ⊆ V.powerset) :
    #Q * #(cone V P) ≤ #P * 2^#V := by
  apply product a b
  intro X x Y y
  simpa only [union_comm] using h.2 _ y _ x

end Frankl.UnionImage
