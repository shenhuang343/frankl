module
public import Frankl.SixEdges

/-!
# Losses on deleting two coordinates

A complete square is a complete edge of the set of bases. Collisions of
parallel edges at a projection are exactly these squares. The finite
order-and-section exclusion is an explicit input to the final implication.
-/
@[expose] public section
namespace Frankl.DoubleProjection
open Finset BasePattern WeakBias LocalWeights SixEdges

variable {α : Type*} [DecidableEq α] {F H : Finset (Finset α)}
    {X : Finset α} {i j z : α}

lemma square_comm (F : Finset (Finset α)) (i j : α) :
    bases (bases F j) i = bases (bases F i) j := by
  ext X
  simp only [both,mem_insert]
  rw [insert_comm i j X]
  grind

lemma projection_comm (F : Finset (Finset α)) (i j : α) :
    dropCol (dropCol F i) j = dropCol (dropCol F j) i := by
  simp only [dropCol,image_image]
  refine image_congr fun X _ => ?_
  change (X.erase i).erase j = (X.erase j).erase i
  ext a
  simp only [mem_erase]
  tauto

lemma project_bases (F : Finset (Finset α)) (ne : j ≠ i) :
    dropCol (bases F j) i ⊆ bases (dropCol F i) j := by
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨a,b⟩,c⟩ := both.mp hy
  refine both.mpr ⟨⟨mem_image.mpr ⟨Y,a,rfl⟩,by simp [b]⟩,?_⟩
  exact mem_image.mpr ⟨insert j Y,c,erase_insert_of_ne ne⟩

theorem edge_bounds (F : Finset (Finset α)) (j : α) :
    #(bases F j) ≤ degree F j ∧ #(bases F j) + degree F j ≤ #F := by
  have h : ((bases F j).image (insert j)) ⊆ {X ∈ F | j ∈ X} := by
    intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨(both.mp hy).2,mem_insert_self ..⟩
  have p : Set.InjOn (insert j) (↑(bases F j) : Set (Finset α)) := by
    intro X hx Y hy he
    simpa [erase_insert (both.mp hx).1.2,erase_insert (both.mp hy).1.2] using
      congrArg (fun Z : Finset α => Z.erase j) he
  have u := card_le_card h
  rw [card_image_of_injOn p] at u
  have v := card_le_card (show bases F j ⊆ {X ∈ F | j ∉ X} from filter_subset _ _)
  have w := card_filter_add_card_filter_not (s:=F) (fun X => j ∈ X)
  unfold degree
  exact ⟨u,by omega⟩

theorem collisions (F : Finset (Finset α)) (ne : j ≠ i) :
    #(bases F j) ≤ #(bases (dropCol F i) j) + #(bases (bases F i) j) := by
  have p := SixEdges.count (bases F j) i
  rw [square_comm] at p
  have r := card_le_card (project_bases F ne)
  omega

theorem at_least_half (F : Finset (Finset α)) (ne : j ≠ i) :
    #(bases F j) ≤ 2 * #(bases (dropCol F i) j) := by
  have a := collisions F ne
  have b := edge_bounds (bases F j) i
  rw [square_comm] at b
  omega

theorem four_squares (ne : j ≠ i) (a : #(bases F i) = 10) (b : 10 ≤ #(bases F j))
    (c : #(bases (dropCol F i) j) ≤ 6) :
    4 ≤ #(bases (bases F i) j) ∧ 4 ≤ degree (bases F i) j ∧ degree (bases F i) j ≤ 6 := by
  have h := collisions F ne
  have y := edge_bounds (bases F i) j
  omega

theorem size (F : Finset (Finset α)) (i j : α) :
    #(dropCol (dropCol F i) j) + #(bases F i) + #(bases (dropCol F i) j) = #F := by
  have := SixEdges.count F i
  have := SixEdges.count (dropCol F i) j
  omega

theorem degree_identity (F : Finset (Finset α)) (zi : z ≠ i) (zj : z ≠ j) :
    degree (dropCol (dropCol F i) j) z + degree (bases F i) z +
      degree (bases (dropCol F i) j) z = degree F z := by
  have := SixEdges.loss F zi
  have := SixEdges.loss (dropCol F i) zj
  omega

theorem second_capacity {D : ℕ} (odd : #F = 2*D+1)
    (lower : degree (dropCol F i) j + 2 ≤ D) :
    D+3 ≤ #(without (dropCol F i) j) + #(bases F i) := by
  have := SixEdges.count F i
  have := card_filter_add_card_filter_not (s:=dropCol F i) (fun X => j ∈ X)
  unfold degree at lower
  unfold without
  omega

def Excluded (r t : ℕ) : Prop :=
  (5 ≤ r ∧ r ≤ 7 ∧ 3 ≤ t ∧ t ≤ 10) ∨ (r = 5 ∧ t = 11) ∨
  (8 ≤ r ∧ r ≤ 10 ∧ r ≤ 2*t ∧ r+t ≤ 16)

theorem seventeen (ne : j ≠ i) (a : 5 ≤ #(bases F i))
    (b : #(bases F i) ≤ #(bases F j))
    (cert : ¬Excluded #(bases F i) #(bases (dropCol F i) j)) :
    #(dropCol (dropCol F i) j) + 17 ≤ #F := by
  have := at_least_half F ne
  have := size F i j
  unfold Excluded at cert
  omega

theorem eleven (ne : j ≠ i) (a : 5 ≤ #(bases F i)) (b : 5 ≤ #(bases F j))
    (s : #(bases F i) ≤ 7)
    (cert : ¬Excluded #(bases F i) #(bases (dropCol F i) j)) :
    11 ≤ #(bases (dropCol F i) j) := by
  have := at_least_half F ne
  unfold Excluded at cert
  omega


/-- If z occurs only with j, none of the upper endpoints at j contains z. -/
lemma outside_gap (ne : z ≠ j) (dom : ∀ X ∈ H, z ∈ X → j ∈ X) :
    degree H z + #(bases H j) ≤ degree H j := by
  let S := H.filter fun A => z ∈ A
  let U := H.filter fun A => j ∈ A
  let f : Finset α → Finset α := insert j
  have sub : S ∪ (bases H j).image f ⊆ U := by
    intro A ha
    rcases mem_union.mp ha with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,dom _ (mem_filter.mp h).1 (mem_filter.mp h).2⟩
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(both.mp hb).2,mem_insert_self ..⟩
  have dis : Disjoint S ((bases H j).image f) := by
    refine disjoint_left.mpr fun A a h => ?_
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    have t := (mem_filter.mp a).2
    exact (both.mp hb).1.2 (dom B (both.mp hb).1.1 ((mem_insert.mp t).resolve_left ne))
  have inj : Set.InjOn f ↑(bases H j) := by
    intro A a B b he
    simpa [f,erase_insert (both.mp a).1.2,erase_insert (both.mp b).1.2] using
      congrArg (fun Y : Finset α => Y.erase j) he
  have p := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at p
  exact p

theorem first_order_bound (dom : ∀ X ∈ dropCol F i, z ∈ X → j ∈ X) :
    degree (bases F i) z ≤ degree (bases F i) j := by
  apply card_le_card
  intro A a
  obtain ⟨b,c⟩ := mem_filter.mp a
  have p := both.mp b
  exact mem_filter.mpr ⟨b,dom _ (projected (missing.mpr p.1)) c⟩

theorem joint_price {x y r t a b : ℤ} (first : x ≤ 1-r+2*(b+1))
    (second : y ≤ t-2) (gap : b+t ≤ a) :
    x+y ≤ 1-r-t+2*a := by omega

lemma lifted (h : X ∈ dropCol F i) : X ∈ F ∨ insert i X ∈ F := by
  obtain ⟨A,a,rfl⟩ := mem_image.mp h
  by_cases p : i ∈ A
  · right
    rwa [insert_erase p]
  left
  rwa [erase_eq_of_notMem p]

lemma absent (h : X ∈ dropCol F i) : i ∉ X := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp h
  simp

/-- A projected edge lifts to a parallel edge or to the increasing diagonal. -/
theorem lift_edge (hc : Joined F) (ne : j ≠ i) (h : X ∈ bases (dropCol F i) j) :
    X ∈ bases F j ∨ insert i X ∈ bases F j ∨ (X ∈ F ∧ insert i (insert j X) ∈ F) := by
  obtain ⟨⟨a,b⟩,c⟩ := both.mp h
  rcases lifted a with u|u <;> rcases lifted c with v|v
  · exact Or.inl (both.mpr ⟨⟨u,b⟩,v⟩)
  · exact Or.inr (Or.inr ⟨u,v⟩)
  · have y : insert j (insert i X) ∈ F := by
      have id : insert i X ∪ insert j X = insert j (insert i X) := by
        ext z
        simp only [mem_union,mem_insert]
        tauto
      exact id ▸ hc _ u _ v
    exact Or.inr (Or.inl (both.mpr ⟨⟨u,by simp [ne,b]⟩,y⟩))
  · rw [insert_comm] at v
    exact Or.inr (Or.inl (both.mpr ⟨⟨u,by simp [ne,b]⟩,v⟩))

end Frankl.DoubleProjection
