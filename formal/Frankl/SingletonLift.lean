module
public import Frankl.DoubleProjection

/-!
# A singleton in the double projection

A point on its own comes from a triple. Every projected row through it
has a lift with both erased coordinates. The same accounting bounds
the number of exterior groups that can avoid this point.
-/
@[expose] public section
namespace Frankl.SingletonLift
open Finset LocalWeights BasePattern WeakBias SixEdges

variable {α : Type*} [DecidableEq α] {F H K : Finset (Finset α)}
    {i j x y : α} {A T X Z : Finset α}

def eraseTwo (i j : α) (A : Finset α) := (A.erase i).erase j

def active (F : Finset (Finset α)) (i j : α) :=
  (F.filter fun X => i ∈ X).image (eraseTwo i j)

theorem image_eq (F : Finset (Finset α)) (i j : α) :
    F.image (eraseTwo i j) = dropCol (dropCol F i) j := by
  rw [dropCol,dropCol,image_image]
  rfl

lemma cost (F : Finset (Finset α)) (i j : α) :
    #(active F i j) ≤ degree F i := card_image_le

lemma inside (F : Finset (Finset α)) (i j : α) :
    active F i j ⊆ dropCol (dropCol F i) j := by
  rw [← image_eq]
  exact image_mono _ (filter_subset _ _)

theorem force_up (hc : Joined F) (a : A ∈ active F i j)
    (z : Z ∈ dropCol (dropCol F i) j) : A ∪ Z ∈ active F i j := by
  obtain ⟨X,h,rfl⟩ := mem_image.mp a
  rw [← image_eq] at z
  obtain ⟨Y,k,rfl⟩ := mem_image.mp z
  obtain ⟨b,c⟩ := mem_filter.mp h
  refine mem_image.mpr ⟨X ∪ Y,mem_filter.mpr ⟨hc _ b _ k,mem_union_left _ c⟩,?_⟩
  simp only [eraseTwo,erase_union_distrib]

lemma singleton_active (small : ∀ B ∈ F, B ≠ ∅ → 3 ≤ #B)
    (a : {x} ∈ dropCol (dropCol F i) j) : {x} ∈ active F i j := by
  rw [← image_eq] at a
  obtain ⟨A,b,e⟩ := mem_image.mp a
  have ne : A ≠ ∅ := by
    rintro rfl
    have p := congrArg card e
    simp [eraseTwo] at p
  refine mem_image.mpr ⟨A,mem_filter.mpr ⟨b,?_⟩,e⟩
  by_contra ni
  unfold eraseTwo at e
  rw [erase_eq_of_notMem ni] at e
  have u := small _ b ne
  have v : A ⊆ insert j {x} := by
    rw [← e]
    exact fun y hy => by
      by_cases h : y = j
      · simp [h]
      exact mem_insert_of_mem (mem_erase.mpr ⟨h,hy⟩)
  have t := (card_le_card v).trans (card_insert_le _ _)
  rw [card_singleton] at t
  omega

lemma through (hc : Joined F) (a : {x} ∈ active F i j) :
    {X ∈ dropCol (dropCol F i) j | x ∈ X} ⊆ active F i j := by
  intro X h
  obtain ⟨u,v⟩ := mem_filter.mp h
  simpa [v] using force_up hc a u

lemma split (H : Finset (Finset α)) (x : α) :
    degree H x + #(without H x) = #H :=
  card_filter_add_card_filter_not (fun A => x ∈ A)

lemma half (h : ∀ A ∈ H, insert x A ∈ H) : #H ≤ 2*degree H x := by
  have u := split H x
  have e : without H x ⊆ bases H x := by
    intro A ha
    exact both.mpr ⟨missing.mp ha,h A (missing.mp ha).1⟩
  have := (card_le_card e).trans (DoubleProjection.edge_bounds H x).1
  omega

lemma add (hc : Joined H) (a : {x} ∈ H) : ∀ A ∈ H, insert x A ∈ H :=
  fun A ha => by simpa using hc _ a _ ha

theorem three_quarters (hc : Joined H) (a : {x} ∈ H) (b : {y} ∈ H) (ne : y ≠ x)
    (sub : {X ∈ H | x ∈ X} ⊆ K) (sub' : {X ∈ H | y ∈ X} ⊆ K) :
    3*#H ≤ 4*#K := by
  have g := half (add hc a)
  have h : #(without H x) ≤ 2 * degree (without H x) y := by
    apply half
    intro A ha
    obtain ⟨u,v⟩ := missing.mp ha
    exact missing.mpr ⟨add hc b A u,by simp [v,ne.symm]⟩
  have s : {X ∈ without H x | y ∈ X} ⊆ {X ∈ K | x ∉ X} := by
    intro A ha
    obtain ⟨u,v⟩ := mem_filter.mp ha
    obtain ⟨i,j⟩ := missing.mp u
    exact mem_filter.mpr ⟨sub' (mem_filter.mpr ⟨i,v⟩),j⟩
  have p := card_le_card s
  have k : degree H x ≤ degree K x :=
    card_le_card fun _ he => mem_filter.mpr ⟨sub he,(mem_filter.mp he).2⟩
  change degree (without H x) y ≤ #(without K x) at p
  have := split H x
  have := split K x
  omega

theorem unique_singleton {D : ℕ} (hc : Joined F)
    (small : ∀ B ∈ F, B ≠ ∅ → 3 ≤ #B) (cap : degree F i ≤ D)
    (size : 4*D < 3*#(dropCol (dropCol F i) j))
    (a : {x} ∈ dropCol (dropCol F i) j) (b : {y} ∈ dropCol (dropCol F i) j) :
    y = x := by
  by_contra h
  have v := three_quarters (SixEdges.closed (SixEdges.closed hc i) j) a b h
    (through hc (singleton_active small a)) (through hc (singleton_active small b))
  have := cost F i j
  omega

lemma small_exception (h : {X ∈ H | x ∈ X} ⊆ K)
    (he : ∀ A ∈ H, insert x A ∈ H) : 2*#(without K x) + #H ≤ 2*#K := by
  have g := half he
  have k : degree H x ≤ degree K x :=
    card_le_card fun _ w => mem_filter.mpr ⟨h w,(mem_filter.mp w).2⟩
  have := split K x
  omega

theorem few_exteriors (hc : Joined F) (a : {x} ∈ active F i j)
    (u : A ∈ active F i j) (miss : x ∉ A) (sub : A ⊆ T) :
    2 * #((without (dropCol (dropCol F i) j) x).image (fun B => B \ T)) +
      #(dropCol (dropCol F i) j) ≤ 2*degree F i := by
  have incl : (without (dropCol (dropCol F i) j) x).image (fun B => B \ T) ⊆
      (without (active F i j) x).image (fun B => B \ T) := by
    intro B hb
    obtain ⟨Y,h,rfl⟩ := mem_image.mp hb
    obtain ⟨y,z⟩ := missing.mp h
    refine mem_image.mpr ⟨A ∪ Y,missing.mpr ⟨force_up hc u y,by simp [miss,z]⟩,?_⟩
    ext t
    simp only [mem_sdiff,mem_union]
    have l : t ∈ A → t ∈ T := fun v => sub v
    tauto
  have f := small_exception (through hc a)
    (add (SixEdges.closed (SixEdges.closed hc i) j) (inside F i j a))
  have := (card_le_card incl).trans card_image_le
  have := cost F i j
  omega

/-- The lifts through x that miss i can all be discarded without
changing the two-coordinate image. -/
theorem through_loss (hc : Joined F) (a : {x} ∈ active F i j) (xi : x ≠ i) (xj : x ≠ j) :
    degree (without F i) x + #(dropCol (dropCol F i) j) ≤ #F := by
  let S := (without F i).filter (fun Y => x ∈ Y)
  have sub : S ⊆ F := fun _ h => (missing.mp (mem_filter.mp h).1).1
  have cov : dropCol (dropCol F i) j ⊆ (F \ S).image (eraseTwo i j) := by
    intro Y h
    by_cases e : x ∈ Y
    · obtain ⟨B,hB,v⟩ := mem_image.mp (through hc a (mem_filter.mpr ⟨h,e⟩))
      refine mem_image.mpr ⟨B,mem_sdiff.mpr ⟨(mem_filter.mp hB).1,?_⟩,v⟩
      intro p
      exact (missing.mp (mem_filter.mp p).1).2 (mem_filter.mp hB).2
    rw [← image_eq] at h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨B,mem_sdiff.mpr ⟨hB,?_⟩,rfl⟩
    intro p
    exact e (mem_erase.mpr ⟨xj,mem_erase.mpr ⟨xi,(mem_filter.mp p).2⟩⟩)
  have := (card_le_card cov).trans card_image_le
  have := card_sdiff_add_card_eq_card sub
  change #S + _ ≤ _
  omega

lemma all_group_tops (hc : Joined F) (u : A ∈ active F i j) (sub : A ⊆ T)
    (z : T ∪ Z ∈ dropCol (dropCol F i) j) : T ∪ Z ∈ active F i j := by
  simpa [← union_assoc,union_eq_right.mpr sub] using force_up hc u z

end Frankl.SingletonLift
