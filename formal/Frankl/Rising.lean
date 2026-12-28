module

public import Frankl.UnionImage

/-!
# Rising intervals in a union-closed family
-/

@[expose] public section
namespace Frankl.UnionImage
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def step (A : CubeFamily α) (i : α) (X : Finset α) : Finset α :=
  if insert i X ∈ A then X else insert i X

def lift (A : CubeFamily α) (i : α) := A.image (step A i)

theorem grow : X ⊆ step A i X := by
  unfold step
  split
  · exact Subset.rfl
  · exact subset_insert ..

theorem push (x : X ∈ A) : insert i X ∈ lift A i := by
  by_cases ok : insert i X ∈ A
  · exact mem_image.mpr ⟨insert i X,ok,by simp [step]⟩
  · exact mem_image.mpr ⟨X,x,by simp [step,ok]⟩

theorem retained (x : X ∈ A) (y : insert i X ∈ A) : X ∈ lift A i :=
  mem_image.mpr ⟨X,x,by simp [step,y]⟩

theorem within (a : A ⊆ V.powerset) (u : i ∈ V) : lift A i ⊆ V.powerset := by
  intro Y y
  obtain ⟨X,x,rfl⟩ := mem_image.mp y
  unfold step
  split
  · exact a x
  · exact mem_powerset.mpr (insert_subset_iff.mpr ⟨u,mem_powerset.mp (a x)⟩)

theorem no_collision (i : α) (A : CubeFamily α) :
    Set.InjOn (step A i) (↑A : Set (Finset α)) := by
  intro X x Y y eq
  change X ∈ A at x
  change Y ∈ A at y
  unfold step at eq
  split at eq <;> split at eq
  · exact eq
  · rename_i _ bad
    exact (bad (eq ▸ x)).elim
  · rename_i bad _
    exact (bad (eq.symm ▸ y)).elim
  · rename_i u v
    have nx : i ∉ X := fun t => u (by rwa [insert_eq_of_mem t])
    have ny : i ∉ Y := fun t => v (by rwa [insert_eq_of_mem t])
    simpa only [erase_insert nx,erase_insert ny] using congrArg (fun Z => Z.erase i) eq

theorem survives (h : Covers A P A) (i : α) : Covers (lift A i) P (lift A i) := by
  intro Z z Y y
  obtain ⟨X,x,rfl⟩ := mem_image.mp z
  unfold step
  split
  · rename_i b
    apply retained (h X x Y y)
    simpa only [insert_union] using h _ b _ y
  · rw [insert_union]
    exact push (h X x Y y)

theorem reflects (h : Covers A P A) (x : X ∈ A) (y : Y ∈ P) (s : Y ⊆ step A i X) :
    Y ⊆ X := by
  unfold step at s
  split at s
  · exact s
  · rename_i miss
    intro j b
    rcases mem_insert.mp (s b) with e|v
    · subst j
      have eq : X ∪ Y = insert i X := Subset.antisymm
        (union_subset (subset_insert ..) s)
        (insert_subset_iff.mpr ⟨mem_union_right _ b,subset_union_left⟩)
      exact (miss (eq ▸ h X x Y y)).elim
    · exact v

def Raised (A : CubeFamily α) (S : Finset α) :=
  ∀ X ∈ A, ∀ i ∈ S, insert i X ∈ A

theorem more (a : Raised A S) : Raised (lift A i) (insert i S) := by
  intro Y y j t
  obtain ⟨X,x,rfl⟩ := mem_image.mp y
  rcases mem_insert.mp t with h|v
  · subst j
    unfold step
    split <;> simpa only [insert_idem] using push (i:=i) x
  · unfold step
    split
    · rename_i b
      apply retained (a _ x j v)
      rw [insert_comm]
      exact a _ b j v
    · rw [insert_comm]
      exact push (a _ x j v)


structure Representation (P : CubeFamily α) (V S : Finset α)
    (f : Finset α → Finset α) : Prop where
  box : P.image f ⊆ V.powerset
  high : Raised (P.image f) S
  acts : Covers (P.image f) P (P.image f)
  inc : ∀ X ∈ P, X ⊆ f X
  inv : ∀ X ∈ P, ∀ Y ∈ P, Y ⊆ f X → Y ⊆ X

theorem rise (p : P ⊆ V.powerset) (cl : Joined P) (s : S ⊆ V) :
    ∃ f, Representation P V S f := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨id,?_⟩
    refine ⟨by simpa,?_,by simpa [Covers,Joined] using cl,fun _ _ => Subset.rfl,
      fun _ _ _ _ h => h⟩
    intro X _ i hi
    simp at hi
  | @insert i S _ ih =>
    obtain ⟨hi,u⟩ := insert_subset_iff.mp s
    obtain ⟨f,b⟩ := ih u
    let g := step (P.image f) i ∘ f
    have eq : P.image g = lift (P.image f) i := (image_image ..).symm
    refine ⟨g,?_⟩
    refine ⟨eq.symm ▸ within b.box hi,?_,?_,fun X x => (b.inc _ x).trans grow,?_⟩
    · rw [eq]
      exact more b.high
    · rw [eq]
      exact survives b.acts i
    · intro X x Y y h
      exact b.inv X x Y y (reflects b.acts (mem_image_of_mem _ x) y h)

variable {f : Finset α → Finset α}

theorem Representation.injective (a : Representation P V S f) :
    Set.InjOn f (↑P : Set (Finset α)) := by
  intro X x Y y eq
  exact Subset.antisymm (a.inv _ y _ x (eq ▸ a.inc _ x))
    (a.inv _ x _ y (eq.symm ▸ a.inc _ y))

theorem Representation.under (a : Representation P V S f) (x : X ∈ P) :
    f X ⊆ V := mem_powerset.mp (a.box (mem_image_of_mem _ x))

lemma raised_subset (r : Raised A V) (x : X ∈ A) (s : S ⊆ V) : S ∪ X ∈ A := by
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S _ ih =>
    obtain ⟨hi,b⟩ := insert_subset_iff.mp s
    rw [insert_union]
    exact r _ (ih b) _ hi

def turned (V : Finset α) (A : CubeFamily α) := A.image (fun X => V \ X)

lemma inverse (h : Y ⊆ V) : V \ (V \ Y) = Y :=
  (sdiff_sdiff_self_left ..).trans (inter_eq_right.mpr h)

lemma turn (r : Raised A V) (b : A ⊆ V.powerset) : IsIdeal V (turned V A) := by
  intro Z z
  obtain ⟨X,x,rfl⟩ := mem_image.mp z
  refine ⟨sdiff_subset,?_⟩
  intro Y y
  have hy : Y ⊆ V := y.trans sdiff_subset
  have sun : X ⊆ V \ Y := fun i h => mem_sdiff.mpr
    ⟨mem_powerset.mp (b x) h,fun t => (mem_sdiff.mp (y t)).2 h⟩
  have e := raised_subset r x (show V \ Y ⊆ V from sdiff_subset)
  rw [union_eq_left.mpr sun] at e
  exact mem_image.mpr ⟨V \ Y,e,inverse hy⟩

lemma reverse_inj (b : A ⊆ V.powerset) :
    Set.InjOn (fun X => V \ X) (↑A : Set (Finset α)) := by
  intro X x Y y e
  have h := congrArg (fun Z => V \ Z) e
  simpa only [inverse (mem_powerset.mp (b x)),
    inverse (mem_powerset.mp (b y))] using h

theorem Representation.cost (a : Representation P V V f) :
    ∑ X ∈ P, #(V \ f X) ≤ Frankl.F #P := by
  have h := (turn a.high a.box).total_size
  unfold turned at h
  rw [sum_image (reverse_inj a.box),card_image_of_injOn (reverse_inj a.box),
    sum_image a.injective,card_image_of_injOn a.injective] at h
  exact h


def gap (f : Finset α → Finset α) (X : Finset α) := (f X \ X).powerset.image (X ∪ ·)

theorem bounds (a : Representation P V S f) (x : X ∈ P) (u : U ∈ gap f X) :
    X ⊆ U ∧ U ⊆ f X := by
  obtain ⟨W,w,rfl⟩ := mem_image.mp u
  exact ⟨subset_union_left,union_subset (a.inc _ x) ((mem_powerset.mp w).trans sdiff_subset)⟩

theorem separate (a : Representation P V S f) :
    Set.PairwiseDisjoint (↑P : Set (Finset α)) (gap f) := by
  intro X x Y y ne
  apply disjoint_left.mpr
  intro Z u v
  obtain ⟨b,c⟩ := bounds a x u
  obtain ⟨d,e⟩ := bounds a y v
  exact ne (Subset.antisymm (a.inv Y y X x (b.trans e)) (a.inv X x Y y (d.trans c)))

theorem gap_card (X : Finset α) (f : Finset α → Finset α) :
    #(gap f X) = 2^#(f X \ X) := by
  have inv (U : Finset α) (u : U ∈ (f X \ X).powerset) : (X ∪ U) \ X = U := by
    ext i
    have k : i ∈ U → i ∉ X := fun h => (mem_sdiff.mp (mem_powerset.mp u h)).2
    simp only [mem_sdiff,mem_union]
    tauto
  have inj : Set.InjOn (X ∪ ·) (↑(f X \ X).powerset : Set (Finset α)) := by
    intro U u W w e
    simpa only [inv _ u,inv _ w] using congrArg (fun T => T \ X) e
  rw [gap,card_image_of_injOn inj,card_powerset]

theorem Representation.intervals (a : Representation P V S f) :
    ∑ X ∈ P, 2^#(f X \ X) ≤ #(cone V P) := by
  have sub : P.biUnion (gap f) ⊆ cone V P := by
    intro U u
    obtain ⟨X,x,v⟩ := mem_biUnion.mp u
    obtain ⟨y,z⟩ := bounds a x v
    exact mem_cone.mpr ⟨z.trans (a.under x),X,x,y⟩
  have h := card_le_card sub
  rw [card_biUnion (separate a)] at h
  simpa only [gap_card] using h

theorem combined (a : Q ⊆ V.powerset) (b : P ⊆ V.powerset) (h : Stable Q P) :
    ∃ f : Finset α → Finset α, Representation P V V f ∧
      (∑ X ∈ P, #(V \ f X)) ≤ Frankl.F #P ∧
      #Q * (∑ X ∈ P, 2^#(f X \ X)) ≤ #P * 2^#V := by
  obtain ⟨f,r⟩ := rise b h.1 Subset.rfl
  exact ⟨f,r,r.cost,(Nat.mul_le_mul_left _ r.intervals).trans (stable h a b)⟩


lemma supporting_line (n k : ℕ) : (k+1)*2^n ≤ n*2^n + 2^k := by
  by_cases e : k < n
  · exact (Nat.mul_le_mul_right _ e).trans (Nat.le_add_right ..)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp e)
    have h : d+1 ≤ 2^d := by
      induction d with
      | zero => decide
      | succ j ih =>
        rw [pow_succ]
        omega
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_right (2^n) h]

lemma linear_row (a : Representation P V S f) (x : X ∈ P) (r : ℕ) :
    (r+1)*2^#V ≤ #X * 2^#V + #(V \ f X)*2^#V + 2^r*2^#(f X \ X) := by
  have v : #X + #(f X \ X) + #(V \ f X) = #V := by
    rw [Nat.add_comm #X,card_sdiff_add_card_eq_card (a.inc _ x),
      Nat.add_comm,card_sdiff_add_card_eq_card (a.under x)]
  have h := supporting_line #V (r + #(f X \ X))
  rw [pow_add] at h
  nlinarith [congrArg (· * 2^#V) v]

/-- The piecewise linear version of the relative average-size inequality. -/
theorem rank_bound (a : Q ⊆ V.powerset) (b : P ⊆ V.powerset) (h : Stable Q P) (r : ℕ) :
    #P * (r+1) * #Q ≤ ((∑ X ∈ P, #X) + Frankl.F #P) * #Q + #P * 2^r := by
  obtain ⟨f,v,g,j⟩ := combined a b h
  have total := sum_le_sum (s:=P) (fun X x => linear_row v x r)
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← sum_mul,← mul_sum] at total
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^#V)
  calc
    _ = #P * ((r+1)*2^#V) * #Q := by ring
    _ ≤ _ := Nat.mul_le_mul_right #Q total
    _ ≤ _ := by
      have a₁ := Nat.mul_le_mul_right (2^#V * #Q) g
      have a₂ := Nat.mul_le_mul_right (2^r) j
      nlinarith only [a₁,a₂]

end Frankl.UnionImage
