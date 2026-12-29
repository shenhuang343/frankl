module

public import Frankl.DensePower

/-!
# Enlarging an upper face one row at a time without violating its shadow cap
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma fits_cone (b : B ⊆ V.powerset) : B ⊆ cone V B :=
  fun X x => mem_cone.mpr ⟨mem_powerset.mp (b x),X,x,Subset.rfl⟩

lemma high_cone (V : Finset α) (B : CubeFamily α) : High V (cone V B) := by
  refine ⟨filter_subset ..,?_⟩
  intro X x Y y v
  obtain ⟨_,Z,z,k⟩ := mem_cone.mp x
  exact mem_cone.mpr ⟨y,Z,z,k.trans v⟩

lemma next_set (f : High V H) (d : B ⊆ H) (e : #B < #H) :
    ∃ X ∈ H, X ∉ B ∧ ∀ Y ⊆ V, X ⊆ Y → Y ∈ insert X B := by
  have z : (H \ B).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset d];omega)
  obtain ⟨X,x,k⟩ := exists_max_image (H \ B) card z
  obtain ⟨a,b⟩ := mem_sdiff.mp x
  refine ⟨X,a,b,?_⟩
  intro Y y u
  by_cases p : Y ∈ B
  · exact mem_insert_of_mem p
  have q := k Y (mem_sdiff.mpr ⟨f.2 _ a Y y u,p⟩)
  exact mem_insert.mpr (.inl (eq_of_subset_of_card_le u q).symm)

lemma next_shadow (b : B ⊆ V.powerset) (g : 3*#(cone V B) < 2^#V)
    (s : 3*(#B+1) < 2^#V) :
    ∃ X ⊆ V, X ∉ B ∧ (∀ Y ⊆ V, X ⊆ Y → Y ∈ insert X B) ∧
      3*#(cone V (insert X B)) < 2^#V := by
  have h := high_cone V B
  rcases lt_or_ge #B #(cone V B) with l|l
  · obtain ⟨X,x,k,t⟩ := next_set h (fits_cone b) l
    refine ⟨X,(mem_cone.mp x).1,k,t,lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card ?_)) g⟩
    intro Y y
    obtain ⟨a,Z,z,q⟩ := mem_cone.mp y
    rcases mem_insert.mp z with rfl|r
    · exact h.2 _ x Y a q
    exact mem_cone.mpr ⟨a,Z,r,q⟩
  obtain ⟨X,x,k,t⟩ := next_set (all_high V) b (by rw [card_powerset];omega)
  refine ⟨X,mem_powerset.mp x,k,t,?_⟩
  have e : cone V B = B := (eq_of_subset_of_card_le (fits_cone b) l).symm
  have u : cone V (insert X B) ⊆ insert X B := by
    intro Y y
    obtain ⟨a,Z,z,q⟩ := mem_cone.mp y
    rcases mem_insert.mp z with rfl|r
    · exact t Y a q
    exact mem_insert_of_mem (show Y ∈ B by rw [← e];exact mem_cone.mpr ⟨a,Z,r,q⟩)
  have d := card_le_card u
  rw [card_insert_of_notMem k] at d
  omega


lemma insert_stable (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (s : Stable A B)
    (e : X ⊆ V) (p : ∀ Y ⊆ V, X ⊆ Y → Y ∈ insert X B) :
    Stable A (insert X B) := by
  constructor
  · intro Y y Z z
    rcases mem_insert.mp y with rfl|v <;> rcases mem_insert.mp z with rfl|w
    · exact p _ (union_subset e e) subset_union_left
    · exact p _ (union_subset e (mem_powerset.mp (b w))) subset_union_left
    · exact p _ (union_subset (mem_powerset.mp (b v)) e) subset_union_right
    exact mem_insert_of_mem (s.1 _ v _ w)
  intro Y y Z z
  rcases mem_insert.mp y with rfl|v
  · exact p _ (union_subset e (mem_powerset.mp (a z))) subset_union_left
  exact mem_insert_of_mem (s.2 _ v _ z)

theorem fill (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (s : Stable A B)
    (h : 3*#(cone V B) < 2^#V) (m : ℕ) (k : #B ≤ m) (v : 3*m < 2^#V) :
    ∃ C, B ⊆ C ∧ C ⊆ V.powerset ∧ Stable A C ∧ 3*#(cone V C) < 2^#V ∧ #C=m ∧
      AverageGap.mass C ≤ AverageGap.mass B + (#V:ℝ)*(m-#B) := by
  induction m,k using Nat.le_induction with
  | base => exact ⟨B,Subset.rfl,b,s,h,rfl,by simp⟩
  | succ m _ ih =>
    obtain ⟨C,f,g,q,r,e,d⟩ := ih (by omega)
    obtain ⟨X,x,u,t,w⟩ := next_shadow g r (by omega)
    refine ⟨insert X C,f.trans (subset_insert ..),insert_subset (mem_powerset.mpr x) g,
      insert_stable a g q x t,w,by rw [card_insert_of_notMem u,e],?_⟩
    have l : (#X:ℝ) ≤ #V := by exact_mod_cast card_le_card x
    unfold AverageGap.mass at *
    rw [sum_insert u,Nat.cast_succ]
    linarith only [d,l]

end Frankl.DenseLimit
