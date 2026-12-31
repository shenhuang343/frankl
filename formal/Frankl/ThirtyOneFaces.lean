module

public import Frankl.ThirtyOneSample

/-!
# Recounting both faces without a closure hypothesis on the sample
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

/-- In these counts we only need containment in the corresponding faces. -/
structure PairOfFaces (V : Finset α) (P : CubeFamily α) (i : α) (A C : CubeFamily α) : Prop where
  low : A ⊆ face₀ (V.erase i) P
  up : C ⊆ face₁ i (V.erase i) P

lemma Sample.rows_zero (p : Sample V P) (hi : i ∈ V) (w : A ⊆ face₀ (V.erase i) P)
    (v : S ⊆ V.erase i) (u : #S ≤ 4) :
    (2:ℝ)^#S * #(rows S A 0) ≤ (2:ℝ)^#(V.erase i)/4 := by
  have n := p.size
  have t := card_erase_add_one hi
  have m : #(V.erase i \ S) + #S = #(V.erase i) := by
    rw [card_sdiff_of_subset v,Nat.sub_add_cancel (card_le_card v)]
  have z := p.sparse (V.erase i \ S) (sdiff_subset.trans (erase_subset ..)) (by omega) (by omega)
  have a := card_le_card (rows_sub w S)
  have b : (4:ℝ)*#(rows S A 0) ≤ 2^#(V.erase i \ S) := by
    exact_mod_cast (show 4*#(rows S A 0) ≤ 2^#(V.erase i \ S) by omega)
  rw [← m,pow_add]
  linarith only [mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 2^#S by positivity)]

lemma PairOfFaces.lower (p : Sample V P) (hi : i ∈ V) (v : PairOfFaces V P i A C) :
    Lower (V.erase i) A (coverAt (V.erase i) A) := by
  have a : A ⊆ (V.erase i).powerset := v.low.trans (filter_subset ..)
  exact ⟨⟨fun _ _ => rising_cover _ _ _,fun _ _ _ z => coverAt_here z,
    fun _ _ => coverAt_sub a _⟩,fun _ _ => coverAt_fit ..,fun _ w _ u => p.rows_zero hi v.low w u⟩

lemma PairOfFaces.lift (p : P ⊆ V.powerset) (v : PairOfFaces V P i A C) : C ⊆ lifted V P i := by
  intro X x
  obtain ⟨a,b⟩ := mem_face₁.mp (v.up x)
  exact mem_face₁.mpr ⟨a,coverAt_sub p _ (mem_filter.mpr ⟨b,mem_insert_self ..⟩)⟩

lemma PairOfFaces.upper (p : P ⊆ V.powerset) (_hi : i ∈ V) (v : PairOfFaces V P i A C)
    (d : lifted V P i ⊆ D) (r : Rising (V.erase i) D) :
    Upper (V.erase i) C (lifted V P i) D (other V P i D) := by
  refine ⟨⟨?_,?_,?_⟩,v.lift p,d,fun _ _ => inter_subset_right,?_⟩
  · intro j _ X x k hk
    obtain ⟨a,b⟩ := mem_inter.mp x
    obtain ⟨s,t⟩ := mem_face₁.mp a
    have u := rising_cover V P j _ t _ (mem_of_mem_erase hk)
    rw [insert_comm] at u
    exact mem_inter.mpr ⟨mem_face₁.mpr ⟨insert_subset_iff.mpr ⟨hk,s⟩,u⟩,r _ b _ hk⟩
  · intro j hj X x
    have u := coverAt_here (mem_face₁.mp (mem_inter.mp x).1).2
    exact (mem_insert.mp u).resolve_left (mem_erase.mp hj).1
  · intro j _ X x
    obtain ⟨y,u⟩ := mem_filter.mp x
    obtain ⟨s,t⟩ := mem_face₁.mp (v.up y)
    exact mem_inter.mpr ⟨mem_face₁.mpr ⟨s,coverAt_sub p _
      (mem_filter.mpr ⟨t,mem_insert_of_mem u⟩)⟩,d (v.lift p y)⟩
  intro j hj X x n
  exact erase_lift hj x fun u => n (mem_inter.mpr
    ⟨mem_face₁.mpr ⟨(mem_face₁.mp x).1,u⟩,d x⟩)

lemma PairOfFaces.occurrences (p : P ⊆ V.powerset) (hi : i ∈ V) (v : PairOfFaces V P i A C) (j : α) :
    #(col A j) + #(col C j) ≤ #(col P j) := by
  rw [halves (P:=col P j) ((filter_subset ..).trans p) hi]
  apply Nat.add_le_add
  · apply card_le_card
    intro X x
    obtain ⟨s,t⟩ := mem_filter.mp x
    obtain ⟨a,b⟩ := mem_face₀.mp (v.low s)
    exact mem_face₀.mpr ⟨a,mem_filter.mpr ⟨b,t⟩⟩
  apply card_le_card
  intro X x
  obtain ⟨s,t⟩ := mem_filter.mp x
  obtain ⟨a,b⟩ := mem_face₁.mp (v.up s)
  exact mem_face₁.mpr ⟨a,mem_filter.mpr ⟨b,mem_insert_of_mem t⟩⟩

lemma PairOfFaces.include_low (v : PairOfFaces V P i A C) (j : α) :
    coverAt (V.erase i) A j ⊆ face₀ (V.erase i) (coverAt V P j) := by
  intro X x
  obtain ⟨s,Y,y,t,b⟩ := mem_coverAt.mp x
  exact mem_face₀.mpr ⟨s,mem_coverAt.mpr
    ⟨s.trans (erase_subset ..),Y,(mem_face₀.mp (v.low y)).2,t,b⟩⟩

lemma PairOfFaces.extra (hi : i ∈ V) (v : PairOfFaces V P i A C) (j : α) (D : CubeFamily α) :
    #(coverAt (V.erase i) A j \ D) + #(other V P i D j) ≤
      #(face₁ i (V.erase i) (coverAt V P j)) := by
  have w : Disjoint (coverAt (V.erase i) A j \ D) (other V P i D j) :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_inter.mp y).2
  rw [← card_union_of_disjoint w]
  refine card_le_card (union_subset ?_ inter_subset_left)
  intro X x
  obtain ⟨a,b⟩ := mem_face₀.mp (v.include_low j (mem_sdiff.mp x).1)
  exact mem_face₁.mpr ⟨a,rising_cover V P j X b i hi⟩

lemma PairOfFaces.closures (hi : i ∈ V) (v : PairOfFaces V P i A C) (j : α) (D : CubeFamily α) :
    #(coverAt (V.erase i) A j) + #(coverAt (V.erase i) A j \ D) +
      #(other V P i D j) ≤ #(coverAt V P j) := by
  rw [halves (coverAt_fit ..) hi,add_assoc]
  exact Nat.add_le_add (card_le_card (v.include_low j)) (v.extra hi j D)


end Frankl.NearQuarter
