module

public import Frankl.CubeBoundary

/-!
# An attaining example for each dyadic index
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def exampleCube (V : Finset α) (i : α) :=
  stack i (V.powerset.erase V) {∅}

lemma example_sub (V : Finset α) (i : α) :
    exampleCube V i ⊆ (insert i V).powerset := by
  intro X x
  rcases mem_union.mp x with a|b
  · exact mem_powerset.mpr ((mem_powerset.mp (mem_erase.mp a).2).trans (subset_insert ..))
  obtain ⟨Y,y,rfl⟩ := mem_image.mp b
  rw [mem_singleton.mp y]
  simp

lemma example_size (hi : i ∉ V) :
    #(exampleCube V i) = 2^#V := by
  have x : ({∅} : CubeFamily α) ⊆ V.powerset := by simp
  rw [exampleCube,stack_size hi (erase_subset _ _) x,
    card_erase_of_mem (mem_powerset.mpr Subset.rfl),card_powerset,card_singleton]
  have h : 0 < 2^#V := by positivity
  omega

lemma example_arcs (hi : i ∉ V) (u : V.Nonempty) :
    arcs (exampleCube V i) + 2*#V = #V*2^#V + 2 := by
  have x : ({∅} : CubeFamily α) ⊆ V.powerset := by simp
  have y : ({∅} : CubeFamily α) ⊆ V.powerset.erase V := by
    exact singleton_subset_iff.mpr (mem_erase.mpr ⟨u.ne_empty.symm,mem_powerset.mpr (empty_subset _)⟩)
  rw [exampleCube,stack_arcs hi (erase_subset _ _) x,inter_eq_right.mpr y,
    card_singleton,arcs_one]
  have g := erase_cube (Subset.rfl : V ⊆ V)
  omega

lemma example_nonbox (hi : i ∉ V) (p : 2 ≤ #V) : ¬ Box (insert i V) (exampleCube V i) := by
  have n : ∅ ∈ exampleCube V i := by
    have v : V.Nonempty := card_pos.mp (by omega)
    exact mem_union_left _ (mem_erase.mpr ⟨v.ne_empty.symm,mem_powerset.mpr (empty_subset _)⟩)
  have all : ∀ j ∈ insert i V, {j} ∈ exampleCube V i := by
    intro j y
    rcases mem_insert.mp y with rfl|v
    · exact mem_union_right _ (mem_image_of_mem _ (mem_singleton_self ∅))
    have t : {j} ≠ V := by
      intro h
      have e := congrArg card h
      rw [card_singleton] at e
      omega
    exact mem_union_left _ (mem_erase.mpr ⟨t,mem_powerset.mpr (singleton_subset_iff.mpr v)⟩)
  rintro ⟨S,s,W,e⟩
  have same : insert i V ⊆ S := by
    intro j y
    by_contra a
    have q := all j y
    rw [e] at q n
    exact notMem_empty j (((tile_mem.mp n).2 j y a).mpr
      (((tile_mem.mp q).2 j y a).mp (mem_singleton_self _)))
  have k := congrArg card e
  rw [example_size hi,tile_size s,Subset.antisymm s same,card_insert_of_notMem hi,pow_succ] at k
  have h : 0 < 2^#V := by positivity
  omega

lemma example_far (hi : i ∉ V) (p : 2 ≤ #V) (b : Box (insert i V) C) :
    2 ≤ dist (exampleCube V i) C := by
  have l := example_size hi
  have x := size_diff (exampleCube V i) C
  have y := size_diff C (exampleCube V i)
  rw [symm] at y
  have u : 2^2 ≤ 2^#V := Nat.pow_le_pow_right (by decide) p
  have z := dist_balance (exampleCube V i) C
  have n : dist (exampleCube V i) C ≠ 0 :=
    fun e => example_nonbox hi p ((dist_zero _ _).mp e ▸ b)
  obtain ⟨S,s,W,rfl⟩ := b
  have k := tile_size s W
  rcases lt_trichotomy #S #V with g|g|g
  · have w := Nat.pow_le_pow_right (by decide : 0 < 2) (show #S+1 ≤ #V by omega)
    rw [pow_succ] at w
    omega
  · rw [g] at k
    omega
  have w := Nat.pow_le_pow_right (by decide : 0 < 2) (show #V+1 ≤ #S by omega)
  rw [pow_succ] at w
  omega


variable {d j₀ : ℕ}

lemma example_exact (hi : i ∉ V) (p : 0 < j₀) (size : #V = j₀+1) :
    2^j₀ * edgeBoundary (insert i V) (exampleCube V i) =
      2^j₀*((#(insert i V)-#V)*#(exampleCube V i)) + j₀*#(exampleCube V i) := by
  have a := example_arcs hi (card_pos.mp (by omega))
  have t := edge_identity (example_sub V i)
  rw [card_insert_of_notMem hi,example_size hi] at t ⊢
  rw [size,pow_succ] at t a ⊢
  rw [show j₀+1+1-(j₀+1)=1 by omega]
  have e : edgeBoundary (insert i V) (exampleCube V i) = 2^j₀*2 + 2*j₀ := by
    nlinarith only [t,a]
  rw [e]
  ring

theorem attained (p : 0 < j₀) :
    ∃ (V : Finset ℕ) (A : CubeFamily ℕ), A ⊆ V.powerset ∧ #V = j₀+2 ∧
      #A=2^(j₀+1) ∧ (∀ C, Box V C → #A ≤ 2^j₀*dist A C) ∧
      2^j₀ * edgeBoundary V A = 2^j₀*((#V-(j₀+1))*#A) + j₀*#A := by
  let V := range (j₀+1)
  let i := j₀+1
  have hi : i ∉ V := by simp [V,i]
  have b : #V = j₀+1 := card_range _
  refine ⟨insert i V,exampleCube V i,example_sub V i,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem hi,b]
  · rw [example_size hi,b]
  · intro C c
    rw [example_size hi,b,pow_succ]
    exact Nat.mul_le_mul_left _ (example_far hi (by omega) c)
  simpa only [b] using example_exact hi p b

noncomputable def normalized (V : Finset α) (A : CubeFamily α) (d : ℕ) :=
  (edgeBoundary V A : ℝ) / #A - ((#V:ℝ) - d)

theorem ratio_lower (a : A ⊆ V.powerset) (m : #A = 2^d) (j₀ : ℕ) :
    (j₀:ℝ) / 2^j₀ ≤ normalized V A d ↔
    2^j₀*((#V-d)*#A)+j₀*#A ≤ 2^j₀ * edgeBoundary V A := by
  have x : 0 < (#A:ℝ) := by rw [m]; positivity
  have y : 0 < (2:ℝ)^j₀ := by positivity
  rw [normalized,le_sub_iff_add_le,le_div_iff₀ x,← mul_le_mul_iff_right₀ y]
  have e : (2:ℝ)^j₀ * (((j₀:ℝ)/2^j₀+(#V-d))*#A) =
      2^j₀*((#V-(d:ℝ))*#A)+j₀*#A := by field_simp; ring
  rw [e,← Nat.cast_sub (size_log a m)]
  norm_cast


lemma ratio_exact (a : A ⊆ V.powerset) (m : #A = 2^d)
    (e : 2^j₀*edgeBoundary V A = 2^j₀*((#V-d)*#A)+j₀*#A) :
    normalized V A d = (j₀:ℝ)/2^j₀ := by
  have x : 0 < (#A:ℝ) := by rw [m]; positivity
  have y : 0 < (2:ℝ)^j₀ := by positivity
  have k : 2^j₀*(edgeBoundary V A:ℝ) =
      2^j₀*(((#V-d:ℕ):ℝ)*#A)+j₀*#A := by exact_mod_cast e
  rw [Nat.cast_sub (size_log a m)] at k
  unfold normalized
  field_simp
  linarith only [k]

def values (j₀ : ℕ) : Set ℝ :=
  {x | ∃ (V : Finset ℕ) (A : CubeFamily ℕ) (d : ℕ), A ⊆ V.powerset ∧ #A = 2^d ∧
    (∀ C, Box V C → #A ≤ 2^j₀ * dist A C) ∧ normalized V A d = x}

/-- Ellis, Conjecture 11. The infimum is attained. -/
theorem dyadic_minimum (p : 0 < j₀) : IsLeast (values j₀) ((j₀:ℝ)/2^j₀) := by
  constructor
  · obtain ⟨V,A,a,_,m,b,e⟩ := attained p
    exact ⟨V,A,j₀+1,a,m,b,ratio_exact a m e⟩
  rintro _ ⟨V,A,d,a,m,b,rfl⟩
  exact (ratio_lower a m j₀).mpr (lower_bound a m p fun C c _ => b C c)

theorem ellis_eleven (p : 0 < j₀) : sInf (values j₀) = (j₀:ℝ)/2^j₀ :=
  (dyadic_minimum p).csInf_eq


/-- The three-vertex example also attains the linear stability rate. -/
theorem sharp_rate {γ : ℝ} (valid : ∀ (V : Finset ℕ) (A : CubeFamily ℕ), A ⊆ V.powerset →
    A.Nonempty → ∃ C, Box V C ∧ γ * dist A C ≤ excess A) : γ ≤ rate := by
  let V := range 2
  let A := V.powerset.erase V
  have p : #V = 2 := card_range _
  have m : #A = 3 := by
    unfold A
    rw [card_erase_of_mem (mem_powerset.mpr Subset.rfl),card_powerset,p]
    decide
  have x := erase_cube (Subset.rfl : V ⊆ V)
  change arcs A + 2*#V = #V*2^#V at x
  rw [p] at x
  have r : excess A = rate := by
    rw [expression,excess,m,show arcs A=4 by omega]
    norm_num
  by_cases l : 0 ≤ γ
  · obtain ⟨C,⟨S,s,W,rfl⟩,b⟩ := valid V A (erase_subset _ _) (card_pos.mp (by omega))
    have h := card_le_card s
    have n : #A ≠ #(tile V S W) := by
      rw [m,tile_size s W]
      rcases (show #S=0 ∨ #S=1 ∨ #S=2 by omega) with u|u|u <;> norm_num [u]
    have t : dist A (tile V S W) ≠ 0 := fun e => n (congrArg card ((dist_zero ..).mp e))
    have f : (1:ℝ) ≤ dist A (tile V S W) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr t
    rw [r] at b
    exact (le_mul_of_one_le_right l f).trans b
  exact (le_of_not_ge l).trans positive

end Frankl.EdgeStability
