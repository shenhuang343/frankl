module

public import Frankl.MarkedGap
public import Frankl.FaceNetwork

/-!
# The top generator class above a minimal nonempty row
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- A nonempty row minimal among all nonempty rows. -/
structure Atom (H : CubeFamily α) (X : Finset α) : Prop where
  mem : X ∈ H
  pos : X.Nonempty
  least : ∀ Y ∈ H, Y ⊆ X → Y = ∅ ∨ Y = X

lemma Atom.push (h : H ⊆ V.powerset) (a : Atom H X) (g : Y ∈ gens (dual V H) (V \ X))
    (u : U ⊆ X) (p : U.Nonempty) : Y ∪ U ∈ gens (dual V H) V := by
  obtain ⟨s,t⟩ := mem_gens.mp g
  refine mem_gens.mpr ⟨union_subset (s.trans sdiff_subset) (u.trans (mem_powerset.mp (h a.mem))),?_⟩
  intro Z z r
  obtain ⟨D,d,rfl⟩ := mem_image.mp z
  have e : V \ X ⊆ V \ D := t _ (mem_image_of_mem _ d) (subset_union_left.trans r)
  have b : D ⊆ X := by
    intro j hj
    by_contra n
    exact (mem_sdiff.mp (e (mem_sdiff.mpr ⟨mem_powerset.mp (h d) hj,n⟩))).2 hj
  rcases a.least D d b with q|q
  · simp [q]
  obtain ⟨i,hi⟩ := p
  exact ((mem_sdiff.mp (r (mem_union_right _ hi))).2 (q ▸ u hi)).elim

lemma Atom.arrow (h : H ⊆ V.powerset) (a : Atom H X) (hi : i ∈ X) :
    V \ X ∈ arrows (dual V H) V i := by
  have v : V \ X ∈ gens (dual V H) (V \ X) :=
    mem_gens.mpr ⟨Subset.rfl,fun _ _ u => u⟩
  have t := a.push h v (singleton_subset_iff.mpr hi) (singleton_nonempty i)
  rw [union_comm,singleton_union] at t
  exact mem_arrows.mpr ⟨mem_image_of_mem _ a.mem,fun u => (mem_sdiff.mp u).2 hi,t⟩

/-- Adjoining any nonempty part of the atom gives a different generator of the top. -/
theorem Atom.generators (h : H ⊆ V.powerset) (a : Atom H X) :
    #(gens (dual V H) (V \ X)) * (2^#X-1) ≤ #(gens (dual V H) V) := by
  have e : ∅ ∈ X.powerset := mem_powerset.mpr (empty_subset _)
  rw [← card_powerset,← card_erase_of_mem e,← card_product]
  let push (p : Finset α × Finset α) := p.1 ∪ p.2
  let M := gens (dual V H) (V \ X) ×ˢ (X.powerset.erase ∅)
  have undo (p) (g : p ∈ M) : push p \ X = p.1 ∧ push p ∩ X = p.2 := by
    obtain ⟨y,u⟩ := mem_product.mp g
    have s := (mem_gens.mp y).1
    have t := mem_powerset.mp (mem_of_mem_erase u)
    constructor <;> ext j <;> simp only [push,mem_sdiff,mem_union,mem_inter] <;>
      have w : j ∈ p.1 → j ∉ X := fun b => (mem_sdiff.mp (s b)).2
    all_goals
      have r : j ∈ p.2 → j ∈ X := fun b => t b
      tauto
  refine card_le_card_of_injOn push ?_ ?_
  · intro p g
    obtain ⟨y,u⟩ := mem_product.mp g
    exact a.push h y (mem_powerset.mp (mem_of_mem_erase u))
      (ne_empty_iff_nonempty.mp (mem_erase.mp u).1)
  intro p hp q hq u
  have v := undo p hp
  rw [u] at v
  exact Prod.ext (v.1.symm.trans (undo q hq).1) (v.2.symm.trans (undo q hq).2)

lemma coefficient {r : ℕ} (h : 3 ≤ r) : 7*(2*r-1) ≤ 5*(2^r-1) := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ n e ih =>
    rw [pow_succ]
    omega

noncomputable def gain (n : ℕ) : ℝ := 1-(2*(n:ℝ)-1)/(2^n-1)

lemma gain_min {n : ℕ} (h : 3 ≤ n) : 2/7 ≤ gain n := by
  have p : (1:ℕ) < 2^n := one_lt_pow₀ (by decide) (by omega)
  have b : (0:ℝ) < 2^n-1 := sub_pos.mpr (by exact_mod_cast p)
  have s : 7*(2*(n:ℝ)-1) ≤ 5*((2:ℝ)^n-1) := by
    have g : 7*(2*(n:ℝ))+5 ≤ 5*2^n+7 := by
      exact_mod_cast (show 7*(2*n)+5 ≤ 5*2^n+7 by have := coefficient h; omega)
    linarith only [g]
  unfold gain
  rw [le_sub_comm,div_le_iff₀ b]
  linarith only [s]


lemma Atom.profit_bound (h : H ⊆ V.powerset) (a : Atom H X) (hi : i ∈ X) :
    gain #X ≤ profit (dual V H) i (V \ X) V := by
  have k : 0 < #X := card_pos.mpr a.pos
  have e : extra i (V \ X) V = X.erase i := by
    ext j
    have p : j ∈ X → j ∈ V := fun x => mem_powerset.mp (h a.mem) x
    simp only [extra,mem_sdiff,mem_insert,mem_erase]
    tauto
  have d : (0:ℝ) < #(gens (dual V H) V) := by exact_mod_cast gen_pos (dual V H) V
  have n : (1:ℕ) < 2^#X := one_lt_pow₀ (by decide) (by omega)
  have m : (0:ℝ) < 2^#X-1 := sub_pos.mpr (by exact_mod_cast n)
  have j : (#(gens (dual V H) (V \ X)):ℝ) * (2^#X-1) ≤ #(gens (dual V H) V) := by
    have u := Nat.cast_le (α:=ℝ) |>.mpr (a.generators h)
    rwa [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at u
  have f : sizeRatio (dual V H) V (V \ X) ≤ 1/(2^#X-1) := by
    rw [sizeRatio,div_le_div_iff₀ d m,one_mul]
    exact j
  have l : (#(X.erase i):ℝ)+1 = #X := by exact_mod_cast card_erase_add_one hi
  rw [gain,profit,ite_eq_left (a.arrow h hi),e]
  have t : 0 ≤ 2*(#(X.erase i):ℝ)+1 := by positivity
  rw [← l,div_eq_mul_one_div]
  have z := mul_le_mul_of_nonneg_left f t
  linarith only [z]

end Frankl.AtomFC
