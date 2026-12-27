module

public import Frankl.Flexible

/-!
# The precise deficit in the sum over incoming groups

The upper generators that do not come from another class pair with
the generators omitting the distinguished bit. This leaves an extra
deduction per omission in that direction.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {A : CubeFamily α}
variable {X Y Z y : Finset α} {i : α}

def holes (A : CubeFamily α) (Z : Finset α) (i : α) :=
  (gens A Z).filter fun y => i ∉ y

theorem incoming_partition (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z) :
    (∑ X ∈ arrows A Z i, #(gens A X)) + 2*#(holes A Z i) = #(gens A Z) := by
  let S := (arrows A Z i).biUnion (gens A)
  let H := holes A Z i
  have pair : (↑(arrows A Z i) : Set (Finset α)).PairwiseDisjoint (gens A) := by
    intro X hx Y hy ne
    exact disjoint_left.mpr fun _ h1 h2 =>
      ne (gen_unique (mem_arrows.mp hx).1 (mem_arrows.mp hy).1 h1 h2)
  have avoid (y : Finset α) (hy : y ∈ S) : i ∉ y := by
    obtain ⟨X,hx,gy⟩ := mem_biUnion.mp hy
    exact fun e => (mem_arrows.mp hx).2.1 ((mem_gens.mp gy).1 e)
  have dis : Disjoint S H := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨X,hx,gy⟩ := mem_biUnion.mp hy
    have eq := gen_unique (mem_arrows.mp hx).1 hz gy (mem_filter.mp hy').1
    exact (mem_arrows.mp hx).2.1 (eq.symm ▸ hi)
  have miss (y) (hy : y ∈ S ∪ H) : i ∉ y :=
    (mem_union.mp hy).elim (avoid _) (fun m => (mem_filter.mp m).2)
  have inj : Set.InjOn (insert i) (↑(S ∪ H) : Set (Finset α)) := by
    intro x hx y hy e
    have a := congrArg (fun q => q.erase i) e
    simpa only [erase_insert (miss _ hx),erase_insert (miss _ hy)] using a
  have eq : (gens A Z).filter (fun y => i ∈ y) = (S ∪ H).image (insert i) := by
    ext y
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨gy,iy⟩
      have sub := (mem_gens.mp gy).1
      have lower := (erase_subset i y).trans sub
      obtain ⟨X,hx,gx⟩ := h.gen_exists ⟨Z,hz,lower⟩
      refine ⟨y.erase i,?_,insert_erase iy⟩
      by_cases j : i ∈ X
      · have xz := (mem_gens.mp gx).2 Z hz lower
        have yz : y ⊆ X := by
          rw [← insert_erase iy]
          exact insert_subset_iff.mpr ⟨j,(mem_gens.mp gx).1⟩
        have r := Subset.antisymm xz ((mem_gens.mp gy).2 _ hx yz)
        exact mem_union_right _ (mem_filter.mpr ⟨r ▸ gx,notMem_erase _ _⟩)
      · have ar := (arrow_image_iff hz hx gx j).mpr
          (show insert i (y.erase i) ∈ gens A Z by rwa [insert_erase iy])
        exact mem_union_left _ (mem_biUnion.mpr ⟨X,ar,gx⟩)
    · rintro ⟨x,hw,rfl⟩
      refine ⟨?_,mem_insert_self ..⟩
      rcases mem_union.mp hw with a|b
      · obtain ⟨X,ar,gx⟩ := mem_biUnion.mp a
        exact (arrow_image_iff hz (mem_arrows.mp ar).1 gx (mem_arrows.mp ar).2.1).mp ar
      · have ⟨m,c⟩ := mem_gens.mp (mem_filter.mp b).1
        exact mem_gens.mpr ⟨insert_subset_iff.mpr ⟨hi,m⟩,
          fun W hw inc => c W hw ((subset_insert i x).trans inc)⟩
  have sum := card_filter_add_card_filter_not (s:=gens A Z) (fun y => i ∈ y)
  rw [eq,card_image_of_injOn inj,card_union_of_disjoint dis] at sum
  rw [← card_biUnion pair]
  change #S + 2*#H = _
  change #S + #H + #H = _ at sum
  omega


/-- Use the exact deficit from the incoming partition in the profile
comparison. Each omitted bit contributes twice the unused share. -/
theorem paired_summary (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z)
    {g R : ℕ → ℝ} {w b : ℝ}
    (cmp : ∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*(2*(#(extra i X Z):ℝ)*w) ≤
      ∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*corrected #(gens A Z) R g b #(gens A X)) :
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*(2*(#(extra i X Z):ℝ)*w)) +
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*g #(gens A X)) +
    (#(gens A Z):ℝ)*g #(gens A Z) +
    2*(#(holes A Z i):ℝ)*(b/(#(gens A Z):ℝ)-g #(gens A Z)) ≤
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*R #(gens A X)) + b := by
  have z : 0 < (#(gens A Z):ℝ) := by exact_mod_cast gen_pos A Z
  have total :
      (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)) + 2*(#(holes A Z i):ℝ) =
      (#(gens A Z):ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast incoming_partition h hz hi
  have share := congrArg
    (fun t : ℝ => t*(b/(#(gens A Z):ℝ)-g #(gens A Z))) total
  rw [mul_sub (#(gens A Z):ℝ), mul_div_cancel₀ _ z.ne'] at share
  simp only [corrected,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul] at cmp
  linarith

theorem Fits.paired (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z)
    {g R : ℕ → ℝ} {w b : ℝ}
    (p : Fits #(gens A Z) (corrected #(gens A Z) R g b) w) :
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*(2*(#(extra i X Z):ℝ)*w)) +
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*g #(gens A X)) +
    (#(gens A Z):ℝ)*g #(gens A Z) +
    2*(#(holes A Z i):ℝ)*(b/(#(gens A Z):ℝ)-g #(gens A Z)) ≤
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*R #(gens A X)) + b := by
  exact paired_summary h hz hi (p.arrows h hz hi)

/-- A simple size-independent lower bound for the extra share. -/
theorem raise_rate {j w b g c d : ℝ} (pos : 0 < j)
    (small : 2*j*g ≤ b) (cw : w ≤ 1/j) (le : c ≤ d) (limit : d ≤ c+b/2) :
    d*w ≤ c*w + (b/j-g) := by
  have eq : b/j-g ≥ (d-c)/j := by
    rw [ge_iff_le, le_sub_iff_add_le, le_div_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
    linarith
  have r := mul_le_mul_of_nonneg_left cw (sub_nonneg.mpr le)
  linarith [show (d-c)*(1/j) = (d-c)/j by ring]

end Frankl
