module

public import Frankl.Facets

/-!
# A finite local test with a lower bound on the weight of one-step groups

Use the least residual per generator among sources bringing at least
two extra coordinates. The resulting expression is affine in the size
of the one-step part. It suffices to test the two ends of its interval.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

def forced (j h t : ℕ) := (h+1-t/j)*j

structure PayLine (k t m S : ℕ) (R : ℕ → ℝ) (w D c : ℝ) : Prop where
  base : 0 ≤ D + (S:ℝ)*c
  first : ∀ j : ℕ, 0 < j → j ≤ t → j ≤ S → j*2+m ≤ k → c ≤ R j - 2*w
  other : ∀ j h : ℕ, 0 < j → 2 ≤ h → j ≤ t → j*2^h+m ≤ k →
    j+forced j h t ≤ S →
    0 ≤ D + (forced j h t:ℝ)*c + ((S:ℝ)-(forced j h t:ℝ))*(R j - 2*(h:ℝ)*w)

def Pays (k : ℕ) (R : ℕ → ℝ) (w : ℝ) : Prop :=
  (∀ t : ℕ, 0 < t → t ≤ k → ∃ c : ℝ, PayLine k t 0 (k-t) R w ((t:ℝ)*R t) c) ∧
  (∀ m : ℕ, 0 < m → 2*m ≤ k → ∃ c : ℝ, PayLine k m m (k-2*m) R w 0 c)

variable {k t m S : ℕ} {D w c : ℝ} {R : ℕ → ℝ}

theorem endpoint {u v q f : ℝ}
    (le : f ≤ u) (cap : u ≤ v) (a : 0 ≤ D+v*c)
    (b : 0 ≤ D+f*c+(v-f)*q) : 0 ≤ D+u*c+(v-u)*q := by
  rcases le_total c q with h|h
  · linarith [mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr h)]
  · linarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h)]

theorem PayLine.sum {β : Type*} [DecidableEq β] (p : PayLine k t m S R w D c)
    (T : Finset β) (j h : β → ℕ)
    (total : ∑ x ∈ T, j x = S) (pos : ∀ x ∈ T, 0 < j x)
    (step : ∀ x ∈ T, 0 < h x) (root : ∀ x ∈ T, j x ≤ t)
    (cap : ∀ x ∈ T, j x * 2^(h x)+m ≤ k)
    (floor : ∀ x ∈ T, forced (j x) (h x) t ≤ ∑ y ∈ T with h y = 1, j y) :
    0 ≤ D + ∑ x ∈ T, (j x:ℝ)*(R (j x)-2*(h x:ℝ)*w) := by
  let P := T.filter fun x => h x = 1
  let Q := T.filter fun x => ¬ h x = 1
  let B (x : β) := R (j x)-2*(h x:ℝ)*w
  have add : (∑ x ∈ P, j x) + (∑ x ∈ Q, j x) = S :=
    (sum_filter_add_sum_filter_not T _ j).trans total
  have real : (∑ x ∈ P, (j x:ℝ)) + (∑ x ∈ Q, (j x:ℝ)) = (S:ℝ) := by
    exact_mod_cast add
  have lower : (∑ x ∈ P, (j x:ℝ))*c ≤ ∑ x ∈ P, (j x:ℝ)*B x := by
    rw [sum_mul]
    apply sum_le_sum
    intro x hx
    obtain ⟨xt,eq⟩ := mem_filter.mp hx
    have le : j x ≤ S := total ▸ single_le_sum (f:=j) (fun _ _ => Nat.zero_le _) xt
    have b := p.first _ (pos _ xt) (root _ xt) le (by simpa only [eq,pow_one] using cap _ xt)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [B,eq,Nat.cast_one,mul_one] using b
  change 0 ≤ D + ∑ x ∈ T, (j x:ℝ)*B x
  rw [← sum_filter_add_sum_filter_not T (fun x => h x = 1)]
  change 0 ≤ D + ((∑ x ∈ P, (j x:ℝ)*B x) + ∑ x ∈ Q, (j x:ℝ)*B x)
  rcases Q.eq_empty_or_nonempty with nil|ne
  · rw [nil,sum_empty,add_zero] at real ⊢
    rw [real] at lower
    linarith [p.base]
  obtain ⟨z,hz,minz⟩ := exists_min_image Q B ne
  obtain ⟨zt,n1⟩ := mem_filter.mp hz
  have le := single_le_sum (f:=j) (fun _ _ => Nat.zero_le _) hz
  have f : forced (j z) (h z) t ≤ ∑ x ∈ P, j x := floor _ zt
  have obj := p.other _ _ (pos _ zt) (by have := step _ zt; omega) (root _ zt)
    (cap _ zt) (by omega)
  have res : (∑ x ∈ Q, (j x:ℝ))*B z ≤ ∑ x ∈ Q, (j x:ℝ)*B x := by
    rw [sum_mul]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (minz x hx) (by positivity)
  have final := endpoint (u:=(∑ x ∈ P, (j x:ℝ))) (by exact_mod_cast f)
    (by linarith [show 0 ≤ ∑ x ∈ Q, (j x:ℝ) by positivity]) p.base obj
  rw [show (S:ℝ)-(∑ x ∈ P, (j x:ℝ)) = ∑ x ∈ Q, (j x:ℝ) by linarith] at final
  unfold B at *
  linarith


variable {α : Type*} [DecidableEq α] {A : CubeFamily α}
variable {X Z : Finset α} {i : α}

private theorem extra_zero (a : X ∈ arrows A Z i) :
    #(extra i X Z) = 0 ↔ X = Z.erase i := by
  obtain ⟨_,miss,hg⟩ := mem_arrows.mp a
  obtain ⟨iz,sub⟩ := insert_subset_iff.mp (mem_gens.mp hg).1
  constructor
  · intro e
    have le : Z ⊆ insert i X := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp e)
    exact Subset.antisymm (subset_erase.mpr ⟨sub,miss⟩)
      fun _ hj => (mem_insert.mp (le (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
  · rintro rfl
    rw [extra,insert_erase iz]
    simp

private theorem spread (a : X ∈ arrows A Z i) (hz : Z ∈ A) :
    #(gens A X) * 2^#(extra i X Z) + #(holes A Z i) ≤ #(gens A Z) := by
  have first := arrow_count hz a
  have total := card_filter_add_card_filter_not (s:=gens A Z) (fun y => i ∈ y)
  unfold holes
  omega

theorem Pays.arrows (p : Pays #(gens A Z) R w) (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z) :
    ∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*(2*(#(extra i X Z):ℝ)*w) ≤
    ∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*R #(gens A X) := by
  let F := Frankl.arrows A Z i
  let T := F.erase (Z.erase i)
  let o := Z.erase i
  let size (X : Finset α) := #(gens A X)
  let steps (X : Finset α) := #(extra i X Z)
  let val (X : Finset α) := (size X:ℝ)*(R (size X)-2*(steps X:ℝ)*w)
  have S (X) (hx : X ∈ T) : X ∈ Frankl.arrows A Z i := mem_of_mem_erase hx
  have key (X) (hx : X ∈ T) : 0 < steps X :=
    Nat.pos_of_ne_zero (fun z => ne_of_mem_erase hx ((extra_zero (S X hx)).mp z))
  have eq : T.filter (fun X => steps X = 1) = oneStep A Z i := by
    ext X
    unfold T
    rw [oneStep,mem_filter,mem_erase,mem_filter]
    refine ⟨fun w => ⟨w.1.2,w.2⟩, fun r => ⟨⟨?_,r.1⟩,r.2⟩⟩
    intro u
    have z := (extra_zero r.1).mpr u
    exact zero_ne_one (z.symm.trans r.2)
  let t := #(holes A (rootRow A Z i) i)
  have large (X) (hx : X ∈ T) : size X ≤ t := root_bound h hz (S X hx)
  have floor (X) (hx : X ∈ T) :
      forced (size X) (steps X) t ≤ ∑ Y ∈ T with steps Y = 1, size Y := by
    rw [eq]
    exact oneStep_bound h hz (S X hx)
  have total : (∑ X ∈ F, size X) + 2*#(holes A Z i) = #(gens A Z) :=
    incoming_partition h hz hi
  rw [← sub_nonneg,← sum_sub_distrib]
  simp_rw [← mul_sub]
  change 0 ≤ ∑ X ∈ F, val X
  by_cases r : Z.erase i ∈ A
  · have no := (holes_empty_of_direct r).resolve_right (not_not.mpr hi)
    have root : t = size o := by unfold t size o; rw [root_capacity,ite_eq_left r]
    have direct : o ∈ F := (arrow_empty hi r).1
    have split : (∑ X ∈ T, size X) + size o = ∑ X ∈ F, size X :=
      sum_erase_add _ _ direct
    have pos : 0 < t := root.symm ▸ gen_pos A o
    obtain ⟨c,g⟩ := p.1 t pos (by omega)
    have pay : 0 ≤ (t:ℝ)*R t + ∑ X ∈ T, val X :=
      g.sum T size steps (by omega) (fun X _ => gen_pos A X) key large
        (fun X hx => by simpa only [no] using spread (S _ hx) hz) floor
    have vo : val o = (t:ℝ)*R t := by
      have step : steps o = 0 := (arrow_empty hi r).2
      simp [val,step,root]
    rw [← add_sum_erase _ _ direct,vo]
    exact pay
  · have root : t = #(holes A Z i) := by unfold t; rw [root_capacity,ite_eq_right r]
    have eq' : T = F := erase_eq_of_notMem fun he => r (mem_arrows.mp he).1
    have pos : 0 < t := by
      rw [root]
      apply card_pos.mpr
      refine ⟨Z.erase i, mem_filter.mpr ⟨?_,notMem_erase _ _⟩⟩
      refine mem_gens.mpr ⟨erase_subset _ _,?_⟩
      intro W hw sub
      by_cases iw : i ∈ W
      · exact (insert_erase hi).symm ▸ insert_subset_iff.mpr ⟨iw,sub⟩
      · have z : Z.erase i = Z ∩ W :=
          Subset.antisymm (subset_inter (erase_subset _ _) sub)
            (subset_erase.mpr ⟨inter_subset_left, fun u => iw (mem_inter.mp u).2⟩)
        exact (r (z.symm ▸ h Z hz W hw)).elim
    obtain ⟨c,g⟩ := p.2 t pos (by omega)
    have pay : 0 ≤ 0 + ∑ X ∈ T, val X :=
      g.sum T size steps (by rw [eq']; omega) (fun X _ => gen_pos A X) key large
        (fun X hx => by rw [root];exact spread (S _ hx) hz) floor
    simpa only [zero_add,eq'] using pay

theorem Pays.paired (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z)
    {g R : ℕ → ℝ} {w b : ℝ}
    (p : Pays #(gens A Z) (corrected #(gens A Z) R g b) w) :
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*(2*(#(extra i X Z):ℝ)*w)) +
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*g #(gens A X)) +
    (#(gens A Z):ℝ)*g #(gens A Z) +
    2*(#(holes A Z i):ℝ)*(b/(#(gens A Z):ℝ)-g #(gens A Z)) ≤
    (∑ X ∈ Frankl.arrows A Z i, (#(gens A X):ℝ)*R #(gens A X)) + b := by
  exact paired_summary h hz hi (p.arrows h hz hi)

end Frankl
