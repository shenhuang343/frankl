module

public import Frankl.LinearBound

/-!
# Regular sufficiency and the exact degree threshold for linear systems
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r d : ℕ}

def Regular (V : Finset α) (P : CubeFamily α) (d : ℕ) :=
  ∀ i ∈ V, #(P.filter (i ∈ ·)) = d

noncomputable def unitRate (r : ℕ) := (r:ℝ) / ((2:ℝ)^r-1)

lemma unit_mono {s : ℕ} (g : 0 < s) (a : s ≤ r) :
    unitRate r ≤ unitRate s := by
  induction r, a using Nat.le_induction with
  | base => exact le_rfl
  | succ r h ih =>
    refine le_trans ?_ ih
    have p : 0 < r := g.trans_le h
    have b : 0 < (2:ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) p.ne')
    have x : 0 < (2:ℝ)^(r+1)-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    rw [unitRate,unitRate,div_le_div_iff₀ x b,Nat.cast_add,Nat.cast_one,pow_succ]
    have z : (1:ℝ) ≤ r := by exact_mod_cast p
    linarith only [mul_le_mul_of_nonneg_right z (show (0:ℝ) ≤ 2^r by positivity)]

lemma regular_price (p : Uniform P r) (z : 0 < r) (g : Regular V P d)
    (x : 2^r ≤ r*d+1) : Priced V P (fun _ => 1) := by
  intro i hi
  have b : 0 < (2:ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) z.ne')
  refine ⟨fun _ => unitRate r,fun _ _ => div_nonneg (Nat.cast_nonneg _) b.le,?_,?_⟩
  · intro X h W a y
    have m := card_le_card a
    rw [size_on_link p h] at m
    simpa [price,unitRate] using unit_mono (card_pos.mpr y) m
  rw [sum_const,nsmul_eq_mul,link,card_image_of_injOn (erase_inj P i),g _ hi,
    unitRate,← mul_div_assoc,le_div_iff₀ b]
  have h : (2:ℝ)^r ≤ r*d+1 := by exact_mod_cast x
  linarith only [h]

theorem regular_fc (v : V.Nonempty) (f : P ⊆ V.powerset) (p : Uniform P r)
    (z : 0 < r) (l : SimpleLinks V P) (g : Regular V P d) (x : 2^r ≤ r*d+1) :
    FC V P := by
  have a : FaceTest V P (fun _ => 1) :=
    linear_suffices f (fun _ => zero_le_one) l (regular_price p z g x)
  have t : 0 < ∑ _i ∈ V, (1:ℝ) := by simpa using card_pos.mpr v
  exact fun _ h y => abundant f (fun _ _ => zero_le_one) t a h y

theorem regular_iff [Infinite α] (v : V.Nonempty) (f : P ⊆ V.powerset) (p : Uniform P r)
    (z : 0 < r) (l : SimpleLinks V P) (g : Regular V P d) :
    FC V P ↔ 2^r ≤ r*d+1 :=
  ⟨degree_fc v f p (fun i hi => (g i hi).le) z,regular_fc v f p z l g⟩

/-- A regular system is complete although all its small subfamilies fail
the restricted inequalities, assuming the finite expansion condition. -/
theorem local_global [Infinite α] (v : V.Nonempty) (f : P ⊆ V.powerset) (p : Uniform P r)
    (h : 3 ≤ r) (l : SimpleLinks V P) (g : Regular V P d)
    (a : 2^r ≤ r*d+1) (b : r*d ≤ 2^r+r-2) {m : ℕ}
    (y : ∀ J ⊆ P, #J ≤ m → 40*r*#J ≤ 40*#(J.biUnion id)+#J) :
    FC V P ∧ ∀ J ⊆ P, #J ≤ m → ¬Pass V J ∧ ¬FC V J := by
  refine ⟨regular_fc v f p (by omega) l g a,fun J j t => ?_⟩
  have e : Expands J r := fun K k => y _ (k.trans j) ((card_le_card k).trans t)
  have z : AtMost V J d := fun i hi =>
    (card_le_card (filter_subset_filter _ j)).trans (g _ hi).le
  have u : Uniform J r := fun X x => p X (j x)
  exact ⟨expansion_fails (j.trans f) u z e h b,expansion_incomplete v (j.trans f) u z e h b⟩


lemma support_mono (v : P ⊆ V.powerset) : P.biUnion id ⊆ V := by
  intro i hi
  obtain ⟨X,x,u⟩ := mem_biUnion.mp hi
  exact mem_powerset.mp (v x) u

theorem subsystem (f : P ⊆ V.powerset) (p : Uniform P r) (h : 3 ≤ r)
    (g : AtMost V P d) (b : r*d ≤ 2^r+r-2)
    (j : H ⊆ P) (e : Expands H r) :
    ¬Pass (H.biUnion id) H := by
  have a := support_mono (j.trans f)
  have v : H ⊆ (H.biUnion id).powerset :=
    fun X x => mem_powerset.mpr fun i hi => mem_biUnion.mpr ⟨X,x,hi⟩
  exact expansion_fails v (fun X x => p X (j x)) (fun i hi =>
    (card_le_card (filter_subset_filter _ j)).trans (g _ (a hi))) e h b


theorem complete_subfamily [Infinite α] (v : V.Nonempty)
    (f : P ⊆ V.powerset) (p : Uniform P r) (h : 3 ≤ r)
    (g : AtMost V P d) (b : r*d ≤ 2^r+r-2)
    (j : H ⊆ P) (c : FC (H.biUnion id) H) :
    ∃ J ⊆ H, 40*#(J.biUnion id)+#J < 40*r*#J := by
  by_contra! o
  have a := support_mono (j.trans f)
  have u : FC V H := by
    intro F y z
    obtain ⟨i,hi,t⟩ := c F y z
    exact ⟨i,a hi,t⟩
  exact expansion_incomplete v (j.trans f) (fun X x => p X (j x))
    (fun i hi => (card_le_card (filter_subset_filter _ j)).trans (g i hi)) o h b u

end Frankl.FactorCosts
