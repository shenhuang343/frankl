module

public import Frankl.IntervalBudget
public import Frankl.GapLines

/-!
# A uniform additive gap above the average set size threshold
-/

@[expose] public section
namespace Frankl.AverageGap
open Finset LocalWeights UnionImage Real CommonBinary WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {f : Finset α → Finset α}

lemma turned_mass (a : Representation P V V f) :
    mass (turned V (P.image f)) = ∑ X ∈ P, (#(V \ f X):ℝ) := by
  unfold mass turned
  rw [sum_image (reverse_inj a.box),sum_image a.injective]

lemma jensen (a : Representation P V V f) (z : P.Nonempty) :
    (#P:ℝ) * lg #P ≤ mass P + mass (turned V (P.image f)) := by
  have t := sum_le_sum (s:=P) (fun X x => log_row a x (card_pos.mpr z))
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,← sum_mul,
    ← sum_div,← mul_sum,mul_one] at t
  have e : (∑ X ∈ P, (2:ℝ)^#(f X \ X)) ≤ 2^#V := by exact_mod_cast allotted a
  have r := (div_le_iff₀ (by positivity : (0:ℝ) < 2^#V)).mpr
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) #P))
  rw [turned_mass a]
  unfold mass lg
  rw [← mul_div_assoc]
  apply (div_le_iff₀ ln).mpr
  linarith

lemma log_width (k : ℕ) {m : ℝ} (p : 0 < m) : lg (2^k/m) = k - lg m := by
  unfold lg
  rw [log_div (by positivity) p.ne',log_pow,sub_div,mul_div_cancel_right₀ _ ln.ne']

noncomputable def balance (P H : CubeFamily α) (S : Finset α) : ℝ :=
  mass P + mass H - (#P:ℝ) * #S

lemma long_line (a : Representation P V V f) (S : Finset α) :
    2*((#P:ℝ)-2^#S) ≤ balance P (turned V (P.image f)) S := by
  have w : (#P:ℝ) * (#S+2) ≤ (∑ X ∈ P, (#X:ℝ)) + (∑ X ∈ P, (#(V \ f X):ℝ)) + 2 * 2^#S :=
    by exact_mod_cast twice a S
  unfold balance
  rw [turned_mass a]
  unfold mass
  linarith

lemma short_line (a : Representation P V V f) (s : S ⊆ V) :
    (#P:ℝ)-2^#S + #(shortRows P f #(V \ S))/2 ≤ balance P (turned V (P.image f)) S := by
  have w : (#P:ℝ) * (2*(#S+1)) + #(shortRows P f #(V \ S)) ≤
      2*(∑ X ∈ P, (#X:ℝ)) + 2*(∑ X ∈ P, (#(V \ f X):ℝ)) + 2 * 2^#S :=
    by exact_mod_cast reserve a s
  unfold balance
  rw [turned_mass a]
  unfold mass
  linarith

theorem missing_line (a : Representation P V V f) (s : S ⊆ V) (d : Sparse P)
    (m : 5 ≤ #P) (k : (#P:ℝ) ≤ 2*2^#S) :
    (#P:ℝ) - 2^#S + 2^#S/3 - #(S.powerset \ turned V (P.image f)) ≤
      balance P (turned V (P.image f)) S := by
  have v : 2 ≤ #S := by
    by_contra! u
    have w : 2^#S ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    have x : #P ≤ 2*2^#S := by exact_mod_cast k
    omega
  have t : 2 * (2:ℝ)^#S ≤ 6 * (#(S.powerset \ turned V (P.image f)):ℝ) +
      3 * #(shortRows P f #(V \ S)) := by exact_mod_cast short_bound a d v
  linarith only [t,short_line a s]


lemma wide (a : Representation P V V f) (s : S ⊆ V) (d : Sparse P)
    (m : 5 ≤ #P) :
    (#P:ℝ)/5 ≤ (7:ℝ)/30 * cost (turned V (P.image f)) S +
      mass P + mass (turned V (P.image f)) - (#P:ℝ)*lg #P := by
  let H := turned V (P.image f)
  have z : P.Nonempty := card_pos.mp (by omega)
  have p : 0 < (#P:ℝ) := by exact_mod_cast card_pos.mpr z
  have k : #H = #P := turned_size a
  have e : (2:ℝ)^#S + #(H \ S.powerset) = (#P:ℝ) + #(S.powerset \ H) := by
    have t := card_sdiff_add_card_inter H S.powerset
    have u := card_sdiff_add_card_inter S.powerset H
    rw [inter_comm,card_powerset] at u
    exact_mod_cast (show 2^#S + #(H \ S.powerset) = #P + #(S.powerset \ H) by omega)
  have b : (#P:ℝ) - 2^#S ≤ balance P H S := by
    have i := short_line a s
    change _ ≤ balance P H S at i
    linarith [Nat.cast_nonneg (α:=ℝ) #(shortRows P f #(V \ S))]
  have u : 0 ≤ balance P H S + (#P:ℝ)*lg (2^#S/#P) := by
    rw [log_width _ p]
    unfold balance H
    linarith only [jensen a z]
  have r := line_bound p (by positivity) (by positivity) e b (long_line a S)
    u (missing_line a s d m)
  rw [log_width _ p, ← price] at r
  unfold balance H at r
  linarith only [r]

/-- The uniform additive gap under the internal density condition. -/
theorem sparse_gap (p : P ⊆ V.powerset) (cl : Joined P) (m : 5 ≤ #P) (d : Sparse P) :
    log #P / (2 * log 2) + 1/5 ≤ (∑ X ∈ P, (#X:ℝ)) / #P := by
  obtain ⟨f,a⟩ := rise p cl Subset.rfl
  have z : 0 < (#P:ℝ) := by exact_mod_cast (by omega : 0 < #P)
  have n : (turned V (P.image f)).Nonempty := card_pos.mp (by rw [turned_size a]; omega)
  obtain ⟨S,s,b⟩ := cube (turn a.high a.box) n
  have g := wide a s d m
  unfold defect at b
  rw [turned_size a] at b
  apply (le_div_iff₀ z).mpr
  rw [show log #P / (2*log 2) = lg #P / 2 by unfold lg; ring]
  change (lg #P/2+1/5)*(#P:ℝ) ≤ mass P
  linarith only [b,g]

/-- A strict counterexample has mean size at least half the binary logarithm plus one fifth. -/
theorem strict_gap (p : P ⊆ V.powerset) (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (r : ∀ i, 2 * degree P i < #P) :
    log #P / (2 * log 2) + 1/5 ≤ (∑ X ∈ P, (#X:ℝ)) / #P :=
  sparse_gap p cl (five cl r z) (sparse cl r)

/-- The low-average case of the union-closed sets conjecture. -/
theorem abundant (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ)) / #P < log #P / (2 * log 2) + 1/5) :
    ∃ i, #P ≤ 2 * degree P i := by
  have p : P ⊆ (P.biUnion id).powerset :=
    fun X x => mem_powerset.mpr fun _ u => mem_biUnion.mpr ⟨X,x,u⟩
  by_contra! h
  exact (strict_gap p cl z h).not_gt low

end Frankl.AverageGap
