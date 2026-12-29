module

public import Frankl.QuarterKnots

/-!
# The integer threshold and dimension six
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {m w a b v : ℕ} {h y : ℝ}

lemma price_log (p : 0 < m) :
    log ((m:ℝ)^(2*m)*2^(7*m)) = 2*((m:ℝ)*lg m+7/2*m)*log 2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  unfold lg
  have u := ln
  field_simp

lemma integer (p : 0 < m) : (m:ℝ)*lg m+7/2*m < 2*w ↔
    m^(2*m)*2^(7*m) < 2^(4*w) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have c : m^(2*m)*2^(7*m) < 2^(4*w) ↔
      (m:ℝ)^(2*m)*2^(7*m) < 2^(4*w) := by norm_cast
  conv_rhs => rw [c,← log_lt_log_iff (by positivity) (by positivity),price_log p,log_pow]
  push_cast
  rw [mul_lt_mul_iff_left₀ ln]
  constructor <;> intro u <;> linarith only [u]

lemma from_table {k : ℕ} (p : 0 < m) (z : m^(2*m)*2^(7*m) < 2^(4*k)) (s : k ≤ w) :
    (m:ℝ)*lg m+7/2*m < 2*w :=
  (integer p).mpr (z.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

set_option exponentiation.threshold 400 in
lemma table_six (p : 10 ≤ m) (t : m ≤ 19)
    (a : 9*m ≤ 2*w+23) (b : 17*m ≤ 4*w+34)
    (d : 10*m ≤ 2*w+40) (q : m = 10 → 35 ≤ w) :
    (m:ℝ)*lg m+7/2*m < 2*w := by
  rcases (show m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact from_table (k:=35) (by decide) (by decide) (by omega)
  · exact from_table (k:=39) (by decide) (by decide) (by omega)
  · exact from_table (k:=43) (by decide) (by decide) (by omega)
  · exact from_table (k:=47) (by decide) (by decide) (by omega)
  · exact from_table (k:=52) (by decide) (by decide) (by omega)
  · exact from_table (k:=56) (by decide) (by decide) (by omega)
  · exact from_table (k:=61) (by decide) (by decide) (by omega)
  · exact from_table (k:=65) (by decide) (by decide) (by omega)
  · exact from_table (k:=70) (by decide) (by decide) (by omega)
  · exact from_table (k:=75) (by decide) (by decide) (by omega)

lemma ten_rows (m : a+b=10) (d : Discrete 5 a w)
    (f : Charges (2^5) h b (2*v-5*b))
    (single : a=9 → b=1 → 4 ≤ v) : 35 ≤ w+v+b := by
  have t : a ≤ 9 := d.count
  have u : 8*a ≤ 2*w+12 := d.three
  have c : 100*(13*b) ≤ 400*v+192 := by exact_mod_cast
    (show (100:ℝ)*(13*b) ≤ 400*v+192 by linarith only [f.base])
  by_cases k : a=9
  · have := single k (by omega)
    omega
  omega

lemma single_upper (cl : Joined A) (r : Reduces A) (s : Stable A B)
    (m : #A=9) (q : #B=1) : 4 ≤ ∑ X ∈ B, #X := by
  obtain ⟨X,x,d⟩ := big_row cl r (Subset.refl A) (by omega)
  obtain ⟨Y,y⟩ := card_pos.mp (show 0 < #B by omega)
  have v := single_le_sum (f:=fun Z : Finset α => #Z) (fun _ _ => Nat.zero_le _) (s.2 Y y X x)
  exact d.trans ((card_le_card subset_union_right).trans v)


theorem dimension_six (rule : Rule α) (cl : Joined P) (r : Reduces P) (V : Finset α)
    (s : #V = 6) (m : 10 ≤ #(P ∩ V.powerset)) :
    (#(P ∩ V.powerset):ℝ)*lg #(P ∩ V.powerset)+7/2*#(P ∩ V.powerset) <
      2*AverageGap.mass (P ∩ V.powerset) := by
  have t := discrete cl r V
  have z := (dense rule cl r V (by omega)).small s
  have f := (lines rule.plain cl r V (by omega)).low
  rw [← CountAll.whole_weight] at z f ⊢
  rw [s] at t f z
  norm_num at z f
  refine table_six m t.count ?_ ?_ t.four ?_
  · exact_mod_cast (show (9:ℝ)*#(P ∩ V.powerset) ≤ 2*(∑ X ∈ P ∩ V.powerset, #X:ℕ)+23 by
      push_cast at *
      linarith only [z])
  · have l : 51*#(P ∩ V.powerset) ≤ 12*(∑ X ∈ P ∩ V.powerset, #X)+104 := by
      exact_mod_cast (show (51:ℝ)*#(P ∩ V.powerset) ≤ 12*(∑ X ∈ P ∩ V.powerset, #X:ℕ)+104 by
        push_cast at *
        linarith only [f])
    omega
  obtain ⟨i,u,b,k⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have g : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  have j := stable_face cl i (V.erase i)
  have p := rule.plain _ _ _ a g j b.le k
  have d := discrete cl r (V.erase i)
  have e : #(V.erase i)=5 := by have := card_erase_add_one u; omega
  unfold MinimumShadow.surplus at p
  rw [e,← CountAll.whole_weight] at p
  rw [e] at d
  intro v
  rw [eq,stack_size (notMem_erase i V) a g] at v
  have w := ten_rows v d p (single_upper (closed_part cl _) (downward r inter_subset_left) j)
  have y : (35:ℝ) ≤ AverageGap.mass (P ∩ V.powerset) := by
    rw [eq,mass_stack (notMem_erase i V) a g,← CountAll.whole_weight,← CountAll.whole_weight]
    exact_mod_cast w
  rw [← CountAll.whole_weight] at y
  exact_mod_cast y

end Frankl.QuarterMean
