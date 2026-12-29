module

public import Frankl.UpperMemory

/-!
# Five dense estimates using projection and integer rounding
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n a b w v u : ℕ} {h y x X : ℝ}

lemma wide_start (s : 5 ≤ n) (d : Discrete n a w)
    (r : FullRows.Bound (2^n) a u) :
    Wide (2^n) a ((n:ℝ)*a-2*w) u := by
  have l := four_half s d
  have f : ((n:ℝ)+4)*a-2*w ≤ 2/3*2^n := by
    rcases le_or_gt n 6 with e|e
    · have k := d.four
      have p : 3*((n+4)*a) ≤ 6*w+2*2^n := by
        rcases (show n=5 ∨ n=6 by omega) with rfl|rfl <;>
          norm_num [LevelGap.bounds,nextBounds,clip] at * <;> omega
      have t : (3:ℝ)*((n+4)*a) ≤ 6*w+2*2^n := by exact_mod_cast p
      linarith only [t]
    linarith only [(table d e).four]
  have t : (30:ℝ)*a ≤ 7*2^n+15*u := by exact_mod_cast r.main
  constructor <;> linarith only [t,f,l]

lemma five_quarter (d : Discrete 5 a w) :
    (5:ℝ)*a-2*w+17/4*a ≤ 73/100*2^5 := by
  have k : (a:ℝ) ≤ 9 := by exact_mod_cast (show a ≤ 9 from d.count)
  have z : (9:ℝ)*a ≤ 2*w+21 := by exact_mod_cast (show 9*a ≤ 2*w+21 from d.four)
  linarith only [k,z]

lemma six_three (d : Discrete 5 a w) (f : Caps (2^5) h y b (2*v-5*b)) :
    9*(a+b:ℝ)-2*(w+v+b) ≤ 23 := by
  have c : 9*a ≤ 2*w+21 := d.four
  have p : 1000*(7*b) ≤ 2000*v+2336 := by
    exact_mod_cast (show (1000:ℝ)*(7*b) ≤ 2000*v+2336 by linarith only [f.q2])
  have k : (9:ℝ)*(a+b) ≤ 2*(w+v+b)+23 := by
    exact_mod_cast (show 9*(a+b) ≤ 2*(w+v+b)+23 by omega)
  linarith only [k]

lemma seven_two (d : (6:ℝ)*a-2*w+3*a ≤ 23)
    (f : Caps (2^6) h y b (2*v-6*b)) :
    9*(a+b:ℝ)-2*(w+v+b) ≤ 24 := by
  have c : 9*a ≤ 2*w+23 := by
    exact_mod_cast (show (9:ℝ)*a ≤ 2*w+23 by linarith only [d])
  have p : 1000*(7*b) ≤ 2000*v+1152 := by
    exact_mod_cast (show (1000:ℝ)*(7*b) ≤ 2000*v+1152 by linarith only [f.q1])
  have k : (9:ℝ)*(a+b) ≤ 2*(w+v+b)+24 := by
    exact_mod_cast (show 9*(a+b) ≤ 2*(w+v+b)+24 by omega)
  linarith only [k]

structure Dense (n : ℕ) (m E t : ℝ) : Prop where
  hist : History (2^n) m E t
  small : n = 6 → E+3*m ≤ 23
  third : 7 ≤ n → Third (2^n) m E t
  half : 7 ≤ n → E+5/2*m ≤ 263/1000*2^n
  quarter : 7 ≤ n → E+9/4*m ≤ 221/1000*2^n
  two : 7 ≤ n → E+2*m ≤ 3/16*2^n


lemma dense_step (s : 5 ≤ n) (d : Discrete n a w)
    (r : FullRows.Bound (2^n) a u) (p : Cross (2^n) h y u X)
    (f : Caps (2^n) h y b (2*v-(n:ℝ)*b))
    (g : Charges (2^n) h b (2*v-(n:ℝ)*b))
    (ih : 6 ≤ n → Dense n a ((n:ℝ)*a-2*w) u) :
    Dense (n+1) ((a:ℝ)+b) (((n+1:ℕ):ℝ)*(a+b)-2*(w+v+b)) X := by
  have dw := wide_start s d r
  rw [Nat.cast_succ,show ((n:ℝ)+1)*(a+b)-2*(w+v+b) =
    ((n:ℝ)*a-2*w)+a-b-(2*v-(n:ℝ)*b) by ring]
  constructor
  · rw [pow_succ']
    apply history_step p dw _ f g
    · rcases s.eq_or_lt with q|q
      · subst n
        have z := six_three d f
        norm_num
        linarith only [z]
      exact narrow_three p dw (ih q).hist.toTight f
    intro t
    rcases s.eq_or_lt with q|q
    · subst n
      exact False.elim (not_lt.mpr (five_quarter d) (by norm_num at t ⊢; exact t))
    exact (ih q).hist.toTight
  · intro e
    have k : n=5 := by omega
    subst n
    norm_num
    linarith only [six_three d f]
  · intro e
    rw [pow_succ']
    exact third_step p dw (ih (by omega)).hist.toTight f
  · intro e
    rw [pow_succ']
    exact score_half p (ih (by omega)).hist f g
  · intro e
    rw [pow_succ']
    exact score_quarter p (ih (by omega)).hist f
  intro e
  rw [pow_succ']
  rcases le_or_gt n 6 with q|q
  · have k : n=6 := by omega
    subst n
    have l := (ih le_rfl).small rfl
    norm_num at l ⊢
    linarith only [seven_two l f]
  exact score_two p (ih (by omega)).hist ((ih (by omega)).third q) f

theorem dense (rule : Rule α) (cl : Joined P) (r : Reduces P) (V : Finset α)
    (s : 6 ≤ #V) :
    Dense #V #(P ∩ V.powerset)
      ((#V:ℝ)*#(P ∩ V.powerset)-2*AverageGap.mass (P ∩ V.powerset))
      #(FullRows.inside V (P ∩ V.powerset)) := by
  obtain ⟨i,u,b,t⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have ih := dense rule cl r (V.erase i)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  let A := P ∩ (V.erase i).powerset
  let B := face₁ i (V.erase i) P
  have a : A ⊆ (V.erase i).powerset := inter_subset_right
  have g : B ⊆ (V.erase i).powerset := filter_subset ..
  have j := stable_face cl i (V.erase i)
  have z : 5 ≤ #(V.erase i) := by have := card_erase_add_one u; omega
  have c := FullRows.bound (closed_part cl _) (downward r inter_subset_left) a (by omega)
  have p := projection (notMem_erase i V) a g j
  rw [insert_erase u] at p
  have f := rule.extra _ _ _ a g j b.le t
  have e := rule.plain _ _ _ a g j b.le t
  unfold MinimumShadow.surplus at f e
  rw [← CountAll.whole_weight] at ih f e
  rw [eq,stack_size (notMem_erase i V) a g,Nat.cast_add,mass_stack (notMem_erase i V) a g,
    ← card_erase_add_one u,← CountAll.whole_weight,← CountAll.whole_weight]
  exact dense_step z (discrete cl r _) c p f e ih
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

end Frankl.QuarterMean
