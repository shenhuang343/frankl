module

public import Frankl.QuarterCuts

/-!
# Sparse increments for upper shadow at most one sixth
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {k r n : ℕ} {a b h q y : ℝ}

lemma tenth (s : 10*k ≤ 2^r) :
    7*k+4*Frankl.F k ≤ 2*(r*k) := by
  have u := corner (show 4*k ≤ 2^r by omega)
  unfold phi at u
  rw [show (2:ℤ)^r = (↑(2^r:ℕ):ℤ) by norm_cast] at u
  omega

lemma lower_tenth (p : B ⊆ V.powerset) (c : Joined B) (s : 10*#(cone V B) ≤ 2^#V) :
    7/2*(#B:ℝ)-MinimumShadow.cost (dual V B) ≤ surplus V B := by
  apply real_bound p c
  intro j u
  have g : 7*(j:ℝ)+4*Frankl.F j ≤ 2*(#V*(j:ℝ)) := by
    exact_mod_cast tenth (r:=#V) (by omega : 10*j ≤ 2^#V)
  linarith only [g]

lemma third_price (h : 10*k ≤ 9*2^r) :
    k+3*(2*Frankl.F (2^r-k)) ≤ 3*(r*(2^r-k)) := by
  by_cases q : 3*k ≤ 2*2^r
  · have u := test r k q
    omega
  have u := sixth (r:=r) (k:=2^r-k)
  have v := plateau (r:=r) (k:=2^r-k)
  unfold phi at u v
  rw [show (2:ℤ)^r = (↑(2^r:ℕ):ℤ) by norm_cast] at v
  omega

lemma rate_third (d : Controls V A B) (l : 2^#V ≤ 10*#(cone V B)) :
    Admits V (avoid V A B) 1 3 := by
  intro j hj
  refine ⟨filter_subset ..,rising V A B j,fun k s => ?_⟩
  have eq : 2^#V = 2*2^#(V.erase j) := by rw [← pow_succ',card_erase_add_one hj]
  have := d j hj
  rw [one_mul]
  exact third_price (by omega)

lemma log_dyadic_line (p : 0 < b) (z : 0 < q) (wide : 4*q ≤ 2^n)
    (s : q*h ≤ b*2^n) : ∃ d : ℕ,
    (d+2-1:ℝ)*b+h/2^(d+2) ≤ b*(n-lg q) := by
  obtain ⟨d,u,v⟩ := exists_nat_pow_near
    ((one_le_div (show 0 < 4*q by positivity)).mpr wide) (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ (by positivity)] at u
  rw [div_lt_iff₀ (by positivity)] at v
  have a : 2^(d+2)*q ≤ (2:ℝ)^n := by rw [pow_add];linarith only [u]
  have e : (2:ℝ)^n ≤ 2^(d+3)*q := by rw [pow_add];rw [pow_succ] at v;linarith only [v]
  have t := line_secant (d:=1/2^(d+2)) (q:=1-((d+2:ℕ):ℝ)) z (by positivity)
    (by rw [pow_succ (n:=d+2)];linarith [show (0:ℝ) < 2^(d+2) by positivity]) a e
    (log_dyadic (d+2)).ge (log_dyadic (d+3)).ge
    (by rw [one_div,inv_mul_cancel₀ (by positivity)];linarith)
    (by rw [pow_succ (n:=d+2),← mul_assoc,one_div,inv_mul_cancel₀ (by positivity)]
        push_cast
        linarith)
  have m := mul_le_mul_of_nonneg_right t p.le
  have l := mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ 1/2^(d+2))
  refine ⟨d,le_of_mul_le_mul_left ?_ z⟩
  push_cast at m
  rw [div_eq_mul_one_div h]
  linarith only [m,l]


lemma large_classes (p : B ⊆ V.powerset) (j : Stable A B) (d : Controls V A B)
    (b : 0 < (#B:ℝ)) (s : 6*#(cone V B) ≤ 2^#V) (l : 2^#V ≤ 10*#(cone V B))
    (z : 0 < q) (w : 4*q ≤ 2^#V) (u : q*#(cone V B) ≤ #B*2^#V) :
    309/100*#B-#B*(#V-lg q) ≤ surplus V B := by
  have e : Expands #V #(domain (dual V B)) 3 := by
    rw [ClassAverage.opposite p j.1]
    intro k x
    have v := sixth (r:=#V) (k:=k) (by omega)
    unfold phi at v
    exact_mod_cast (show 3*k+2*Frankl.F k ≤ #V*k by omega)
  have h := payment_dual p j (rate_third d l) (by decide) (by decide)
  push_cast at h
  obtain ⟨k,y⟩ := log_dyadic_line b z w u
  have g := dyadic_gain (dual_closed V j.1) (dual_cube V B) e h k
  rw [ClassAverage.opposite p j.1,dual_size p] at g
  linarith only [y,g]

lemma few_lower (e : 0 ≤ a) (p : 0 < b) (f : a ≤ 5*b) (v : 6*b ≤ q) :
    (a+b)*lg (a+b)-a*lg a ≤ b*lg q+25/19*b := by
  have d := ratio_bound e p (by norm_num) f
    (show lg (1+1/5) ≤ 5/19 by norm_num; linarith only [log_six_fifths])
  have t : lg (a+b) ≤ lg q :=
    div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith only [f,v])) ln.le
  linarith only [d,mul_le_mul_of_nonneg_left t p.le]

def Allow (a b r : ℝ) := r=3531/1000 ∨ r=73/20 ∧ a ≤ 3*b

lemma allow_le {r : ℝ} (h : Allow a b r) : r ≤ 73/20 := by
  rcases h with rfl|⟨rfl,_⟩ <;> norm_num

theorem small_shadow {c : ℝ} (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (j : Stable A B) (d : Controls V A B)
    (pos : 0 < #B) (s : 6*#(cone V B) ≤ 2^#V)
    (width : 4*((#A:ℝ)+#B) ≤ 2^#V) (pick : Allow #A #B c) :
    ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+c*#B ≤ 2*(AverageGap.mass B+#B) := by
  have b : 0 < (#B:ℝ) := by exact_mod_cast pos
  rcases le_total (#A:ℝ) (5*#B) with t|t
  · obtain ⟨q,_,v,k⟩ := upper_cost p a j pos 6 (by decide) s
    norm_num at v
    have u := lower_three p j.1 s
    unfold MinimumShadow.surplus at u
    linarith only [k,b,u,few_lower (by positivity) b t v,
      mul_le_mul_of_nonneg_right (allow_le pick) b.le]
  have ce : c = 3531/1000 := by
    rcases pick with rfl|⟨_,q⟩
    · rfl
    linarith only [q,t,b]
  rw [ce]
  rcases le_total (10*#(cone V B)) (2^#V) with l|l
  · obtain ⟨q,u,v,k⟩ := upper_cost p a j pos 6 (by decide) s
    norm_num at v
    have g := lower_tenth p j.1 l
    unfold MinimumShadow.surplus at g
    linarith only [k,b,g,shifted_six (by positivity) b u v]
  let q := max (#A:ℝ) (6*#B)
  have w : 4*q ≤ 2^#V := by
    have z : q ≤ (#A:ℝ)+#B := max_le (by linarith) (by linarith)
    linarith only [z,width]
  have k : q*#(cone V B) ≤ #B*2^#V := by
    have h : (#A:ℝ)*#(cone V B) ≤ #B*2^#V := by exact_mod_cast UnionImage.stable j a p
    have i : 6*(#(cone V B):ℝ) ≤ 2^#V := by exact_mod_cast s
    unfold q
    rw [max_mul_of_nonneg _ _ (by positivity)]
    exact max_le h (by linarith only [mul_le_mul_of_nonneg_left i b.le])
  have u : (#A:ℝ) ≤ q := le_max_left ..
  have v : 6*(#B:ℝ) ≤ q := le_max_right ..
  have g := large_classes p j d b s l (by linarith only [b,v] : 0 < q) w k
  unfold MinimumShadow.surplus at g
  linarith only [g,b,shifted_six (by positivity) b u v]

end Frankl.QuarterMean
