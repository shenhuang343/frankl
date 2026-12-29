module

public import Frankl.FiveCuts

/-!
# The increment at sparse splits
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {k r n : ℕ} {a b h q y : ℝ}

lemma eleventh (s : 11*k ≤ 2^r) :
    15*k+8*Frankl.F k ≤ 4*(r*k) := by
  have u := corner (show 4*k ≤ 2^r by omega)
  unfold phi at u
  rw [show (2:ℤ)^r = (↑(2^r:ℕ):ℤ) by norm_cast] at u
  omega

lemma lower_eleventh (p : B ⊆ V.powerset) (c : Joined B) (s : 11*#(cone V B) ≤ 2^#V) :
    15/4*(#B:ℝ)-MinimumShadow.cost (dual V B) ≤ surplus V B := by
  apply real_bound p c
  intro j u
  have g : 15*(j:ℝ)+8*Frankl.F j ≤ 4*(#V*(j:ℝ)) := by
    exact_mod_cast eleventh (r:=#V) (by omega : 11*j ≤ 2^#V)
  linarith only [g]

lemma entry_cost (h : 11*k ≤ 10*2^r) :
    3*k+8*(2*Frankl.F (2^r-k)) ≤ 8*(r*(2^r-k)) := by
  by_cases q : 3*k ≤ 2*2^r
  · have u := StopProfile.test r k q
    omega
  have u := EdgeStability.third (r:=r) (k:=2^r-k) (by omega)
  unfold phi at u
  by_cases d : 4*(2^r-k) ≤ 2^r
  · have v := corner d
    unfold phi at v
    rw [show (2:ℤ)^r = (↑(2^r:ℕ):ℤ) by norm_cast] at v
    omega
  omega

lemma entry (d : Controls V A B) (l : 2^#V ≤ 11*#(cone V B)) :
    Admits V (avoid V A B) 3 8 := by
  intro j hj
  refine ⟨filter_subset ..,rising V A B j,fun k s => ?_⟩
  have eq : 2^#V = 2*2^#(V.erase j) := by rw [← pow_succ',card_erase_add_one hj]
  have := d j hj
  exact entry_cost (by omega)

lemma log_long_line (p : 0 < b) (z : 0 < q) (wide : 32*q ≤ 2^n)
    (s : q*h ≤ b*2^n) : ∃ d : ℕ,
    (d+5-1:ℝ)*b+h/2^(d+5) ≤ b*(n-lg q) := by
  obtain ⟨d,u,v⟩ := exists_nat_pow_near
    ((one_le_div (show 0 < 32*q by positivity)).mpr wide) (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ (by positivity)] at u
  rw [div_lt_iff₀ (by positivity)] at v
  have a : 2^(d+5)*q ≤ (2:ℝ)^n := by rw [pow_add];linarith only [u]
  have e : (2:ℝ)^n ≤ 2^(d+6)*q := by rw [pow_add];rw [pow_succ] at v;linarith only [v]
  have t := line_secant (d:=1/2^(d+5)) (q:=1-((d+5:ℕ):ℝ)) z (by positivity)
    (by rw [pow_succ (n:=d+5)];linarith [show (0:ℝ) < 2^(d+5) by positivity]) a e
    (log_dyadic (d+5)).ge (log_dyadic (d+6)).ge
    (by rw [one_div,inv_mul_cancel₀ (by positivity)];linarith)
    (by rw [pow_succ (n:=d+5),← mul_assoc,one_div,inv_mul_cancel₀ (by positivity)]
        push_cast
        linarith)
  have m := mul_le_mul_of_nonneg_right t p.le
  have l := mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ 1/2^(d+5))
  refine ⟨d,le_of_mul_le_mul_left ?_ z⟩
  push_cast at m
  rw [div_eq_mul_one_div h]
  linarith only [m,l]


lemma mid_size (p : B ⊆ V.powerset) (j : Stable A B) (d : Controls V A B)
    (b : 0 < (#B:ℝ)) (s : 6*#(cone V B) ≤ 2^#V) (l : 2^#V ≤ 11*#(cone V B))
    (z : 0 < q) (w : 32*q ≤ 2^#V) (u : q*#(cone V B) ≤ #B*2^#V) :
    18/5*#B-#B*(#V-lg q) ≤ surplus V B := by
  have e : Expands #V #(domain (dual V B)) 3 := by
    rw [ClassAverage.opposite p j.1]
    intro k x
    have v := sixth (r:=#V) (k:=k) (by omega)
    unfold phi at v
    exact_mod_cast (show 3*k+2*Frankl.F k ≤ #V*k by omega)
  have h := payment_dual p j (entry d l) (by decide) (by decide)
  push_cast at h
  obtain ⟨k,y⟩ := log_long_line b z w u
  have g := five_gain (dual_closed V j.1) (dual_cube V B) e h k
  rw [ClassAverage.opposite p j.1,dual_size p] at g
  linarith only [y,g]


lemma entropy_five (e : 0 ≤ a) (p : 0 < b) (s : a ≤ q) (v : 5*b ≤ q) :
    (a+b)*lg (a+b)-a*lg a ≤ b*lg q+8/5*b := by
  have t : 0 < q := by linarith
  have z := chord_bound (x:=q) (y:=q*(6/5)) t.le (by positivity)
    (s:=q-5*b) (t:=5*b) (by linarith) (by linarith) (by linarith)
    (m:=q+b) (by ring)
  rw [log_prod t (by norm_num)] at z
  apply (shift e p s).trans
  apply le_of_mul_le_mul_left _ t
  linarith only [z,mul_le_mul_of_nonneg_left log_six_fifths
    (by positivity : 0 ≤ 6*b*q),mul_pos p t]

lemma low_rate (a : A ⊆ V.powerset) (p : B ⊆ V.powerset) (j : Stable A B)
    (pos : 0 < #B) (s : 11*#(cone V B) ≤ 2^#V) :
    ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+4*#B ≤ 2*(AverageGap.mass B+#B) := by
  obtain ⟨q,u,v,k⟩ := upper_cost p a j pos 5 (by decide) (by omega)
  norm_num at v
  have b : 0 < (#B:ℝ) := by exact_mod_cast pos
  have g := lower_eleventh p j.1 s
  unfold MinimumShadow.surplus at g
  linarith only [k,b,g,entropy_five (by positivity) b u v]

lemma choose_entropy {N : ℝ} (e : 0 ≤ a) (p : 0 < b)
    (cross : a*h ≤ b*N) (s : 6*h ≤ N) (l : 0 ≤ h) :
    ∃ q : ℝ, 0 < q ∧ q ≤ a+b ∧ q*h ≤ b*N ∧
      (a+b)*lg (a+b)-a*lg a ≤ b*lg q+8/5*b := by
  rcases le_total a (5*b) with v|v
  · refine ⟨a+b,by positivity,le_rfl,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_right v l,mul_le_mul_of_nonneg_left s p.le]
    have d := ratio_bound e p (by norm_num) v
      (show lg (1+1/5) ≤ 5/19 by norm_num;linarith only [log_six_fifths])
    linarith only [d,p]
  exact ⟨a,by linarith,by linarith,cross,entropy_five e p le_rfl v⟩

lemma central_rate (a : A ⊆ V.powerset) (p : B ⊆ V.powerset) (j : Stable A B)
    (d : Controls V A B) (pos : 0 < #B) (s : 6*#(cone V B) ≤ 2^#V)
    (l : 2^#V ≤ 11*#(cone V B)) (w : 32*((#A:ℝ)+#B) ≤ 2^#V) :
    ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+4*#B ≤ 2*(AverageGap.mass B+#B) := by
  have b : 0 < (#B:ℝ) := by exact_mod_cast pos
  obtain ⟨q,z,u,k,t⟩ := choose_entropy (a:=#A) (h:=#(cone V B)) (N:=2^#V) (by positivity) b
    (by exact_mod_cast UnionImage.stable j a p) (by exact_mod_cast s) (by positivity)
  have y := mid_size p j d b s l z (by linarith only [u,w]) k
  unfold MinimumShadow.surplus at y
  linarith only [t,y]

lemma high_rate (a : A ⊆ V.powerset) (p : B ⊆ V.powerset) (j : Stable A B)
    (d : Controls V A B) (pos : 0 < #B) (s : 3*#(cone V B) ≤ 2^#V)
    (l : 2^#V ≤ 6*#(cone V B)) (w : 64*((#A:ℝ)+#B) ≤ 2^#V) :
    ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+4*#B ≤ 2*(AverageGap.mass B+#B) := by
  have b : 0 < (#B:ℝ) := by exact_mod_cast pos
  obtain ⟨q,k,v,t⟩ := upper_cost p a j pos 3 (by decide) s
  norm_num at v
  have c := long_charge (by positivity) b k v
  have u := sixty_rate (budget p j d s) (by exact_mod_cast l)
  unfold MinimumShadow.surplus at u
  have f : lg (2^6) ≤ lg (2^#V/((#A:ℝ)+#B)) :=
    div_le_div_of_nonneg_right (log_le_log (by positivity)
      ((le_div_iff₀ (by positivity)).mpr (by norm_num;exact w))) ln.le
  rw [log_dyadic,log_width _ (by positivity)] at f
  push_cast at f
  linarith only [t,c,u,mul_le_mul_of_nonneg_left f b.le,b]


end Frankl.SignedGap
