module

public import Frankl.StopWindow

/-!
# Verifying the logarithmic tests at all ten intervals
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {x r u v : ℝ}

lemma power_upper (a b n k : ℕ) (e : x = (a:ℝ)/b)
    (p : 0 < a) (q : 0 < b) (d : 0 < k) (t : a^k ≤ 2^n*b^k) : lg x ≤ (n:ℝ)/k := by
  have s : 0 < (k:ℝ) := by exact_mod_cast d
  have z : 0 < (a:ℝ)/b := by positivity
  have u : ((a:ℝ)/b)^k ≤ 2^n := by
    rw [div_pow]
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast t)
  have v := log_le_log (pow_pos z k) u
  rw [log_pow,log_pow] at v
  rw [e,lg]
  exact (div_le_div_iff₀ ln s).mpr (by linarith only [v])

lemma power_lower (a b n k : ℕ) (e : x = (a:ℝ)/b)
    (q : 0 < b) (d : 0 < k) (t : 2^n*b^k ≤ a^k) : (n:ℝ)/k ≤ lg x := by
  have s : 0 < (k:ℝ) := by exact_mod_cast d
  have u : 2^n ≤ ((a:ℝ)/b)^k := by
    rw [div_pow]
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast t)
  have v := log_le_log (by positivity) u
  rw [log_pow,log_pow] at v
  rw [e,lg]
  exact (div_le_div_iff₀ s ln).mpr (by linarith only [v])

lemma fits (p : 0 < x) (t : x < 1) (a : lg r ≤ u) (b : lg ((1-x)/x*r) ≤ v)
    (d : u ≤ 7/2) (w : u+(1-x)/x*v ≤ 7/2) : Fits x r := by
  refine ⟨p,t,?_⟩
  have g := mul_le_mul_of_nonneg_left b (div_pos (sub_pos.mpr t) p).le
  rw [← le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [a,g,d,w]



lemma window0 : Window 3 (63/20) (76/125) 8 (387/100) (37/500) := by
  refine ⟨by norm_num,by norm_num,?_,?_,Or.inl ⟨rfl,by norm_num⟩,by norm_num,by norm_num⟩
  · refine Or.inr ⟨by norm_num,?_⟩
    exact fits (by norm_num) (by norm_num)
      (power_upper 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 8 3 3 2 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)
  · exact fits (by norm_num) (by norm_num)
      (power_upper 1575 304 19 8 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 77175 23104 47 27 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)

lemma window1 : Window (63/20) (17/5) (623/1000) (41/5) (387/100) (63/1000) := by
  refine ⟨by norm_num,by norm_num,?_,?_,Or.inl ⟨rfl,by norm_num⟩,by norm_num,by norm_num⟩
  · refine Or.inr ⟨by norm_num,?_⟩
    exact fits (by norm_num) (by norm_num)
      (power_upper 41 5 34 11 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 779 315 4 3 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)
  · exact fits (by norm_num) (by norm_num)
      (power_upper 3400 623 27 11 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 1281800 388129 19 11 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)

lemma window2 : Window (17/5) (37/10) (639/1000) (171/20) (387/100) (13/250) := by
  refine ⟨by norm_num,by norm_num,?_,?_,Or.inl ⟨rfl,by norm_num⟩,by norm_num,by norm_num⟩
  · refine Or.inr ⟨by norm_num,?_⟩
    exact fits (by norm_num) (by norm_num)
      (power_upper 171 20 19 6 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 1197 544 7 6 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)
  · exact fits (by norm_num) (by norm_num)
      (power_upper 3700 639 299 118 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 1335700 408321 171 100 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)

lemma window3 : Window (37/10) 4 (131/200) 9 (387/100) (21/500) := by
  refine ⟨by norm_num,by norm_num,?_,?_,Or.inl ⟨rfl,by norm_num⟩,by norm_num,by norm_num⟩
  · refine Or.inr ⟨by norm_num,?_⟩
    exact fits (by norm_num) (by norm_num)
      (power_upper 9 1 13 4 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 72 37 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)
  · exact fits (by norm_num) (by norm_num)
      (power_upper 800 131 47 18 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 55200 17161 27 16 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)

lemma window4 : Window 4 (22/5) (27/40) (47/5) 4 (23/250) := by
  refine ⟨by norm_num,by norm_num,?_,?_,Or.inr ⟨rfl,by norm_num⟩,by norm_num,by norm_num⟩
  · refine Or.inr ⟨by norm_num,?_⟩
    exact fits (by norm_num) (by norm_num)
      (power_upper 47 5 13 4 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 329 200 3 4 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)
  · exact fits (by norm_num) (by norm_num)
      (power_upper 176 27 119 44 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 2288 729 71 43 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)

lemma window5 : Window (22/5) (24/5) (347/500) 10 4 (19/250) := by
  refine ⟨by norm_num,by norm_num,?_,?_,Or.inr ⟨rfl,by norm_num⟩,by norm_num,by norm_num⟩
  · refine Or.inr ⟨by norm_num,?_⟩
    exact fits (by norm_num) (by norm_num)
      (power_upper 10 1 10 3 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 15 11 1 2 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)
  · exact fits (by norm_num) (by norm_num)
      (power_upper 2400 347 173 62 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 367200 120409 37 23 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)

lemma window6 : Window (24/5) (26/5) (713/1000) (21/2) 4 (61/1000) := by
  refine ⟨by norm_num,by norm_num,?_,?_,Or.inr ⟨rfl,by norm_num⟩,by norm_num,by norm_num⟩
  · refine Or.inr ⟨by norm_num,?_⟩
    exact fits (by norm_num) (by norm_num)
      (power_upper 21 2 7 2 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 63 64 0 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)
  · exact fits (by norm_num) (by norm_num)
      (power_upper 5200 713 43 15 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 1492400 508369 14 9 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)

lemma window7 : Window (26/5) (111/20) (91/125) 11 4 (47/1000) := by
  refine ⟨by norm_num,by norm_num,?_,?_,Or.inr ⟨rfl,by norm_num⟩,by norm_num,by norm_num⟩
  · refine Or.inr ⟨by norm_num,?_⟩
    exact fits (by norm_num) (by norm_num)
      (power_upper 11 1 7 2 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 33 52 0 1 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)
  · exact fits (by norm_num) (by norm_num)
      (power_upper 2775 364 85 29 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 47175 16562 44 29 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)

lemma window8 : Window (111/20) (29/5) (369/500) (111/10) 4 (39/1000) := by
  refine ⟨by norm_num,by norm_num,?_,?_,Or.inr ⟨rfl,by norm_num⟩,by norm_num,by norm_num⟩
  · exact Or.inl (by norm_num)
  · exact fits (by norm_num) (by norm_num)
      (power_upper 2900 369 699 235 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 379900 136161 188 127 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)

lemma window9 : Window (29/5) 6 (747/1000) (58/5) 4 (7/200) := by
  refine ⟨by norm_num,by norm_num,?_,?_,Or.inr ⟨rfl,by norm_num⟩,by norm_num,by norm_num⟩
  · exact Or.inl (by norm_num)
  · exact fits (by norm_num) (by norm_num)
      (power_upper 2000 249 280 93 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (power_upper 506000 186003 13 9 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num) (by norm_num)

structure Rates (α : Type*) [DecidableEq α] : Prop where
  upper : Rate α 12 (387/100) 0
  far : Rate α 16 4 0
  case0 : Rate α 8 (387/100) (37/500)
  case1 : Rate α (41/5) (387/100) (63/1000)
  case2 : Rate α (171/20) (387/100) (13/250)
  case3 : Rate α 9 (387/100) (21/500)
  case4 : Rate α (47/5) 4 (23/250)
  case5 : Rate α 10 4 (19/250)
  case6 : Rate α (21/2) 4 (61/1000)
  case7 : Rate α 11 4 (47/1000)
  case8 : Rate α (111/10) 4 (39/1000)
  case9 : Rate α (58/5) 4 (7/200)

theorem Rates.schedule (p : Rates α) : Schedule α := by
  intro t a last
  rcases le_total t (63/20) with b|e0
  · exact ⟨3,(63/20),(76/125),8,(387/100),(37/500),a,b,window0,
      Rate.mono p.upper (by norm_num),p.case0⟩
  rcases le_total t (17/5) with b|e1
  · exact ⟨(63/20),(17/5),(623/1000),(41/5),(387/100),(63/1000),e0,b,window1,
      Rate.mono p.upper (by norm_num),p.case1⟩
  rcases le_total t (37/10) with b|e2
  · exact ⟨(17/5),(37/10),(639/1000),(171/20),(387/100),(13/250),e1,b,window2,
      Rate.mono p.upper (by norm_num),p.case2⟩
  rcases le_total t 4 with b|e3
  · exact ⟨(37/10),4,(131/200),9,(387/100),(21/500),e2,b,window3,
      Rate.mono p.upper (by norm_num),p.case3⟩
  rcases le_total t (22/5) with b|e4
  · exact ⟨4,(22/5),(27/40),(47/5),4,(23/250),e3,b,window4,
      Rate.mono p.far (by norm_num),p.case4⟩
  rcases le_total t (24/5) with b|e5
  · exact ⟨(22/5),(24/5),(347/500),10,4,(19/250),e4,b,window5,
      Rate.mono p.far (by norm_num),p.case5⟩
  rcases le_total t (26/5) with b|e6
  · exact ⟨(24/5),(26/5),(713/1000),(21/2),4,(61/1000),e5,b,window6,
      Rate.mono p.far (by norm_num),p.case6⟩
  rcases le_total t (111/20) with b|e7
  · exact ⟨(26/5),(111/20),(91/125),11,4,(47/1000),e6,b,window7,
      Rate.mono p.far (by norm_num),p.case7⟩
  rcases le_total t (29/5) with b|e8
  · exact ⟨(111/20),(29/5),(369/500),(111/10),4,(39/1000),e7,b,window8,
      Rate.mono p.far (by norm_num),p.case8⟩
  exact ⟨(29/5),6,(747/1000),(58/5),4,(7/200),e8,last,window9,
    Rate.mono p.far (by norm_num),p.case9⟩

end Frankl.SignedGap
