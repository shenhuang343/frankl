module

public import Frankl.ReachRows

/-!
# From a nearby loss to an integral strict inequality
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {M N : α → α → ℝ} {y : α → ℝ} {D q R : ℝ} {s : ℕ}

noncomputable def stepAt (V : Finset α) (N : α → α → ℝ) (y : α → ℝ) :
    ℕ → α → ℝ
  | 0 => y
  | t+1 => applyTo V N (stepAt V N y t)

noncomputable def gain (V : Finset α) (N : α → α → ℝ) (y : α → ℝ) (t : ℕ) (i : α) :=
  y i - stepAt V N y t i

noncomputable def series (V : Finset α) (N : α → α → ℝ) (y : α → ℝ) :
    ℕ → α → ℝ
  | 0 => fun _ => 0
  | t+1 => fun i => y i+applyTo V N (series V N y t) i

omit [DecidableEq α] in
lemma telescope (V : Finset α) (N : α → α → ℝ) (y : α → ℝ) (t : ℕ) (i : α) :
    series V N y t i - applyTo V N (series V N y t) i = gain V N y t i := by
  induction t generalizing i with
  | zero => simp [series,applyTo,gain,stepAt]
  | succ t ih =>
    have h (j : α) : series V N y (t+1) j = series V N y t j + stepAt V N y t j := by
      have g := ih j
      rw [series]
      unfold gain at g
      linarith only [g]
    rw [gain,stepAt]
    have e : applyTo V N (series V N y (t+1)) i =
        applyTo V N (series V N y t) i + applyTo V N (stepAt V N y t) i := by
      simp only [applyTo,h,mul_add,sum_add_distrib]
    rw [e,series]
    ring

lemma Pruning.range_step (p : Pruning V M N y D s) (r : Rows V M y D q R)
    (h : i ∈ V) (t : ℕ) : 0 ≤ stepAt V N y t i ∧ stepAt V N y t i ≤ y i := by
  induction t generalizing i with
  | zero => exact ⟨(r.unity i h).le,le_rfl⟩
  | succ t ih =>
    rw [stepAt]
    exact ⟨sum_nonneg fun j u => mul_nonneg (p.less i h j u).1 (ih u).1,
      (row_mono (p.less i h) (fun _ v => ih v)).trans (r.strict i h).le⟩

lemma Pruning.range_sum (p : Pruning V M N y D s) (r : Rows V M y D q R)
    (h : i ∈ V) (t : ℕ) :
    0 ≤ series V N y t i ∧ series V N y t i ≤ t * y i := by
  induction t generalizing i with
  | zero => simp [series]
  | succ t ih =>
    rw [series]
    refine ⟨add_nonneg (r.unity i h).le (sum_nonneg fun j a =>
      mul_nonneg (p.less i h j a).1 (ih a).1),?_⟩
    have g := row_mono (p.less i h) (fun _ v => ih v)
    have b := mul_le_mul_of_nonneg_left (r.strict i h).le (Nat.cast_nonneg t)
    have e : applyTo V M (fun j => (t:ℝ)*y j) i = t*applyTo V M y i := by
      rw [applyTo,applyTo,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [e] at g
    push_cast
    linarith only [g,b]

lemma Pruning.gain_up (p : Pruning V M N y D s) (r : Rows V M y D q R)
    (h : i ∈ V) (t : ℕ) : gain V N y t i ≤ gain V N y (t+1) i := by
  unfold gain
  apply sub_le_sub_left
  induction t generalizing i with
  | zero => exact (p.initial r h).trans (r.strict i h).le
  | succ t ih =>
    rw [stepAt,stepAt]
    exact row_mono (fun j a => ⟨(p.less i h j a).1,le_rfl⟩)
      (fun j a => ⟨(p.range_step r a (t+1)).1,ih a⟩)



lemma Pruning.along (p : Pruning V M N y D s) (r : Rows V M y D q R)
    (h : i ∈ V) (hj : j ∈ V) (f : 0 < M i j) (t : ℕ) :
    gain V N y t j ≤ D * gain V N y (t+1) i := by
  have e : applyTo V M (gain V N y t) i ≤ gain V N y (t+1) i := by
    have b := row_mono (p.less i h) (fun _ a => ⟨(p.range_step r a t).1,le_rfl⟩)
    simp only [applyTo,gain,mul_sub,sum_sub_distrib,stepAt]
    unfold applyTo at b
    have g := r.strict i h
    unfold applyTo at g
    linarith only [g,b]
  have w (l : α) (x : l ∈ V) : 0 ≤ gain V N y t l :=
    sub_nonneg.mpr (p.range_step r x t).2
  have m : M i j*gain V N y t j ≤ gain V N y (t+1) i :=
    le_trans (single_le_sum (fun l x => mul_nonneg (r.positive i h l x) (w l x)) hj) e
  have l := le_mul_of_one_le_left (w j hj) (r.step i h j hj f)
  rw [mul_assoc] at l
  exact l.trans (mul_le_mul_of_nonneg_left m (zero_le_one.trans r.bound))

theorem Pruning.near (p : Pruning V M N y D s) (r : Rows V M y D q R)
    (h : i ∈ V) (l : ℕ) (hj : j ∈ sites V M i l) (t : ℕ) :
    gain V N y t j ≤ D^l * gain V N y (t+l) i := by
  induction l generalizing j t with
  | zero =>
    rw [sites,mem_singleton] at hj
    simp [hj]
  | succ l ih =>
    have b := zero_le_one.trans r.bound
    rw [pow_succ',mul_assoc,show t+(l+1)=t+1+l by omega]
    obtain a|⟨k,kj,jV,pos⟩ := next_iff.mp hj
    · have y1 := (p.gain_up r (sites_in h M l a) t).trans (ih a (t+1))
      exact y1.trans (le_mul_of_one_le_left
        (mul_nonneg (pow_nonneg b _) (sub_nonneg.mpr (p.range_step r h _).2)) r.bound)
    exact (p.along r (sites_in h M l kj) jV pos t).trans
      (mul_le_mul_of_nonneg_left (ih kj (t+1)) b)

noncomputable def multiplier (q D : ℝ) (s : ℕ) := (3*q)^s*D^(s+1)

theorem Pruning.gain_lower (p : Pruning V M N y D s) (r : Rows V M y D q R)
    (h : i ∈ V) : 1 ≤ multiplier q D s * gain V N y (s+1) i := by
  obtain ⟨j,a,u⟩ := p.nearby r h
  change 1 ≤ (3*q)^s*D*gain V N y 1 j at u
  have d := r.bound
  have l := r.denom
  have g := u.trans (mul_le_mul_of_nonneg_left (p.near r h s a 1) (by positivity))
  rw [add_comm 1] at g
  rw [multiplier,pow_succ',← mul_assoc, mul_assoc _ (D^s)]
  exact g



theorem Pruning.round (p : Pruning V M N y D s) (r : Rows V M y D q R) :
    ∃ w : α → ℕ, ∀ i ∈ V, 0 < w i ∧
      (w i:ℝ) ≤ multiplier q D s*((s:ℝ)+1)*R ∧
      applyTo V N (fun j => w j) i < w i := by
  let c := multiplier q D s
  let f := series V N y (s+1)
  let w := fun i => ⌊c*f i⌋₊
  have z : 0 < c := by
    have l := r.denom
    have t := r.bound
    unfold c multiplier
    positivity
  have b (i : α) (a : i ∈ V) : (w i:ℝ) ≤ c*f i :=
    Nat.floor_le (mul_nonneg z.le (p.range_sum r a (s+1)).1)
  refine ⟨w,fun i hi => ?_⟩
  have e : applyTo V N (fun j => w j) i < w i := by
    have m := p.gain_lower r hi
    rw [← telescope] at m
    change 1 ≤ c*(f i-applyTo V N f i) at m
    have t : applyTo V N (fun j => w j) i ≤ c*applyTo V N f i := by
      rw [applyTo,applyTo,mul_sum]
      refine sum_le_sum fun j jx => ?_
      rw [mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (b j jx) (p.less i hi j jx).1
    have a : c*f i < w i+(1:ℝ) := Nat.lt_floor_add_one _
    linarith only [a,m,t]
  refine ⟨by exact_mod_cast (lt_of_le_of_lt (sum_nonneg fun j x =>
    mul_nonneg (p.less i hi j x).1 (Nat.cast_nonneg (w j))) e),?_,e⟩
  rw [mul_assoc]
  refine (b i hi).trans (mul_le_mul_of_nonneg_left ?_ z.le)
  have a := (p.range_sum r hi (s+1)).2
  push_cast at a
  exact a.trans (mul_le_mul_of_nonneg_left (r.weight i hi).2 (by positivity))


end Frankl.FiniteThreshold
