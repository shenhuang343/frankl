module

public import Frankl.FourLimits
public import Frankl.FaceExtensions

/-!
# A signed mean bound from exterior fibres
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a m r x θ : ℝ}

/-- Each exterior pattern is tested separately. -/
lemma trace_bound (p : A ⊆ V.powerset) (q : H ⊆ V.powerset) (c : Stable A H)
    (a : A.Nonempty) (s : (#H:ℝ) ≤ x) :
    0 ≤ ∑ X ∈ H, (2*(#X:ℝ) - (2*lg #A-lg x)) := by
  rcases H.eq_empty_or_nonempty with e|h
  · simp [e]
  have y : (0:ℝ) < #H := by exact_mod_cast card_pos.mpr h
  have z : lg #H ≤ lg x := div_le_div_of_nonneg_right (log_le_log y s) ln.le
  have t := (le_div_iff₀ y).mp (UnionImage.average p q c a h)
  rw [show log #H/(2*log 2) = lg #H/2 by unfold lg;ring] at t
  simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  change (lg #A-lg #H/2)*#H ≤ _ at t
  linarith only [t,mul_le_mul_of_nonneg_left z y.le]

lemma outside_card (P : CubeFamily α) (V : Finset α) (z : Z ≠ ∅) :
    #(fibre P V Z)+#(P ∩ V.powerset) ≤ #P := by
  have v : {X ∈ P | X \ V = Z} ⊆ P \ (P ∩ V.powerset) := by
    intro X u
    obtain ⟨p,e⟩ := mem_filter.mp u
    exact mem_sdiff.mpr ⟨p,fun t => z (e.symm.trans
      (sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp (mem_inter.mp t).2)))⟩
  have g : #(fibre P V Z) ≤ #(P \ (P ∩ V.powerset)) :=
    card_image_le.trans (card_le_card v)
  exact (Nat.add_le_add_right g _).trans_eq (card_sdiff_add_card_eq_card inter_subset_left)

lemma max_trace (h : Strict P) (V : Finset α) :
    2 * ∑ X ∈ P, (#(X ∩ V):ℝ) ≤ (#V:ℝ) * #P := by
  have e (X : Finset α) : (#(X ∩ V):ℝ) = ∑ i ∈ V, if i ∈ X then (1:ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_comm]
  have d (i : α) : 2 * (#{X ∈ P | i ∈ X}:ℝ) ≤ #P := by
    exact_mod_cast (h i).le
  simp only [e]
  rw [sum_comm,mul_sum]
  simp only [sum_boole]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=V) (fun i _ => d i)



theorem trace_pressure (c : Joined P) (h : Strict P) (fit : A = P ∩ V.powerset)
    (a : A.Nonempty) (s : ∀ Z : Finset α, Z ≠ ∅ → (#(fibre P V Z):ℝ) ≤ x) :
    2 * AverageGap.mass A + ((#P:ℝ)-#A)*(2*lg #A-lg x) ≤ #V*(#P:ℝ) := by
  subst A
  let D := P.image (fun X => X \ V)
  have e : ∅ ∈ D := by
    obtain ⟨X,hx⟩ := a
    exact mem_image.mpr ⟨X,(mem_inter.mp hx).1,sdiff_eq_empty_iff_subset.mpr
      (mem_powerset.mp (mem_inter.mp hx).2)⟩
  let g := fun X : Finset α => 2*(#X:ℝ)-(2*lg #(P ∩ V.powerset)-lg x)
  have q : 0 ≤ ∑ Z ∈ D.erase ∅, ∑ X ∈ fibre P V Z, g X :=
    sum_nonneg fun Z z => trace_bound inter_subset_right fibre_internal
      (fibre_stable c inter_subset_left inter_subset_right) a (s Z (mem_erase.mp z).1)
  have y : fibre P V ∅ = P ∩ V.powerset := by
    rw [StoppedFibre.internal]
    ext X
    simp
  have b : (∑ X ∈ fibre P V ∅, g X) ≤ ∑ X ∈ P, g (X ∩ V) := by
    rw [← SingleFace.trace_sum,← sum_erase_add _ _ e]
    exact le_add_of_nonneg_left q
  rw [y] at b
  simp only [g,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at b
  unfold AverageGap.mass
  linarith only [b,max_trace h V]

lemma pressure_log {t : ℝ} {n : ℕ} (p : 0 < a) (v : 0 < θ) (f : a ≤ m)
    (h : m-a ≤ θ*a) (u : 2^n ≤ r*a)
    (y : 7/2*a + a*lg a < 2*t)
    (b : 2*t + (m-a)*(2*lg a-lg (θ*a)) ≤ n*m) :
    7/2 < lg r + max 0 (θ * lg (θ*r)) := by
  have d : lg (2^n/a) ≤ lg r :=
    div_le_div_of_nonneg_right (log_le_log (by positivity) ((div_le_iff₀ p).mpr u)) ln.le
  have w : 0 < r := lt_of_lt_of_le (by positivity) ((div_le_iff₀ p).mpr u)
  rw [log_width _ p] at d
  have z : lg (θ*a) = lg θ+lg a := by
    unfold lg
    rw [log_mul v.ne' p.ne',add_div]
  have o : lg (θ*r) = lg θ+lg r := by
    unfold lg
    rw [log_mul v.ne' w.ne',add_div]
  have l : (m-a)*lg (θ*r) ≤ a*max 0 (θ * lg (θ*r)) := by
    rcases le_total (lg (θ*r)) 0 with q|q
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr f) q).trans
        (mul_nonneg p.le (le_max_left ..))
    exact le_trans (mul_le_mul_of_nonneg_right h q) (by
      rw [mul_comm θ a,mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) p.le)
  rw [z] at b
  rw [o] at l ⊢
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [mul_le_mul_of_nonneg_left d (p.le.trans f),b,l,y]



/-- If many rows fit on a small ground, their excess incidence cannot
be offset by the remaining rows. No upper bound on the ambient dimension. -/
theorem pressure (rule : QuarterMean.Rule α) (c : Joined P) (h : Strict P)
    (n : 10 ≤ #(P ∩ V.powerset)) (v : 0 < θ)
    (f : ((#P:ℝ)-#(P ∩ V.powerset)) ≤ θ*#(P ∩ V.powerset))
    (u : 2^#V ≤ r*(#(P ∩ V.powerset):ℝ)) :
    7/2 < lg r + max 0 (θ * lg (θ*r)) := by
  have k : (P ∩ V.powerset).Nonempty := card_pos.mp (by omega)
  have a : 0 < (#(P ∩ V.powerset):ℝ) := by exact_mod_cast card_pos.mpr k
  have s : (#(P ∩ V.powerset):ℝ) ≤ #P :=
    by exact_mod_cast card_le_card inter_subset_left
  apply pressure_log a v s f u _ (trace_pressure c h rfl k ?_)
  · rw [add_comm]
    exact QuarterMean.restricted rule c (fun _ => fails_stop c h) V n
  intro Z z
  have m : (#(fibre P V Z):ℝ)+#(P ∩ V.powerset) ≤ #P := by
    exact_mod_cast outside_card P V z
  linarith only [f,m]

def Fits (x r : ℝ) : Prop :=
  let t := (1-x)/x
  0 < x ∧ x < 1 ∧ lg r + max 0 (t * lg (t*r)) ≤ 7/2

theorem sparse_at (rule : QuarterMean.Rule α) (c : Joined P) (h : Strict P)
    (n : 10 ≤ #(P ∩ V.powerset)) (e : Fits x r)
    (u : 2^#V ≤ r*(#(P ∩ V.powerset):ℝ)) :
    (#(P ∩ V.powerset):ℝ) < x*#P := by
  by_contra! w
  obtain ⟨l,t,d⟩ := e
  refine d.not_gt (pressure rule c h n (div_pos (sub_pos.mpr t) l) ?_ u)
  rw [div_mul_eq_mul_div,le_div_iff₀ l]
  linarith only [w]


end Frankl.SignedGap
