module
public import Frankl.SignalSharp
public import Frankl.Information

/-!
# Averaging two laws with a common marginal

The marked mass is required separately in each conditional law.
No independence of the second pair after averaging is used.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalMean
open Real SignalRoot SignalKernel SignalSharp

variable {I S : Type*} [Fintype I] [Fintype S]

def E (w f : I → ℝ) := ∑ i, w i * f i

def pair (w : I → ℝ) (f : I → I → ℝ) := E w (fun i => E w (f i))

structure Law (w : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

variable {w : I → ℝ}

lemma mono (hw : Law w) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : E w f ≤ E w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.pos i)

lemma nonneg (hw : Law w) {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ E w f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw.pos i) (h i)

lemma add (w f g : I → ℝ) :
    E w (fun i => f i + g i) = E w f + E w g := by
  simp only [E,mul_add,Finset.sum_add_distrib]

lemma sub (w f g : I → ℝ) :
    E w (fun i => f i - g i) = E w f - E w g := by
  simp only [E,mul_sub,Finset.sum_sub_distrib]

lemma mul (w f : I → ℝ) (a : ℝ) :
    E w (fun i => a * f i) = a * E w f := by
  simp only [E,Finset.mul_sum,mul_left_comm]

lemma right (w f : I → ℝ) (a : ℝ) :
    E w (fun i => f i * a) = E w f * a := by
  simp only [E,Finset.sum_mul,mul_assoc]

lemma const (hw : Law w) (a : ℝ) : E w (fun _ => a) = a := by
  rw [E,← Finset.sum_mul,hw.total,one_mul]

lemma pair_mul (w f g : I → ℝ) :
    pair w (fun i j => f i*g j) = E w f*E w g := by
  unfold pair
  simp only [mul,right]

lemma pair_add (w : I → ℝ) (f g : I → I → ℝ) :
    pair w (fun i j => f i j+g i j) = pair w f + pair w g := by
  unfold pair
  simp only [add]

lemma pair_const (w : I → ℝ) (f : I → I → ℝ) (a : ℝ) :
    pair w (fun i j => a*f i j) = a*pair w f := by
  unfold pair
  simp only [mul]

lemma pair_mono (hw : Law w) {f g : I → I → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    pair w f ≤ pair w g := mono hw (fun i => mono hw (h i))

lemma pair_nonneg (hw : Law w) {f : I → I → ℝ} (h : ∀ i j, 0 ≤ f i j) :
    0 ≤ pair w f := nonneg hw (fun i => nonneg hw (h i))

lemma marg {v : S → ℝ} {u : S → I → ℝ} (m : ∀ i, E v (fun s => u s i) = w i)
    (f : I → ℝ) : E v (fun s => E (u s) f) = E w f := by
  unfold E
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← m i,E,Finset.sum_mul]
  simp only [mul_assoc]

lemma square (hw : Law w) (f : I → ℝ) :
    E w (fun i => (f i)^2) = (E w f)^2 + E w (fun i => (f i-E w f)^2) := by
  have h : (fun i => (f i-E w f)^2) =
      fun i => (f i)^2 - 2*E w f*f i + (E w f)^2 := by funext; ring
  rw [h,add,sub,mul,const hw]
  ring

def iidH (x : I → ℝ) (i j : I) := binEntropy (x i*x j)
def depH (k : ℝ) (x : I → ℝ) (i j : I) := binEntropy (R k (x i) (x j))
def bitH (x : I → ℝ) (i : I) := binEntropy (x i)
def profile (x : I → ℝ) (i : I) := psi (x i)

lemma independent_mean (hw : Law w) {x : I → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    2*E w x*E w (bitH x) ≤ pair w (iidH x) + (E w (profile x))^2 := by
  have h : pair w (fun i j => x i*bitH x j+bitH x i*x j) ≤
      pair w (fun i j => iidH x i j+profile x i*profile x j) := by
    apply pair_mono hw
    intro i j
    rw [mul_comm (bitH x i)]
    exact independent (hx i) (hx j)
  rw [pair_add,pair_mul,pair_mul,pair_add,pair_mul] at h
  linarith only [h]

lemma shared_mean {t k d : ℝ} (p : Parameters t k d) (hw : Law w) {x a : I → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (ha : ∀ i, a i = 0 ∨ (a i = 1 ∧ x i = 1)) :
    (E w (profile x))^2 + 2*d*E w a*E w (bitH x) ≤ d*pair w (depH k x) := by
  have h : pair w (fun i j => profile x i*profile x j +
      d*(a i*bitH x j + bitH x i*a j)) ≤ pair w (fun i j => d*depH k x i j) := by
    apply pair_mono hw
    intro i j
    rw [mul_comm (bitH x i)]
    exact marked p (hx i) (hx j) (ha i) (ha j)
  rw [pair_add,pair_mul,pair_const,pair_add,pair_mul,pair_mul,pair_const] at h
  linarith only [h]

def variation (v : S → ℝ) (u : S → I → ℝ) (x : I → ℝ) :=
  E v (fun s => (E (u s) (profile x)-E v (fun z => E (u z) (profile x)))^2)

theorem mixture {t k d : ℝ} (p : Parameters t k d) {v : S → ℝ} {u : S → I → ℝ}
    (hw : Law w) (hv : Law v) (hu : ∀ s, Law (u s))
    (m : ∀ i, E v (fun s => u s i) = w i)
    {x a : I → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i, a i = 0 ∨ (a i = 1 ∧ x i = 1)) :
    2*E w x*E w (bitH x) + 2*d*E v (fun s => E (u s) a*E (u s) (bitH x)) +
      variation v u x ≤ pair w (iidH x) + d*E v (fun s => pair (u s) (depH k x)) := by
  have h := mono hv (fun s => shared_mean p (hu s) hx ha)
  simp only [mul_assoc (2*d)] at h
  rw [add,mul,mul,square hv] at h
  unfold variation
  rw [marg m] at h ⊢
  linarith only [h,independent_mean hw hx]

theorem threshold {t k d q δ : ℝ} (p : Parameters t k d) {v : S → ℝ} {u : S → I → ℝ}
    (hw : Law w) (hv : Law v) (hu : ∀ s, Law (u s))
    (m : ∀ i, E v (fun s => u s i) = w i)
    {x a : I → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i, a i = 0 ∨ (a i = 1 ∧ x i = 1))
    (mean : q ≤ E w x) (mark : ∀ s, δ ≤ E (u s) a) :
    (2*q+2*d*δ)*E w (bitH x) ≤ pair w (iidH x) + d*E v (fun s => pair (u s) (depH k x)) := by
  have h := mixture p hw hv hu m hx ha
  have nn (i : I) : 0 ≤ bitH x i := binEntropy_nonneg (hx i).1 (hx i).2
  have b := mono hv fun s => mul_le_mul_of_nonneg_right (mark s) (nonneg (hu s) nn)
  rw [mul,marg m] at b
  have z : 0 ≤ variation v u x := nonneg hv fun _ => sq_nonneg _
  have r : 0 ≤ d := by linarith only [p.min_d]
  linarith only [h,z,mul_le_mul_of_nonneg_left b r,
    mul_le_mul_of_nonneg_right mean (nonneg hw nn)]

end Frankl.SignalMean
