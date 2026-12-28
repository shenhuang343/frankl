module

public import Frankl.OptimalPlan
public import Frankl.RootFraction

/-!
# The exact positive correction from the two fractional parts
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ} {z : ℝ}

noncomputable def highShare (r a h : ℕ) (z : ℝ) := h*(a+z)/mass r a h z

lemma highShare_range (u : 0 < a) (q : 0 < h) (s : h < r) (v : 0 ≤ z) :
    0 < highShare r a h z ∧ highShare r a h z < 1 := by
  unfold highShare
  have g := mass_pos (a:=a) s v
  refine ⟨div_pos (by positivity) g, (div_lt_one g).mpr ?_⟩
  unfold mass
  have p : (h:ℝ) < r := by exact_mod_cast s
  linarith only [p,mul_lt_mul_of_pos_right p (show 0 < (a+z:ℝ) by positivity)]

lemma mean_counts (s : h < r) (v : 0 ≤ z) (b : room r a h z = 0) :
    let u := highShare r a h z
    let R := (r+1:ℝ)*(a+1)*u-h*(a+u)
    ((r:ℝ)-h)*R = (r+1:ℝ)*(1-u)*(h*z) ∧
      (h+1:ℝ)*R = (r+1:ℝ)*u*(a+1-((r:ℝ)-h)*z) := by
  dsimp only [highShare]
  have y := mass_pos (a:=a) s v
  unfold room at b
  have f := congrArg (fun t => (h:ℝ)*((r:ℝ)-h)*t) b
  constructor <;> field_simp <;> unfold mass <;> linarith only [f]

noncomputable def DegreePlan.regularPay (p : DegreePlan) :=
  (p.a+1)*(2*p.r*p.x+2*p.h)-p.D*(2*p.x+1)
noncomputable def DegreePlan.regularRate (p : DegreePlan) :=
  (p.r+1)*(p.r*p.x^2+p.regularPay)-p.h*(p.h+1)
noncomputable def DegreePlan.regularDebt (p : DegreePlan) := p.D*p.x^2+p.a*p.regularPay
noncomputable def DegreePlan.premium (p : DegreePlan) (s : ℝ) :=
  fracVar (p.level s) / (p.D+p.a+s)
noncomputable def DegreePlan.saving (p : DegreePlan) (u : ℝ) :=
  (1-u)*p.premium 0+u*p.premium 1

lemma DegreePlan.adjust (p : DegreePlan) (u : ℝ) :
    let R := (p.r+1)*(p.a+1)*u-p.h*(p.a+u)
    (p.a+u)*p.profit-(p.r+1)*p.bill =
    ((p.a+u)*p.regularRate-(p.r+1)*p.regularDebt) +
      (p.r+1)*((1-u)*p.gain 0+u*p.gain 1) + R*p.fee := by
  dsimp only [DegreePlan.profit,DegreePlan.bill,DegreePlan.base,DegreePlan.price,
    DegreePlan.unitPay,DegreePlan.slope,DegreePlan.mid,DegreePlan.regularRate,
    DegreePlan.regularDebt,DegreePlan.regularPay]
  ring

lemma DegreePlan.precise (p : DegreePlan) (u : ℝ)
    (b : (p.a+u)*p.regularRate = (p.r+1)*p.regularDebt)
    (l : (p.r-p.h)*((p.r+1)*(p.a+1)*u-p.h*(p.a+u)) = (p.r+1)*(1-u)*p.level 0)
    (m : (p.h+1)*((p.r+1)*(p.a+1)*u-p.h*(p.a+u)) = (p.r+1)*u*p.level 1) :
    (p.a+u)*p.profit-(p.r+1)*p.bill = (p.r+1)*p.saving u := by
  rw [p.adjust u,b,sub_self,zero_add,DegreePlan.saving,DegreePlan.fee]
  have f : ∀ s : ℝ, p.gain s = p.premium s - p.cost s * p.level s := fun _ => rfl
  rw [f 0,f 1]
  linarith only [congrArg (fun t => t*p.cost 0) l,congrArg (fun t => t*p.cost 1) m]



lemma plan_match (e : 2^r-1=r*a+h) (s : h < r) :
    let p := certPlan r a h
    let z := root r a h
    p.level 0 = h*z ∧ p.level 1 = a+1-((r:ℝ)-h)*z ∧
    (p.a+highShare r a h z)*p.regularRate=(p.r+1)*p.regularDebt := by
  let p := certPlan r a h
  have v : p.D = p.r*p.a+p.h := den_formula e
  have b : p.regularPay = bonus r a h (a+root r a h) := by
    unfold DegreePlan.regularPay bonus
    dsimp only [p,certPlan]
    rw [den_formula e]
    ring
  have m : p.regularRate = returnRate r a h (a+root r a h) := by
    rw [DegreePlan.regularRate,b]
    dsimp only [p,certPlan,returnRate,flat]
    ring
  have n : p.regularDebt = debit r a h (a+root r a h) := by
    rw [DegreePlan.regularDebt,b]
    rfl
  dsimp only
  rw [p.level_zero,p.level_one,v,m,n]
  refine ⟨?_,?_,sharp e s⟩ <;> dsimp only [p,certPlan] <;> ring

lemma plan_identity (e : 2^r-1=r*a+h) (s : h < r) :
    let p := certPlan r a h
    let z := root r a h
    meanBound r a h z*p.profit-(r+1:ℝ)*p.bill = (r+1:ℝ)*p.saving (highShare r a h z) := by
  obtain ⟨v,u⟩ := root_spec r a h
  obtain ⟨l,m⟩ := mean_counts s v u
  obtain ⟨c,b,f⟩ := plan_match e s
  refine DegreePlan.precise (certPlan r a h) (highShare r a h (root r a h)) f ?_ ?_
  · rw [c];exact l
  rw [b];exact m

lemma plan_saving (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r) :
    0 < (certPlan r a h).saving (highShare r a h (root r a h)) := by
  obtain ⟨t,j,_⟩ := Critical.optimal_degree (by omega) e s
  have u : 0 < a := by omega
  obtain ⟨v,q⟩ := root_spec r a h
  obtain ⟨c,b,_⟩ := plan_match e s
  obtain ⟨l,m⟩ := highShare_range u t s v
  obtain ⟨h1,h2⟩ := cutoffs (a:=a) u s
  have g := nonintegral_counts (by omega : 0 < r) h1 h2 q
  rw [← c,← b] at g
  have w := (plan_range z e s).valid.size
  have n : 0 < (certPlan r a h).D+(certPlan r a h).a := by linarith only [w]
  rw [DegreePlan.saving,DegreePlan.premium,DegreePlan.premium,add_zero]
  rcases g with g|g
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr m) (div_pos g n))
      (mul_nonneg l.le (div_nonneg (fracVar_range _).1 (by positivity)))
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr m.le) (div_nonneg (fracVar_range _).1 n.le))
    (mul_pos l (div_pos g (by positivity)))

theorem precise_average (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r) :
    let p := certPlan r a h
    let u := root r a h
    roundedBound r a h = meanBound r a h u -
      (r+1:ℝ)*p.saving (highShare r a h u)/p.profit ∧
      roundedBound r a h < meanBound r a h u := by
  have m := (plan_range z e s).profit_pos
  have b := plan_identity e s
  have l := plan_saving z e s
  dsimp only [roundedBound] at *
  constructor
  · rw [div_eq_iff m.ne',sub_mul,div_mul_cancel₀ _ m.ne']
    linarith only [b]
  rw [div_lt_iff₀ m]
  linarith only [b,mul_pos (show 0 < (r+1:ℝ) by positivity) l]


end Frankl.DegreeBound
