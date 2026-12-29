module

public import Frankl.OuterLayers

/-!
# The last two slices in a strict failure
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {k : ℕ} {d D x L r z a m N : ℝ}

def ShortCost (r z : ℝ) : Prop :=
  (r = 387/100 ∧ z ≤ 74/1000) ∨ (r = 4 ∧ z ≤ 92/1000)

structure Window (d D x L r z : ℝ) : Prop where
  pos : 0 < d
  last : 0 < L
  before : L ≤ 2*d ∨ 3/4 ≤ 2*d/L ∧ Fits (2*d/L) L
  after : Fits x (D/x)
  costs : ShortCost r z
  fee : 0 ≤ z
  net : 1/10 < (r-7/2)*(1-x)-z*x

lemma first_size (rule : QuarterMean.Rule α) (cl : Joined P) (h : Strict P)
    (c : Window d D x L r z) (p : 15 ≤ (#P:ℝ)) (s : d*#P ≤ N)
    (v : (2:ℝ)^#V = 2*N) :
    L*(#(P ∩ V.powerset):ℝ) ≤ 2^#V := by
  have a : (#(P ∩ V.powerset):ℝ) ≤ #P := by exact_mod_cast card_le_card inter_subset_left
  rcases c.before with u|⟨u,b⟩
  · linarith only [v,s,mul_le_mul_of_nonneg_right u (show 0 ≤ (#P:ℝ) by positivity),
      mul_le_mul_of_nonneg_left a c.last.le]
  by_contra! w
  have g : 2*d/L*(#P:ℝ) < #(P ∩ V.powerset) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ c.last]
    linarith only [s,v,w]
  have n : 10 ≤ #(P ∩ V.powerset) := by
    have q := mul_le_mul_of_nonneg_right u (show 0 ≤ (#P:ℝ) by positivity)
    exact_mod_cast (show 10 ≤ (#(P ∩ V.powerset):ℝ) by linarith only [p,g,q])
  exact (sparse_at rule cl h n b w.le).not_ge g.le

lemma last_size (rule : QuarterMean.Rule α) (cl : Joined P) (h : Strict P)
    (e : Fits x (D/x)) (n : 10 ≤ #(P ∩ U.powerset))
    (s : (2:ℝ)^#U ≤ D*#P) :
    (#(P ∩ U.powerset):ℝ) < x*#P := by
  by_contra! w
  have a := e.1
  have p : 0 < D :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) s) (by positivity)
  apply (sparse_at rule cl h n e _).not_ge w
  rw [div_mul_eq_mul_div,le_div_iff₀ a]
  linarith only [mul_le_mul_of_nonneg_right s a.le,mul_le_mul_of_nonneg_left w p.le]

lemma ShortCost.tiny (c : ShortCost r z) (p : 15 ≤ m) (q : 0 ≤ a) (b : a ≤ 4) :
    18/5*m < 4*(a-1)+r*(m-a)-z*a := by
  rcases c with ⟨rfl,e⟩|⟨rfl,e⟩ <;>
    linarith only [p,q,b,mul_le_mul_of_nonneg_right e q]

lemma ShortCost.few (c : ShortCost r z) (p : 15 ≤ m) (l : 5 ≤ a) (u : a ≤ 9) :
    18/5*m < 8*a-12-a*lg a+r*(m-a)-z*a := by
  have v := chord_bound (x:=5) (y:=9) (by norm_num) (by norm_num)
    (s:=9-a) (t:=a-5) (by linarith) (by linarith) (by linarith) (m:=a) (by ring)
  have i := mul_le_mul_of_nonneg_left five_bounds.2 (sub_nonneg.mpr u)
  have j := mul_le_mul_of_nonneg_left cost_nine (sub_nonneg.mpr l)
  have t : 0 ≤ a := by linarith
  rcases c with ⟨rfl,e⟩|⟨rfl,e⟩ <;>
    linarith only [p,l,u,v,i,j,mul_le_mul_of_nonneg_right e t]

lemma Window.profit (c : Window d D x L r z) (p : 0 < m) (q : a ≤ x*m) :
    18/5*m < 7/2*a+r*(m-a)-z*a := by
  have e : 0 ≤ r-7/2+z := by
    rcases c.costs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith only [c.fee]
  linarith only [mul_lt_mul_of_pos_right c.net p,mul_le_mul_of_nonneg_left q e]



lemma residue (rule : QuarterMean.Rule α) (cl : Joined P) (h : Strict P)
    (c : Window d D x L r z) (p : 15 ≤ (#P:ℝ))
    (s : (2:ℝ)^#U ≤ D*#P) :
    18/5*(#P:ℝ) < gap (P ∩ U.powerset)+r*((#P:ℝ)-#(P ∩ U.powerset))
      - z*#(P ∩ U.powerset) := by
  have v : Reduces P := fun _ => fails_stop cl h
  have f : Reduces (P ∩ U.powerset) := downward v inter_subset_left
  have g := closed_part cl U
  unfold gap
  rcases le_or_gt #(P ∩ U.powerset) 4 with w|w
  · have l := CountAll.short g f w
    have t := c.costs.tiny p (a:=#(P ∩ U.powerset)) (by positivity) (by exact_mod_cast w)
    linarith only [t,l]
  rcases le_or_gt #(P ∩ U.powerset) 9 with q|q
  · have l := short_cost g f q
    have t := c.costs.few p (a:=#(P ∩ U.powerset)) (by exact_mod_cast (show 5 ≤ _ from w))
      (by exact_mod_cast q)
    linarith only [t,l]
  have t := last_size rule cl h c.after q s
  have j := c.profit (by linarith only [p] : 0 < (#P:ℝ)) t.le
  linarith only [j,QuarterMean.restricted rule cl v U q]

theorem signed (rule : QuarterMean.Rule α) (cl : Joined P) (h : Strict P)
    (m : 15 ≤ #P) (w : (2:ℝ)^k ≤ 6*#P) (c : Window d D x L r z)
    (l : d*#P ≤ (2:ℝ)^k) (u : (2:ℝ)^k ≤ D*#P)
    (f : Rate α (4*d) r 0) (g : Rate α L r z) :
    18/5*(#P:ℝ) < gap P := by
  have v : Reduces P := fun _ => fails_stop cl h
  obtain ⟨S,_,s⟩ := top_row cl (by omega)
  have a := many_points rule cl h s (by omega) w
  have b : 4*d*#P ≤ (2:ℝ)^(k+1+1) := by
    rw [pow_succ,pow_succ]
    linarith only [l]
  obtain ⟨V,t,y⟩ := descend cl v f (by linarith only [c.pos]) S a b
  rw [inter_eq_left.mpr s] at y
  have p : 15 ≤ (#P:ℝ) := by exact_mod_cast m
  have j := first_size (V:=V) rule cl h c p l (by rw [t,pow_succ,mul_comm])
  obtain ⟨U,i,q⟩ := select cl v g (by omega) j
  have r := residue (U:=U) rule cl h c p (by rw [show #U=k by omega];exact u)
  linarith only [r,q,y]

def Schedule (α : Type*) [DecidableEq α] : Prop :=
  ∀ t : ℝ, 3 ≤ t → t ≤ 6 → ∃ d D x L r z : ℝ,
    d ≤ t ∧ t ≤ D ∧ Window d D x L r z ∧ Rate α (4*d) r 0 ∧ Rate α L r z

theorem scheduled (rule : QuarterMean.Rule α) (schedule : Schedule α)
    (cl : Joined P) (h : Strict P) (a : 5 ≤ #P) :
    (#P:ℝ)*lg #P+18/5*#P < 2*AverageGap.mass P := by
  rcases le_or_gt #P 14 with b|b
  · exact SignedGap.short rule cl h a b
  obtain ⟨k,j,w⟩ := row_scale (P:=P) (by omega)
  have t : 0 < (#P:ℝ) := by exact_mod_cast (show 0 < #P by omega)
  obtain ⟨d,D,x,L,r,z,l,u,c,f,g⟩ := schedule _ ((le_div_iff₀ t).mpr j)
    ((div_le_iff₀ t).mpr w)
  have s := signed rule cl h b w c ((le_div_iff₀ t).mp l) ((div_le_iff₀ t).mp u) f g
  unfold gap at s
  linarith only [s]


end Frankl.SignedGap
