module

public import Frankl.PairBessel
public import Frankl.PairBellman

/-!
# Induction for the combined first and second moments on every increasing family
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}

noncomputable def rim (V : Finset α) (P : CubeFamily α) := FinerFC.total V P / (2:ℝ)^#V
noncomputable def square (V : Finset α) (P : CubeFamily α) := second V P / ((2:ℝ)^#V)^2

omit [DecidableEq α] in
lemma level_between (p : P ⊆ V.powerset) : 0 ≤ QuarterFC.level V P ∧ QuarterFC.level V P ≤ 1 := by
  constructor
  · unfold QuarterFC.level;positivity
  rw [QuarterFC.level,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (card_le_card p).trans_eq (card_powerset V)

lemma nested (r : Rising (insert i V) P) : face₀ V P ⊆ face₁ i V P := by
  intro X x
  obtain ⟨v,a⟩ := mem_face₀.mp x
  exact mem_face₁.mpr ⟨v,r _ a _ (mem_insert_self ..)⟩

lemma size_split (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    QuarterFC.level (insert i V) (stack i A B) = (QuarterFC.level V A + QuarterFC.level V B)/2 := by
  rw [QuarterFC.level,stack_size o a b,card_insert_of_notMem o,pow_succ,QuarterFC.level,QuarterFC.level,Nat.cast_add]
  ring

lemma norm {M x y u v a b g k : ℝ} (m : 0 < M)
    (l : k ≤ (M-(y-x))*(y-x)) (h : 2*k ≤ M*(y-x))
    (e : g+k=(y-x)^2+2*(a+b)) :
    priceStep ((y/M-x/M)/2) +
      ((5/4*(u/M)+a/M^2)+(5/4*(v/M)+b/M^2))/2 ≤
        5/4*((y-x+u+v)/(M*2))+g/(M*2)^2 := by
  rw [priceStep,← max_add_add_right,max_le_iff]
  constructor
  · field_simp
    linarith only [e,h]
  field_simp
  linarith only [e,l]

lemma charge_step (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (c : A ⊆ B)
    (s : Rising V A) (t : Rising V B) :
    priceStep ((QuarterFC.level V B-QuarterFC.level V A)/2) +
      ((5/4*rim V A+square V A)+(5/4*rim V B+square V B))/2 ≤
        5/4*rim (insert i V) (stack i A B) + square (insert i V) (stack i A B) := by
  obtain ⟨l,h⟩ := indicator (sdiff_subset.trans b : B \ A ⊆ V.powerset)
  rw [card_sdiff_of_subset c,Nat.cast_sub (card_le_card c)] at l h
  unfold rim square QuarterFC.level
  rw [stack_total o a b,mark_stack o a b,card_insert_of_notMem o,pow_succ]
  exact norm (by positivity) l h (identity o a b c s t)

lemma combine (a : 0 ≤ x) (b : y ≤ 1) (c : x ≤ y)
    (l : curve x ≤ u) (r : curve y ≤ v)
    (z : priceStep ((y-x)/2) + (u+v)/2 ≤ t) :
    curve ((x+y)/2) ≤ t := by
  have h := bellman (x:=(x+y)/2) (d:=(y-x)/2) (by linarith only [c])
    (by linarith only [a]) (by linarith only [b])
  rw [show (x+y)/2-(y-x)/2=x by ring,show (x+y)/2+(y-x)/2=y by ring] at h
  linarith only [h,l,r,z]

theorem gradient (p : P ⊆ V.powerset) (r : Rising V P) :
    curve (QuarterFC.level V P) ≤ 5/4*rim V P + square V P := by
  induction V using Finset.induction_on generalizing P with
  | empty =>
    rcases EdgeStability.tiny p with rfl|rfl <;>
      norm_num [QuarterFC.level,rim,square,FinerFC.total,second,curve,arc,start,mid,finish]
  | @insert i V o ih =>
    have a : face₀ V P ⊆ V.powerset := filter_subset ..
    have b : face₁ i V P ⊆ V.powerset := filter_subset ..
    have c := nested r
    have s := low_rises i r
    have t := high_rises r
    rw [EdgeStability.split o p,size_split o a b]
    exact combine (level_between a).1 (level_between b).2 (level_mono V c)
      (ih a s) (ih b t) (charge_step o a b c s t)

end Frankl.PairFC
