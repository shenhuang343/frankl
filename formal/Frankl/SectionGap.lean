module

public import Frankl.FiveEighteenths

/-!
# Small maximal influences near the central layer
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {x h d s t a b e : ℝ}

lemma side_base (g : Admissible x a) (l : 1/32 ≤ x) (u : x ≤ 1/12) :
    2*x + 3/32 ≤ a := by
  have p := twice g (by linarith only [u])
  rcases le_total (2*x) (1/12) with c|c
  · linarith only [p.before c,l]
  linarith only [(p.after c (by linarith only [u])).1]

lemma side_large (g : Admissible x a) (l : 1/12 ≤ x) (u : x ≤ 41/96) :
    x + 3/16 ≤ a := by
  rcases le_total x (5/12) with c|c
  · linarith only [line13 g l c]
  linarith only [g.center (by linarith only [c]) (by linarith only [u]),u]

lemma two_sides (m : 1/6 ≤ d) (u : d ≤ 3/8)
    (l : 13/32 ≤ h) (_r : h ≤ 19/32) (p : h ≤ 1/2)
    (v : Admissible (h-d) a) (w : Admissible (1-h-d) b) :
    45/64 ≤ d+(a+b)/2 := by
  rcases le_total (1/12) (h-d) with c|c
  · have z := (v.after c (by linarith only [m,p])).1
    have y := side_large w (by linarith only [c,p]) (by linarith only [m,l])
    linarith only [z,y]
  rcases le_total (1-h-d) (1/6) with f|f
  · linarith only [v.tiny (by linarith only [c]),w.tiny f,u]
  have y := w.plate f (by linarith only [l,m])
  linarith only [side_base v (by linarith only [l,u]) c,y,l]

theorem central (k : Shape h s t d) (l : 13/32 ≤ h) (r : h ≤ 19/32) (u : d ≤ 3/8) :
    45/64 ≤ s := by
  rcases le_total d (1/6) with m|m
  · have a : 0 ≤ s := by linarith only [l,k.profile.unit (by linarith only [r])]
    linarith only [k.moment,k.max_bound,mul_le_mul_of_nonneg_right m a,
      mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]
  obtain ⟨a,b,v,w,g⟩ := k.sides
  have y : Admissible (1-h-d) b := by rw [show 1-h-d = 1-(h+d) by ring]; exact w.reflect
  rcases le_total h (1/2) with p|p
  · rw [g]
    exact two_sides m u l r p v y
  have z := two_sides m u (h:=1-h) (by linarith only [r]) (by linarith only [l])
    (by linarith only [p]) y (show Admissible (1-(1-h)-d) a by simpa using v)
  linarith only [z,g]


structure Guard (h d s : ℝ) : Prop where
  central : 13/32 ≤ h → h ≤ 19/32 → d ≤ 3/16 → 45/64 ≤ s
  narrow : 11/24 ≤ h → h ≤ 13/24 → d ≤ 5/24 → 2/3 ≤ s
  linear : 11/24 ≤ h → h ≤ 13/24 → 5/24 ≤ d → 3/2-4*d ≤ s

theorem guard_shape (k : Shape h s t e) (m : e ≤ 2*d) : Guard h d s := by
  have w (l : 11/24 ≤ h) (r : h ≤ 13/24) : 45/64 ≤ s ∨ 3/2-4*d ≤ s := by
    rcases le_total e (3/8) with u|u
    · exact .inl (central k (by linarith only [l]) (by linarith only [r]) u)
    obtain ⟨a,b,v,y,g⟩ := k.sides
    right
    linarith only [m,g,v.tiny (by linarith only [r,u]),
      y.reflect.tiny (by linarith only [l,u])]
  constructor
  · exact fun l r u => central k l r (by linarith only [m,u])
  · intro l r u
    rcases w l r with p|p <;> linarith only [p,u]
  intro l r u
  rcases w l r with p|p <;> linarith only [p,u]

lemma guard_cube (p : A ⊆ V.powerset) (r : Rising V A)
    (u : ∀ j ∈ V, mark j A ≤ 2*d*2^#V) :
    Guard (((2:ℝ)^#V-#A)/2^#V) d (total V A/2^#V) := by
  rcases V.eq_empty_or_nonempty with q|q
  · have n : #A = 0 ∨ #A = 1 := by
      have c := card_le_card p
      rw [card_powerset,q] at c
      simp at c
      omega
    rcases n with n|n <;> rw [n,q] <;> constructor <;> norm_num
  obtain ⟨j,hj,z⟩ := exists_max_image V (fun j => mark j A) q
  have m : (0:ℝ) < 2^#V := by positivity
  have f := from_mark p r (h:=((2:ℝ)^#V-#A)/2^#V) (s:=total V A/2^#V)
    (div_mul_cancel₀ _ m.ne') (div_mul_cancel₀ _ m.ne')
  refine guard_shape (t:=second V A / (2^#V)^2) ?_ ((div_le_iff₀ m).2 (u j hj))
  refine (sections p r hj).normalize m f (mark_nonneg p r hj) ?_ (second_moment p r)
  rw [FinerFC.total,second,mul_sum]
  refine sum_le_sum (fun k hk => ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (z k hk) (mark_nonneg p r hk)


def Sides (h d s : ℝ) :=
  ∃ a b, Admissible (h-d) a ∧ Admissible (h+d) b ∧ Guard (h+d) d b ∧ s=d+(a+b)/2

theorem stack_sides (o : i ∉ V) (p : A ⊆ V.powerset) (q : B ⊆ V.powerset)
    (r : Rising V A) (u : Rising V B)
    (k : ∀ j ∈ insert i V, mark j (stack i A B) ≤ mark i (stack i A B)) :
    Sides (((2:ℝ)^#(insert i V) - #(stack i A B)) / 2^#(insert i V))
      (mark i (stack i A B)/2^#(insert i V))
      (total (insert i V) (stack i A B)/2^#(insert i V)) := by
  have w (j) (hj : j ∈ V) : mark j A ≤ (#B:ℝ)-#A := by
    have z := k j (mem_insert_of_mem hj)
    rw [other_mark o p q j hj,mark_stack o p q] at z
    linarith only [z,mark_nonneg q u hj]
  rw [card_insert_of_notMem o,pow_succ,stack_total o p q,stack_size o p q,mark_stack o p q,
    Nat.cast_add]
  have M : (0:ℝ) < 2^#V := by positivity
  have eq : ((2:ℝ)^#V*2 - (#A+#B:ℝ))/(2^#V*2) + ((#B:ℝ)-#A)/(2^#V*2) =
      (2^#V-#A)/2^#V := by field_simp; ring
  unfold Sides
  rw [eq]
  refine ⟨total V B / 2^#V,total V A / 2^#V,?_,?_,?_,?_⟩
  · refine from_mark q u ?_ (div_mul_cancel₀ _ M.ne')
    field_simp
    ring
  · exact from_mark p r (div_mul_cancel₀ _ M.ne') (div_mul_cancel₀ _ M.ne')
  · apply guard_cube p r
    intro j hj
    refine (w j hj).trans_eq ?_
    field_simp
  field_simp
  ring

theorem sides_maximum (p : P ⊆ V.powerset) (r : Rising V P) (hi : i ∈ V)
    (k : ∀ j ∈ V, mark j P ≤ mark i P) :
    Sides (((2:ℝ)^#V - #P) / 2^#V) (mark i P/2^#V) (total V P/2^#V) := by
  have o := notMem_erase i V
  have q : P ⊆ (insert i (V.erase i)).powerset := by rwa [insert_erase hi]
  have t : Rising (insert i (V.erase i)) P := by rwa [insert_erase hi]
  have z := stack_sides (A:=face₀ (V.erase i) P) (B:=face₁ i (V.erase i) P)
    o (filter_subset ..) (filter_subset ..) (low_rises i t) (high_rises t)
  rw [← EdgeStability.split o q,insert_erase hi] at z
  exact z k

end Frankl.DeepFC
