module
public import Frankl.CommonKL

/-!
# The two log-cardinality budgets in bits

One uses the actual labels of the input. The other uses a statistic
that can be recovered from the output.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonBudget
open Real Finset SignalMean SignalSplit SignalCap CommonTree Information
open scoped Classical

variable {A B Ω : Type} [Fintype A] [Fintype B]

def capacity (F : Finset Ω) := size F / log 2

lemma expectation_log {μ : A → ℝ} (l : A → B) :
    E μ (fun a => log (push μ l (l a))) = -Information.entropy (push μ l) := by
  rw [← formula μ l (fun i => log (push μ l i))]
  simp [E,Information.entropy]

lemma input_bound {μ : A → ℝ} (P : Law μ) {F : Finset Ω} (m : 0 < F.card)
    {l : A → B} {X : A → Ω} (rows : ∀ a, 0 < μ a → X a ∈ F)
    (inj : ∀ a b, l a=l b → X a=X b → a=b) :
    bits μ - bits (push μ l) ≤ capacity F := by
  let w := push μ l
  let f (a : A) := if 0 < μ a then w (l a)/(F.card:ℝ) else 0
  have n : 0 < (F.card:ℝ) := by exact_mod_cast m
  have W := SignalSplit.law P l
  have size : ∑ a, f a ≤ 1 := by
    let r (b : B × Ω) := w b.1/(F.card:ℝ)
    have cover : ∑ b ∈ (univ ×ˢ F : Finset (B × Ω)), r b = 1 := by
      rw [sum_product]
      simp only [r,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ n.ne']
      exact W.total
    rw [← cover]
    unfold f
    rw [← sum_filter]
    apply sum_le_sum_of_injOn (fun a => (l a,X a))
    · intro a _ b _ e
      exact inj a b (congrArg Prod.fst e) (congrArg Prod.snd e)
    · intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      exact mem_product.mpr ⟨mem_univ _,rows a (mem_filter.mp ha).2⟩
    · exact fun _ _ => le_rfl
    · exact fun v _ _ => div_nonneg (W.pos _) n.le
  have point (a : A) : μ a - f a ≤ μ a*(log (μ a)-log (w (l a))+log F.card) := by
    rcases (P.pos a).eq_or_lt with z|z
    · simp [f,← z]
    have p : 0 < w (l a) := CommonKL.positive P l a z
    have k := term_ge_sub z.le (div_pos p n).le (fun _ => div_pos p n)
    unfold f
    rw [ite_eq_left z]
    rwa [term,log_div p.ne' n.ne',sub_sub_eq_add_sub,add_sub_right_comm] at k
  have u := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_sub_distrib,P.total,← E,SignalMean.add,SignalMean.sub,SignalMean.const P] at u
  have t : E μ (fun a => log (w (l a))) = -Information.entropy w := expectation_log l
  rw [t] at u
  have v : E μ (fun a => log (μ a)) = -Information.entropy μ := by simp [E,Information.entropy]
  rw [v] at u
  unfold bits capacity SignalCap.size
  rw [←sub_div,div_le_div_iff_of_pos_right CommonBinary.ln]
  change Information.entropy μ-Information.entropy w ≤ _
  linarith only [u,size]

def fibre (F : Finset Ω) (T : Ω → B) (j : B) := F.filter (fun r => T r = j)

lemma count (F : Finset Ω) (T : Ω → B) :
    ∑ j, ((fibre F T j).card:ℝ) = (F.card:ℝ) := by
  have k (j : B) : ((fibre F T j).card:ℝ) = ∑ r ∈ F, if T r=j then (1:ℝ) else 0 := by
    rw [←sum_filter]
    simp [fibre]
  simp only [k]
  rw [sum_comm]
  simp

theorem alphabet {w : B → ℝ} (hw : Law w) {F : Finset Ω} (T : Ω → B)
    (h : ∀ j, 0 < w j → (fibre F T j).Nonempty) :
    E w (fun j => size (fibre F T j))/log 2 + bits w ≤ capacity F := by
  have n (j : B) : 0 ≤ ((fibre F T j).card:ℝ) := Nat.cast_nonneg _
  have d := Information.log_sum hw.pos n (fun j hj => Nat.cast_pos.mpr (card_pos.mpr (h j hj)))
  rw [hw.total,count] at d
  unfold bits capacity size
  rw [←add_div,div_le_div_iff_of_pos_right CommonBinary.ln]
  simp only [term,log_one,mul_sub,sum_sub_distrib] at d
  unfold E Information.entropy
  linarith only [d]

def joint (w : B → ℝ) (z : B × B) := w z.1*w z.2
def merged (w : B → ℝ) (U : B → B → B) := push (joint w) (fun z => U z.1 z.2)

lemma merge_law {w : B → ℝ} (hw : Law w) (U : B → B → B) : Law (merged w U) := by
  apply SignalSplit.law
  refine ⟨fun z => mul_nonneg (hw.pos _) (hw.pos _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint,← mul_sum,hw.total,mul_one]

theorem output_bound {w : B → ℝ} (hw : Law w) (F : Finset Ω) (T : Ω → B) (U : B → B → B)
    (s : ∀ i j, 0 < w i → 0 < w j → (fibre F T (U i j)).Nonempty) :
    pair w (cap (fun i j => fibre F T (U i j)))/log 2 + bits (merged w U) ≤ capacity F := by
  have h (j : B) (hj : 0 < merged w U j) : (fibre F T j).Nonempty := by
    obtain ⟨z,rfl,ha⟩ := witness hj
    exact s z.1 z.2 (pos_of_mul_pos_left ha (hw.pos _)) (pos_of_mul_pos_right ha (hw.pos _))
  have a := alphabet (merge_law hw U) T h
  rw [merged,formula] at a
  have eq : E (joint w) (fun z => size (fibre F T (U z.1 z.2))) =
      pair w (cap (fun i j => fibre F T (U i j))) := by
    unfold E pair
    rw [Fintype.sum_prod_type]
    simp only [joint,cap,E,Finset.mul_sum,mul_assoc]
  rwa [eq] at a

end Frankl.CommonBudget
