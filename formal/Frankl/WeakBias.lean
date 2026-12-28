module

public import Frankl.SixTail
public import Frankl.BasePattern

/-!
# A density bound retaining the individual biases

Use unnormalized integer weights on projections. Each column in a stopped
suffix has zero bias. Thus all deletions of such suffixes can preserve the
same mass and every nonzero bias. The geometric stopping implication and
the complete-order estimates are hypotheses in this file.
-/
@[expose] public section
namespace Frankl.WeakBias
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {F P : Finset (Finset α)}
  {V A B X Y : Finset α} {i : α}

def traces (F : Finset (Finset α)) (A : Finset α) :=
  F.image (fun X => X ∩ A)

def tails (F : Finset (Finset α)) (A X : Finset α) :=
  (F.filter (fun Z => Z ∩ A = X)).image (fun Z => Z \ A)

def degree (F : Finset (Finset α)) (i : α) := #{X ∈ F | i ∈ X}

lemma tail_iff : Y ∈ tails F A X ↔ ∃ Z ∈ F, Z ∩ A = X ∧ Z \ A = Y := by
  simp [tails,and_assoc]

lemma tail_mass (F : Finset (Finset α)) (A X : Finset α) :
    #(tails F A X) = #{Z ∈ F | Z ∩ A = X} := by
  refine card_image_of_injOn ?_
  intro Y hy Z hz eq
  change Y \ A = Z \ A at eq
  rw [← sdiff_union_inter Y A,← sdiff_union_inter Z A,eq,(mem_filter.mp hy).2,(mem_filter.mp hz).2]

lemma full_mass (F : Finset (Finset α)) (A : Finset α) :
    (∑ X ∈ traces F A, #(tails F A X)) = #F := by
  simp only [tail_mass]
  exact card_eq_sum_card_fiberwise (s := F) (t := traces F A) (f := fun Z => Z ∩ A)
    (fun Z hz => mem_image_of_mem _ hz) |>.symm

lemma projection_degree (hi : i ∈ A) (F : Finset (Finset α)) :
    (∑ X ∈ traces F A, if i ∈ X then #(tails F A X) else 0) = degree F i := by
  let G := {Z ∈ F | i ∈ Z}
  have good : Set.MapsTo (fun Z => Z ∩ A) ↑G ↑(traces F A) :=
    fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
  have e := card_eq_sum_card_fiberwise good
  unfold degree
  refine Eq.trans ?_ e.symm
  refine sum_congr rfl ?_
  intro X _
  rw [tail_mass]
  by_cases ix : i ∈ X
  · simp only [ix,↓reduceIte]
    have same : {Z ∈ F | Z ∩ A = X} = {Z ∈ G | Z ∩ A = X} := by
      ext Z
      simp only [G,mem_filter]
      exact ⟨fun h => ⟨⟨h.1,(mem_inter.mp (h.2.symm ▸ ix : i ∈ Z ∩ A)).1⟩,h.2⟩,
        fun h => ⟨h.1.1,h.2⟩⟩
    rw [same]
  simp only [ix,↓reduceIte]
  symm
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro Z hz
  obtain ⟨zg,eq⟩ := mem_filter.mp hz
  exact ix (eq ▸ mem_inter.mpr ⟨(mem_filter.mp zg).2,hi⟩)

lemma tail_size (sub : F ⊆ V.powerset) (av : A ⊆ V) (X : Finset α) :
    #(tails F A X) ≤ 2^(#V - #A) := by
  rw [← card_sdiff_of_subset av,← card_powerset]
  refine card_le_card ?_
  intro Y hy
  obtain ⟨Z,hz,_,rfl⟩ := tail_iff.mp hy
  exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (sub hz)) (Subset.refl A))

/-- A stopped projection in the original union-closed orientation contains
each trace as a row with no suffix points. -/
def Realized (F : Finset (Finset α)) (A : Finset α) := traces F A ⊆ F

lemma initial (sub : F ⊆ V.powerset) : Realized F V := by
  intro Y hy
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
  rwa [inter_eq_left.mpr (mem_powerset.mp (sub hx))]

lemma again (h : Realized F A) (ba : B ⊆ A) (sub : traces (traces F A) B ⊆ traces F A) :
    Realized F B := by
  intro Y hy
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
  apply h
  apply sub
  have eq : (X ∩ A) ∩ B = X ∩ B := by rw [inter_assoc,inter_eq_right.mpr ba]
  exact mem_image.mpr ⟨X ∩ A,mem_image_of_mem _ hx,eq⟩

theorem nesting (hc : Joined F) (h : Realized F A) (xy : X ⊆ Y)
    (hy : Y ∈ traces F A) : tails F A X ⊆ tails F A Y := by
  intro R hr
  obtain ⟨Z,hz,zx,rfl⟩ := tail_iff.mp hr
  have ya : Y ⊆ A := by
    obtain ⟨B,_,rfl⟩ := mem_image.mp hy
    exact inter_subset_right
  exact tail_iff.mpr ⟨Z ∪ Y,hc Z hz Y (h hy),by
    rw [union_inter_distrib_right,zx,inter_eq_left.mpr ya,union_eq_right.mpr xy],by
    rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr ya,union_empty]⟩


def allowance (m : ℕ) (d : α → ℕ) (A : Finset α) :=
  ∃ i ∈ A, 16*m + 11*(∑ z ∈ A.erase i, d z) ≤ 16*650

theorem complete (m : ℕ) (d : α → ℕ) (hi : i ∈ A)
    (h : 16*m + 11*(∑ z ∈ A.erase i, d z) ≤ 16*650) :
    allowance m d A := ⟨i,hi,h⟩

lemma outside_zero {d : α → ℕ} (ba : B ⊆ A) (zero : ∀ j ∈ A, j ∉ B → d j = 0)
    (i : α) : ∑ z ∈ B.erase i, d z = ∑ z ∈ A.erase i, d z := by
  refine sum_subset (erase_subset_erase i ba) ?_
  intro z hz out
  obtain ⟨ne,za⟩ := mem_erase.mp hz
  exact zero z za (fun h => out (mem_erase.mpr ⟨ne,h⟩))

lemma return_step {m : ℕ} {d : α → ℕ} (ba : B ⊆ A)
    (zero : ∀ j ∈ A, j ∉ B → d j = 0)
    (h : allowance m d B) : allowance m d A := by
  obtain ⟨i,hi,b⟩ := h
  exact ⟨i,ba hi,by rwa [← outside_zero ba zero]⟩

/-- The sorting dichotomy suffices on each realized projection. This form
tracks the original (unnormalized) mass all the way down. -/
theorem retain {m : ℕ} {d : α → ℕ} (sub : F ⊆ V.powerset) (pos : ∃ i ∈ V, 0 < d i)
    (step : ∀ A ⊆ V, Realized F A → (∃ i ∈ A, 0 < d i) →
      allowance m d A ∨ ∃ B ⊂ A, traces (traces F A) B ⊆ traces F A ∧
        ∀ j ∈ A, j ∉ B → d j = 0) : allowance m d V := by
  suffices h : ∀ k : ℕ, ∀ A ⊆ V, #A ≤ k → Realized F A → (∃ i ∈ A, 0 < d i) →
      allowance m d A from h #V V (Subset.refl _) le_rfl (initial sub) pos
  intro k
  induction k with
  | zero =>
    rintro A _ small _ ⟨i,hi,_⟩
    have := card_pos.mpr ⟨i,hi⟩
    omega
  | succ k ih =>
    intro A av small real p
    rcases step A av real p with h | ⟨B,ba,inc,zero⟩
    · exact h
    refine return_step ba.1 zero (ih B (ba.1.trans av) ?_ (again real ba.1 inc) ?_)
    · have := card_lt_card ba
      omega
    obtain ⟨i,hi,di⟩ := p
    exact ⟨i,by_contra fun out => di.ne' (zero i hi out),di⟩

theorem finite_caps (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 14)
    (value : ℕ)
    (table : value ≤ match n with
       | 7 => 8 | 8 => 48 | 9 => 152 | 10 => 325
       | 11 => 647 | 12 => 1266 | 13 => 2560 | _ => 5149) :
    2^(14-n)*value ≤ 8*650 := by
  have ns : n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 := by omega
  rcases ns with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at table ⊢ <;> omega

/-- For all but an arbitrary exceptional column, an incident base costs
two in the bias, after a fixed allowance per column. -/
lemma mass_outside (sub : P ⊆ V.powerset) (i : α) :
    (∑ X ∈ P, #X) ≤ #P + ∑ j ∈ V.erase i, degree P j := by
  have b : ∑ X ∈ P, #X ≤ ∑ X ∈ P, (1 + #{j ∈ V.erase i | j ∈ X}) := by
    refine sum_le_sum fun X hx => ?_
    have inc : X.erase i ⊆ {j ∈ V.erase i | j ∈ X} := by
      intro j hj
      obtain ⟨ne,hx'⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_powerset.mp (sub hx) hx'⟩,hx'⟩
    have h := card_le_card inc
    by_cases has : i ∈ X
    · rw [card_erase_of_mem has] at h
      omega
    rw [erase_eq_of_notMem has] at h
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at b
  simp only [degree,card_filter] at b ⊢
  rwa [sum_comm (s := P) (t := V.erase i)] at b

lemma surplus (d : α → ℕ) (k : ℕ) (sub : P ⊆ V.powerset)
    (cost : ∀ j ∈ V, 2 * degree P j ≤ 2*k + d j)
    (size : #V = 14) (hi : i ∈ V) :
    2 * (∑ X ∈ P, #X) ≤ 2 * #P + 13*(2*k) + ∑ j ∈ V.erase i, d j := by
  have a := mass_outside sub i
  have b : (∑ j ∈ V.erase i, 2*degree P j) ≤ ∑ j ∈ V.erase i, (2*k + d j) :=
    sum_le_sum fun _ h => cost _ (mem_erase.mp h).2
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hi,size] at b
  omega

theorem odd_projection (d : α → ℕ) (k m : ℕ) (sub : P ⊆ V.powerset)
    (cost : ∀ j ∈ V, 2 * degree P j ≤ 2*k + d j)
    (size : #V = 14) (large : 653 ≤ m)
    (cases : (#P = 5 ∧ k = 2 ∧ 38 ≤ ∑ X ∈ P, #X) ∨
             (#P = 7 ∧ k = 3 ∧ 50 ≤ ∑ X ∈ P, #X)) :
    ¬ allowance (m-#P) d V := by
  rintro ⟨i,hi,h⟩
  have b := surplus d k sub cost size hi
  omega

theorem six_projection (d : α → ℕ) (m : ℕ) (sub : A ⊆ V)
    (cost : ∀ j ∈ V, 2 * degree P j ≤ 6 + d j)
    (many : ∀ j ∈ A, 4 ≤ degree P j)
    (size : 6 ≤ #A) (large : 653 ≤ m) : ¬ allowance (m-7) d V := by
  rintro ⟨i,hi,h⟩
  have a : 5 ≤ #(A.erase i) := by
    by_cases ia : i ∈ A
    · rw [card_erase_of_mem ia]
      omega
    rw [erase_eq_of_notMem ia]
    omega
  have b : (∑ _ ∈ A.erase i, 2) ≤ ∑ j ∈ A.erase i, d j := by
    refine sum_le_sum fun j hj => ?_
    have jA := (mem_erase.mp hj).2
    have := cost j (sub jA)
    have := many j jA
    omega
  have c := b.trans (sum_le_sum_of_subset (erase_subset_erase i sub))
  rw [sum_const,smul_eq_mul] at c
  omega

open BasePattern

def sizeFloor (a : ℕ) := 6*a + min a 5 + min a 2 + min a 1

lemma next_rank (hc : Joined F) (ha : A ∈ bases F i)
    (many : 327 ≤ #(without F i)) {j : ℕ} (bound : #(above F i A) ≤ j+1) (small : j < 7) :
    sizeFloor (j+1) ≤ sizeFloor j + #A := by
  have six := BasePattern.rank (t := 5) (k := 7) hc ha (by omega) (by omega)
  have seven (h : j < 5) := BasePattern.rank (t := 6) (k := 5) hc ha (by omega) (by omega)
  have eight (h : j < 2) := BasePattern.rank (t := 7) (k := 2) hc ha (by omega) (by omega)
  have nine (h : j < 1) := BasePattern.rank (t := 8) (k := 1) hc ha (by omega) (by omega)
  unfold sizeFloor
  omega

lemma maximal (sub : P ⊆ bases F i) (largest : ∀ B ∈ P, #B ≤ #A) :
    #(above F i A) ≤ #(bases F i) - #P + 1 := by
  have le : above F i A ⊆ insert A (bases F i \ P) := by
    intro B hb
    obtain ⟨mem,ab⟩ := mem_filter.mp hb
    by_cases bp : B ∈ P
    · exact mem_insert.mpr (Or.inl (eq_of_subset_of_card_le ab (largest B bp)).symm)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem,bp⟩)
  have h := (card_le_card le).trans (card_insert_le _ _)
  rwa [card_sdiff_of_subset sub] at h

/-- Repeatedly remove a largest base and use the exact shadow count.
The seven successive increments are 9, 8, 7, 7, 7, 6, 6. -/
theorem ranks (hc : Joined F) (many : 327 ≤ #(without F i)) (small : #(bases F i) ≤ 7) :
    sizeFloor #(bases F i) ≤ ∑ X ∈ bases F i, #X := by
  let B := bases F i
  suffices h : ∀ k : ℕ, ∀ P ⊆ B, #P ≤ k →
      sizeFloor #B ≤ sizeFloor (#B - #P) + ∑ X ∈ P, #X by
    simpa [B,sizeFloor] using h #B B (Subset.refl _) le_rfl
  intro k
  induction k with
  | zero =>
    intro P _ size
    rw [card_eq_zero.mp (by omega : #P = 0)]
    simp
  | succ k ih =>
    intro P sub size
    by_cases ne : P.Nonempty
    · obtain ⟨A,ha,big⟩ := exists_max_image P card ne
      have lt : #B - #P < 7 := by
        have : #B ≤ 7 := small
        have := card_pos.mpr ne
        omega
      have a := next_rank hc (sub ha) many (maximal sub big) lt
      have less := card_erase_of_mem ha
      have sz := card_le_card sub
      have b := ih _ ((erase_subset A P).trans sub) (by omega)
      rw [show #B - #(P.erase A) = #B - #P + 1 by
        have := card_pos.mpr ne
        omega] at b
      rw [← add_sum_erase _ _ ha]
      change sizeFloor (#B - #P + 1) ≤ sizeFloor (#B - #P) + #A at a
      omega
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp

theorem odd_ranks (hc : Joined F) (many : 327 ≤ #(without F i))
    (count : #(bases F i) = 5 ∨ #(bases F i) = 7) :
    (#(bases F i) = 5 ∧ 38 ≤ ∑ X ∈ bases F i, #X) ∨
    (#(bases F i) = 7 ∧ 50 ≤ ∑ X ∈ bases F i, #X) := by
  have res := ranks hc many (by omega)
  unfold sizeFloor at res
  omega

end Frankl.WeakBias
