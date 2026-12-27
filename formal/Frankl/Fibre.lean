module

public import Frankl.Arrows

/-!
# How many omissions can be placed on designated coordinates?
Count low binary digits in complete fibres, then the remaining part.
-/

@[expose] public section
namespace Frankl
open Finset

def packed (r j : ℕ) : ℕ :=
  (j / 2^r) * F (2^r) + F (j % 2^r)

theorem packed_low (r j : ℕ) (small : j ≤ 2^r) : packed r j = F j := by
  unfold packed
  rcases small.eq_or_lt with h|h
  · subst j
    simp [Nat.div_self (by positivity : 0 < 2^r)]
  · simp [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

theorem packed_shift (r j a : ℕ) :
    packed r (2^r*a+j) = a*F (2^r) + packed r j := by
  unfold packed
  rw [Nat.mul_add_div (by positivity), Nat.mul_add_mod, Nat.add_mul, Nat.add_assoc]

theorem packed_join (r a b : ℕ) : packed r a + packed r b ≤ packed r (a+b) := by
  have base (x y : ℕ) (hx : x ≤ 2^r) (hy : y ≤ 2^r) :
      F x + F y ≤ packed r (x+y) := by
    by_cases small : x+y ≤ 2^r
    · rw [packed_low _ _ small]
      have g := F_join x y
      omega
    let u := 2^r-x
    let v := 2^r-y
    have ex := F_complement r u (by dsimp [u]; omega)
    have ey := F_complement r v (by dsimp [v]; omega)
    have ez := F_complement r (u+v) (by dsimp [u,v]; omega)
    rw [show 2^r-u=x by dsimp [u]; omega] at ex
    rw [show 2^r-v=y by dsimp [v]; omega] at ey
    rw [Nat.mul_add] at ez
    have g := F_join u v
    rw [show x+y = 2^r*1+(2^r-(u+v)) by dsimp [u,v]; omega,
      packed_shift, one_mul, packed_low _ _ (Nat.sub_le ..)]
    omega
  have h := base (a%2^r) (b%2^r) (Nat.mod_lt _ (by positivity)).le
    (Nat.mod_lt _ (by positivity)).le
  have eq : a+b = 2^r*(a/2^r+b/2^r)+(a%2^r+b%2^r) := by
    rw [Nat.mul_add]
    have ae := Nat.div_add_mod a (2^r)
    have be := Nat.div_add_mod b (2^r)
    omega
  rw [eq, packed_shift, Nat.add_mul]
  unfold packed at *
  omega

variable {α : Type*} [DecidableEq α] {s : Finset α} {A : CubeFamily α}

theorem IsIdeal.total_size (h : IsIdeal s A) :
    ∑ x ∈ A, #x ≤ F #A := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have e : ∀ x ∈ A, #x = 0 :=
      fun x hx => card_eq_zero.mpr (subset_empty.mp (h x hx).1)
    rw [sum_eq_zero e]
    exact Nat.zero_le _
  | @insert i s hi ih =>
    have a := ih h.low
    have b := ih h.high
    have q := F_join #(face₀ s A) #(face₁ i s A)
    rw [min_eq_right (card_le_card h.nested)] at q
    have succ : ∑ x ∈ face₁ i s A, #(insert i x) =
        (∑ x ∈ face₁ i s A, #x) + #(face₁ i s A) := by
      calc
        _ = ∑ x ∈ face₁ i s A, (#x+1) := by
          apply sum_congr rfl
          intro x hx
          exact card_insert_of_notMem (fun p => hi ((mem_face₁.mp hx).1 p))
        _ = _ := by simp [sum_add_distrib]
    rw [h.card_split hi, h.sum_split hi, succ]
    omega

theorem IsIdeal.designated {s : Finset α} {A : CubeFamily α} (h : IsIdeal s A) (B : Finset α) :
    ∑ x ∈ A, #(B ∩ x) ≤ packed #B #A := by
  by_cases sub : s ⊆ B
  · have small := h.card.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card sub))
    rw [packed_low _ _ small]
    exact (sum_le_sum (s:=A) fun x _ => card_le_card (inter_subset_right (s₁:=B) (s₂:=x))).trans
      h.total_size
  obtain ⟨i,hi,miss⟩ := not_subset.mp sub
  have k : IsIdeal (insert i (s.erase i)) A := by rwa [insert_erase hi]
  have first := k.low.designated B
  have second := k.high.designated B
  rw [k.card_split (notMem_erase i s), k.sum_split (notMem_erase i s)]
  simp only [inter_insert_of_notMem miss]
  exact (Nat.add_le_add first second).trans (packed_join ..)
termination_by #s
decreasing_by all_goals exact card_erase_lt_of_mem hi

/-- The sets of omitted coordinates in a closure class form a downset. -/
theorem gen_holes (A : CubeFamily α) (X : Finset α) :
    IsIdeal X ((gens A X).image (fun y => X \ y)) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  refine ⟨sdiff_subset,?_⟩
  intro w hw
  have sub : w ⊆ X := hw.trans sdiff_subset
  refine mem_image.mpr ⟨X \ w, mem_gens.mpr ⟨sdiff_subset,?_⟩, Finset.sdiff_sdiff_eq_self sub⟩
  intro Z hz inc
  apply (mem_gens.mp hy).2 Z hz
  apply Subset.trans _ inc
  intro i hi
  exact mem_sdiff.mpr ⟨(mem_gens.mp hy).1 hi, fun h => (mem_sdiff.mp (hw h)).2 hi⟩

theorem designated_omissions (A : CubeFamily α) (X B : Finset α) :
    ∑ y ∈ gens A X, #(B ∩ (X \ y)) ≤ packed #B #(gens A X) := by
  have inj : Set.InjOn (fun y => X \ y) (↑(gens A X) : Set (Finset α)) := by
    intro x hx y hy e
    have eq := congrArg (fun t => X \ t) e
    simpa only [Finset.sdiff_sdiff_eq_self (mem_gens.mp hx).1, Finset.sdiff_sdiff_eq_self (mem_gens.mp hy).1]
      using eq
  have bound := (gen_holes A X).designated B
  rwa [sum_image inj,card_image_of_injOn inj] at bound

end Frankl
