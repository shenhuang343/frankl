module

public import Frankl.SparseBound

/-!
# The incoming cut rate on a punctured cube
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {t : ℝ}

def Changes (V : Finset α) (A : CubeFamily α) (j : α) :=
  ∃ X ∈ V.powerset, X ∉ A ∧ insert j X ∈ A

lemma positive_change (r : Rising V A) (a : A ⊆ V.powerset) (h : j ∈ V)
    (o : Changes V A j) : 1 ≤ mark j A := by
  obtain ⟨X,x,b,g⟩ := o
  rw [← edges h a r]
  have s := single_le_sum (s:=V.powerset) (f:=fun T => (enter A T j : ℝ))
    (fun _ _ => Nat.cast_nonneg _) x
  simpa [enter,b,g] using s

def omitPoint (A : CubeFamily α) (j : α) := A.filter fun X => j ∉ X

lemma omit_fit (a : A ⊆ V.powerset) : omitPoint A j ⊆ (V.erase j).powerset :=
  fun _ x => mem_powerset.mpr (subset_erase.mpr
    ⟨mem_powerset.mp (a (mem_filter.mp x).1),(mem_filter.mp x).2⟩)

lemma omit_rising (r : Rising V A) : Rising (V.erase j) (omitPoint A j) := by
  intro X x i hi
  obtain ⟨y,z⟩ := mem_filter.mp x
  obtain ⟨l,s⟩ := mem_erase.mp hi
  exact mem_filter.mpr ⟨r _ y _ s,fun o => (mem_insert.mp o).elim l.symm z⟩

lemma constant_section (r : Rising V A) (a : A ⊆ V.powerset) (h : j ∈ V)
    (m : ¬Changes V A j) : A = box (omitPoint A j) ({j} : Finset α).powerset := by
  ext X
  constructor
  · intro x
    have u : X.erase j ∈ A := by
      by_cases y : j ∈ X
      · by_contra f
        exact m ⟨X.erase j,mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp (a x))),
          f,by rwa [insert_erase y]⟩
      rwa [erase_eq_of_notMem y]
    have k : X.erase j ∈ omitPoint A j := mem_filter.mpr ⟨u,notMem_erase _ _⟩
    have l := box_intro k (mem_powerset.mpr
      (inter_subset_right : X ∩ {j} ⊆ ({j} : Finset α)))
    simpa [← sdiff_singleton_eq_erase] using l
  intro t
  obtain ⟨Y,y,Z,z,rfl⟩ := box_elim t
  exact upward r (mem_filter.mp y).1 subset_union_left (union_subset
    (mem_powerset.mp (a (mem_filter.mp y).1))
    ((mem_powerset.mp z).trans (singleton_subset_iff.mpr h)))

theorem punctured (a : A ⊆ V.powerset) (r : Rising V A) (n : ∅ ∉ A)
    (w : 0 ≤ q) (u : 0 ≤ t) (h : ∀ W ⊆ V, W.Nonempty → t ≤ price q W) :
    t * #A ≤ score V q A := by
  induction V using Finset.strongInductionOn generalizing A with
  | _ V ih =>
    by_cases b : A.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp b]
      simp [score,mark]
    by_cases l : ∀ j ∈ V, Changes V A j
    · obtain ⟨X,x⟩ := b
      have g : V.Nonempty :=
        (ne_empty_iff_nonempty.mp (show X ≠ ∅ from fun e => n (e ▸ x))).mono (mem_powerset.mp (a x))
      have v : 0 < (2:ℝ)^#V-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (card_pos.mpr g).ne')
      have k : #A + 1 ≤ 2^#V := by
        simpa [card_insert_of_notMem n] using
          card_le_card (insert_subset (mem_powerset.mpr (empty_subset _)) a)
      have y : (#A:ℝ) ≤ 2^#V-1 := le_sub_iff_add_le.mpr (by exact_mod_cast k)
      refine (mul_le_mul_of_nonneg_left y u).trans (((le_div_iff₀ v).mp (h V Subset.rfl g)).trans ?_)
      exact sum_le_sum fun j hj => le_mul_of_one_le_right (w j) (positive_change r a hj (l j hj))
    push Not at l
    obtain ⟨j,hj,k⟩ := l
    have d : Disjoint (V.erase j) {j} := disjoint_singleton_right.mpr (notMem_erase _ _)
    have o := omit_fit (j:=j) a
    have b := ih _ (erase_ssubset hj) o (omit_rising r) (fun y => n (mem_filter.mp y).1)
      (fun T z => h T (z.trans (erase_subset ..)))
    have eq : V.erase j ∪ {j} = V := by rw [union_comm,singleton_union,insert_erase hj]
    have f := box_score d o Subset.rfl q
    rw [eq,cube_score,mul_zero,add_zero] at f
    rw [constant_section r a hj k,box_card d o Subset.rfl,f,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg
      #(({j} : Finset α).powerset) : (0:ℝ) ≤ _)]

end Frankl.FactorCosts
