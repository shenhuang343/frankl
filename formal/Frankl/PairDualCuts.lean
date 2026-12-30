module

public import Frankl.PairFixedCosts

/-!
# Two necessary tests in the cube with the pair removed
-/

@[expose] public section
namespace Frankl.PairCore
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}

lemma side_inclusion (a : A ⊆ V.powerset)
    (l : face₁ i (V.erase i) A ⊆ D) :
    together p q A ⊆ stack i (insert p (insert q (V.erase i))).powerset (together p q D) := by
  intro Z z
  obtain ⟨X,x,rfl⟩ := together_mem.mp z
  have y := mem_powerset.mp (a x)
  by_cases t : i ∈ X
  · refine mem_union_right _ (mem_image.mpr ⟨insert p (insert q (X.erase i)),?_,?_⟩)
    · exact together_mem.mpr ⟨X.erase i,l (mem_face₁.mpr ⟨erase_subset_erase i y,
        by rwa [insert_erase t]⟩),rfl⟩
    rw [insert_comm i p,insert_comm i q,insert_erase t]
  exact mem_union_left _ (mem_powerset.mpr
    (insert_subset_insert p (insert_subset_insert q (subset_erase.mpr ⟨y,t⟩))))

lemma side_test (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (u : Extensions (insert p (insert q V)) (together p q A) f)
    (a : A ⊆ V.powerset) (hi : i ∈ V) (l : face₁ i (V.erase i) A ⊆ D)
    (d : Cut (V.erase i) D) :
    f i*(4-QuarterFC.level (V.erase i) D) ≤
      QuarterFC.level (V.erase i) D*(f p+f q)+cash (V.erase i) D f := by
  have ip : i ≠ p := fun e => op (e ▸ hi)
  have iq : i ≠ q := fun e => oq (e ▸ hi)
  have h : i ∉ insert p (insert q (V.erase i)) := by simp [ip,iq]
  have r : insert p (insert q V) = insert i (insert p (insert q (V.erase i))) := by
    rw [insert_comm i p,insert_comm i q,insert_erase hi]
  rw [r] at u
  have v := upper_test h (fixed_cut p (fixed_cut q d)) u (side_inclusion a l)
  have e : p ∉ V.erase i := fun y => op (mem_of_mem_erase y)
  have g : q ∉ V.erase i := fun y => oq (mem_of_mem_erase y)
  rw [← show together p q D = fixedAt p (fixedAt q D) from rfl,
    together_cost e g pq d.fit,together_level e g pq d.fit] at v
  linarith only [v]

structure Dual (V : Finset α) (A : CubeFamily α) (f : α → ℝ) (m : ℝ) : Prop where
  fit : A ⊆ V.powerset
  mass : 0 < m
  nonneg : ∀ i ∈ V, 0 ≤ f i
  principal : ∀ {D}, A ⊆ D → Cut V D → m*(1-QuarterFC.level V D) ≤ cash V D f
  side : ∀ {i}, i ∈ V → ∀ {D}, face₁ i (V.erase i) A ⊆ D → Cut (V.erase i) D →
    f i*(4-QuarterFC.level (V.erase i) D) ≤
      QuarterFC.level (V.erase i) D*m + cash (V.erase i) D f

lemma third_bound (b : ∀ {i}, i ∈ V → ∀ {D}, face₁ i (V.erase i) A ⊆ D →
    Cut (V.erase i) D → f i*(4-QuarterFC.level (V.erase i) D) ≤
      QuarterFC.level (V.erase i) D*m+cash (V.erase i) D f) (hi : i ∈ V) :
    3*f i ≤ m := by
  have h := b hi (filter_subset ..) (cut_cube (V.erase i))
  rw [level_cube,cash_cube] at h
  linarith only [h]

lemma Dual.third (b : Dual V A f m) (hi : i ∈ V) : 3*f i ≤ m :=
  third_bound b.side hi

theorem dual_of_fc [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : A ⊆ V.powerset) (c : FC (insert p (insert q V)) (together p q A)) :
    ∃ f m, Dual V A f m := by
  have r := together_fit p q a
  obtain ⟨f,g,e⟩ := (iff_certificate r (insert_nonempty ..)).mp c
  have z := (extension_faces r (fun i _ => g.1.1 i)).mpr e
  have b := fun {i} (hi : i ∈ V) {D} (l : face₁ i (V.erase i) A ⊆ D)
    (d : Cut (V.erase i) D) => side_test op oq pq z a hi l d
  refine ⟨f,f p+f q,a,?_,fun i _ => g.1.1 i,?_,b⟩
  · by_contra! h
    have k : ∑ i ∈ insert p (insert q V), f i = 1 := g.2
    rw [sum_insert (by simp [op,pq]),sum_insert oq] at k
    have j : ∑ i ∈ V, f i ≤ 0 :=
      sum_nonpos fun i hi => by linarith only [third_bound b hi,h]
    linarith only [k,h,j]
  intro D l d
  exact principal_test op oq pq z l d

end Frankl.PairCore
