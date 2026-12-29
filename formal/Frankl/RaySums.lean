module

public import Frankl.PayingSingleton

/-!
# Reduction from arbitrary admissible biases to single columns
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {z : α → ℤ} {n x y : ℕ}

lemma coefficients (d : Deletable P) (a : Admissible P z) :
    ∃ w : α → ℕ, Neutral P (fun i => z i - (w i:ℤ)) := by
  obtain ⟨g,b⟩ := d.matching
  refine ⟨fun i => (z i).toNat - (-z (g i)).toNat,?_⟩
  intro i j m
  dsimp only
  rw [(b i m.first).unique d m,(b j m.symm.first).unique d m.symm]
  have := a i j m
  omega

lemma combination (r : ∀ i ∈ covered P, Adds V P (fun l => (n:ℤ)*unitAt i l))
    (w : α → ℕ) : Adds V P (fun l => (n:ℤ)*if l ∈ covered P then (w l:ℤ) else 0) := by
  let f := fun i l => (w i:ℤ)*((n:ℤ)*unitAt i l)
  refine (Adds.sum (w:=f) (covered P) fun i u => (r i u).mul (w i)).congr fun l _ => ?_
  simp only [f,unitAt,mul_ite,mul_one,mul_zero,sum_ite_eq,mul_comm]

theorem of_rays [Infinite α] (h : Eligible V P)
    (g : ∀ u : α → ℤ, OnGrid V P (fun l => (n:ℤ)*u l))
    (r : ∀ i ∈ covered P, Adds V P (fun l => (n:ℤ)*unitAt i l)) :
    Universal V P n := by
  intro z a
  obtain ⟨w,t⟩ := coefficients h.criterion.1 a
  let y := fun i => if i ∈ covered P then (w i:ℤ) else 0
  have b : Neutral P (fun i => z i - y i) := t.transfer fun i u => by simp [y,u]
  have u := (grid_transfer h (b.mul (n:ℤ)) (g _)).1
  apply (increments_iff h).mp
  exact ((combination r w).add u).congr fun i _ => by unfold y;ring

theorem generator_works [Infinite α] (h : Eligible V P) (p : 0 < pairCount V P)
    (w : Product23 (pairCount V P-2) x) :
    Universal V P (2*2^#(free V P)*x) := by
  have e : ((2*2^#(free V P)*x:ℕ):ℤ) = 2*factor V P*(x:ℤ) := by
    unfold factor
    push_cast
    rfl
  apply of_rays h
  · rw [e]
    exact grid_scaled (dvd_mul_right ..)
  intro i u
  rw [e]
  obtain ⟨j,_,m⟩ := h.criterion.1.choose_mate u
  by_cases b : i = j
  · subst j
    exact singleton_ray h (mem_filter.mpr ⟨h.core.1 u,self_iff.mp m⟩) p w
  exact pair_ray h m b w



lemma Universal.zero [Infinite α] (h : Eligible V P) : Universal V P 0 :=
  fun _ _ => by simpa using h.tie

lemma Universal.add [Infinite α] (h : Eligible V P) (a : Universal V P x)
    (b : Universal V P y) : Universal V P (x+y) := by
  intro z t
  have u := (increments_iff h).mpr (a _ t)
  have v := (increments_iff h).mpr (b _ t)
  exact (increments_iff h).mp ((u.add v).congr fun _ _ => by rw [Nat.cast_add,add_mul])

theorem pairs_iff [Infinite α] (h : Eligible V P) (p : 0 < pairCount V P) :
    Universal V P n ↔ Multiple (2*2^#(free V P)) (pairCount V P-2) n := by
  refine ⟨pair_needed h p,?_⟩
  rintro ⟨x,w,rfl⟩
  induction w with
  | zero => rw [mul_zero];exact Universal.zero h
  | add _ _ ha hb => rw [mul_add];exact Universal.add h ha hb
  | gen t => exact generator_works h p t


end Frankl.UniversalFC
