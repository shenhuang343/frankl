module

public import Frankl.PureRays

/-!
# The complete list of universal bias multipliers
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n : ℕ}

def shift (V : Finset α) (P : CubeFamily α) :=
  if pairCount V P = 0 then #(free V P) + min #(rest V P) 2 - 1 else #(free V P) + 1

def level (V : Finset α) (P : CubeFamily α) := pairCount V P - 2

def least (V : Finset α) (P : CubeFamily α) := 2^(shift V P + level V P)

lemma necessary_tie (a : Universal V P n) : Eligible V P := by
  obtain ⟨F,c,e,b⟩ := a (fun _ => 0) (fun _ _ _ => by simp)
  have u : P ⊆ V.powerset := e ▸ inter_subset_right
  have g : Joined P := by
    intro X x Y y
    rw [← e] at x y ⊢
    obtain ⟨p,r⟩ := mem_inter.mp x
    obtain ⟨q,s⟩ := mem_inter.mp y
    exact mem_inter.mpr ⟨c _ p _ q,mem_powerset.mpr
      (union_subset (mem_powerset.mp r) (mem_powerset.mp s))⟩
  refine ⟨u,g,AtomFC.necessary c e (fun i hi => ?_)⟩
  have t : bias F i = (n:ℤ)*0 := b i hi
  unfold bias at t
  rw [mul_zero] at t
  omega

lemma level_zero (n k : ℕ) : Multiple k 0 n ↔ k ∣ n := by
  refine ⟨?_,?_⟩
  · rintro ⟨x,_,e⟩
    exact ⟨x,e⟩
  rintro ⟨x,e⟩
  exact ⟨x,Coins.base _,e⟩

/-- The criterion also detects families admitting no universal multiple. -/
theorem universal_iff [Infinite α] :
    Universal V P n ↔ Eligible V P ∧ Multiple (2^shift V P) (level V P) n := by
  by_cases u : Eligible V P
  · rw [and_iff_right u]
    by_cases p : pairCount V P = 0
    · rw [pure_iff u p,level,p,shift,ite_eq_left p,level_zero,pureScale]
    rw [pairs_iff u (Nat.pos_of_ne_zero p),shift,ite_eq_right p,pow_succ',level]
  exact iff_of_false (fun a => u (necessary_tie a)) (fun a => u a.1)

theorem least_works [Infinite α] (h : Eligible V P) : Universal V P (least V P) :=
  universal_iff.mpr ⟨h,_,.gen (first_product _),pow_add ..⟩

theorem least_bound (f : Universal V P n) (v : 0 < n) : least V P ≤ n := by
  have h := necessary_tie f
  by_cases p : pairCount V P = 0
  · rw [least,shift,ite_eq_left p,level,p,Nat.zero_sub,add_zero]
    exact Nat.le_of_dvd v (pure_needed f)
  obtain ⟨x,t,e⟩ := pair_needed h (Nat.pos_of_ne_zero p) f
  rcases t.minimal with y|y
  · simp [e,y] at v
  rw [least,shift,ite_eq_right p,level,pow_add,pow_succ',e]
  exact Nat.mul_le_mul_left _ y



lemma width_bound (V : Finset α) (P : CubeFamily α) (h : Eligible V P) :
    shift V P + level V P ≤ #V - 1 := by
  have s : #(rest V P) + #(free V P) = #V := card_sdiff_add_card_eq_card (filter_subset ..)
  have w : 2*pairCount V P ≤ #(rest V P) := by
    have t : twinsOf V P ⊆ rest V P := sdiff_subset_sdiff h.core.1 Subset.rfl
    rw [pairCount,twins_even h (twins_paired h.criterion.1 V) Subset.rfl]
    exact card_le_card t
  unfold shift level
  split_ifs <;> omega

theorem uniform_power [Infinite α] (h : Eligible V P) :
    Universal V P (2^(#V-1)) := by
  have t := width_bound V P h
  apply universal_iff.mpr
  let k := #V - 1 - (shift V P + level V P)
  refine ⟨h,_,(Coins.gen (first_product (level V P))).scale (2^k),?_⟩
  rw [← pow_add,← pow_add]
  congr 1
  unfold k
  omega

theorem cofinite_iff [Infinite α] (h : Eligible V P) :
    (∀ y ≥ n, Universal V P (2^shift V P*y)) ↔
      3^(level V P+1) < n + 4*2^level V P := by
  rw [← conductor]
  constructor
  · intro f y hy
    obtain ⟨_,x,t,e⟩ := universal_iff.mp (f y hy)
    have v : y = x := Nat.eq_of_mul_eq_mul_left (by positivity) e
    rwa [v]
  exact fun f y u => universal_iff.mpr ⟨h,y,f y u,rfl⟩


end Frankl.UniversalFC
