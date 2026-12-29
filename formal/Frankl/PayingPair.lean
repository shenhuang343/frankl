module

public import Frankl.FiveRows

/-!
# Universal multiples in the direction of a paired column
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {x : ℕ} {q : ℤ}

theorem paying_twins (h : Eligible V P) (m : Mate P i j) (e : i ≠ j)
    (w : Product23 (pairCount V P-2) x) :
    ∃ A, Pays P (twinsOf V P) A i (2*(x:ℤ)) := by
  have d := h.criterion.1
  have a := pair_twins m e V
  have b := (twins_paired d V).remove (pair_paired d m)
  have t : pairCount V P = #(twinsOf V P \ {i,j})/2+1 := half_sub_pair a e
  rcases (twinsOf V P \ {i,j}).eq_empty_or_nonempty with z|z
  · rw [t,z,card_empty] at w
    obtain ⟨r,u,rfl⟩ := w
    have l : r = 0 := by omega
    have v := eq_of_subset_of_card_le a (card_le_card (sdiff_eq_empty_iff_subset.mp z))
    rw [← v,l]
    exact ⟨_,by simpa using mandatory_pair d m e⟩
  obtain ⟨k,l,n,f,u⟩ := pick_pair h b sdiff_subset z
  have s : Disjoint ({i,j} : Finset α) {k,l} := disjoint_sdiff.mono_right u
  obtain ⟨B,g,_⟩ := five_rows d m e n f s
  have v := union_subset a (u.trans sdiff_subset)
  have p := (twins_paired d V).remove g.paired
  rw [t,half_sub_pair u f,show ∀ a : ℕ, a+1+1-2 = a from fun a => by omega,
    sdiff_sdiff_left] at w
  obtain ⟨C,c,y⟩ := choose_shape h p sdiff_subset w
  have r := g.product c disjoint_sdiff
  rw [union_sdiff_of_subset v,y] at r
  exact ⟨_,r⟩

lemma paying_covered (h : Eligible V P) (a : Pays P (twinsOf V P) A i q) :
    Pays P (covered P) (box A (free V P).powerset) i (q*factor V P) := by
  have b := a.product (full_balanced (free_paired h.criterion.1 V)) (twins_disjoint V P)
  rw [twins_split,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at b
  exact b

lemma Pays.neutral_difference (h : Eligible V P) (a : Pays P (covered P) A i q) :
    Neutral P (fun l => q * unitAt i l - bias (padded (covered P) V A) l) := by
  intro l k m
  dsimp only
  rw [pad_inner h.core.1 a.fit m.first,pad_inner h.core.1 a.fit m.symm.first]
  have u := a.sum l m.first k m
  rw [mul_add] at u
  omega

lemma add_difference [Infinite α] (h : Eligible V P) {y z : α → ℤ}
    (b : Adds V P y) (v : Neutral P (fun l => z l - y l))
    (u : OnGrid V P z) (w : OnGrid V P y) : Adds V P z :=
  (b.add (grid_transfer h v (u.sub w)).1).congr (fun i _ => by ring)

lemma grid_even (V : Finset α) (P : CubeFamily α) {z : α → ℤ}
    (u : ∀ i ∈ rest V P, 2*factor V P ∣ z i) : OnGrid V P z := by
  refine ⟨0,fun i hi => ?_⟩
  obtain ⟨r,e⟩ := u i hi
  exact ⟨r,by rw [e];ring⟩

lemma grid_scaled (u : 2*factor V P ∣ q) (z : α → ℤ) : OnGrid V P (fun i => q*z i) :=
  grid_even V P (fun _ _ => dvd_mul_of_dvd_left u _)



theorem pair_ray [Infinite α] (h : Eligible V P) (m : Mate P i j) (e : i ≠ j)
    (w : Product23 (pairCount V P-2) x) :
    Adds V P (fun l => (2*factor V P*(x:ℤ))*unitAt i l) := by
  obtain ⟨A,a⟩ := paying_twins h m e w
  have b := (paying_covered h a).cast (show 2*(x:ℤ)*factor V P =
    2*factor V P*x by ring)
  have u := b.toBlockTest.inc h h.core
  have v := b.neutral_difference h
  apply add_difference h u v (grid_scaled (dvd_mul_right _ _) _)
  apply grid_required ((increments_iff h).mp u)
  intro l hl
  have t := v.vanish hl
  have n : l ≠ i := fun y => (mem_sdiff.mp (twins_mem m e V)).2 (y ▸ hl)
  simp [unitAt,n] at t
  exact t


end Frankl.UniversalFC
