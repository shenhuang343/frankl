module

public import Frankl.TwoLists

/-!
# Realizing the desired differences on a fixed ambient set
-/

@[expose] public section
namespace Frankl.SignedFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces AtomFC Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {L : Finset α} {v b s m a : ℕ} {z : α → ℤ}

def puncture (V : Finset α) (i : α) : CubeFamily α := V.powerset.erase {i}

lemma puncture_stable (p : P ⊆ V.powerset) (d : ¬ FC V P) (hi : i ∈ V) :
    puncture V i ⊆ V.powerset ∧ Stable P (puncture V i) := by
  refine ⟨erase_subset ..,omit_row p (by simp) (fun Y y s => ?_)⟩
  by_contra n
  have t := card_pos.mpr (ne_empty_iff_nonempty.mp n)
  have e := eq_of_subset_of_card_le s (by rw [card_singleton];omega)
  exact no_one d hi (e ▸ y)

lemma puncture_sum (r : α → ℕ) (hj : j ∈ V) :
    ∑ i ∈ V, (r i:ℤ)*bias (puncture V i) j = (∑ i ∈ V, (r i:ℤ)) - 2*(r j:ℤ) := by
  have f (i) (hi : i ∈ V) : (r i:ℤ)*bias (puncture V i) j =
      (r i:ℤ) - (if i = j then 2*(r i:ℤ) else 0) := by
    rw [puncture,erase_bias (singleton_subset_iff.mpr hi) hj]
    by_cases e : i = j
    · subst i
      simp
      ring
    simp [e,Ne.symm e]
  rw [sum_congr rfl f,sum_sub_distrib,sum_ite_eq',ite_eq_left hj]

omit [DecidableEq α] in
lemma product_amount {r c : ℕ} (u : c ≤ totalCost V a)
    (l : width V * r ≤ m * bound V) : c*r ≤ budget V m a := by
  refine (Nat.mul_le_mul_right r u).trans ?_
  rw [totalCost,budget,mul_assoc,mul_assoc (#V * (a+1)) m]
  exact Nat.mul_le_mul_left _ l

theorem fixed_counts (p : P ⊆ V.powerset) (f : Joined P) (d : ¬ FC V P)
    (n : V.Nonempty) (g : #V ≤ m^2) (t : Form V a z)
    (u : V ⊆ L) (l : #V + (b+s) ≤ #L) (y : budget V m a ≤ 2^b)
    (q : 0 < v) (e : 2*#V+1 ≤ s.choose v) :
    ∃ F ⊆ L.powerset, Joined F ∧ F ∩ V.powerset = P ∧ ∀ j ∈ V, bias F j = z j := by
  obtain ⟨T,w,D,k,r,h,o,x⟩ := drop_tests p n (fun j => d (certificate_suffices p j)) g
  obtain ⟨c,B,t',i,j,m',a'⟩ := form_pay p d n t g r h
  have z₀ : V.powerset.erase ∅ ⊆ V.powerset ∧ Stable P (V.powerset.erase ∅) :=
    ⟨erase_subset ..,omit_row p (by simp) (fun _ _ s => subset_empty.mp s)⟩
  have fit (i) (hi : i ∈ V) : T i ⊆ V.powerset ∧ Stable P (T i) :=
    ⟨(k _ hi).fit,(k _ hi).closed,fun _ a _ b => (k _ hi).closed _ a _ ((k _ hi).includes b)⟩
  obtain ⟨F,hF,C,G,R⟩ := encode_two (u:=fun j => c*w j)
    p f z₀ fit (fun _ h' => puncture_stable p d h') u l q e (j.trans y)
      (fun _ h' => (product_amount i (o _ h')).trans y) (fun _ h' => (m' _ h').trans y)
  refine ⟨F,hF,C,G,fun j hj => ?_⟩
  rw [R _ hj,a' _ hj,erase_bias (empty_subset _) hj,ite_eq_right (notMem_empty _),
    puncture_sum _ hj]
  have w' : (∑ i ∈ V, ((c*w i:ℕ):ℤ) * bias (T i) j) = -(c:ℤ)*D := by
    simp only [Nat.cast_mul,mul_assoc,← mul_sum,x j hj]
    ring
  rw [w']
  ring



theorem bounded_exact (p : P ⊆ V.powerset) (f : Joined P) (d : ¬ FC V P)
    (n : V.Nonempty) (g : #V ≤ m^2) (t : SameParity V z) (h : ∀ i ∈ V, |z i| ≤ ↑(a*width V))
    (u : V ⊆ L) (l : #V + (((#V-1)^2+b)+s) ≤ #L) (y : #V*(a+1)*m ≤ 2^b)
    (q : 0 < v) (e : 2*#V+1 ≤ s.choose v) :
    ∃ F ⊆ L.powerset, Joined F ∧ F ∩ V.powerset = P ∧ ∀ j ∈ V, bias F j = z j := by
  refine fixed_counts p f d n g (bounded_form t h) u l ?_ q e
  rw [pow_add,mul_comm (2^((#V-1)^2))]
  exact Nat.mul_le_mul_right _ y

theorem bounded_near (p : P ⊆ V.powerset) (f : Joined P) (d : ¬ FC V P)
    (n : V.Nonempty) (g : #V ≤ m^2) (u : V ⊆ L) (l : #V + (((#V-1)^2+b)+s) ≤ #L)
    (y : #V*m ≤ 2^b) (q : 0 < v) (e : 2*#V+1 ≤ s.choose v) :
    ∃ F ⊆ L.powerset, Joined F ∧ F ∩ V.powerset = P ∧
      ∀ j ∈ V, 2*#(F.filter (j ∈ ·)) + 1 = #F := by
  have z : Form V 0 (fun _ => -1) := ⟨-1,le_rfl,by simp,fun _ => 0,by simp⟩
  have r : budget V m 0 ≤ 2^((#V-1)^2+b) := by
    rw [pow_add,mul_comm (2^((#V-1)^2)),budget,zero_add,mul_one]
    exact Nat.mul_le_mul_right _ y
  obtain ⟨F,a,k,w,x⟩ := fixed_counts p f d n g z u l r q e
  refine ⟨F,a,k,w,fun j hj => ?_⟩
  have t : bias F j = -1 := x j hj
  unfold bias at t
  omega


end Frankl.SignedFC
