module

public import Frankl.BiasBudget

/-!
# Two families of increments and one uniform increment
-/

@[expose] public section
namespace Frankl.SignedFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces AtomFC Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {L : Finset α} {r b s c : ℕ} {u e : α → ℕ} {T D : α → CubeFamily α}

def both (V : Finset α) : Finset (Option (α × Bool)) :=
  insert none ((V ×ˢ univ).image some)

lemma both_size (V : Finset α) : #(both V) = 2*#V+1 := by
  rw [both,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _),
    card_product,card_univ,Fintype.card_bool,mul_comm]

def install {β : Type*} (a : β) (T D : α → β) (i : Option (α × Bool)) : β :=
  Option.elim i a (fun x => if x.2 then T x.1 else D x.1)

lemma install_bound {β : Type*} {a : β} {R F : α → β} {ok : β → Prop} (w : ok a)
    (p : ∀ i ∈ V, ok (R i)) (q : ∀ i ∈ V, ok (F i)) :
    ∀ j ∈ both V, ok (install a R F j) := by
  rintro j hj
  rcases mem_insert.mp hj with h|h
  · subst j
    exact w
  obtain ⟨⟨i,b⟩,t,rfl⟩ := mem_image.mp h
  have m := (mem_product.mp t).1
  cases b
  · exact q i m
  exact p i m

lemma install_sum (V : Finset α) (c : ℕ) (u e : α → ℕ) (B : CubeFamily α)
    (T D : α → CubeFamily α) (j : α) :
    (∑ i ∈ both V, (↑(install c u e i : ℕ):ℤ) * bias (install B T D i) j) =
      (c:ℤ) * bias B j + (∑ i ∈ V, (u i:ℤ)*bias (T i) j) + ∑ i ∈ V, (e i:ℤ)*bias (D i) j := by
  rw [both,sum_insert (by simp),sum_image (Set.injOn_of_injective (Option.some_injective _)),
    sum_product,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [install]

theorem encode_two (p : P ⊆ V.powerset) (k : Joined P)
    (w : B ⊆ V.powerset ∧ Stable P B)
    (t : ∀ i ∈ V, T i ⊆ V.powerset ∧ Stable P (T i))
    (d : ∀ i ∈ V, D i ⊆ V.powerset ∧ Stable P (D i))
    (v : V ⊆ L) (n : #V + (b+s) ≤ #L) (h : 0 < r) (l : 2*#V+1 ≤ s.choose r)
    (q : c ≤ 2^b) (a : ∀ i ∈ V, u i ≤ 2^b) (x : ∀ i ∈ V, e i ≤ 2^b) :
    ∃ F ⊆ L.powerset, Joined F ∧ F ∩ V.powerset = P ∧
      ∀ j ∈ V, bias F j = bias P j + ((c:ℤ) * bias B j +
        (∑ i ∈ V, (u i:ℤ)*bias (T i) j) + ∑ i ∈ V, (e i:ℤ)*bias (D i) j) := by
  obtain ⟨F,f,y,m,o⟩ := stable_layers p k
    (install_bound (ok:=fun A => A ⊆ V.powerset ∧ Stable P A) w t d) v n h
    (by rwa [both_size]) (install_bound (ok:=fun z => z ≤ 2^b) q a x)
  exact ⟨F,f,y,m,fun j hj => by rw [o j hj,install_sum]⟩


end Frankl.SignedFC
