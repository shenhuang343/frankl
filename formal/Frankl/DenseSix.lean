module

public import Frankl.DenseRange

/-!
# Six points and the size-thirteen exception
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma many_inside (cl : Joined A) (r : Reduces A) (p : A ⊆ V.powerset)
    (f : #V=5) (m : 9 ≤ #A) : 5 ≤ #(FullRows.inside V A) := by
  obtain ⟨Z,z,u⟩ := CountAll.top_size cl r (by omega)
  have e := eq_of_subset_of_card_le (mem_powerset.mp (p z)) (by omega)
  have q : V ∈ A := e ▸ z
  have t : A ⊆ insert ∅ (triples A) ∪ FullRows.inside V A := by
    intro X x
    rcases eq_empty_or_nonempty X with b|b
    · exact mem_union_left _ (mem_insert.mpr (.inl b))
    have k := three r x b
    rcases k.eq_or_lt with d|d
    · exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨x,d.symm⟩))
    refine mem_union_right _ (mem_inside.mpr ⟨mem_powerset.mp (p x),?_⟩)
    intro Y y v
    rcases eq_or_ne X Y with h|h
    · exact h ▸ x
    have g := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨v,h⟩)
    have o := eq_of_subset_of_card_le y (by omega)
    exact o.symm ▸ q
  have a := (card_le_card t).trans (card_union_le ..)
  have b := card_insert_le (∅ : Finset α) (triples A)
  have c := sparse_triples r p (by omega)
  omega

lemma six_numerator {a b u v : ℕ} {h y x z : ℝ}
    (d : Discrete 5 a u) (p : Pair (2^5) h y x z) (g : Score (2^5) h y b (2*v-5*b))
    (f : 9 ≤ a → 5 ≤ x) : 9*(a+b) ≤ 2*(u+v+b)+22 := by
  have c : 8*a ≤ 2*u+12 := d.three
  have m : 9*a ≤ 2*u+21 := d.four
  by_cases e : 9 ≤ a
  · have t := g.a20 (p.one (d:=12/100) (by linarith only [f e]))
    have j : 100*(7*b) ≤ 200*v+192 := by exact_mod_cast
      (show (100:ℝ)*(7*b) ≤ 200*v+192 by linarith only [t])
    omega
  have j : 125*(7*b) ≤ 250*v+301 := by exact_mod_cast
    (show (125:ℝ)*(7*b) ≤ 250*v+301 by linarith only [g.a18,g.low])
  omega

theorem numerator (s : Inputs α) (cl : Joined P) (r : Reduces P) (p : P ⊆ V.powerset)
    (f : #V=6) : 9*#P ≤ 2*(∑ X ∈ P, #X)+22 := by
  obtain ⟨i,u,b,t⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u,inter_eq_left.mpr p] at eq
  let A := P ∩ (V.erase i).powerset
  let B := face₁ i (V.erase i) P
  have a : A ⊆ (V.erase i).powerset := inter_subset_right
  have g : B ⊆ (V.erase i).powerset := filter_subset ..
  have j := stable_face cl i (V.erase i)
  have l := discrete cl r (V.erase i)
  have d := across_pair (notMem_erase i V) a g j
  have q := scores s a g j b.le t
  have v : #(V.erase i)=5 := by have := card_erase_add_one u;omega
  unfold MinimumShadow.surplus at q
  rw [← CountAll.whole_weight] at q
  rw [v] at l d q
  rw [Nat.cast_ofNat] at q
  rw [eq,stack_size (notMem_erase i V) a g]
  have w := mass_stack (notMem_erase i V) a g
  rw [← CountAll.whole_weight,← CountAll.whole_weight,← CountAll.whole_weight] at w
  have z : (∑ X ∈ stack i A B, #X) = (∑ X ∈ A, #X)+(∑ X ∈ B, #X)+#B := by
    exact_mod_cast w
  rw [z]
  exact six_numerator l d q fun m =>
    by exact_mod_cast many_inside (closed_part cl _) (downward r inter_subset_left) a v m

end Frankl.DenseLimit
