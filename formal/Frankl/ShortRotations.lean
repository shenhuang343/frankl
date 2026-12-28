module

public import Frankl.RotationPadding

/-!
# Extending and applying two short rotations
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι : Type*} {I : Finset ι} {v : ι → Finset α} {b : ι → CubeFamily α}
  {n m k : ℕ}

def Pair (I : Finset ι) (v : ι → Finset α) (b : ι → CubeFamily α) (m : ℕ) :=
  ∃ (t u : ι → Fin m → CubeFamily α) (s r : Fin m → ℕ) (a : ℕ),
    (∀ i ∈ I, ListOn (v i) (b i) (t i)) ∧
    (∀ i ∈ I, ListOn (v i) (b i) (u i)) ∧
    (∀ i ∈ I, #(b i) = a) ∧ (∀ i ∈ I, ∀ w, #(t i w) = s w) ∧
    (∀ i ∈ I, ∀ w, #(u i w) = r w) ∧
    ∀ i ∈ I, ∀ j ∈ v i, ((∏ w, s w):ℕ)*(∑ w, relative j (t i w)) +
      ((∏ w, r w):ℕ)*(∑ w, relative j (u i w)) ≤ -(a:ℝ)^m

def padSizes (n k : ℕ) (s : Fin m → ℕ) : Fin (m+k) → ℕ :=
  Fin.addCases (motive:=fun _ => ℕ) s (fun _ => 2^n)

omit [DecidableEq α] in
lemma append_sizes {s : Fin m → ℕ} {t : Fin m → CubeFamily α} (k : ℕ)
    (p : #V = n) (z : ∀ u, #(t u) = s u) (u : Fin (m+k)) :
    #(appendCube k V t u) = padSizes n k s u := by
  cases u using Fin.addCases <;>
    simp only [appendCube,padSizes,Fin.addCases_left,Fin.addCases_right,z,card_powerset,p]

lemma pad_mul (n k : ℕ) (s : Fin m → ℕ) :
    ∏ u, padSizes n k s u = (∏ u, s u)*(2^n)^k := by
  rw [Fin.prod_univ_add]
  simp only [padSizes,Fin.addCases_left,Fin.addCases_right,prod_const,card_univ,Fintype.card_fin]

lemma Pair.padded (z : Pair I v b m) (f : ∀ i ∈ I, #(v i) = n) (k : ℕ) :
    Pair I v b (m+k) := by
  obtain ⟨t,u,s,r,a,p,q,g,h,y,l⟩ := z
  refine ⟨fun i => appendCube k (v i) (t i),fun i => appendCube k (v i) (u i),
    padSizes n k s,padSizes n k r,a,fun i hi => append_list (p i hi) k,
    fun i hi => append_list (q i hi) k,g,fun i hi => append_sizes k (f _ hi) (h _ hi),
    fun i hi => append_sizes k (f _ hi) (y _ hi),fun i hi j hj => ?_⟩
  have e : (a:ℝ) ≤ 2^n := by
    have e' := card_le_card (p i hi).fit
    rw [g _ hi,card_powerset,f _ hi] at e'
    exact_mod_cast e'
  rw [append_total k hj,append_total k hj,pad_mul,pad_mul,pow_add]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have w := mul_le_mul_of_nonneg_right (l i hi j hj) (show 0 ≤ ((2:ℝ)^n)^k by positivity)
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) e k)
    (show 0 ≤ (a:ℝ)^m by positivity)
  linarith only [w,d]


theorem Pair.apply (z : Pair I v b m) (d : (I : Set ι).PairwiseDisjoint v)
    (h : 0 < m) : Cover I v b m (2*m) := by
  classical
  let _ : NeZero m := ⟨h.ne'⟩
  intro S o e
  let f := Fintype.equivOfCardEq (show Fintype.card (Fin m) = Fintype.card ↥S by
    rw [Fintype.card_fin,Fintype.card_coe,e])
  let g := fun i => (f i).val
  have g0 (i : Fin m) : g i ∈ I := o (f i).property
  have b0 : (Set.univ : Set (Fin m)).PairwiseDisjoint (fun i => v (g i)) := by
    intro i _ j _ ne
    exact d (g0 i) (g0 j) (fun a => ne (f.injective (Subtype.ext a)))
  have p0 : univ.biUnion (fun i => v (g i)) = S.biUnion v := by
    ext x
    rw [mem_biUnion,mem_biUnion]
    refine ⟨fun ⟨i,_,r⟩ => ⟨g i,(f i).property,r⟩,?_⟩
    rintro ⟨i,w,y⟩
    obtain ⟨j,l⟩ := f.surjective ⟨i,w⟩
    exact ⟨j,mem_univ _,by simpa [g,l] using y⟩
  obtain ⟨t,u,s,r,a,p,q,w,y,k,l⟩ := z
  have size : (∏ i, #(b (g i))) = a^m := by
    simp only [fun i => w _ (g0 i),prod_const,card_univ,Fintype.card_fin]
  obtain ⟨B,R,a0,i0,c0⟩ := two_rotations (E:=fun i => b (g i)) (T:=fun i => t (g i))
    (D:=fun i => u (g i)) (s:=s) (t:=r) b0
    (fun i => p _ (g0 i)) (fun i => q _ (g0 i))
    (fun i => y _ (g0 i)) (fun i => k _ (g0 i))
    (fun i j hj => by rw [size,Nat.cast_pow];exact l _ (g0 i) j hj)
  rw [p0] at a0 c0
  refine ⟨_,_,B,R,by simp [two_mul],?_,a0,c0⟩
  intro X x
  obtain ⟨i,w0,s0⟩ := mem_biUnion.mp x
  obtain ⟨j,j0⟩ := f.surjective ⟨i,w0⟩
  apply i0 j
  simpa [g,j0] using s0

theorem Pair.extend (z : Pair I v b m) (d : (I : Set ι).PairwiseDisjoint v)
    (f : ∀ i ∈ I, #(v i) = n) (h : 0 < m) (u : m ≤ k) : Cover I v b k (2*k) := by
  have p := z.padded f (k-m)
  rw [Nat.add_sub_of_le u] at p
  exact p.apply d (h.trans_le u)

end Frankl.RepeatedBlocks
