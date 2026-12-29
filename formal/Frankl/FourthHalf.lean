module

public import Frankl.FourthFrame

/-!
# Selecting exactly half a face of prescribed rows
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Dense (V : Finset α) (P : CubeFamily α) : Prop where
  fit : P ⊆ V.powerset
  size : 7 ≤ #V
  all : 2^#V ≤ 4*#P
  rest : ∀ W ⊆ V, 2 ≤ #W → #W < #V → 4*#(P ∩ W.powerset) ≤ 2^#W

noncomputable def price (V : Finset α) (P : CubeFamily α) (i : α) : ℝ :=
  min 1 (fraction V P i + upperPart V P i)

lemma halves (p : P ⊆ V.powerset) (hi : i ∈ V) :
    #P = #(face₀ (V.erase i) P) + #(face₁ i (V.erase i) P) :=
  UnionImage.faces (by rwa [insert_erase hi]) (notMem_erase _ _)

lemma face_zero (U : Finset α) (P : CubeFamily α) :
    face₀ U P = P ∩ U.powerset := by
  ext
  simp [and_comm]

lemma face_one (p : P ⊆ V.powerset) (hi : i ∈ V) :
    #(face₁ i (V.erase i) P) = #(col P i) := by
  have b := halves p hi
  rw [face_zero] at b
  have := col_size p i
  omega

lemma Dense.lower (p : Dense V P) (hi : i ∈ V) :
    2^#(V.erase i) ≤ 4*#(col P i) := by
  have t := p.size
  have := card_erase_add_one hi
  have w := p.rest _ (erase_subset i V) (by omega) (by omega)
  have a := p.all
  rw [← card_erase_add_one hi,pow_succ] at a
  have := col_size p.fit i
  omega

lemma Dense.price (p : Dense V P) (hi : i ∈ V) : 1/2 ≤ price V P i := by
  have u := p.lower hi
  have b : (2:ℝ)^#(V.erase i) ≤ 4*#(col P i) := by exact_mod_cast u
  have a : (#(col P i):ℝ) ≤ #(coverAt V P i) := by exact_mod_cast card_le_card (coverAt_sub p.fit i)
  rw [QuarterFC.price,fraction,upperPart,size_erase hi,← add_div]
  exact le_min (by norm_num) ((le_div_iff₀ (by positivity)).mpr (by linarith only [a,b]))

structure Half (V : Finset α) (P : CubeFamily α) (i : α) (A C : CubeFamily α) : Prop where
  low : A ⊆ face₀ (V.erase i) P
  up : C ⊆ face₁ i (V.erase i) P
  counted : (#A:ℝ) + #C = (2:ℝ)^#(V.erase i)/2
  quarter : (2:ℝ)^#(V.erase i)/4 ≤ #C
  either : #C = #(col P i) ∨ (#C:ℝ) = (2:ℝ)^#(V.erase i)/2

theorem Dense.choose (p : Dense V P) (hi : i ∈ V) : ∃ A C, Half V P i A C := by
  have a := p.all
  have b := p.lower hi
  have n := p.size
  have t := card_erase_add_one hi
  let M : ℕ := 2^(#(V.erase i)-1)
  have e : 2^#(V.erase i) = M*2 := by
    unfold M
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [← t,pow_succ,e] at a
  rw [e] at b
  have k := halves p.fit hi
  rw [face_one p.fit hi] at k
  obtain ⟨C,c,r⟩ := exists_subset_card_eq
    (s:=face₁ i (V.erase i) P) (n:=min M #(col P i))
    (by rw [face_one p.fit hi];exact min_le_right ..)
  obtain ⟨A,w,u⟩ := exists_subset_card_eq
    (s:=face₀ (V.erase i) P) (n:=M-#C) (by omega)
  have s : (#A:ℝ)+#C = M := by exact_mod_cast (show #A+#C=M by omega)
  have v : (2:ℝ)^#(V.erase i) = M*2 := by exact_mod_cast e
  refine ⟨A,C,w,c,by linarith only [s,v],?_,?_⟩
  · have z : (M:ℝ) ≤ 2*#C := by exact_mod_cast (show M ≤ 2*#C by omega)
    linarith only [z,v]
  rcases min_choice M #(col P i) with l|l
  · exact .inr (by rw [r,l];linarith only [v])
  exact .inl (r.trans l)


end Frankl.QuarterFC
