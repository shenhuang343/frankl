module

public import Frankl.FourthBounds

/-!
# Normalizing all cut estimates on the same cube
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {g q f u L B μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

lemma flip (x : Admissible (1-h) s)
    (y : ∃ a b, Admissible (1-h-d) a ∧ Admissible (1-h+d) b ∧ s = d+(a+b)/2)
    (z : Bonus (1-h) s T d) :
    Admissible h s ∧ (∃ a b, Admissible (h-d) a ∧ Admissible (h+d) b ∧ s = d+(a+b)/2) ∧
    Bonus h s T d := by
  obtain ⟨a,b,m,n,u⟩ := y
  obtain ⟨c,v,w⟩ := z
  refine ⟨?_,⟨b,a,?_,?_,by linarith only [u]⟩,⟨c,v,by linarith only [w]⟩⟩
  · simpa using x.reflect
  · rw [show h-d=1-(1-h+d) by ring]
    exact n.reflect
  · rw [show h+d=1-(1-h-d) by ring]
    exact m.reflect

noncomputable def level (V : Finset α) (A : CubeFamily α) := (#A:ℝ)/2^#V
noncomputable def direction (V : Finset α) (D : CubeFamily α) (i : α) :=
  mark i D/(2:ℝ)^#V

theorem find_geometry (p : P ⊆ V.powerset) (r : Rising V P) (n : 6 ≤ #V) :
    ∃ j d e s T, Geometry V j (direction V P) (level V P) d e s T := by
  obtain ⟨j,hj,b⟩ := exists_max_image V (direction V P) (card_pos.mp (by omega))
  let d := direction V P j
  have m : (0:ℝ) < 2^#V := by positivity
  have a := from_mark p r (h:=((2:ℝ)^#V-#P)/2^#V) (s:=total V P/2^#V)
    (div_mul_cancel₀ _ m.ne') (div_mul_cancel₀ _ m.ne')
  have v := (sections p r hj).sides
  have u := bonus p r hj
  have q : ((2:ℝ)^#V-#P)/2^#V = 1-level V P := by
    rw [sub_div,div_self m.ne',level]
  rw [q] at a v u
  obtain ⟨y,k,l⟩ := flip a v u
  have g : level V P + d ≤ 1 := by
    obtain ⟨_,_,_,t,_⟩ := k
    exact (between t).2
  have z : d ≤ 1/2 := by
    obtain ⟨_,_,t,_,_⟩ := k
    have z : 0 ≤ level V P-d := (between t).1
    linarith only [z,g]
  have g₀ (i) (x : i ∈ V) : 0 ≤ direction V P i := div_nonneg (mark_nonneg p r x) m.le
  have t (i) (x : i ∈ V.erase j) : d+direction V P i ≤ 1/2 := by
    have w := two_marks p hj (mem_of_mem_erase x) (mem_erase.mp x).1.symm
    unfold d direction
    rw [← add_div,div_le_iff₀ m]
    linarith only [w,Nat.cast_nonneg (α:=ℝ) #(withoutCol (withoutCol P j) i)]
  refine ⟨j,d,min d (1/2-d),total V P/2^#V,second V P/((2:ℝ)^#V)^2,
    ⟨n,hj,rfl,le_min (g₀ j hj) (sub_nonneg.mpr z),g₀,?_,?_⟩,b,t,rfl,?_,y,k,?_,l⟩
  · exact fun i x => le_min (b i (mem_of_mem_erase x)) (by linarith only [t i x])
  · simp only [direction,← sum_div,FinerFC.total]
  · simp only [direction,div_pow,← sum_div,second]
  unfold d direction level
  field_simp
  linarith only [reflected_bound p r hj]


end Frankl.QuarterFC
