module

public import Frankl.PentagonCut

/-!
# Deleting a common direction and reflecting the remaining cube
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α}

lemma CutFive.suppress (v : CutFive V D) (hi : i ∈ V) (u : mark i D = #D) :
    ∃ E : CubeFamily α, Four (V.erase i) E ∧ #E = #D ∧
      (∀ j ∈ V.erase i, mark j D = mark j E) ∧ total V D = (#D:ℝ)+total (V.erase i) E := by
  have k := v.fit
  have r := v.up
  have o := notMem_erase i V
  rw [← insert_erase hi] at k r
  have a : face₀ (V.erase i) D = ∅ := by
    rw [face_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro X x
    obtain ⟨e,t⟩ := mem_inter.mp x
    exact o (mem_powerset.mp t ((common_iff ..).mp u _ e))
  have n := halves v.fit hi
  rw [a,card_empty,zero_add] at n
  have e (j) (hj : j ∈ V.erase i) : mark j D = mark j (face₁ i (V.erase i) D) := by
    have z := other_mark (A:=face₀ (V.erase i) D) (B:=face₁ i (V.erase i) D)
      o (filter_subset ..) (filter_subset ..) j hj
    rw [← EdgeStability.split o k,a,show mark j (∅ : CubeFamily α)=0 by simp [mark],zero_add] at z
    exact z
  refine ⟨face₁ i (V.erase i) D,⟨by rw [card_erase_of_mem hi,v.size],
    filter_subset ..,high_rises r,by have := v.low;omega⟩,n.symm,e,?_⟩
  rw [FinerFC.total,← add_sum_erase _ _ hi,u,sum_congr rfl e,FinerFC.total]

lemma CutFive.buddy (v : CutFive V D) (hi : i ∈ V) (u : mark i D = #D)
    (h : #D ≤ 10) (s : total V D < (#D:ℝ)+12) :
    ∃ j ∈ V, i ≠ j ∧ mark j D = 16-(#D:ℝ) := by
  obtain ⟨E,f,n,b,t⟩ := v.suppress hi u
  have z := complement_size f.fit
  rw [f.size,n] at z
  have l := v.low
  have m : Four (V.erase i) (model (V.erase i) E) :=
    ⟨f.size,SingleFace.fit,rising_model f.fit f.up,by omega⟩
  have x : total (V.erase i) (model (V.erase i) E) = total (V.erase i) E :=
    sum_congr rfl fun _ w => model_mark f.fit w
  obtain ⟨j,hj,a⟩ := m.peak (by omega) (by linarith only [t,x,s])
  have y : (#(model (V.erase i) E):ℝ) + #D = 16 := by
    exact_mod_cast (show #(model (V.erase i) E) + #D = 16 from z)
  rw [model_mark f.fit hj] at a
  exact ⟨j,mem_of_mem_erase hj,(mem_erase.mp hj).1.symm,
    by rw [b _ hj,a];linarith only [y]⟩

end Frankl.EndpointFC
