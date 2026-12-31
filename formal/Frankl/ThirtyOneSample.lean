module

public import Frankl.ThirtyOneAverage
public import Frankl.SharpQuarter

/-!
# Selecting a subfamily of the exact required size
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

structure Sample (V : Finset α) (P : CubeFamily α) : Prop where
  fit : P ⊆ V.powerset
  size : 7 ≤ #V
  exactSize : 128*#P = 31*2^#V
  sparse : ∀ W ⊆ V, 2 ≤ #W → #W < #V → 4*#(P ∩ W.powerset) ≤ 2^#W
  deletion : ∀ i ∈ V, 128*#(P ∩ (V.erase i).powerset) ≤ 31*2^#(V.erase i)

abbrev Threshold (V : Finset α) (P : CubeFamily α) :=
  31*2^#V ≤ 128*#(P ∩ V.powerset)

lemma select_sample (n : 7 ≤ #V) (d : Threshold V P) :
    ∃ A ⊆ P ∩ V.powerset, 128*#A = 31*2^#V := by
  let k := #V-7
  have r : #V=k+7 := by unfold k; omega
  have b : 31*2^#V = 128*(31*2^k) := by rw [r,pow_add]; ring
  unfold Threshold at d
  obtain ⟨A,w,v⟩ := exists_subset_card_eq (s:=P ∩ V.powerset) (n:=31*2^k) (by omega)
  exact ⟨A,w,by rw [b,v]⟩

lemma small_rounding (n : #V ≤ 6) (d : Threshold V P) :
    2^#V ≤ 4*#(P ∩ V.powerset) := by
  unfold Threshold at d
  rcases (show #V = 0 ∨ #V = 1 ∨ #V = 2 ∨ #V = 3 ∨ #V = 4 ∨ #V = 5 ∨ #V = 6 by omega)
    with e|e|e|e|e|e|e <;> rw [e] at d ⊢ <;> omega

lemma least_ground (n : 5 ≤ #V) (d : Threshold V P) :
    ∃ W ⊆ V, 5 ≤ #W ∧ Threshold W P ∧
      ∀ U ⊆ W, 5 ≤ #U → Threshold U P → #W ≤ #U := by
  let B := V.powerset.filter fun U => 5 ≤ #U ∧ Threshold U P
  have a : V ∈ B := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n,d⟩
  obtain ⟨W,w,o⟩ := exists_min_image B card ⟨V,a⟩
  obtain ⟨u,r,g⟩ := mem_filter.mp w
  have b := mem_powerset.mp u
  exact ⟨W,b,r,g,fun U l h y => o U (mem_filter.mpr ⟨mem_powerset.mpr (l.trans b),h,y⟩)⟩

lemma sample_on (m : 7 ≤ #W) (g : Threshold W P)
    (o : ∀ U ⊆ W, 5 ≤ #U → Threshold U P → #W ≤ #U)
    (r : ∀ U ⊆ W, 2 ≤ #U → 4*#(P ∩ U.powerset) ≤ 2^#U) :
    ∃ A ⊆ P, Sample W A := by
  obtain ⟨A,y,t⟩ := select_sample m g
  have z := y.trans inter_subset_left
  refine ⟨A,z,y.trans inter_subset_right,m,t,?_,?_⟩
  · intro U l h _
    have e := card_le_card (inter_subset_inter z (Subset.refl U.powerset))
    have := r U l h
    omega
  intro i hi
  have v := card_erase_add_one hi
  have c := card_le_card (inter_subset_inter z (Subset.refl (W.erase i).powerset))
  by_contra! e
  have l : Threshold (W.erase i) P := by unfold Threshold; omega
  have h := o (W.erase i) (erase_subset ..) (by omega) l
  omega

lemma minimal_sample (n : 5 ≤ #V) (d : Threshold V P) (f : ¬ FC V P) :
    ∃ W ⊆ V, ∃ A ⊆ P, Sample W A := by
  obtain ⟨W,b,r,g,o⟩ := least_ground n d
  have m : 7 ≤ #W := by
    by_contra! k
    exact f (subfamily (EndpointFC.inclusive r (small_rounding (by omega) g)) b Subset.rfl)
  exact ⟨W,b,sample_on m g o (fun _ l h => QuarterFC.every_ground f (l.trans b) h)⟩

lemma Sample.column (p : Sample V P) (hi : i ∈ V) :
    31*2^#(V.erase i) ≤ 128*#(col P i) := by
  have a := p.exactSize
  rw [← card_erase_add_one hi,pow_succ] at a
  have := p.deletion i hi
  have := col_size p.fit i
  omega



noncomputable def fee (V : Finset α) (P : CubeFamily α) (i : α) :=
  min (23/24) ((7*fraction V P i+17*upperPart V P i)/12+1/48)

lemma Sample.floor (p : Sample V P) (hi : i ∈ V) : 1/2 ≤ fee V P i := by
  have b : (31:ℝ)*2^#(V.erase i) ≤ 128*#(col P i) := by exact_mod_cast p.column hi
  have a : (#(col P i):ℝ) ≤ #(coverAt V P i) := by
    exact_mod_cast card_le_card (coverAt_sub p.fit i)
  rw [fee,fraction,upperPart,size_erase hi]
  apply le_min (by norm_num)
  field_simp
  linarith only [a,b,Nat.cast_nonneg (α:=ℝ) #(col P i)]

lemma Sample.count (p : Sample V P) (hi : i ∈ V) :
    (#(face₀ (V.erase i) P):ℝ) + #(face₁ i (V.erase i) P) = 31*(2:ℝ)^#(V.erase i)/64 := by
  have v := p.exactSize
  rw [halves p.fit hi,← card_erase_add_one hi,pow_succ] at v
  have a := congrArg (Nat.cast (R:=ℝ)) v
  push_cast at a
  linarith only [a]

lemma Sample.own (p : Sample V P) (hi : i ∈ V) :
    fee V P i ≤ (7*QuarterFC.level (V.erase i) (face₁ i (V.erase i) P)
      +17*QuarterFC.level (V.erase i) (lifted V P i))/12 + 1/48 := by
  rw [fee,fraction,upperPart,size_erase hi,QuarterFC.level,QuarterFC.level,
    face_one p.fit hi,lifted_count hi]
  exact min_le_right ..


end Frankl.NearQuarter
