module

public import Frankl.NearColumns

/-!
# Inverting increments that preserve all short-row equalities
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Eligible (V : Finset α) (P : CubeFamily α) : Prop where
  fit : P ⊆ V.powerset
  closed : Joined P
  criterion : Criterion V P

def Neutral (P : CubeFamily α) (z : α → ℤ) :=
  ∀ i j, Mate P i j → z i + z j = 0

variable {l : α} {z y : α → ℤ} {g : α → α}

lemma Neutral.minus (a : Neutral P z) (b : Neutral P y) :
    Neutral P (fun i => z i - y i) := by
  intro i j t
  dsimp only
  have u := a i j t
  have := b i j t
  omega

lemma Neutral.mul (a : Neutral P z) (u : ℤ) : Neutral P (fun i => u * z i) := by
  intro i j h
  rw [← mul_add,a i j h,mul_zero]

lemma Neutral.transfer (a : Neutral P z) (b : ∀ i ∈ covered P, z i = y i) :
    Neutral P y := by
  intro i j t
  rw [← b i t.first,← b j t.symm.first,a i j t]

lemma neutral_base (h : Eligible V P) : Neutral P (bias P) := by
  intro i j q
  have u := pair_total h.closed h.criterion.1 q.1
  unfold occurs at u
  unfold bias
  omega

lemma Eligible.has_negative [Infinite α] (h : Eligible V P) :
    ∃ z : α → ℤ, Adds V P z ∧ (∀ i ∈ covered P, z i = 0) ∧
      ∀ i ∈ leftOver V P, z i < 0 := by
  obtain ⟨L,v,u⟩ := Infinite.exists_superset_card_eq V (#V + ((#V)^2+3)) (by omega)
  obtain ⟨F,_,c,m,r,t⟩ := bounded_pattern h.fit h.closed h.criterion v u.ge
  refine ⟨bias F,from_extension h.fit (m ▸ inter_subset_left) c,fun i hi => ?_,fun i hi => ?_⟩
  · have b := r i hi
    unfold bias
    omega
  have b := t i hi
  unfold bias
  omega

lemma Eligible.fill [Infinite α] (h : Eligible V P) (x : Adds V P y)
    (e : ∀ i ∈ covered P, y i = z i) : Adds V P (fun i => 2^#V * z i) := by
  obtain ⟨w,a,b,t⟩ := h.has_negative
  obtain ⟨m,g⟩ := dominate t (fun i => z i - y i)
  have u (i) (hi : i ∈ V) : 0 ≤ z i - (y i + (m:ℤ)*w i) := by
    by_cases f : i ∈ covered P
    · rw [e i f,b i f]
      omega
    have := g i (mem_sdiff.mpr ⟨hi,f⟩)
    omega
  refine (((x.add (a.mul m)).mul (2^#V)).add (SignedFC.positive_steps h.fit u)).congr fun _ _ => ?_
  push_cast
  ring

def switch (i j l : α) : ℤ :=
  (if l = j then 1 else 0) - (if l = i then 1 else 0)

lemma switch_sum (d : Deletable P) (m : Matching P g)
    (a : ∀ i ∈ covered P, z i + z (g i) = 0) (u : j ∈ covered P) :
    ∑ i ∈ covered P, ((-z i).toNat:ℤ)*switch i (g i) j = z j := by
  have b (i) (hi : i ∈ covered P) : switch i (g i) j =
      (if i = g j then 1 else 0) - (if i = j then 1 else 0) := by
    have e : j = g i ↔ i = g j :=
      ⟨fun t => by rw [t,m.fixed d hi],fun t => by rw [t,m.fixed d u]⟩
    simp only [switch,e,eq_comm (a:=j) (b:=i)]
  rw [sum_congr rfl (show ∀ i ∈ covered P, ((-z i).toNat:ℤ)*switch i (g i) j =
      ((-z i).toNat:ℤ)*((if i = g j then 1 else 0) - (if i = j then 1 else 0))
    from fun i hi => congrArg (((-z i).toNat:ℤ)*·) (b _ hi))]
  simp only [mul_sub,mul_ite,mul_zero,mul_one,sum_sub_distrib,sum_ite_eq',(m j u).symm.first,u,ite_true]
  have := a j u
  omega

lemma Eligible.switch_layer [Infinite α] (h : Eligible V P) (m : Mate P i j) :
    Adds V P (bias (layer V (covered P) i j)) := by
  exact from_extension h.fit (m.layer_in h.fit h.criterion.1) (layer_closed _ _ _ _)

lemma layer_value (h : Eligible V P) (m : Mate P i j) (v : l ∈ covered P) :
    bias (layer V (covered P) i j) l = (scale (covered P):ℤ)*switch i j l := by
  have a := layer_pair (covered_sub h.fit) m.first m.symm.first v
  rw [← to_mark] at a
  unfold switch
  simp only [mul_sub,mul_ite,mul_one,mul_zero]
  split_ifs at * <;> exact_mod_cast a



theorem Eligible.power [Infinite α] (h : Eligible V P) (a : Neutral P z) :
    Adds V P (fun i => 2^(#V + (#(covered P)-2)) * z i) := by
  obtain ⟨g,m⟩ := h.criterion.1.matching
  let f := fun i l => ((-z i).toNat:ℤ) * bias (layer V (covered P) i (g i)) l
  have v := Adds.sum (w:=f) (covered P) (fun i hi =>
    (h.switch_layer (m i hi)).mul (-z i).toNat)
  have e (l) (hl : l ∈ covered P) : ∑ i ∈ covered P, f i l =
      (scale (covered P):ℤ)*z l := by
    calc
      _ = (scale (covered P):ℤ)*∑ i ∈ covered P, ((-z i).toNat:ℤ)*switch i (g i) l := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        unfold f
        rw [layer_value h (m i hi) hl]
        ring
      _ = _ := by rw [switch_sum h.criterion.1 m (fun i hi => a _ _ (m i hi)) hl]
  exact (h.fill v e).congr fun i _ => by simp only [scale,pow_add,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

/-- Both signs can be added, with no change to the prescribed rows. -/
def BothWays (V : Finset α) (P : CubeFamily α) (z : α → ℤ) :=
  Adds V P z ∧ Adds V P (fun i => -z i)

theorem Eligible.reversible [Infinite α] (h : Eligible V P) (a : Neutral P z) (t : Adds V P z) :
    BothWays V P z := by
  have u : Neutral P (fun i => -z i) := by simpa only [neg_one_mul] using a.mul (-1)
  exact ⟨t,t.invert (n:=2^(#V + (#(covered P)-2))) (by positivity) (by push_cast;exact h.power u)⟩

lemma BothWays.add (a : BothWays V P z) (b : BothWays V P y) :
    BothWays V P (fun i => z i + y i) :=
  ⟨a.1.add b.1,(a.2.add b.2).congr fun _ _ => by ring⟩

lemma BothWays.neg (a : BothWays V P z) : BothWays V P (fun i => -z i) :=
  ⟨a.2,a.1.congr fun _ _ => by ring⟩

lemma BothWays.sub (a : BothWays V P z) (b : BothWays V P y) :
    BothWays V P (fun i => z i - y i) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

lemma BothWays.mul (a : BothWays V P z) (u : ℤ) :
    BothWays V P (fun i => u * z i) := by
  suffices t : ∀ w, BothWays V P w → Adds V P (fun i => u * w i) from
    ⟨t z a,(t _ a.neg).congr fun _ _ => by ring⟩
  intro w b
  refine ((b.1.mul u.toNat).add (b.2.mul (-u).toNat)).congr fun _ _ => ?_
  rw [mul_neg,← sub_eq_add_neg,← sub_mul,show (↑u.toNat:ℤ) - ↑(-u).toNat = u by omega]

lemma BothWays.congr (a : BothWays V P z) (b : ∀ i ∈ V, z i = y i) : BothWays V P y :=
  ⟨a.1.congr b,a.2.congr fun i hi => congrArg Neg.neg (b i hi)⟩

lemma BothWays.sum {β : Type*} (J : Finset β) {w : β → α → ℤ}
    (a : ∀ j ∈ J, BothWays V P (w j)) : BothWays V P (fun i => ∑ j ∈ J, w j i) := by
  refine ⟨Adds.sum J (fun j hj => (a j hj).1),?_⟩
  exact (Adds.sum J (w:=fun i j => -w i j) (fun j hj => (a j hj).2)).congr fun _ _ =>
    by rw [sum_neg_distrib]

lemma odd_step {k : ℤ} (o : Odd k) (t : BothWays V P (fun i => k*z i))
    {n : ℕ} (w : BothWays V P (fun i => 2^n*z i)) : BothWays V P z := by
  obtain ⟨r,e⟩ := o
  induction n with
  | zero => exact w.congr fun _ _ => by simp
  | succ n ih =>
    apply ih
    exact ((t.mul (2^n)).sub (w.mul r)).congr fun i _ => by rw [e,pow_succ];ring

theorem Eligible.odd [Infinite α] (h : Eligible V P) (a : Neutral P z)
    {k : ℤ} (o : Odd k) (t : BothWays V P (fun i => k*z i)) : BothWays V P z :=
  odd_step o t (h.reversible (a.mul _) (h.power a))


end Frankl.NeutralFC
