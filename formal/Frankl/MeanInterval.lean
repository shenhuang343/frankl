module

public import Frankl.ReadTable

/-!
# Two-sided bounds at every uniformity from finite integer data
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a t : ℕ} {q x : ℝ}

def values (r : ℕ) (B : ℝ) : Set ℝ :=
  {v | v=0 ∨ ∃ (ι α β : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (_ : Fintype α) (_ : DecidableEq α) (_ : Nonempty α)
    (_ : Fintype β) (_ : DecidableEq β) (p : Table r ι α β),
    (∀ i, ∃ w : ℕ, p.w i=w ∧ (w:ℝ) ≤ B) ∧
      v=Fintype.card β*((r:ℝ)+1)/Fintype.card α}

noncomputable def threshold (r : ℕ) := sSup (nonFCMeans r)

noncomputable def approx (r : ℕ) (B : ℝ) := sSup (values r B)

lemma one_edge (h : 2 ≤ r) : 1 ∈ nonFCMeans r := by
  let V := range (r+1)
  have a : #V=r+1 := card_range _
  have p : ({V} : CubeFamily ℕ) ⊆ V.powerset := singleton_subset_iff.mpr
    (mem_powerset.mpr Subset.rfl)
  have u : Uniform {V} r := fun X x => (mem_singleton.mp x).symm ▸ a
  have l : SimpleLinks V {V} := by
    intro i x j _
    rw [link,filter_singleton,ite_eq_left x,image_singleton]
    exact (card_filter_le ..).trans (card_singleton _).le
  have v : V.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  have g : Regular V {V} 1 := fun i x => by rw [filter_singleton,ite_eq_left x,card_singleton]
  have d : r*1+1 < 2^r := by
    clear g v l u p a V
    induction r,h using Nat.le_induction with
    | base => decide
    | succ r h ih => rw [pow_succ];omega
  refine ⟨ℕ,inferInstance,inferInstance,{V},?_⟩
  rw [mean,singleton_biUnion,id_eq]
  refine ⟨v,l,u,mt (regular_iff v p u (by omega) l g).mp d.not_ge,?_⟩
  rw [a,card_singleton,Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_one,
    div_self (by positivity)]

lemma general_upper (h : 2 ≤ r) : den r / r ∈ upperBounds (nonFCMeans r) := by
  rintro _ ⟨α,_,_,P,n,l,u,d,rfl⟩
  let V := P.biUnion id
  have v : 0 < (#V:ℝ) := by exact_mod_cast card_pos.mpr n
  have a : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [mean,div_le_div_iff₀ v a]
  by_contra! g
  have p : P ⊆ V.powerset := fun X x =>
    mem_powerset.mpr fun i e => mem_biUnion.mpr ⟨X,x,e⟩
  obtain ⟨i,t⟩ := n
  apply d (rayleigh_uniform (c:=fun _ => 1) p l ⟨i,t,one_ne_zero⟩ h u
    (fun _ _ _ => ⟨fun _ _ => zero_le_one,fun _ _ _ _ => by norm_num⟩) ?_)
  have b (X : Finset α) (x : X ∈ P) : cross (fun _ => 1) X = ((r:ℝ)+1)*r := by
    simp [cross,squares,u _ x]
    ring
  rw [sum_congr rfl b,sum_const,nsmul_eq_mul]
  simp only [squares,one_pow,sum_const,nsmul_eq_mul,mul_one]
  rw [← mul_assoc]
  exact g.le

lemma sup_one (h : 2 ≤ r) : 1 ≤ threshold r :=
  le_csSup ⟨_,general_upper h⟩ (one_edge h)

lemma sup_is_bound (h : 2 ≤ r) : threshold r ∈ upperBounds (nonFCMeans r) :=
  fun _ x => le_csSup ⟨_,general_upper h⟩ x

lemma value_bound (h : 2 ≤ r) (B : ℝ) : threshold r ∈ upperBounds (values r B) := by
  have d := zero_le_one.trans (sup_one h)
  rintro _ (rfl|⟨ι,α,β,_,_,_,_,_,_,_,p,_,rfl⟩)
  · exact d
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=α))]
  exact p.bound (by omega) d (sup_is_bound h)

lemma approx_le (h : 2 ≤ r) (B : ℝ) : approx r B ≤ threshold r :=
  csSup_le ⟨0,Or.inl rfl⟩ (fun _ x => value_bound h B x)



lemma arithmetic {n m l k d A : ℝ} (v : 0 < n) (z : 0 < A) (b : 0 ≤ k)
    (e : A*(m-l) ≤ m+2*n) (g : m*k/n ≤ d) :
    m*k/n ≤ l*k/n+(d+2*k)/A := by
  rw [← sub_le_iff_le_add',le_div_iff₀ z,← sub_div]
  have t := (div_le_iff₀ v).mp g
  rw [div_mul_eq_mul_div,div_le_iff₀ v]
  linarith only [mul_le_mul_of_nonneg_right e b,t]

lemma compress_mean (h : 2 ≤ r) (u : Common q r) (z : 0 < a) (e : a ≤ 2^t)
    (v : x ∈ nonFCMeans r) :
    x ≤ approx r (ceiling r a t q) + (den r / r+2*((r:ℝ)+1))/a := by
  have b := general_upper h v
  obtain ⟨α,_,_,P,n,l,o,d,rfl⟩ := v
  let V := P.biUnion id
  have p : P ⊆ V.powerset := fun X x =>
    mem_powerset.mpr fun i e => mem_biUnion.mpr ⟨X,x,e⟩
  obtain ⟨F,f,m,g⟩ := compress_bounded p o h n l d u z e
  obtain ⟨k,j⟩ := read_table (f.trans p) (fun X x => o X (f x)) g
  have y : (#F:ℝ)*((r:ℝ)+1)/#V ∈ values r (ceiling r a t q) :=
    Or.inr ⟨Inc V F,↥V,↥F,inferInstance,inferInstance,inferInstance,inferInstance,
      n.to_subtype,inferInstance,inferInstance,k,j,by rw [Fintype.card_coe,Fintype.card_coe]⟩
  have t' : (#F:ℝ)*((r:ℝ)+1)/#V ≤ approx r (ceiling r a t q) :=
    le_csSup ⟨_,value_bound h _⟩ y
  have a' : (a:ℝ)*((#P:ℝ)-#F) ≤ #P+2*(#V:ℝ) := by
    have m' := (Nat.cast_le (α:=ℝ)).mpr m
    rw [Nat.cast_mul,Nat.cast_sub (card_le_card f)] at m'
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using m'
  have n' : (0:ℝ) < #V := by exact_mod_cast card_pos.mpr n
  exact (arithmetic n' (by exact_mod_cast z) (by positivity) a' b).trans
    (add_le_add_left t' _)

theorem approximation (h : 2 ≤ r) (u : Common q r) (z : 0 < a) (e : a ≤ 2^t) :
    approx r (ceiling r a t q) ≤ threshold r ∧
    threshold r ≤ approx r (ceiling r a t q)+(den r / r+2*((r:ℝ)+1))/a :=
  ⟨approx_le h _,csSup_le ⟨_,one_edge h⟩ fun _ b => compress_mean h u z e b⟩

theorem arbitrary_accuracy (h : 2 ≤ r) {ε : ℝ} (pos : 0 < ε) :
    ∃ B : ℕ, approx r B ≤ threshold r ∧ threshold r < approx r B+ε := by
  obtain ⟨q,u⟩ := common_exists r
  let W := den r / r + 2*((r:ℝ)+1)
  obtain ⟨a,m⟩ := exists_nat_gt (W/ε+1)
  have f := den_gt h
  have w : 0 ≤ W := by unfold W;positivity
  have z : 0 < a := by exact_mod_cast (show (0:ℝ) < a by
    linarith only [m,div_nonneg w pos.le])
  have t := approximation h u z (Nat.lt_two_pow_self (n:=a)).le
  let b := ceiling r a a q
  obtain ⟨B,x⟩ := exists_nat_gt b
  have k : approx r b ≤ approx r B := by
    refine csSup_le ⟨0,Or.inl rfl⟩ (fun y l => le_csSup ⟨_,value_bound h _⟩ ?_)
    rcases l with e|⟨ι,α,β,i,j,k,l,n,m,o,p,g,y'⟩
    · exact Or.inl e
    refine Or.inr ⟨ι,α,β,i,j,k,l,n,m,o,p,fun i => ?_,y'⟩
    obtain ⟨d,e,u⟩ := g i
    exact ⟨d,e,u.trans x.le⟩
  have m' : W/a < ε := by
    rw [div_lt_iff₀ (by exact_mod_cast z),mul_comm,← div_lt_iff₀ pos]
    linarith only [m]
  exact ⟨B,approx_le h _,t.2.trans_lt (add_lt_add_of_le_of_lt k m')⟩


end Frankl.FiniteThreshold
