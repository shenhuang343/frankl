module

public import Frankl.NewQuad
public import Frankl.QuadWitness

/-!
# Strict bounds at uniformities four, five, six and eight
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


theorem four_upper {t : ℝ} (h : t ∈ nonFCMeans 3) :
    t < 41582595066/18359860091 := by
  obtain ⟨α,_,_,P,v,l,f,w,rfl⟩ := h
  have p : P ⊆ (P.biUnion id).powerset :=
    fun X x => mem_powerset.mpr fun i hi => mem_biUnion.mpr ⟨X,x,hi⟩
  rw [mean,div_lt_div_iff₀ (by exact_mod_cast card_pos.mpr v) (by norm_num)]
  norm_num
  by_contra! q
  apply w (quadruple v p l f ?_)
  exact_mod_cast (show 41582595066*(#(P.biUnion id):ℝ) ≤ 18359860091*(4*(#P:ℝ)) by
    linarith only [q])

theorem four_interval :
    (496:ℝ)/219 ≤ sSup (nonFCMeans 3) ∧
      sSup (nonFCMeans 3) ≤ 41582595066/18359860091 := by
  have y : (41582595066:ℝ)/18359860091 ∈ upperBounds (nonFCMeans 3) :=
    fun _ h => (four_upper h).le
  exact ⟨le_csSup ⟨_,y⟩ four_lower,csSup_le ⟨_,four_lower⟩ (fun _ h => y h)⟩

lemma concrete {p : Plan} (t₀ t₁ L₀ L₁ : ℤ)
    (a : 0 < p.x ∧ p.x ≤ p.y)
    (e : p.t₀=t₀ ∧ p.t₁=t₁ ∧ p.L₀=L₀ ∧ p.L₁=L₁)
    (u : 0 ≤ p.U 0 ∧ p.U 0 ≤ p.change ∧ 0 ≤ p.U 1 ∧ p.U 1 ≤ p.change)
    (b : 2*p.y+1 ≤ p.G 0 ∧ p.G 0-2*p.x-1 ≤ p.unitPay+p.x^2 ∧
      p.unitPay+p.y^2 ≤ p.W ∧ 0 ≤ (p.y-p.x)^2-(p.L₁-p.L₀)^2+p.U 1-p.U 0) :
    p.Valid := by
  refine ⟨a.1,a.2,?_,?_,?_,b.1,b.2.1,b.2.2.1,b.2.2.2⟩
  · intro s h
    rcases h with rfl|rfl
    · exact ⟨t₀,by simp [Plan.t,e.1]⟩
    exact ⟨t₁,by rw [Plan.t,e.2.1];ring⟩
  · rintro s ⟨m,rfl⟩
    exact ⟨L₀+(L₁-L₀)*m,by rw [Plan.L,e.2.2.1,e.2.2.2];push_cast;rfl⟩
  intro s h
  rcases h with rfl|rfl
  · exact ⟨u.1,u.2.1⟩
  exact u.2.2



noncomputable def plan5 : Plan := ⟨5,3,3,15,37294/625,384673/5000,1,3,1,2⟩

lemma valid5 : plan5.Valid := by
  apply concrete 1 3 1 2 <;>
    norm_num [plan5,Plan.G,Plan.change,Plan.T,Plan.L,Plan.U,Plan.t,Plan.value,Plan.A,
      Plan.W,Plan.unitPay,Plan.C]

theorem sufficient5 (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (u : Uniform P 4) (m : 8563856063095* #V ≤ 2313397814353*(5* #P)) :
    FC V P := by
  apply complete (a:=3) (h:=3) v p l u (by decide) valid5 <;> norm_num [plan5,den]
  have y : 8563856063095*(#V:ℝ) ≤ 2313397814353*(5*(#P:ℝ)) := by exact_mod_cast m
  norm_num [Plan.bill,Plan.rate,Plan.G,Plan.change,Plan.T,Plan.L,Plan.U,Plan.t,Plan.value,Plan.A,
    Plan.W,Plan.unitPay,Plan.C]
  linarith only [y]

noncomputable def plan6 : Plan := ⟨6,6,1,31,128599/500,2929621/10000,1,2,0,2⟩

lemma valid6 : plan6.Valid := by
  apply concrete 1 2 0 2 <;>
    norm_num [plan6,Plan.G,Plan.change,Plan.T,Plan.L,Plan.U,Plan.t,Plan.value,Plan.A,
      Plan.W,Plan.unitPay,Plan.C]

theorem sufficient6 (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (u : Uniform P 5) (m : 355523420572767* #V ≤ 57530186186254*(6* #P)) :
    FC V P := by
  apply complete (a:=6) (h:=1) v p l u (by decide) valid6 <;> norm_num [plan6,den]
  have y : 355523420572767*(#V:ℝ) ≤ 57530186186254*(6*(#P:ℝ)) := by exact_mod_cast m
  norm_num [Plan.bill,Plan.rate,Plan.G,Plan.change,Plan.T,Plan.L,Plan.U,Plan.t,Plan.value,Plan.A,
    Plan.W,Plan.unitPay,Plan.C]
  linarith only [y]

noncomputable def plan8 : Plan := ⟨8,18,1,127,5785687/2000,30344771/10000,2,4,3,4⟩

lemma valid8 : plan8.Valid := by
  apply concrete 2 4 3 4 <;>
    norm_num [plan8,Plan.G,Plan.change,Plan.T,Plan.L,Plan.U,Plan.t,Plan.value,Plan.A,
      Plan.W,Plan.unitPay,Plan.C]

theorem sufficient8 (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (u : Uniform P 7) (m : 111957308295166743* #V ≤ 6172840277277527*(8* #P)) :
    FC V P := by
  apply complete (a:=18) (h:=1) v p l u (by decide) valid8 <;> norm_num [plan8,den]
  have y : 111957308295166743*(#V:ℝ) ≤ 6172840277277527*(8*(#P:ℝ)) := by exact_mod_cast m
  norm_num [Plan.bill,Plan.rate,Plan.G,Plan.change,Plan.T,Plan.L,Plan.U,Plan.t,Plan.value,Plan.A,
    Plan.W,Plan.unitPay,Plan.C]
  linarith only [y]


end Frankl.FourLevels
