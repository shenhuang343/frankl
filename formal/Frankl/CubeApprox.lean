module

public import Frankl.AsymmetricGap

/-!
# An asymmetric distance to a Boolean subcube
-/

@[expose] public section
namespace Frankl.AverageGap
open Finset LocalWeights Real

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def mass (A : CubeFamily α) : ℝ := ∑ X ∈ A, (#X:ℝ)

noncomputable def cost (A : CubeFamily α) (S : Finset α) : ℝ :=
  2 * (#A:ℝ) + 2^#S - 3 * #(A ∩ S.powerset)

noncomputable def defect (A : CubeFamily α) : ℝ := #A * lg #A - 2 * mass A

theorem price (A : CubeFamily α) (S : Finset α) :
    cost A S = 2*(#(A \ S.powerset):ℝ) + #(S.powerset \ A) := by
  have a := card_sdiff_add_card_inter A S.powerset
  have b := card_sdiff_add_card_inter S.powerset A
  rw [inter_comm, card_powerset] at b
  have x : (#(A \ S.powerset):ℝ)+#(A ∩ S.powerset)=#A := by exact_mod_cast a
  have y : (#(S.powerset \ A):ℝ)+#(A ∩ S.powerset)=2^#S := by exact_mod_cast b
  unfold cost
  linarith

theorem between (sub : B ⊆ A) (S : Finset α) :
    cost B S - (#A - (#B:ℝ)) ≤ cost A S ∧ cost A S ≤ cost B S + 2*(#A - (#B:ℝ)) := by
  have lo := card_le_card (inter_subset_inter sub (Subset.rfl : S.powerset ⊆ S.powerset))
  have hi := card_le_card (sdiff_subset_sdiff sub (Subset.rfl : S.powerset ⊆ S.powerset))
  have x : (#(B ∩ S.powerset):ℝ) ≤ #(A ∩ S.powerset) := by exact_mod_cast lo
  have y : (#(A ∩ S.powerset):ℝ)+#B ≤ (#(B ∩ S.powerset):ℝ)+#A := by
    exact_mod_cast (show #(A ∩ S.powerset)+#B ≤ #(B ∩ S.powerset)+#A by
      have := card_sdiff_add_card_inter A S.powerset
      have := card_sdiff_add_card_inter B S.powerset
      omega)
  unfold cost
  constructor <;> linarith

lemma mass_split (h : IsIdeal (insert i V) H) (hi : i ∉ V) :
    mass H = mass (face₀ V H) + mass (face₁ i V H) + #(face₁ i V H) := by
  have k : (∑ X ∈ H, #X) = (∑ X ∈ face₀ V H, #X) +
      (∑ X ∈ face₁ i V H, #X) + #(face₁ i V H) := by
    rw [h.sum_split hi card,add_assoc]
    have e : (∑ X ∈ face₁ i V H, #(insert i X)) = ∑ X ∈ face₁ i V H, (#X+1) :=
      sum_congr rfl fun X x => card_insert_of_notMem (fun w => hi ((mem_face₁.mp x).1 w))
    simp [e,sum_add_distrib]
  unfold mass
  exact_mod_cast k

lemma restrict_low (s : S ⊆ V) (H : CubeFamily α) :
    face₀ V H ∩ S.powerset = H ∩ S.powerset := by
  ext X
  simp only [mem_inter,mem_face₀,mem_powerset]
  exact ⟨fun ⟨⟨_,p⟩,q⟩ => ⟨p,q⟩,fun ⟨p,q⟩ => ⟨⟨q.trans s,p⟩,q⟩⟩

lemma partial_cost (h : IsIdeal (insert i V) H) (hi : i ∉ V) (s : S ⊆ V) :
    cost H S = cost (face₀ V H) S + 2 * #(face₁ i V H) := by
  unfold cost
  rw [restrict_low s,h.card_split hi]
  push_cast
  ring

theorem duplicate_cost (h : IsIdeal (insert i V) H) (hi : i ∉ V) (s : S ⊆ V) :
    cost H (insert i S) = cost (face₀ V H) S + cost (face₁ i V H) S := by
  have u : i ∉ S := fun v => hi (s v)
  have g : IsIdeal (insert i S) (H ∩ (insert i S).powerset) := by
    intro X x
    obtain ⟨x,v⟩ := mem_inter.mp x
    exact ⟨mem_powerset.mp v,fun Y y => mem_inter.mpr
      ⟨(h _ x).2 _ y,mem_powerset.mpr (y.trans (mem_powerset.mp v))⟩⟩
  have a : face₀ S (H ∩ (insert i S).powerset) = H ∩ S.powerset := by
    ext X
    simp only [mem_face₀,mem_inter,mem_powerset]
    exact ⟨fun ⟨p,q,_⟩ => ⟨q,p⟩,fun ⟨p,q⟩ => ⟨q,p,q.trans (subset_insert ..)⟩⟩
  have b : face₁ i S (H ∩ (insert i S).powerset) = face₁ i V H ∩ S.powerset := by
    ext X
    simp only [mem_face₁,mem_inter,mem_powerset]
    exact ⟨fun ⟨p,q,_⟩ => ⟨⟨p.trans s,q⟩,p⟩,fun ⟨⟨_,q⟩,p⟩ => ⟨p,q,insert_subset_insert i p⟩⟩
  unfold cost
  rw [card_insert_of_notMem u,pow_succ,g.card_split u,a,b,restrict_low s,h.card_split hi]
  push_cast
  ring


lemma split_allowance (h : IsIdeal (insert i V) H) (hi : i ∉ V) :
    7 * min (4*(#(face₁ i V H):ℝ)) (3*((#(face₀ V H):ℝ) - #(face₁ i V H))) ≤
      30 * (defect H - defect (face₀ V H) - defect (face₁ i V H)) := by
  have k := split_price (a := (#(face₀ V H):ℝ)) (b := (#(face₁ i V H):ℝ))
    (by positivity) (by exact_mod_cast card_le_card h.nested)
  unfold defect
  rw [mass_split h hi,h.card_split hi]
  push_cast
  linarith

theorem cube (h : IsIdeal V H) (ne : H.Nonempty) :
    ∃ S ⊆ V, 7 * cost H S ≤ 15 * defect H := by
  induction V using Finset.induction_on generalizing H with
  | empty =>
    obtain ⟨X,hx⟩ := ne
    have eq : H = {∅} := by
      ext Y
      constructor
      · intro y
        exact mem_singleton.mpr (subset_empty.mp (h _ y).1)
      intro y
      rw [mem_singleton.mp y]
      exact (h _ hx).2 _ (empty_subset _)
    refine ⟨∅,Subset.rfl,?_⟩
    norm_num [eq,cost,defect,mass,lg]
  | @insert i V hi ih =>
    have z : (face₀ V H).Nonempty := by
      obtain ⟨X,x⟩ := ne
      exact ⟨∅,mem_face₀.mpr ⟨empty_subset _,(h _ x).2 _ (empty_subset _)⟩⟩
    obtain ⟨S,s,a⟩ := ih h.low z
    by_cases u : (face₁ i V H).Nonempty
    · obtain ⟨T,t,b⟩ := ih h.high u
      obtain ⟨W,w,least⟩ := exists_min_image (insert i V).powerset (cost H)
        ⟨∅,mem_powerset.mpr (empty_subset _)⟩
      refine ⟨W,mem_powerset.mp w,?_⟩
      have c := least S (mem_powerset.mpr (s.trans (subset_insert ..)))
      have d := least (insert i S) (mem_powerset.mpr (insert_subset_insert i s))
      have e := least (insert i T) (mem_powerset.mpr (insert_subset_insert i t))
      rw [partial_cost h hi s] at c
      rw [duplicate_cost h hi s] at d
      rw [duplicate_cost h hi t] at e
      have g := (between h.nested S).1
      have k := (between h.nested T).2
      have p := split_allowance h hi
      have n : 0 ≤ cost (face₁ i V H) T := by rw [price]; positivity
      rcases le_total (4*(#(face₁ i V H):ℝ)) (3*((#(face₀ V H):ℝ) - #(face₁ i V H)))
        with l|l
      · rw [min_eq_left l] at p
        linarith only [a,b,c,p,n]
      rw [min_eq_right l] at p
      linarith only [a,b,d,e,g,k,p]
    have eq : H = face₀ V H := by
      conv_lhs => rw [h.split,not_nonempty_iff_eq_empty.mp u,image_empty,union_empty]
    exact ⟨S,s.trans (subset_insert ..),by rwa [eq]⟩

end Frankl.AverageGap
