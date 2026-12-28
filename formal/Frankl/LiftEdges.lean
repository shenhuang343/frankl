module

public import Frankl.DoubleProjection
public import Frankl.TwoBases

/-!
# Disjoint lifted edges, prescribed actual edges and projected collisions
-/
@[expose] public section
namespace Frankl.LiftEdges
open Finset LocalWeights WeakBias BasePattern JointRow TwoMarks EdgeSignature DoubleProjection SixEdges

variable {α : Type*} [DecidableEq α] {F G H K : Finset (Finset α)}
  {X Y U V T W : Finset α} {a b c i j k x : α}

variable {D : Finset α} {e : ℕ}

/-- Pick the actual edge whenever possible. Only a forced diagonal remains. -/
def Usable (F : Finset (Finset α)) (i j : α) (X : Finset α) : Prop :=
  X ∈ bases F j ∨
  (X ∈ F ∧ i ∉ X ∧ j ∉ X ∧ insert i X ∉ F ∧ insert j X ∉ F ∧
    insert i (insert j X) ∈ F)

def upper (F : Finset (Finset α)) (i j : α) (X : Finset α) : Finset α :=
  if X ∈ bases F j then insert j X else insert i (insert j X)

lemma lift (hc : Joined F) (ne : j ≠ i) (h : X ∈ bases (dropCol F i) j) :
    ∃ Y, Usable F i j Y ∧ Y.erase i = X := by
  obtain ⟨⟨g,m⟩,_⟩ := both.mp h
  have z := DoubleProjection.absent g
  by_cases a : X ∈ bases F j
  · exact ⟨X,Or.inl a,erase_eq_of_notMem z⟩
  by_cases b : insert i X ∈ bases F j
  · exact ⟨insert i X,Or.inl b,erase_insert z⟩
  obtain ⟨u,v⟩ := ((lift_edge hc ne h).resolve_left a).resolve_left b
  have no : insert i X ∉ F := by
    intro p
    apply b
    exact both.mpr ⟨⟨p,by simp [ne,m]⟩,by rwa [insert_comm]⟩
  exact ⟨X,Or.inr ⟨u,z,m,no,fun p => a (both.mpr ⟨⟨u,m⟩,p⟩),v⟩,erase_eq_of_notMem z⟩

lemma endpoints (ne : j ≠ i) (h : Usable F i j X) :
    X ∈ F ∧ upper F i j X ∈ F ∧ j ∉ X ∧ j ∈ upper F i j X ∧
    (upper F i j X).erase i = insert j (X.erase i) := by
  unfold upper
  split_ifs with e
  · obtain ⟨⟨a,b⟩,c⟩ := both.mp e
    exact ⟨a,c,b,mem_insert_self ..,erase_insert_of_ne ne⟩
  obtain ⟨u,z,m,_,_,v⟩ := h.resolve_left e
  exact ⟨u,v,m,by simp,by rw [erase_insert (by simp [Ne.symm ne,z]),erase_eq_of_notMem z]⟩

lemma different (ne : j ≠ i) (a : Usable F i j X) (b : Usable F i j Y)
    (eq : upper F i j X = upper F i j Y) : X = Y := by
  have h := congrArg (fun Z : Finset α => Z.erase j) eq
  obtain ⟨x,_,nx,_⟩ := endpoints ne a
  obtain ⟨y,_,ny,_⟩ := endpoints ne b
  unfold upper at h
  split_ifs at h with ex ey ey
  · simpa [erase_insert nx,erase_insert ny] using h
  · rw [erase_insert nx,erase_insert_of_ne (Ne.symm ne),erase_insert ny] at h
    exact False.elim ((b.resolve_left ey).2.2.2.1 (h ▸ x))
  · rw [erase_insert ny,erase_insert_of_ne (Ne.symm ne),erase_insert nx] at h
    exact False.elim ((a.resolve_left ex).2.2.2.1 (h.symm ▸ y))
  · rw [erase_insert_of_ne (Ne.symm ne),erase_insert nx,
        erase_insert_of_ne (Ne.symm ne),erase_insert ny] at h
    simpa [erase_insert (a.resolve_left ex).2.1,erase_insert (b.resolve_left ey).2.1] using
      congrArg (fun Z : Finset α => Z.erase i) h

theorem mark (h : Usable F i j X) (e : X ∈ bases F k)
    (top : ∀ Z ∈ without F k, Z ⊆ X) : k = j ∧ X ∈ bases F j := by
  have a := (both.mp e).1.2
  rcases h with u|⟨_,m,_,c,d,v⟩
  · refine ⟨?_,u⟩
    by_contra n
    have sub := top _ (missing.mpr ⟨(both.mp u).2,by simp [n,a]⟩)
    exact (both.mp u).1.2 (sub (mem_insert_self ..))
  · have ab := (both.mp e).2
    have ni : k ≠ i := by rintro rfl; exact c ab
    have nj : k ≠ j := by rintro rfl; exact d ab
    have sub := top _ (missing.mpr ⟨v,by simp [ni,nj,a]⟩)
    exact False.elim (m (sub (mem_insert_self ..)))

theorem nonempty (ne : j ≠ i) (h : Usable F i j X)
    (small : ∀ Z ∈ F, Z ≠ ∅ → 3 ≤ #Z) : X ≠ ∅ ∧ upper F i j X ≠ ∅ := by
  obtain ⟨_,u,_,v,_⟩ := endpoints ne h
  have n : upper F i j X ≠ ∅ := ne_empty_of_mem v
  refine ⟨?_,n⟩
  have d := small _ u n
  rintro rfl
  unfold upper at d
  split_ifs at d <;> simp [card_insert_of_notMem,Ne.symm ne] at d

/-- Prescribe any set of actual bases. Add one pair in each new projection. -/
theorem extend (hc : Joined F) (ne : j ≠ i) (sub : H ⊆ bases F j)
    (h : #(dropCol H i) ≤ e) (size : e ≤ #(bases (dropCol F i) j)) :
    ∃ K, H ⊆ K ∧ (∀ X ∈ K, Usable F i j X) ∧
      #(dropCol K i) = e ∧ #K + #(dropCol H i) = #H + e := by
  induction e, h using Nat.le_induction with
  | base => exact ⟨H,Subset.rfl,fun _ hx => Or.inl (sub hx),rfl,rfl⟩
  | succ e _ ih =>
    obtain ⟨K,subK,useK,eqK,num⟩ := ih (by omega)
    obtain ⟨X,hx,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show #(dropCol K i) < #(bases (dropCol F i) j) by omega)
    obtain ⟨Y,hy,rfl⟩ := lift hc ne hx
    have ny : Y ∉ K := fun h => miss (mem_image.mpr ⟨Y,h,rfl⟩)
    refine ⟨insert Y K,Subset.trans subK (subset_insert ..),?_,?_,?_⟩
    · intro Z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hy
      · exact useK _ hz
    · unfold dropCol at miss eqK ⊢
      rw [image_insert,card_insert_of_notMem miss,eqK]
    · rw [card_insert_of_notMem ny]
      omega

theorem same_block (sub : H ⊆ K) (hid : ∀ X ∈ H, X.erase i \ D = W) :
    #H ≤ 2^(#D) + #(bases K i) := by
  have cap : #(dropCol H i) ≤ 2^(#D) := by
    let f := fun A : Finset α => A ∩ D
    have inj : Set.InjOn f (↑(dropCol H i) : Set (Finset α)) := by
      intro X hx Y hy eq
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
      change A.erase i ∩ D = B.erase i ∩ D at eq
      calc
        A.erase i = (A.erase i \ D) ∪ (A.erase i ∩ D) := by ext; simp; tauto
        _ = (B.erase i \ D) ∪ (B.erase i ∩ D) := by rw [hid _ ha,hid _ hb,eq]
        _ = B.erase i := by ext; simp; tauto
    have h : (dropCol H i).image f ⊆ D.powerset := by
      intro X hx
      obtain ⟨A,_,rfl⟩ := mem_image.mp hx
      exact mem_powerset.mpr inter_subset_right
    simpa only [card_image_of_injOn inj,card_powerset] using card_le_card h
  have s : bases H i ⊆ bases K i := by
    intro X hx
    obtain ⟨⟨x,p⟩,q⟩ := both.mp hx
    exact both.mpr ⟨⟨sub x,p⟩,sub q⟩
  rw [← SixEdges.count H i]
  exact Nat.add_le_add cap (card_le_card s)

theorem five (hc : Joined F) (ne : j ≠ i) (sub : H ⊆ bases F j) (sizeH : #H = 5)
    (floor : 5 ≤ e) (size : e ≤ #(bases (dropCol F i) j)) :
    ∃ K, H ⊆ K ∧ (∀ X ∈ K, Usable F i j X) ∧
      #(dropCol K i) = e ∧ #K = e + #(bases H i) ∧
      #(bases K i) = #(bases H i) ∧ #(bases H i) ≤ 2 := by
  have eq := SixEdges.count H i
  obtain ⟨K,subK,useK,eqK,num⟩ := extend hc ne sub (by omega : #(dropCol H i) ≤ e) size
  have h := SixEdges.count K i
  have d := edge_bounds H i
  exact ⟨K,subK,useK,eqK,by omega,by omega,by omega⟩

/-- A second choice with three distinct true images, including the mark. -/
theorem three_actual (h : X ∈ H) (sizeH : #H = 5) (i : α) :
    ∃ T ⊆ H, X ∈ T ∧ #T = 3 ∧ #(dropCol T i) = 3 := by
  have eq := SixEdges.count H i
  have d := edge_bounds H i
  have head : X.erase i ∈ dropCol H i := mem_image.mpr ⟨X,h,rfl⟩
  have size : 2 ≤ #((dropCol H i).erase (X.erase i)) := by
    rw [card_erase_of_mem head]
    omega
  obtain ⟨Y,hy,Z,hz,ne⟩ := one_lt_card.mp size
  obtain ⟨ny,hy⟩ := mem_erase.mp hy
  obtain ⟨nz,hz⟩ := mem_erase.mp hz
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hz
  have ax : A ≠ X := by rintro rfl; exact ny rfl
  have bx : B ≠ X := by rintro rfl; exact nz rfl
  have ab : A ≠ B := by rintro rfl; exact ne rfl
  refine ⟨{A,B,X},?_,by simp,?_,?_⟩
  · intro Z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  · simp [card_insert_of_notMem,ax,bx,ab]
  · simp [dropCol,card_insert_of_notMem,ny,nz,ne]

end Frankl.LiftEdges
