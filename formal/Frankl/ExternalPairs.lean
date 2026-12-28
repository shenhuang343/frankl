module

public import Frankl.WitnessChains

/-!
# External fibres, deletion and extensions

The internal rows P act by union on an external family H.
An external row need not lie in P, and H may omit the empty row.
-/
@[expose] public section
namespace Frankl.ExternalPairs
open Finset LocalWeights Transversal WitnessChains

variable {α : Type*} [DecidableEq α] {V A K L T E U B Z : Finset α}
  {P H F : Finset (Finset α)} {i : α}

lemma fibre_size (h : i ∈ Z) (F : Finset (Finset α)) (V : Finset α) :
    #(fibre F V Z) ≤ #{X ∈ F | i ∈ X} := by
  unfold fibre
  refine card_image_le.trans (card_le_card ?_)
  intro X hx
  obtain ⟨hX,eq⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hX,(mem_sdiff.mp (eq.symm ▸ h : i ∈ X \ V)).1⟩

theorem small_fibre (nz : Z.Nonempty)
    (rare : ∀ i ∈ Z, 2 * #{X ∈ F | i ∈ X} < #F)
    (size : #F ≤ 750) (V : Finset α) : #(fibre F V Z) ≤ 374 := by
  obtain ⟨i,hi⟩ := nz
  have := rare i hi
  have := fibre_size hi F V
  omega

def kept (H : Finset (Finset α)) (i : α) := H.filter (fun X => i ∉ X)

def supp (H : Finset (Finset α)) := H.biUnion id

lemma below (h : A ∈ H) : A ⊆ supp H :=
  fun _ ha => mem_biUnion.mpr ⟨A,h,ha⟩

lemma sup_mem (h : Joined H) (sub : P ⊆ H) (ne : P.Nonempty) : supp P ∈ H := by
  induction P using Finset.induction_on with
  | empty => simp at ne
  | @insert X S _ step =>
    have hx := sub (mem_insert_self X S)
    by_cases ns : S.Nonempty
    · rw [supp,biUnion_insert]
      exact h X hx _ (step ((subset_insert X S).trans sub) ns)
    simp [not_nonempty_iff_eq_empty.mp ns,supp,hx]

lemma full (h : Joined H) (ne : H.Nonempty) : supp H ∈ H :=
  sup_mem h (Subset.refl _) ne

lemma retained (h : Stable P H) (i : α) : Stable (kept P i) (kept H i) := by
  constructor
  · intro A ha X hx
    obtain ⟨ah,ia⟩ := mem_filter.mp ha
    obtain ⟨xh,ix⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h.1 _ ah _ xh,by simp [ia,ix]⟩
  intro A ha X hx
  obtain ⟨ah,ia⟩ := mem_filter.mp ha
  obtain ⟨xp,ix⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h.2 _ ah _ xp,by simp [ia,ix]⟩

theorem shrink (h : Stable P H) (ne : (kept H i).Nonempty) :
    kept P i ⊆ (supp (kept H i)).powerset := by
  obtain ⟨A,ha⟩ := ne
  intro X hx
  exact mem_powerset.mpr (subset_union_right.trans (below ((retained h i).2 A ha X hx)))

lemma survives (h : Stable P H) (ne : (kept H i).Nonempty)
    {d : ℕ} (atLeast : ∀ Z, Cover P Z → d ≤ #Z)
    (cover : Cover (internal (kept P i) (supp (kept H i))) B) :
    d ≤ #B + 1 := by
  have c : Cover P (insert i B) := by
    intro X hx nz
    by_cases ix : i ∈ X
    · exact ⟨i,ix,mem_insert_self i B⟩
    have keep : X ∈ kept P i := mem_filter.mpr ⟨hx,ix⟩
    obtain ⟨j,hj,jb⟩ := cover X (mem_filter.mpr
      ⟨keep,mem_powerset.mp (shrink h ne keep)⟩) nz
    exact ⟨j,hj,mem_insert_of_mem jb⟩
  exact (atLeast _ c).trans (card_insert_le i B)

theorem full_step (h : Joined H) (sub : H ⊆ V.powerset) :
    ((kept H i).Nonempty ∧ supp (kept H i) = V.erase i) ↔ V.erase i ∈ H := by
  constructor
  · rintro ⟨ne,eq⟩
    have joined := (retained (P := H) ⟨h,h⟩ i).1
    exact eq ▸ (mem_filter.mp (full joined ne)).1
  intro member
  have yes : V.erase i ∈ kept H i := mem_filter.mpr ⟨member,notMem_erase _ _⟩
  refine ⟨⟨_,yes⟩,Subset.antisymm ?_ (below yes)⟩
  intro j hj
  obtain ⟨X,ke,jx⟩ := mem_biUnion.mp hj
  obtain ⟨hx,ix⟩ := mem_filter.mp ke
  exact mem_erase.mpr ⟨fun eq => ix (eq ▸ (show j ∈ X from jx)),mem_powerset.mp (sub hx) jx⟩

/-- Hits inside A, hits in the extension, and the excluded positions
together meet every nonempty row. -/
lemma combine (hp : Stable P H) (ha : A ∈ H) (sub : P ⊆ V.powerset)
    (inside : Cover (internal P A) B) (outside : Cover (Ext H A K) T) :
    Cover P ((V \ (A ∪ K)) ∪ (B ∪ T)) := by
  intro X hx ne
  by_cases ok : X ⊆ A
  · obtain ⟨i,ix,ib⟩ := inside X (mem_filter.mpr ⟨hx,ok⟩) ne
    exact ⟨i,ix,mem_union_right _ (mem_union_left _ ib)⟩
  by_cases has : X ⊆ A ∪ K
  · have sk : X \ A ⊆ K := by
      intro i hi
      obtain ⟨ix,ia⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (has ix)).resolve_left ia
    have eq : A ∪ (X \ A) = A ∪ X := by ext; simp
    have ex : X \ A ∈ Ext H A K := ext_mem.mpr ⟨sk,by rw [eq]; exact hp.2 A ha X hx⟩
    obtain ⟨i,ix,ia⟩ := not_subset.mp ok
    have nz : X \ A ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨i,mem_sdiff.mpr ⟨ix,ia⟩⟩
    obtain ⟨j,hj,jt⟩ := outside _ ex nz
    exact ⟨j,(mem_sdiff.mp hj).1,mem_union_right _ (mem_union_right _ jt)⟩
  obtain ⟨i,ix,out⟩ := not_subset.mp has
  exact ⟨i,ix,mem_union_left _ (mem_sdiff.mpr ⟨mem_powerset.mp (sub hx) ix,out⟩)⟩

theorem hit_bound (hp : Stable P H) (ha : A ∈ H) (sub : P ⊆ V.powerset)
    (inside : Cover (internal P A) B) (outside : Cover (Ext H A K) T)
    {d : ℕ} (atLeast : ∀ Z, Cover P Z → d ≤ #Z) :
    d ≤ #(V \ (A ∪ K)) + #B + #T := by
  have h := atLeast _ (combine hp ha sub inside outside)
  have u := card_union_le (V \ (A ∪ K)) (B ∪ T)
  have v := card_union_le B T
  omega




lemma worth (hp : Joined P) (h : Least P T) {i : α} (hi : i ∈ T) :
    2 ^ (#T-1) ≤ #{X ∈ P | i ∈ X} := by
  obtain ⟨w,hw⟩ := witnesses h
  have sub : {j ∈ T | i ∉ w j} ⊆ T.erase i := by
    intro j hj
    obtain ⟨jt,no⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨fun eq => no (eq.symm ▸ (hw j jt).2.1),jt⟩
  have b := card_le_card sub
  rw [card_erase_of_mem hi] at b
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) b
  have e : 2 ^ #T = 2 ^ (#T-1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩ : 1 ≤ #T), pow_succ]
  have p := containing hp hw i
  omega

theorem rank_mass (hp : Joined P) (h : Least P T) :
    #T * 2 ^ (#T-1) ≤ ∑ X ∈ P, #X := by
  have b : (∑ _ ∈ T, 2 ^ (#T-1)) ≤ ∑ i ∈ T, #{X ∈ P | i ∈ X} :=
    sum_le_sum (fun _ hi => worth hp h hi)
  rw [sum_const,smul_eq_mul] at b
  simp only [card_filter] at b
  rw [sum_comm] at b
  refine b.trans (sum_le_sum ?_)
  intro X _
  rw [← card_filter]
  exact card_le_card (fun _ hx => (mem_filter.mp hx).2)

lemma count (hp : Joined P) (h : Least P T) (em : ∅ ∈ P) :
    2 ^ #T ≤ #P := by
  obtain ⟨w,hw⟩ := witnesses h
  have maps : Set.MapsTo (fun B : Finset α => B.biUnion w) ↑T.powerset ↑P := by
    intro B hb
    by_cases ne : B.Nonempty
    · exact union_mem hp hw (mem_powerset.mp hb) ne
    · simpa [not_nonempty_iff_eq_empty.mp ne] using em
  simpa only [card_powerset] using card_le_card_of_injOn _ maps (injective hw)

theorem extension_bounds (hp : Stable P H) (ha : A ∈ H) (sub : P ⊆ V.powerset)
    (inside : Cover (internal P A) B)
    {d j : ℕ} (atLeast : ∀ Z, Cover P Z → d ≤ #Z)
    (cost : #(V \ (A ∪ K)) + #B + j ≤ d) :
    2 ^ j ≤ #(Ext H A K) ∧ j * 2 ^ (j-1) ≤ ∑ X ∈ Ext H A K, #X := by
  obtain ⟨T,_,h⟩ := ext_least H A K
  have bd := hit_bound hp ha sub inside h.1 atLeast
  have lo : j ≤ #T := by omega
  have hc := ext_joined hp.1 A K
  have em : ∅ ∈ Ext H A K := by simpa [ext_mem] using ha
  refine ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) lo).trans (count hc h em),?_⟩
  exact (Nat.mul_le_mul lo (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le_sub_right lo 1))).trans (rank_mass hc h)

lemma from_singles (hp : Joined H) (ha : A ∈ H) (K : Finset α) (b : ℕ) :
    (#(singles H A K)).choose b ≤ #{X ∈ Ext H A K | #X = b} := by
  rw [← card_powersetCard]
  refine card_le_card ?_
  intro X hx
  obtain ⟨sx,size⟩ := mem_powersetCard.mp hx
  exact mem_filter.mpr ⟨WitnessChains.cube hp ha sx,size⟩

/-- Even if the empty trace is absent, each nonempty set of singleton
traces gives a member of the exterior fibre. -/
lemma external_singles (hp : Joined H) (L : Finset α) (one : ∀ i ∈ L, {i} ∈ H)
    {b : ℕ} (pos : 0 < b) :
    (#L).choose b ≤ #{X ∈ H | #X = b} := by
  rw [← card_powersetCard]
  refine card_le_card ?_
  intro X hx
  obtain ⟨sx,size⟩ := mem_powersetCard.mp hx
  refine mem_filter.mpr ⟨?_,size⟩
  have ne := card_pos.mp (show 0 < #X by omega)
  have incl : X.image (fun i => ({i} : Finset α)) ⊆ H := by
    intro S hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact one _ (sx hi)
  have got := sup_mem hp incl (ne.image _)
  have eq : supp (X.image (fun i => ({i} : Finset α))) = X := by
    ext i
    simp [supp]
  exact eq ▸ got

theorem uniform_singletons (hp : Stable P H) (ha : A ∈ H) (sub : P ⊆ V.powerset)
    (inside : Cover (internal P A) B)
    {d : ℕ} (atLeast : ∀ Z, Cover P Z → d ≤ #Z)
    (cost : #(V \ (A ∪ K)) + #B < d) (large : 2 ≤ #K)
    (same : K ⊆ singles H A K ∨ singles H A K = ∅) :
    ∃ X ∈ Ext H A K, 2 ≤ #X := by
  rcases same with s | s
  · exact ⟨K,WitnessChains.cube hp.1 ha s,large⟩
  obtain ⟨T,_,h⟩ := ext_least H A K
  have bd := hit_bound hp ha sub inside h.1 atLeast
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #T by omega)
  obtain ⟨w,hw⟩ := witnesses h
  refine ⟨w i,(hw i hi).1,?_⟩
  have mem : w i ∈ Ext H A (K \ singles H A K) := by simpa [s] using (hw i hi).1
  exact nontrivial mem ⟨i,(hw i hi).2.1⟩

def pairs (H : Finset (Finset α)) (a b : ℕ) :=
  (H ×ˢ H).filter fun p => #p.1 = a ∧ #p.2 = b ∧ p.1 ⊆ p.2

lemma within (H : Finset (Finset α)) (a b : ℕ) (i : α) :
    pairs (kept H i) a b = {p ∈ pairs H a b | i ∉ p.2} := by
  ext p
  simp only [pairs,kept,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,hy,ny⟩,ha,hb,s⟩
    exact ⟨⟨⟨hx,hy⟩,ha,hb,s⟩,ny⟩
  rintro ⟨⟨⟨hx,hy⟩,ha,hb,s⟩,ny⟩
  exact ⟨⟨⟨hx,fun pos => ny (s pos)⟩,hy,ny⟩,ha,hb,s⟩

theorem deletion_sum (sub : H ⊆ V.powerset) (a b : ℕ) :
    (∑ i ∈ V, #(pairs (kept H i) a b)) = #(pairs H a b) * (#V - b) := by
  simp only [within,card_filter]
  rw [sum_comm,← smul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro p hp
  rw [← card_filter]
  obtain ⟨hpair,_,hb,_⟩ := mem_filter.mp hp
  have eq : {i ∈ V | i ∉ p.2} = V \ p.2 := by ext; simp
  rw [eq,card_sdiff_of_subset (mem_powerset.mp (sub (mem_product.mp hpair).2)),hb]

lemma deletion_split (H : Finset (Finset α)) (V : Finset α) (a b : ℕ) :
    (∑ i ∈ V, #(pairs (kept H i) a b)) =
      (∑ i ∈ V, if (kept H i).Nonempty then #(pairs (kept H i) a b) else 0) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (kept H i).Nonempty
  · simp [h]
  simp [not_nonempty_iff_eq_empty.mp h,pairs]

lemma singleton_cap (H : Finset (Finset α)) (b : ℕ) :
    #(pairs H 1 b) ≤ #{X ∈ H | #X = 1} * #{X ∈ H | #X = b} := by
  rw [← card_product]
  refine card_le_card ?_
  intro p hp
  obtain ⟨hxy,hx,hy,_⟩ := mem_filter.mp hp
  obtain ⟨x,y⟩ := mem_product.mp hxy
  exact mem_product.mpr ⟨mem_filter.mpr ⟨x,hx⟩,mem_filter.mpr ⟨y,hy⟩⟩

def score (q p : ℤ) (X : Finset α) := q * #X - p

lemma total_score (V : Finset α) (F : Finset (Finset α)) (q p : ℤ) :
    (∑ X ∈ F, score q p (X ∩ V)) =
      (∑ i ∈ V, q * (#{X ∈ F | i ∈ X} : ℤ)) - #F * p := by
  simp only [score,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have eq : (∑ X ∈ F, (#(X ∩ V) : ℤ)) = ∑ i ∈ V, (#{X ∈ F | i ∈ X} : ℤ) := by
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [sum_comm (s := V)]
    refine sum_congr rfl fun X _ => ?_
    rw [sum_boole]
    have same : {i ∈ V | i ∈ X} = X ∩ V := by ext; simp [and_comm]
    rw [same]
  rw [eq]

lemma bottom (F : Finset (Finset α)) (V : Finset α) :
    fibre F V ∅ = internal F V := by
  ext X
  rw [mem_fibre,internal,mem_filter]
  constructor
  · rintro ⟨Y,hy,eq,rfl⟩
    have sub := sdiff_eq_empty_iff_subset.mp eq
    rw [inter_eq_left.mpr sub]
    exact ⟨hy,sub⟩
  rintro ⟨hx,s⟩
  exact ⟨X,hx,sdiff_eq_empty_iff_subset.mpr s,inter_eq_left.mpr s⟩

lemma exterior (V : Finset α) (F : Finset (Finset α)) (q p : ℤ)
    (pos : ∀ Z ∈ F.image (fun X => X \ V), Z ≠ ∅ →
      0 ≤ ∑ X ∈ fibre F V Z, score q p X) :
    (∑ X ∈ internal F V, score q p X) ≤ ∑ X ∈ F, score q p (X ∩ V) := by
  rw [← fibres_sum F V (score q p),← bottom F V]
  by_cases h : ∅ ∈ F.image (fun X => X \ V)
  · rw [← add_sum_erase _ _ h]
    exact le_add_of_nonneg_right (sum_nonneg (fun Z hz =>
      pos Z (mem_erase.mp hz).2 (mem_erase.mp hz).1))
  have emp : fibre F V ∅ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro X hx
    obtain ⟨Y,hy,eq,_⟩ := mem_fibre.mp hx
    exact h (mem_image.mpr ⟨Y,hy,eq⟩)
  rw [emp,sum_empty]
  exact sum_nonneg (fun Z hz => pos Z hz (fun e => h (e ▸ hz)))

lemma with_empty (q p : ℤ) (nonneg : 0 ≤ p) (H : Finset (Finset α)) :
    (∑ X ∈ H.erase ∅, score q p X) - p ≤ ∑ X ∈ H, score q p X := by
  by_cases em : ∅ ∈ H
  · rw [← add_sum_erase _ _ em]
    simp only [score,card_empty,Nat.cast_zero,mul_zero]
    omega
  rw [erase_eq_of_notMem em]
  omega

theorem contradiction {q p B : ℤ} {D : ℕ}
    (qpos : 0 ≤ q) (ppos : 0 ≤ p)
    (low : B ≤ ∑ X ∈ (internal F V).erase ∅, score q p X)
    (pos : ∀ Z ∈ F.image (fun X => X \ V), Z ≠ ∅ →
      0 ≤ ∑ X ∈ fibre F V Z, score q p X)
    (rare : ∀ i ∈ V, #{X ∈ F | i ∈ X} ≤ D)
    (gap : #V * (q * D) < B - p + #F * p) : False := by
  have le : B - p ≤ ∑ X ∈ F, score q p (X ∩ V) :=
    (sub_le_sub_right low p).trans ((with_empty q p ppos _).trans (exterior V F q p pos))
  rw [total_score] at le
  have upper : (∑ i ∈ V, q * (#{X ∈ F | i ∈ X} : ℤ)) ≤ ∑ _ ∈ V, q * D :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (rare i hi)) qpos
  rw [sum_const,nsmul_eq_mul] at upper
  omega

lemma twelve_gap (m D : ℕ) (small : m ≤ 750) (half : 2 * D < m) :
    12 * ((200 : ℤ) * D) < 90850 - 1079 + m * 1079 := by omega

lemma thirteen_gap (m D : ℕ) (small : m ≤ 2478) (half : 2 * D < m) :
    13 * ((100 : ℤ) * D) < 126330 - 599 + m * 599 := by omega

lemma fourteen_gap (m D : ℕ) (small : m ≤ 800) (half : 2 * D < m) :
    14 * ((50 : ℤ) * D) < 48768 - 289 + m * 289 := by omega

lemma sixteen_gap (m D : ℕ) (small : m ≤ 1168) (half : 2 * D < m) :
    16 * ((10 : ℤ) * D) < 26826 - 57 + m * 57 := by omega

end Frankl.ExternalPairs
