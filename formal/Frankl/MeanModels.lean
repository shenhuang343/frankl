module

public import Frankl.DefectSpectrum

/-!
# Examples with every column present
-/

@[expose] public section
namespace Frankl.MeanStability
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- The spare dimension estimate allows repeated adjunction of top rows. -/
def Realized (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
    ∃ (V : Finset ℕ) (P : CubeFamily ℕ), FullRows.Good V P ∧ V ∈ P ∧
      6 ≤ #V ∧ m ≤ #P ∧ (#V:ℝ)+2 < ε*#P ∧
      (x-ε)*2^#V < #P ∧ (#P:ℝ) < (x+ε)*2^#V ∧
      ClassAverage.gap P < DenseLimit.target/2+ε

variable {x ε : ℝ}

lemma Realized.weak (h : Realized x) : Clusters x := by
  intro ε e m
  obtain ⟨V,P,g,_,_,p,_,l,u,v⟩ := h ε e m
  exact ⟨V,P,g.fit,g.closed,g.pass,p,l,u,v⟩

lemma supported (p : FullRows.Good V P) (m : 10 ≤ #P)
    (d : (#P:ℝ)=5/16*2^#V) : V ∈ P := by
  obtain ⟨U,u,g⟩ := top_row p.closed (by omega)
  have h := mem_powerset.mp (p.fit u)
  have a : 6 ≤ #U := counts p.closed p.pass U (by rwa [inter_eq_left.mpr g])
  have z := (four p.closed p.pass U (by omega)).1
  rw [inter_eq_left.mpr g] at z
  by_contra t
  have s : #U < #V := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨h,fun e => t (e ▸ u)⟩)
  have q : (2:ℝ)^(#U+1) ≤ 2^#V :=
    pow_le_pow_right₀ (by norm_num) s
  rw [pow_succ] at q
  linarith only [z,d,q,show 0 < (2:ℝ)^#V by positivity]

lemma many_columns {k s : ℕ} {m : ℝ} (l : 6 ≤ s) (h : k ≤ s) (p : 8/ε < k)
    (e : 0 < ε) (d : m=5/16*2^s) : (s:ℝ)+2 < ε*m := by
  have f : (s:ℝ) < ε*2^s/8 := by
    have q : 8 < ε*s := by
      rw [mul_comm]
      exact (div_lt_iff₀ e).mp (p.trans_le (by exact_mod_cast h))
    have t := mul_le_mul_of_nonneg_left (Avoidance.spare (t:=s) (by omega)) e.le
    linarith only [t,mul_lt_mul_of_pos_right q
      (show (0:ℝ) < s by exact_mod_cast (show 0 < s by omega))]
  rw [d]
  linarith only [f,show (6:ℝ) ≤ s by exact_mod_cast l]

theorem realize_first : Realized (5/16) := by
  intro ε e m
  obtain ⟨k,h⟩ := exists_nat_gt (8/ε)
  obtain ⟨V,P,g,_,l,d,_,u⟩ := DenseLimit.near 0 (2^k+m+10) e
  have b : 0 ≤ (2:ℕ)^k := Nat.zero_le _
  rw [density_first] at d u
  have a : 6 ≤ #V := counts g.closed g.pass V (by rw [inter_eq_left.mpr g.fit];omega)
  have t : k ≤ #V := by
    by_contra! w
    have p : #P ≤ 2^#V := (card_le_card g.fit).trans (card_powerset V).le
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) w.le
    omega
  have y : 0 < ε*(2:ℝ)^#V := by positivity
  refine ⟨V,P,g,supported g (by omega) d,a,by omega,many_columns a t h e d,
    by linarith only [d,y],by linarith only [d,y],?_⟩
  rw [shape,show (1:ℝ)/(5/16)=16/5 by norm_num] at u
  unfold DenseLimit.target
  linarith only [u]



omit [DecidableEq α] in
lemma high_top (V : Finset α) : High V {V} := by
  refine ⟨singleton_subset_iff.mpr (mem_powerset_self _),?_⟩
  intro X x Y y h
  rw [mem_singleton.mp x] at h
  exact mem_singleton.mpr (Subset.antisymm y h)

lemma add_one (g : FullRows.Good V P) (e : i ∉ V) (v : 6 ≤ #V) :
    FullRows.Good (insert i V) (stack i P {V}) ∧
    insert i V ∈ stack i P {V} ∧
    #(stack i P {V}) = #P+1 ∧
    AverageGap.mass (stack i P {V}) = AverageGap.mass P+#V+1 := by
  have b : 3*#({V}:CubeFamily α) < 2^#V := by
    rw [card_singleton]
    exact lt_of_lt_of_le (by decide : 3*1 < (2:ℕ)^6) (Nat.pow_le_pow_right (by decide) v)
  have a := high_top V
  refine ⟨g.adjoin e a b,mem_union_right _ (mem_image.mpr ⟨V,mem_singleton_self _,rfl⟩),?_,?_⟩
  · rw [stack_size e g.fit a.1,card_singleton]
  rw [mass_stack e g.fit a.1,card_singleton]
  simp [AverageGap.mass]

lemma append_error {s m w : ℝ} (p : 0 < m) (n : 0 ≤ w) (u : 0 < ε) (g : s+2 < ε*m) :
    (w+s+1)/(m+1)-lg (m+1)/2 < w/m-lg m/2+ε := by
  have h : lg m ≤ lg (m+1) := div_le_div_of_nonneg_right
    (log_le_log p (by linarith only)) ln.le
  have t : (w+s+1)/(m+1) < w/m+ε := by
    field_simp
    linarith only [mul_lt_mul_of_pos_right g p,n,p,mul_pos u p]
  linarith only [h,t]


theorem Realized.halve (a : Realized x) : Realized (x/2) := by
  intro ε e m
  obtain ⟨V,P,g,_,h,l,c,u,v,y⟩ := a (ε/2) (by positivity) (m+1)
  obtain ⟨i,t⟩ := V.exists_notMem
  obtain ⟨b,z,f,w⟩ := add_one g t h
  have n : (6:ℝ) ≤ #V := by exact_mod_cast h
  have p : 0 < (#P:ℝ) := by exact_mod_cast (show 0 < #P by omega)
  have r : (#P:ℝ) ≤ 2^#V := by exact_mod_cast (card_le_card g.fit).trans (card_powerset V).le
  have k := mul_le_mul_of_nonneg_left r e.le
  refine ⟨insert i V,stack i P {V},b,z,by rw [card_insert_of_notMem t];omega,by omega,?_⟩
  unfold ClassAverage.gap at y ⊢
  rw [card_insert_of_notMem t,f,w,pow_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  refine ⟨by linarith only [n,c,e],by linarith only [u,k,c,n],by linarith only [v,k,c,n],?_⟩
  have s : 0 ≤ AverageGap.mass P := by unfold AverageGap.mass;positivity
  linarith only [y,append_error p s (by positivity) c]



theorem realize (k : ℕ) : Realized (level k) := by
  induction k with
  | zero => rw [origin]; exact realize_first
  | succ k ih => rw [half]; exact ih.halve

theorem realize_zero : Realized 0 := by
  intro ε e m
  obtain ⟨k,g⟩ := small_level (show 0 < ε/2 by positivity)
  obtain ⟨V,P,p,v,t,u,a,b,c,d⟩ := realize k (ε/2) (by positivity) m
  have r : 0 < level k := by unfold level;positivity
  have h : 0 < (2:ℝ)^#V := by positivity
  refine ⟨V,P,p,v,t,u,?_,?_,?_,by linarith only [d,e]⟩
  · linarith only [a,show 0 ≤ (#V:ℝ) by positivity]
  · linarith only [mul_pos e h,show 0 ≤ (#P:ℝ) by positivity]
  linarith only [mul_lt_mul_of_pos_right g h,c]

theorem classification (s : Data ℕ) (x : ℝ) :
    Clusters x ↔ x = 0 ∨ ∃ k : ℕ, x = (5/16)/2^k := by
  refine ⟨fun h => h.list s,?_⟩
  rintro (rfl|⟨k,rfl⟩)
  · exact realize_zero.weak
  exact (realize k).weak

theorem active_classification (s : Data ℕ) (x : ℝ) :
    Realized x ↔ x = 0 ∨ ∃ k : ℕ, x = (5/16)/2^k := by
  refine ⟨fun h => h.weak.list s,?_⟩
  rintro (rfl|⟨k,rfl⟩)
  · exact realize_zero
  exact realize k

end Frankl.MeanStability
