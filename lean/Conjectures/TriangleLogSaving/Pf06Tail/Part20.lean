import Conjectures.TriangleLogSaving.Pf06Tail.Part19
import Conjectures.TriangleLogSaving.Pf06Tail.Part03
import Mathlib
import Conjectures.TriangleLogSaving.Pf06Tail.Part02

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k J m : ℕ} {α C γ : ℝ} {H D : Masks} {w : ℕ → ℝ}

def Separated (X m z : ℕ) (D : Masks) : Prop :=
  ∃ A ∈ (primes X).powersetCard m, ∃ B ∈ (primes X).powersetCard m,
    (∀ q ∈ A, q ≤ z) ∧ (∀ r ∈ B, z < r) ∧ (∀ U ∈ D, rawRead A U = rawRead B U) ∧
      ∃ f : ℕ → ℕ, Set.InjOn f A ∧ ∀ q ∈ A, f q ∈ B ∧
        ∀ U ∈ D, walsh (primeTable q) U = walsh (primeTable (f q)) U

theorem separated_of_cap {z : ℕ} (x : 2 ≤ X) (o : Valid X k)
    (s : ∀ U ∈ D, U ⊆ range k) (y : D.image oddPart ⊆ H)
    (c : m ≤ cap (tag H) (primes X) z) : Separated X m z D := by
  obtain ⟨A,u,B,v,e,g,h⟩ := pair_at _ _ c
  obtain ⟨f,i,a⟩ := fiber_match h
  have p : A ⊆ primes X := u.trans (filter_subset _ _)
  have q : B ⊆ primes X := v.trans (filter_subset _ _)
  have eq : A.image f = B := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun t b => (a t b).1) (by rw [card_image_of_injOn i,g,e])
  have j (r : ℕ) (b : r ∈ A) (U : Finset ℕ) (t : U ∈ D) :
      walsh (primeTable r) U = walsh (primeTable (f r)) U :=
    tag_read x o (p b) (q (a r b).1) (a r b).2 (s U t) (y (mem_image_of_mem _ t))
  refine ⟨A,mem_powersetCard.mpr ⟨p,e⟩,B,mem_powersetCard.mpr ⟨q,g⟩,
    fun _ b => (mem_filter.mp (u b)).2,fun _ b => lt_of_not_ge (mem_filter.mp (v b)).2,
    ?_,f,i,fun r b => ⟨(a r b).1,j r b⟩⟩
  intro U t
  rw [← eq,raw_eq,raw_eq,reading,reading,sum_image i]
  exact sum_congr rfl fun r b => j r b U t

theorem find_family (s : ∀ U ∈ D, U ⊆ range k) :
    ∃ H : Masks, Subspace (testPrimes k 8) H ∧ D.image oddPart ⊆ H ∧ H.card ≤ 2^D.card := by
  have y (V : Finset ℕ) (v : V ∈ D.image oddPart) : V ⊆ testPrimes k 8 := by
    obtain ⟨U,u,rfl⟩ := mem_image.mp v
    exact odd_sub (s _ u)
  obtain ⟨H,a,b,e⟩ := generate y
  exact ⟨H,a,b,e.trans (Nat.pow_le_pow_right (by decide) card_image_le)⟩

theorem Control.matches (h : Control X k α γ C w) (c : 0 < C) (a : 1/2 < α) (b : 0 < k)
    (p : 0 < J) (x : J ≤ X) (l : (J:ℝ) ≤ L X) (n : (X:ℝ) ≤ 8*size X*L X)
    (z : 192 * slabFactor α C ≤ J) (hx : 2 ≤ X) (o : Valid X k)
    (s : ∀ U ∈ D, U ⊆ range k) (d : (2:ℝ)^D.card * tiny γ X^2 ≤ 1) :
    ∃ r ∈ cuts X, ∀ m : ℕ, 12*J*m ≤ size X → Separated X m r D := by
  obtain ⟨H,v,u,g⟩ := find_family s
  have y : H.card * tiny γ X ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show (H.card:ℝ) ≤ 2^D.card by exact_mod_cast g)
      (sq_nonneg _)).trans d
  have t := v.peak_bound h c a b p x l n y z hx
  obtain ⟨r,m,e⟩ := exists_mem_eq_sup _ (cuts_ne X) (cap (tag H) (primes X))
  rw [peak,e] at t
  exact ⟨r,m,fun M i => separated_of_cap hx o s u
    (Nat.le_of_mul_le_mul_left (i.trans t) (by positivity))⟩

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {β γ : ℝ} {X k : ℕ} {D : Masks}

theorem range_allowance (v : β < γ) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, (d:ℝ) ≤ (L X)^β →
      (2:ℝ)^d * tiny γ X^2 ≤ 1 := by
  filter_upwards [good_logs,(saving_large (sub_pos.mpr v)).eventually (eventually_ge_atTop 2)]
    with X x e
  intro d b
  have q := x.2.1
  rw [rpow_def_of_pos q,mul_comm _ β] at b
  have j : (2:ℝ) * d ≤ saving γ X := by
    have p := mul_le_mul e b (Nat.cast_nonneg _) (show 0 ≤ saving (γ-β) X from (exp_pos _).le)
    exact p.trans_eq (by unfold saving;rw [← exp_add,show log (L X) = F X from rfl];congr 1;ring)
  rw [tiny,← log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp,log_one]
  push_cast
  have s : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith only [j,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) d)]

theorem parity_matching (g : 0 < β) (b : β < 1/2) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ D : Masks, (∀ U ∈ D, U ⊆ range (cols X t)) → (D.card:ℝ) ≤ (L X)^β →
        ∃ z ∈ cuts X, ∀ m : ℕ, M*m ≤ size X → Separated X m z D := by
  obtain ⟨γ,v,y⟩ := exists_between b
  obtain ⟨α,a,r⟩ := exists_between (show (1:ℝ)/2 < 1-γ by linarith)
  obtain ⟨C,c,h⟩ := prime_majorant (by linarith : 0 < α) (g.trans v) (by linarith)
  obtain ⟨J,j⟩ := exists_nat_gt (192 * slabFactor α C)
  have p : 0 < J := Nat.cast_pos.mp (lt_trans (mul_pos (by norm_num) (slabFactor_pos a C)) j)
  refine ⟨12*J,by positivity,?_⟩
  filter_upwards [h,range_allowance v,good_logs,eventually_size,
    eventually_ge_atTop J,L_top.eventually (eventually_ge_atTop (J:ℝ)),cols_pos,eventually_valid]
    with X h d x n i l k u
  intro t m e D s w
  obtain ⟨w',f⟩ := h t m e
  exact f.matches c a (k t m) p i l n.2.2.1 j.le x.1 (u t e) s (d _ w)

theorem parity_quota (g : 0 < β) (b : β < 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ D : Masks, (∀ U ∈ D, U ⊆ range (cols X t)) → (D.card:ℝ) ≤ (L X)^β →
        ∃ z ∈ cuts X, Separated X (quota X) z D := by
  obtain ⟨M,p,h⟩ := parity_matching g b
  filter_upwards [h,good_logs,L_top.eventually (eventually_ge_atTop (M:ℝ))] with X v x l
  intro t i j D s e
  obtain ⟨z,a,q⟩ := v t i j D s e
  have u : (quota X:ℝ)*L X ≤ size X := (le_div_iff₀ x.2.1).mp (Nat.floor_le (by
    have := x.2.1;positivity))
  have w : (M:ℝ)*quota X ≤ size X :=
    ((mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (quota X))).trans_eq (mul_comm _ _)).trans u
  exact ⟨z,a,q _ (by exact_mod_cast w)⟩

theorem Separated.gap {m z : ℕ} (v : Separated X m z D) :
    ∃ A ∈ (primes X).powersetCard m, ∃ B ∈ (primes X).powersetCard m,
      (∀ U ∈ D, rawRead A U = rawRead B U) ∧ |count A z - count B z| = m := by
  obtain ⟨A,u,B,h,s,d,e,_⟩ := v
  have q : lo A z = A := filter_true_of_mem s
  have r : lo B z = ∅ := filter_eq_empty_iff.mpr fun b a => not_le_of_gt (d b a)
  refine ⟨A,u,B,h,e,?_⟩
  rw [count,count,q,r,card_empty,Nat.cast_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg _),
    (mem_powersetCard.mp u).2]

theorem restricted_gap (g : 0 < β) (b : β < 1/2) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ D : Masks, (∀ U ∈ D, U ⊆ range (cols X t)) → (D.card:ℝ) ≤ (log X)^β →
        ∃ A ∈ (primes X).powersetCard (quota X), ∃ B ∈ (primes X).powersetCard (quota X),
          (∀ U ∈ D, rawRead A U = rawRead B U) ∧
          ∃ z ∈ cuts X, |count A z - count B z| = quota X := by
  filter_upwards [eventually_quota,parity_quota g b] with X p h
  refine ⟨p.1,?_⟩
  intro t i j D a e
  obtain ⟨z,u,v⟩ := h t i j D a e
  obtain ⟨A,y,B,q,eq,f⟩ := v.gap
  exact ⟨A,y,B,q,eq,z,u,f⟩

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06
open Finset Filter
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem freq_step (g : ℕ → V) (P : Finset ℕ) (v : V) (z : ℕ) :
    freq g (lo P (z+1)) v ≤ freq g (lo P z) v + 1 := by
  apply le_trans _ (card_insert_le (z+1) _)
  apply card_le_card
  intro a h
  obtain ⟨hp,e⟩ := mem_filter.mp h
  obtain ⟨ha,hu⟩ := mem_filter.mp hp
  exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
    mem_filter.mpr ⟨mem_filter.mpr ⟨ha,by omega⟩,e⟩)

omit [Fintype V] in

theorem freq_prefix (g : ℕ → V) {P : Finset ℕ} {X Y m : ℕ} {v : V}
    (hxy : X ≤ Y) (hp : P ⊆ Ioc X Y) (hm : m ≤ freq g P v) :
    ∃ z ∈ Icc X Y, freq g (lo P z) v = m := by
  have start : lo P X = ∅ := filter_eq_empty_iff.mpr fun _ h =>
    not_le.mpr (mem_Ioc.mp (hp h)).1
  have last : lo P Y = P := filter_true_of_mem fun _ h => (mem_Ioc.mp (hp h)).2
  let p (z : ℕ) := X ≤ z ∧ m ≤ freq g (lo P z) v
  have hy : p Y := ⟨hxy,by rw [last]; exact hm⟩
  have he : ∃ z, p z := ⟨Y,hy⟩
  let z := Nat.find he
  obtain ⟨hz,ht⟩ : p z := Nat.find_spec he
  refine ⟨z,mem_Icc.mpr ⟨hz,Nat.find_min' he hy⟩,le_antisymm ?_ ht⟩
  rcases hz.eq_or_lt with e|e
  · rw [← e,start]; simp [freq]
  · have l : ¬ p (z-1) := Nat.find_min he (show z-1 < z by omega)
    have h : freq g (lo P (z-1)) v < m := lt_of_not_ge fun u => l ⟨by omega,u⟩
    have a := freq_step g P v (z-1)
    rw [Nat.sub_add_cancel (by omega)] at a
    omega

theorem big_fiber (g : ℕ → V) {P : Finset ℕ} {X Y m : ℕ} {v : V}
    (hxy : X ≤ Y) (hp : P ⊆ Ioc X Y) (hm : 2*m ≤ freq g P v) :
    m ≤ peak g P (Icc X Y) := by
  obtain ⟨z,hz,e⟩ := freq_prefix g (v := v) (m := m) hxy hp (by omega)
  apply le_trans _ (le_sup (f := cap g P) hz)
  have := split_freq g P z v
  apply le_trans _ (single_le_sum_of_canonicallyOrdered (f := fun w =>
    min (freq g (lo P z) w) (freq g (hi P z) w)) (mem_univ v))
  omega

theorem pigeonhole_capacity (b : Table) {P : Finset ℕ} {X Y m k : ℕ}
    (hxy : X ≤ Y) (hp : P ⊆ Ioc X Y) (hm : 2^k * (2*m) ≤ P.card) :
    m ≤ peak (row b k) P (Icc X Y) := by
  have h : ∑ _ : Word k, 2*m ≤ ∑ v, freq (row b k) P v := by
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      smul_eq_mul,sum_freq]
    exact hm
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le univ_nonempty h
  exact big_fiber _ hxy hp hv

theorem eventually_full : ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∀ k : ℕ,
    (2 : ℝ)^(k+1) ≤ Real.log X → gap X k = quota X := by
  filter_upwards [eventually_size,eventually_quota] with X h hq
  refine ⟨hq.1,fun k hk => ?_⟩
  rw [gap_eq hq.2,min_eq_left]
  apply pigeonhole_capacity primeTable (by omega) (filter_subset Nat.Prime _)
  have hl : 0 < Real.log X := by linarith [h.2.1]
  have t : (quota X : ℝ) * Real.log X ≤ size X :=
    (le_div_iff₀ hl).mp (Nat.floor_le (by positivity : 0 ≤ (size X : ℝ)/Real.log X))
  have p := (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (quota X))).trans t
  rw [pow_succ] at p
  have u : (2 : ℝ)^k * (2 * quota X) ≤ size X := by nlinarith
  exact_mod_cast u

theorem full_fixed (k : ℕ) : ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ gap X k = quota X := by
  filter_upwards [eventually_full,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((2 : ℝ)^(k+1)))] with X h e
  exact ⟨h.1,h.2 k e⟩

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

abbrev Probe (k : ℕ) := ↥(range k).powerset
abbrev Draw (k d : ℕ) := Fin d → Probe k

def response (b : Table) (q : ℕ) (U : Finset ℕ) := decide (walsh (b q) U = -1)

def reportBits {k d : ℕ} (b : Table) (f : Draw k d) (q : ℕ) : Word d :=
  fun i => response b q (f i).val

variable {k d : ℕ}

theorem probe_card (k : ℕ) : Fintype.card (Probe k) = 2^k := by
  rw [Fintype.card_coe,card_powerset,card_range]

theorem draw_card (k d : ℕ) : Fintype.card (Draw k d) = (2^k)^d := by
  rw [Fintype.card_fun,probe_card,Fintype.card_fin]

theorem response_product (b : Table) (q r : ℕ) (U : Finset ℕ) :
    (if response b r U = response b q U then (2:ℤ) else 0) =
    1 + walsh (b q) U * walsh (b r) U := by
  simp only [response,walsh_parity]
  split_ifs <;> simp_all

theorem response_sum (b : Table) (q r k : ℕ) :
    (∑ u : Probe k, if response b r u.val = response b q u.val then (2:ℝ) else 0) =
      (2:ℝ)^k * (if row b k r = row b k q then 2 else 1) := by
  have e : (∑ u : Probe k, if response b r u.val = response b q u.val then (2:ℤ) else 0) =
      (2:ℤ)^k * (if row b k r = row b k q then 2 else 1) := by
    change (∑ u ∈ (range k).powerset.attach, if response b r u.val = response b q u.val then (2:ℤ) else 0) = _
    rw [sum_attach (range k).powerset (fun u => if response b r u = response b q u then (2:ℤ) else 0)]
    simp only [response_product,sum_add_distrib,sum_const,card_powerset,card_range,
      nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
    have z : (∑ u ∈ (range k).powerset, walsh (b q) u * walsh (b r) u) =
        if row b k q = row b k r then (2:ℤ)^k else 0 := by
      apply Eq.trans _ (walsh_kernel b q (row b k r))
      exact sum_congr rfl fun u h => by rw [walsh_ext b r (row b k r) rfl h]
    simp only [z,eq_comm (a := row b k q)]
    split <;> ring
  exact_mod_cast e

theorem draw_sum (b : Table) (q r k d : ℕ) :
    (∑ f : Draw k d, if reportBits b f r = reportBits b f q then (2:ℝ)^d else 0) =
      (Fintype.card (Draw k d):ℝ) *
        (1+((2:ℝ)^d-1)*(if row b k r = row b k q then 1 else 0)) := by
  let h (_ : Fin d) (u : Probe k) :=
    if response b r u.val = response b q u.val then (2:ℝ) else 0
  have v (f : Draw k d) : (∏ i, h i (f i)) =
      if reportBits b f r = reportBits b f q then (2:ℝ)^d else 0 := by
    simp only [h,Fintype.prod_ite_zero,prod_const,card_univ,Fintype.card_fin]
    simp only [funext_iff (f := reportBits b f r) (g := reportBits b f q),reportBits]
  simp_rw [← v]
  rw [← Fintype.prod_sum h]
  simp only [h,response_sum,prod_const,card_univ,Fintype.card_fin,draw_card,Nat.cast_pow,
    Nat.cast_ofNat,mul_pow]
  split <;> ring

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.GroupMass
open Finset
noncomputable section

def pos (x : ℝ) := max x 0
def neg (x : ℝ) := max (-x) 0

private theorem split (x : ℝ) : pos x - neg x = x ∧ pos x + neg x = |x| := by
  unfold pos neg
  rcases le_total 0 x with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
    simp
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
    simp

variable {ι κ : Type}

def mass (s : Finset ι) (F : ι → ℝ) := ∑ i ∈ s, neg (F i)

theorem identity (s : Finset ι) (F : ι → ℝ) :
    2 * mass s F = (∑ i ∈ s, |F i|) - ∑ i ∈ s, F i := by
  rw [mass,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by linarith [(split (F i)).1,(split (F i)).2]

theorem dual (s : Finset ι) (F : ι → ℝ) :
    IsGreatest {z | ∃ u : ι → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      z = ∑ i ∈ s, -(u i * F i)} (mass s F) := by
  constructor
  · refine ⟨fun i => if F i < 0 then 1 else 0, ?_, ?_⟩
    · intro i
      dsimp only
      split <;> simp
    · refine sum_congr rfl fun i _ => ?_
      dsimp only [neg]
      split
      · rename_i h
        rw [max_eq_left (by linarith)]
        ring
      · rename_i h
        rw [max_eq_right (by linarith)]
        ring
  · rintro _ ⟨u,h,rfl⟩
    refine sum_le_sum fun i _ => ?_
    obtain ⟨lo,hi⟩ := h i
    rcases le_total 0 (F i) with l|l
    · exact le_trans (neg_nonpos.mpr (mul_nonneg lo l)) (le_max_right _ _)
    · exact le_trans (by nlinarith : -(u i * F i) ≤ -F i) (le_max_left _ _)

theorem local_drop (s : Finset ι) (F : ι → ℝ) :
    mass s F - neg (∑ i ∈ s, F i) = min (∑ i ∈ s, pos (F i)) (mass s F) := by
  have e : (∑ i ∈ s, pos (F i)) - mass s F = ∑ i ∈ s, F i := by
    rw [mass,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (split (F i)).1
  unfold neg
  rw [← e]
  rcases le_total (∑ i ∈ s, pos (F i)) (mass s F) with h|h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

variable [DecidableEq κ] [Fintype κ]

def group (s : Finset ι) (g : ι → κ) (F : ι → ℝ) (j : κ) :=
  ∑ i ∈ s with g i = j, F i

theorem drop (s : Finset ι) (g : ι → κ) (F : ι → ℝ) :
    mass s F - mass univ (group s g F) =
      ∑ j, min (group s g (pos ∘ F) j) (group s g (neg ∘ F) j) := by
  have h : mass s F = ∑ j, mass (s.filter fun i => g i = j) F :=
    (sum_fiberwise s g (fun i => neg (F i))).symm
  rw [h, show mass univ (group s g F) = ∑ j, neg (group s g F j) from rfl, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => local_drop _ _

theorem contract (s : Finset ι) (g : ι → κ) (F : ι → ℝ) :
    mass univ (group s g F) ≤ mass s F := by
  rw [← sub_nonneg, drop]
  exact sum_nonneg fun _ _ => le_min (sum_nonneg fun _ _ => le_max_right _ _)
    (sum_nonneg fun _ _ => le_max_right _ _)

theorem gain (s : Finset ι) (g : ι → κ) (F : ι → ℝ) :
    (∑ i ∈ s, |F i|) - (∑ j, |group s g F j|) =
      2 * ∑ j, min (group s g (pos ∘ F) j) (group s g (neg ∘ F) j) := by
  rw [← drop]
  have h := identity univ (group s g F)
  rw [show ∑ j, group s g F j = ∑ i ∈ s, F i from sum_fiberwise s g F] at h
  linarith [identity s F]

theorem bounds (s : Finset ι) (g : ι → κ) (F : ι → ℝ) :
    |∑ i ∈ s, F i| ≤ (∑ j, |group s g F j|) ∧
      (∑ j, |group s g F j|) ≤ ∑ i ∈ s, |F i| := by
  constructor
  · exact (sum_fiberwise s g F) ▸ abs_sum_le_sum_abs (group s g F) univ
  · have h := gain s g F
    rw [← drop] at h
    linarith [contract s g F]

theorem cross (s : Finset ι) (F : ι → ℝ) [DecidableEq ι] :
    (∑ i ∈ s, F i)^2 = (∑ i ∈ s, (F i)^2) +
      ∑ i ∈ s, ∑ j ∈ s.erase i, F i * F j := by
  rw [sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, sq, add_comm, sum_erase_add _ _ hi]

end
end GoldbachResearchTail.GroupMass

namespace GoldbachResearchTail.Blocks
open Finset
variable {ι : Type} [DecidableEq ι] {A B : Finset ι} {a b k : ℕ}

omit [DecidableEq ι] in
private theorem take_n (s : Finset ι) (n : ℕ) (h : n ≤ s.card) :
    ∃ t ⊆ s, t.card = n := by
  obtain ⟨t,_,ht,e⟩ := exists_subsuperset_card_eq (empty_subset s) (by simp) h
  exact ⟨t,ht,e⟩

private theorem select (h : k ≤ a) (common : k ≤ (A ∩ B).card)
    (free : a-k ≤ (A \ B).card) : ∃ X ⊆ A, X.card = a ∧ (X ∩ B).card = k := by
  obtain ⟨U,hu,eu⟩ := take_n (A ∩ B) k common
  obtain ⟨V,hv,ev⟩ := take_n (A \ B) (a-k) free
  have dis : Disjoint U V := disjoint_left.mpr fun _ m l =>
    (mem_sdiff.mp (hv l)).2 (mem_inter.mp (hu m)).2
  refine ⟨U ∪ V, union_subset (hu.trans inter_subset_left) (hv.trans sdiff_subset), ?_, ?_⟩
  · rw [card_union_of_disjoint dis, eu, ev, Nat.add_sub_of_le h]
  · have eq : (U ∪ V) ∩ B = U := by
      ext i
      constructor
      · intro hi
        obtain ⟨m,l⟩ := mem_inter.mp hi
        exact (mem_union.mp m).resolve_right (fun v => (mem_sdiff.mp (hv v)).2 l)
      · intro hi
        exact mem_inter.mpr ⟨mem_union_left _ hi, (mem_inter.mp (hu hi)).2⟩
    rwa [eq]

theorem attainable (ha : a ≤ A.card) (hb : b ≤ B.card) :
    (∃ X ⊆ A, ∃ Y ⊆ B, X.card = a ∧ Y.card = b ∧ (X ∩ Y).card = k) ↔
      a+b-(A ∪ B).card ≤ k ∧ k ≤ min a (min b (A ∩ B).card) := by
  have h₁ := card_union_add_card_inter A B
  constructor
  · rintro ⟨X,hX,Y,hY,rfl,rfl,rfl⟩
    have h₂ := card_union_add_card_inter X Y
    have h₃ := card_le_card (union_subset_union hX hY)
    exact ⟨by omega,le_min (card_le_card inter_subset_left)
      (le_min (card_le_card inter_subset_right) (card_le_card (inter_subset_inter hX hY)))⟩
  · rintro ⟨lo,hi⟩
    let t := max k (a-(A \ B).card)
    have h₂ := card_sdiff_add_card_inter A B
    obtain ⟨X,hX,ex,hx⟩ := select (A := A) (B := B) (k := t) (a := a)
      (by unfold t; omega) (by unfold t; omega) (by unfold t; omega)
    rw [inter_comm] at hx
    have h₃ := card_sdiff_add_card_inter B X
    obtain ⟨Y,hY,ey,hy⟩ := select (A := B) (B := X) (k := k) (a := b)
      (by omega) (by unfold t at hx; omega) (by unfold t at hx; omega)
    exact ⟨X,hX,Y,hY,ex,ey,by rwa [inter_comm]⟩

theorem minimum (ha : a ≤ A.card) (hb : b ≤ B.card) :
    ∃ X ⊆ A, ∃ Y ⊆ B, X.card = a ∧ Y.card = b ∧ (X ∩ Y).card = a+b-(A ∪ B).card := by
  apply (attainable ha hb).mpr
  have := card_union_add_card_inter A B
  have := card_le_card (show A ⊆ A ∪ B from subset_union_left)
  have := card_le_card (show B ⊆ A ∪ B from subset_union_right)
  omega

theorem vacancies (P Q : Finset ι) (hp : P ⊆ A) (hq : Q ⊆ B) :
    P.card+Q.card-(A ∪ B).card = (P ∩ Q).card - ((A ∪ B) \ (P ∪ Q)).card := by
  have h := union_subset_union hp hq
  rw [card_sdiff_of_subset h]
  have := card_union_add_card_inter P Q
  have := card_le_card h
  omega

theorem capacities (ha : a ≤ A.card) (hb : b ≤ B.card) :
    a+b-(A ∪ B).card = (A ∩ B).card - ((A.card-a)+(B.card-b)) := by
  have := card_union_add_card_inter A B
  omega

omit [DecidableEq ι] in
theorem count (A B : Finset ι) (a b : ℕ) :
    (A.powersetCard a ×ˢ B.powersetCard b).card = A.card.choose a * B.card.choose b := by
  rw [card_product,card_powersetCard,card_powersetCard]

theorem simultaneous {J : Type} [Fintype J] (U V : J → Finset ι) (l r : J → ℕ)
    (hl : ∀ i, l i ≤ (U i).card) (hr : ∀ i, r i ≤ (V i).card) :
    ∃ X Y : J → Finset ι,
      (∀ i, X i ⊆ U i ∧ Y i ⊆ V i ∧ (X i).card = l i ∧ (Y i).card = r i) ∧
      (∑ i, (X i ∩ Y i).card) = ∑ i, (l i+r i-(U i ∪ V i).card) := by
  choose X hX Y hY h using fun i => minimum (hl i) (hr i)
  exact ⟨X,Y,fun i => ⟨hX i,hY i,(h i).1,(h i).2.1⟩,sum_congr rfl fun i _ => (h i).2.2⟩

theorem energy (A B : Finset ι) :
    3 * ((A \ B).card + (B \ A).card) +
      ((A \ B).card + (B \ A).card + 4*(A ∩ B).card) = 4 * (A ∪ B).card := by
  have := card_union_add_card_inter A B
  have := card_sdiff_add_card_inter A B
  have t := card_sdiff_add_card_inter B A
  rw [inter_comm] at t
  omega

theorem distance (P Q X Y : Finset ι) (p : P.card = X.card) (q : Q.card = Y.card) :
    2*((P ∩ Q).card - (X ∩ Y).card) ≤
      (P \ X).card + (X \ P).card + (Q \ Y).card + (Y \ Q).card := by
  have sub : P ∩ Q ⊆ X ∩ Y ∪ (P \ X) ∪ (Q \ Y) := by
    intro i hi
    simp only [mem_union,mem_inter,mem_sdiff] at *
    tauto
  have h := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (X ∩ Y) (P \ X)
  have a := card_sdiff_add_card_inter P X
  have b := card_sdiff_add_card_inter X P
  have c := card_sdiff_add_card_inter Q Y
  have d := card_sdiff_add_card_inter Y Q
  rw [inter_comm] at b d
  omega

theorem odd_lag (s : Finset ℕ) (two : 2 ∈ s) (one : 1 ∉ s) (zero : 0 ∉ s)
    (only : ∀ n ∈ s, n % 2 = 0 → n = 2) (d : ℕ) (hd : d % 2 = 1) :
    s.filter (fun n => n+d ∈ s) = if 2+d ∈ s then {2} else ∅ := by
  ext n
  by_cases e : n = 2
  · subst n
    split <;> simp_all
  · have ne : ¬(n ∈ s ∧ n+d ∈ s) := by
      rintro ⟨hn,h⟩
      have a := only n hn
      have b := only (n+d) h
      have : n ≠ 1 := by rintro rfl; contradiction
      have : n ≠ 0 := by rintro rfl; contradiction
      omega
    split <;> simp [e,ne]

end GoldbachResearchTail.Blocks

namespace GoldbachResearchTail.PF06
open Finset GroupMass
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

def side (z q : ℕ) : ℝ := if q ≤ z then 1 else -1

def imbalance (g : ℕ → V) (P : Finset ℕ) (z : ℕ) :=
  ∑ v, |(freq g (lo P z) v : ℝ) - freq g (hi P z) v|

omit [Fintype V] in
theorem side_sums (g : ℕ → V) (P : Finset ℕ) (z : ℕ) (v : V) :
    group P g (pos ∘ side z) v = (freq g (lo P z) v : ℝ) ∧
    group P g (neg ∘ side z) v = (freq g (hi P z) v : ℝ) ∧
    group P g (side z) v = (freq g (lo P z) v : ℝ) - freq g (hi P z) v := by
  have hp (q : ℕ) : (pos ∘ side z) q = if q ≤ z then (1 : ℝ) else 0 := by
    simp only [Function.comp_apply, pos, side]
    split <;> norm_num
  have hn (q : ℕ) : (neg ∘ side z) q = if ¬ q ≤ z then (1 : ℝ) else 0 := by
    by_cases h : q ≤ z <;> norm_num [neg, side, h]
  have plus : group P g (pos ∘ side z) v = (freq g (lo P z) v : ℝ) := by
    simp only [group, hp, sum_boole, freq, lo, filter_filter, and_comm]
  have minus : group P g (neg ∘ side z) v = (freq g (hi P z) v : ℝ) := by
    simp only [group, hn, sum_boole, freq, hi, filter_filter, and_comm]
  refine ⟨plus,minus,?_⟩
  rw [← plus, ← minus, group, group, group, ← sum_sub_distrib]
  exact sum_congr rfl fun q _ => by rw [hp,hn]; by_cases h : q ≤ z <;> simp [side,h]

theorem mass_formula (g : ℕ → V) (P : Finset ℕ) (z : ℕ) :
    (cap g P z : ℝ) = (P.card - imbalance g P z) / 2 := by
  have h := gain P g (side z)
  have h1 : ∑ q ∈ P, |side z q| = (P.card : ℝ) := by
    have hu (q : ℕ) : |side z q| = 1 := by unfold side; split <;> simp
    simp [hu]
  rw [h1] at h
  simp_rw [fun v => (side_sums g P z v).1, fun v => (side_sums g P z v).2.1,
    fun v => (side_sums g P z v).2.2] at h
  simp only [cap, Nat.cast_sum, Nat.cast_min, imbalance]
  linarith

theorem quota_interval (C : Finset ℕ) (z : ℕ) {a t : ℕ} (ha : a ≤ C.card) :
    (∃ R ⊆ C, R.card = a ∧ (lo R z).card = t) ↔
      a - (hi C z).card ≤ t ∧ t ≤ min a (lo C z).card := by
  have sub : lo C z ⊆ C := filter_subset _ _
  have e (R : Finset ℕ) (h : R ⊆ C) : R ∩ lo C z = lo R z := by
    ext q
    simp only [mem_inter, lo, mem_filter]
    exact ⟨fun a => ⟨a.1,a.2.2⟩, fun a => ⟨a.1,h a.1,a.2⟩⟩
  have test := Blocks.attainable (A := C) (B := lo C z) (a := a)
    (b := (lo C z).card) (k := t) ha le_rfl
  rw [union_eq_left.mpr sub, inter_eq_right.mpr sub, min_self] at test
  have sp := split_card C z
  constructor
  · rintro ⟨R,hR,ra,rt⟩
    have u := test.mp ⟨R,hR,lo C z,Subset.rfl,ra,rfl,by rw [e R hR,rt]⟩
    omega
  · intro h
    obtain ⟨R,hR,Y,hY,ra,yc,ct⟩ := test.mpr (by omega)
    have y : Y = lo C z := eq_of_subset_of_card_le hY yc.ge
    rw [y,e R hR] at ct
    exact ⟨R,hR,ra,ct⟩

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

open GroupMass

variable {V : Type} [DecidableEq V] [Fintype V]

def squareSum (g : ℕ → V) (P : Finset ℕ) (a : ℕ → ℝ) :=
  ∑ v, (group P g a v)^2

theorem square_pairs (g : ℕ → V) (P : Finset ℕ) (a : ℕ → ℝ) :
    squareSum g P a = ∑ q ∈ P, ∑ r ∈ P, a q * a r * (if g r = g q then 1 else 0) := by
  rw [← sum_fiberwise P g]
  refine sum_congr rfl fun v _ => ?_
  rw [group,sq,sum_mul]
  refine sum_congr rfl fun q u => ?_
  rw [mul_sum,(mem_filter.mp u).2,sum_filter]
  simp only [mul_ite,mul_one,mul_zero]

theorem square_bound (g : ℕ → V) (P : Finset ℕ) (z : ℕ) :
    squareSum g P (side z) ≤ edges g P P := by
  rw [square_pairs,edges_fiber,Nat.cast_sum]
  refine sum_le_sum fun q _ => ?_
  rw [freq,← sum_boole]
  refine sum_le_sum fun r _ => ?_
  unfold side
  split_ifs <;> norm_num

theorem imbalance_bound (g : ℕ → V) (P : Finset ℕ) (z : ℕ) :
    (imbalance g P z)^2 ≤ Fintype.card V * squareSum g P (side z) := by
  have t := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1:ℝ))
    (fun v => |group P g (side z) v|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs,card_univ] at t
  unfold squareSum imbalance
  simpa only [fun v => (side_sums g P z v).2.2] using t

theorem square_draws (b : Table) (P : Finset ℕ) (a : ℕ → ℝ) (k d : ℕ) :
    (∑ f : Draw k d, (2:ℝ)^d * squareSum (reportBits b f) P a) =
      (Fintype.card (Draw k d):ℝ) * ((∑ q ∈ P, a q)^2 +
        ((2:ℝ)^d-1)*squareSum (row b k) P a) := by
  rw [sq,sum_mul_sum]
  simp only [square_pairs,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  have u (f : Draw k d) : (2:ℝ)^d * (a q * a r *
      (if reportBits b f r = reportBits b f q then 1 else 0)) =
      a q * a r * (if reportBits b f r = reportBits b f q then (2:ℝ)^d else 0) := by
    split <;> ring
  simp_rw [u,← mul_sum,draw_sum]
  ring

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X z k d : ℕ} {η : ℝ}

def failures (X z k d : ℕ) (η : ℝ) := (univ : Finset (Draw k d)).filter fun f =>
  2 * (cap (reportBits primeTable f) (primes X) z:ℝ) < (1-η)*size X

theorem median_cut (X : ℕ) : ∃ z ∈ cuts X, (∑ q ∈ primes X, side z q)^2 ≤ 1 := by
  let P := primes X
  have h : P.card/2 ≤ freq (fun _ => ()) P () := by simp [freq];omega
  obtain ⟨z,a,e⟩ := freq_prefix (X := X) (Y := 2*X) (fun _ => ())
    (by omega) (P := P) (filter_subset _ _) h
  have b : (lo P z).card = P.card/2 := by simpa only [freq,filter_true] using e
  have v := split_card P z
  have i : (∑ q ∈ P, side z q) = (↑(lo P z).card:ℝ) - (hi P z).card := by
    have j := (side_sums (fun _ => ()) P z ()).2.2
    simpa [GroupMass.group,freq] using j
  refine ⟨z,a,?_⟩
  change (∑ q ∈ P, side z q)^2 ≤ 1
  rw [i]
  have y : ((lo P z).card:ℝ) ≤ (hi P z).card := by
    exact_mod_cast (show (lo P z).card ≤ (hi P z).card by omega)
  have w : ((hi P z).card:ℝ) ≤ (lo P z).card + 1 := by
    exact_mod_cast (show (hi P z).card ≤ (lo P z).card + 1 by omega)
  nlinarith

theorem total_deficit (x : 0 < size X) (h : (∑ q ∈ primes X, side z q)^2 ≤ 1) (k d : ℕ) :
    (∑ f : Draw k d, (imbalance (reportBits primeTable f) (primes X) z)^2) ≤
      (Fintype.card (Draw k d):ℝ) * ((2:ℝ)^d * (size X + (pairs X k:ℝ))) := by
  have c : Fintype.card (Word d) = 2^d := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have v (f : Draw k d) (_ : f ∈ univ) := imbalance_bound (reportBits primeTable f) (primes X) z
  apply (sum_le_sum v).trans
  simp only [c,Nat.cast_pow,Nat.cast_ofNat]
  rw [square_draws]
  have p := square_bound (row primeTable k) (primes X) z
  rw [edges_diag,Nat.cast_add] at p
  change squareSum _ _ _ ≤ (size X:ℝ) + pairs X k at p
  have s : (1:ℝ) ≤ size X := by exact_mod_cast x
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [h,s,Nat.cast_nonneg (α := ℝ) (pairs X k),mul_le_mul_of_nonneg_left p
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d)))]

theorem failure_bound (x : 0 < size X) (h : (∑ q ∈ primes X, side z q)^2 ≤ 1)
    (p : 0 ≤ η) (k d : ℕ) :
    (failures X z k d η).card * (η*size X)^2 ≤
      (Fintype.card (Draw k d):ℝ) * ((2:ℝ)^d * (size X + (pairs X k:ℝ))) := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (total_deficit x h k d)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show failures X z k d η ⊆ univ from subset_univ _) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun f u => pow_le_pow_left₀ (by positivity) ?_ 2
  have b := (mem_filter.mp u).2
  rw [mass_formula] at b
  change η * (primes X).card ≤ _
  unfold size at b
  linarith

theorem draw_tail {b e v : ℝ} (x : 0 < size X) (h : (∑ q ∈ primes X, side z q)^2 ≤ 1)
    (w : ((size X:ℝ) + pairs X k) * exp b ≤ (size X:ℝ)^2)
    (i : d*log 2 + 2*e + v ≤ b) :
    (failures X z k d (exp (-e))).card * exp v ≤ Fintype.card (Draw k d) := by
  have u : (2:ℝ)^d * exp (2*e+v) ≤ exp b := by
    rw [← exp_log (by positivity : 0 < (2:ℝ)^d),log_pow,← exp_add,exp_le_exp]
    linarith
  have p := (mul_le_mul_of_nonneg_left u (show 0 ≤ (size X:ℝ)+pairs X k by positivity)).trans w
  have t := failure_bound x h (exp_pos (-e)).le k d
  have m := mul_le_mul_of_nonneg_right t (exp_pos (2*e+v)).le
  have j : exp (-e)^2 * exp (2*e+v) = exp v := by
    rw [← exp_nat_mul,← exp_add];push_cast;congr 1;ring
  rw [mul_pow,show (failures X z k d (exp (-e))).card * (exp (-e)^2*(size X:ℝ)^2) *
      exp (2*e+v) = (failures X z k d (exp (-e))).card *
        (exp (-e)^2*exp (2*e+v))*(size X:ℝ)^2 by ring,j] at m
  apply le_of_mul_le_mul_right _ (show 0 < (size X:ℝ)^2 by positivity)
  linarith only [m,mul_le_mul_of_nonneg_left p
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Draw k d)))]

end
end GoldbachResearchTail.PF06.Balance
