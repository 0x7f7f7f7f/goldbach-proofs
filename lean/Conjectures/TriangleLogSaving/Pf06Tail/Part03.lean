import Conjectures.TriangleLogSaving.Pf06Tail.Part02
import Mathlib.NumberTheory.SumPrimeReciprocals

namespace GoldbachResearchTail.PF06
open Finset Filter
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

def edges (g : ℕ → V) (A B : Finset ℕ) : ℕ :=
  ∑ v, freq g A v * freq g B v

def off (g : ℕ → V) (P : Finset ℕ) : ℕ :=
  ∑ v, freq g P v * (freq g P v - 1)

def extra (g : ℕ → V) (A B : Finset ℕ) : ℕ :=
  ∑ v, freq g A v * freq g B v * (freq g A v + freq g B v - 2)

theorem edges_fiber (g : ℕ → V) (A B : Finset ℕ) :
    edges g A B = ∑ q ∈ A, freq g B (g q) := by
  rw [← sum_fiberwise A g]
  refine sum_congr rfl fun v _ => ?_
  simp only [freq, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]

theorem edges_diag (g : ℕ → V) (P : Finset ℕ) :
    edges g P P = P.card + off g P := by
  rw [← sum_freq g P, off, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  cases freq g P v <;> simp
  ring

theorem edges_anti {V' : Type} [DecidableEq V'] [Fintype V']
    {g : ℕ → V} {g' : ℕ → V'} (A B : Finset ℕ)
    (h : ∀ a b, g' a = g' b → g a = g b) : edges g' A B ≤ edges g A B := by
  rw [edges_fiber, edges_fiber]
  refine sum_le_sum fun q _ => card_le_card ?_
  exact fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, h _ _ (mem_filter.mp hr).2⟩

theorem off_anti (b : Table) (P : Finset ℕ) : Antitone (fun k => off (row b k) P) := by
  intro i k hik
  have h : edges (row b k) P P ≤ edges (row b i) P P := by
    apply edges_anti
    intro a c e
    funext j
    exact congrFun e ⟨j, j.isLt.trans_le hik⟩
  rw [edges_diag, edges_diag] at h
  exact Nat.le_of_add_le_add_left h

theorem edges_walsh (b : Table) (A B : Finset ℕ) (k : ℕ) :
    ∑ u ∈ (range k).powerset, reading b A u * reading b B u =
      (2 : ℤ) ^ k * edges (row b k) A B := by
  rw [edges_fiber, Nat.cast_sum, mul_sum]
  simp only [reading, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← walsh_inverse b B]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_comm, walsh_ext b q (row b k q) rfl hu]
  rfl

theorem edges_jacobi {X k : ℕ} (ok : Valid X k) {A B : Finset ℕ}
    (ha : A ⊆ primes X) (hb : B ⊆ primes X) :
    ∑ u ∈ (range k).powerset, (∑ q ∈ A, jacobiSym (maskValue u) q) *
      (∑ r ∈ B, jacobiSym (maskValue u) r) =
      (2 : ℤ) ^ k * edges (row primeTable k) A B := by
  rw [← edges_walsh]
  exact sum_congr rfl fun u hu => by rw [reading_eq ok ha hu, reading_eq ok hb hu]

theorem edges_pass {X k : ℕ} (ok : Valid X k) {A B : Finset ℕ}
    (ha : A ⊆ primes X) (hb : B ⊆ primes X) :
    edges (row primeTable k) A B =
      ∑ q ∈ A, (B.filter fun r => passes k (q*r)).card := by
  rw [edges_fiber]
  refine sum_congr rfl fun q hq => congrArg card ?_
  exact filter_congr fun r hr => eq_comm.trans (row_eq_iff ok (ha hq) (hb hr))

theorem cap_le_edges (g : ℕ → V) (P : Finset ℕ) (z : ℕ) :
    cap g P z ≤ edges g (lo P z) (hi P z) := by
  refine sum_le_sum fun v _ => ?_
  generalize freq g (lo P z) v = a
  generalize freq g (hi P z) v = b
  rcases Nat.eq_zero_or_pos b with e|e
  · simp [e]
  · exact (min_le_left _ _).trans (Nat.le_mul_of_pos_right _ e)

theorem twice_edges_le_off (g : ℕ → V) (P : Finset ℕ) (z : ℕ) :
    2 * edges g (lo P z) (hi P z) ≤ off g P := by
  rw [edges, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← split_freq g P z]
  generalize freq g (lo P z) v = a
  generalize freq g (hi P z) v = b
  cases a <;> cases b <;> simp
  nlinarith

theorem twice_peak_le_off (g : ℕ → V) (P I : Finset ℕ) :
    2 * peak g P I ≤ off g P := by
  rw [mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  apply Finset.sup_le
  intro z _
  apply (cap_le_edges g P z).trans
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), mul_comm]
  exact twice_edges_le_off g P z

private theorem two_min (a b : ℕ) :
    2 * (a*b) ≤ 2 * min a b + a*b*(a+b-2) := by
  by_cases h : 4 ≤ a+b
  · exact le_add_left (by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega))
  · have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> decide

theorem edges_le_cap_extra (g : ℕ → V) (P : Finset ℕ) (z : ℕ) :
    2 * edges g (lo P z) (hi P z) ≤
      2 * cap g P z + extra g (lo P z) (hi P z) := by
  rw [edges, cap, extra, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => two_min _ _

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset Filter
noncomputable section

theorem size_log_upper {X : ℕ} (hx : 0 < X) :
    (size X : ℝ) * Real.log X ≤ 8 * X := by
  have hb : X ^ size X ≤ 4 ^ (2*X) := calc
    _ = ∏ _p ∈ primes X, X := by rw [prod_const]; rfl
    _ ≤ ∏ p ∈ primes X, p :=
      prod_le_prod fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).1.le
    _ ≤ primorial (2*X) := by
      apply prod_le_prod_of_subset_of_one_le
      · exact fun p h => mem_filter.mpr ⟨mem_range.mpr
          (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp h).1).2),(mem_filter.mp h).2⟩
      · exact fun p h _ => (mem_filter.mp h).2.pos
    _ ≤ _ := primorial_le_four_pow _
  have hb' : (X : ℝ) ^ size X ≤ 4 ^ (2*X) := by exact_mod_cast hb
  have t := Real.log_le_log (by positivity) hb'
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at t
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

def center (X : ℕ) := ⌊Real.log X / Real.log 2⌋₊

theorem center_eq (X : ℕ) (hx : 0 < X) : center X = Nat.log 2 X := by
  have l2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl : (2 : ℝ) ^ Nat.log 2 X ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have hu : (X : ℝ) < 2 ^ (Nat.log 2 X + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have t := Real.log_le_log (by positivity) hl
  have u := Real.log_lt_log (by positivity) hu
  rw [Real.log_pow] at t
  rw [Real.log_pow] at u
  exact Nat.floor_eq_iff (div_nonneg (Real.log_nonneg (by exact_mod_cast hx)) l2.le) |>.mpr
    ⟨(le_div_iff₀ l2).mpr t, (div_lt_iff₀ l2).mpr (by push_cast at u; exact u)⟩

theorem loglog_grows {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun X : ℕ => δ * Real.log (Real.log X)) atTop atTop :=
  (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).const_mul_atTop hδ

theorem eventually_window {δ : ℝ} (hδ : 0 < δ) (s : ℕ) :
    ∀ᶠ X : ℕ in atTop, cols X (1-δ) + s ≤ center X ∧
      center X + s ≤ cols X (1+δ) := by
  have l2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  filter_upwards [eventually_size, (loglog_grows hδ).eventually
    (eventually_ge_atTop (Real.log 8 + s * Real.log 2)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((s : ℝ) * Real.log 2))] with X h hδX hs
  obtain ⟨hx,hL,hn,h10⟩ := h
  have xp : 0 < X := by omega
  have pl : 0 < Real.log X := by linarith
  have pn : 0 < (size X : ℝ) := by linarith
  have a := Real.log_le_log (by positivity) hn
  have b := Real.log_le_log (by positivity) (size_log_upper xp)
  rw [Real.log_mul (by positivity) pl.ne', Real.log_mul (by norm_num) pn.ne'] at a
  rw [Real.log_mul pn.ne' pl.ne', Real.log_mul (by norm_num) (by positivity)] at b
  change (s : ℝ) * Real.log 2 ≤ Real.log X at hs
  change Real.log 8 + s * Real.log 2 ≤ δ * Real.log (Real.log X) at hδX
  have hs' := (le_div_iff₀ l2).mpr hs
  unfold center cols
  constructor
  · have red : ⌊(Real.log (size X) + (1-δ) * Real.log (Real.log X)) / Real.log 2⌋₊ ≤
        ⌊Real.log X / Real.log 2 - s⌋₊ := by
      apply Nat.floor_mono
      apply (div_le_iff₀ l2).mpr
      rw [sub_mul _ _ (Real.log 2), div_mul_cancel₀ _ l2.ne']
      linarith
    have eq := Nat.floor_add_natCast (sub_nonneg.mpr hs') s
    rw [sub_add_cancel] at eq
    rw [eq]
    exact Nat.add_le_add_right red s
  · rw [← Nat.floor_add_natCast (div_nonneg pl.le l2.le)]
    apply Nat.floor_mono
    apply (le_div_iff₀ l2).mpr
    rw [add_mul, div_mul_cancel₀ _ l2.ne']
    linarith

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset Filter
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

theorem twice_cap_le_card (g : ℕ → V) (P : Finset ℕ) (z : ℕ) :
    2 * cap g P z ≤ P.card := by
  rw [cap, mul_sum, ← sum_freq g P]
  refine sum_le_sum fun v _ => ?_
  rw [← split_freq g P z]
  omega

theorem peak_antitone (b : Table) (P I : Finset ℕ) (hne : I.Nonempty) :
    Antitone (fun k => peak (row b k) P I) := by
  have e (k : ℕ) : maximumGap b P I (P.card / 2) k = peak (row b k) P I := by
    apply min_eq_right
    obtain ⟨z,_,hz⟩ := exists_mem_eq_sup I hne (cap (row b k) P)
    rw [peak, hz]
    have := twice_cap_le_card (row b k) P z
    omega
  intro i k hik
  dsimp only
  rw [← e, ← e]
  exact maximum_antitone b P I (by omega) hne hik

theorem capacity_antitone (X : ℕ) : Antitone (capacity X) :=
  peak_antitone primeTable (primes X) (cuts X) (cuts_ne X)

private theorem factor_pair (a b : ℕ) :
    a*b ≤ min a b * (1 + (a+b-2)) := by
  rcases Nat.eq_zero_or_pos a with h|h
  · simp [h]
  rcases Nat.eq_zero_or_pos b with h'|h'
  · simp [h']
  rcases le_total a b with e|e
  · rw [min_eq_left e]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [min_eq_right e, mul_comm a]
    exact Nat.mul_le_mul_left _ (by omega)

theorem edges_sq_le (g : ℕ → V) (P : Finset ℕ) (z : ℕ) :
    (edges g (lo P z) (hi P z))^2 ≤
      cap g P z * (edges g (lo P z) (hi P z) + extra g (lo P z) (hi P z)) := by
  let a := freq g (lo P z)
  let b := freq g (hi P z)
  let c (v : V) := min (a v) (b v)
  let d (v : V) := a v*b v + a v*b v*(a v+b v-2)
  let u (v : V) := Real.sqrt (c v)
  let w (v : V) := Real.sqrt (d v)
  have h (v : V) : ((a v*b v : ℕ) : ℝ) ≤ u v * w v := by
    have e : (a v*b v)^2 ≤ c v * d v := calc
      _ ≤ c v * (1 + (a v+b v-2)) * (a v*b v) := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (factor_pair _ _)
      _ = _ := by unfold d; ring
    unfold u w
    rw [← Real.sqrt_mul (by positivity)]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast e)
  have f : ∑ v, ((a v*b v : ℕ) : ℝ) ≤ ∑ v, u v * w v := sum_le_sum fun v _ => h v
  have t := (pow_le_pow_left₀ (by positivity) f 2).trans (sum_mul_sq_le_sq_mul_sq univ u w)
  simp only [u,w,Real.sq_sqrt (Nat.cast_nonneg _), ← Nat.cast_sum] at t
  unfold cap edges extra
  rw [← sum_add_distrib]
  exact_mod_cast t

def pairs (X k : ℕ) := off (row primeTable k) (primes X)
def cross (X k z : ℕ) := edges (row primeTable k) (lo (primes X) z) (hi (primes X) z)
def triples (X k z : ℕ) := extra (row primeTable k) (lo (primes X) z) (hi (primes X) z)

def TailBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : ℕ, ∀ᶠ X : ℕ in atTop,
    (pairs X (center X + s) : ℝ) < ε * quota X

def SplitBound : Prop :=
  ∃ (s : ℕ) (c B : ℝ), 0 < c ∧ 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
    ∃ z ∈ cuts X, let k := center X - s
      c * quota X ≤ (cross X k z : ℝ) ∧ (triples X k z : ℝ) ≤ B * cross X k z

theorem upper_of_tail (h : TailBound) {δ : ℝ} (hd : 0 < δ) : Upper δ := by
  intro ε he
  obtain ⟨s,hs⟩ := h ε he
  filter_upwards [hs,eventually_window hd s] with X hX hW
  have h1 := capacity_antitone X hW.2
  have h2 : 2 * capacity X (center X + s) ≤ pairs X (center X + s) :=
    twice_peak_le_off _ _ _
  exact lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hX

theorem cross_le_capacity {X k z : ℕ} (hz : z ∈ cuts X) {B : ℝ} (hB : 0 ≤ B)
    (ht : (triples X k z : ℝ) ≤ B * cross X k z) :
    (cross X k z : ℝ) ≤ (1+B) * capacity X k := by
  have ca : cap (row primeTable k) (primes X) z ≤ capacity X k := le_sup hz
  have h : (cross X k z)^2 ≤ capacity X k * (cross X k z + triples X k z) :=
    (edges_sq_le _ _ _).trans (Nat.mul_le_mul_right _ ca)
  have u : (cross X k z : ℝ)^2 ≤ (capacity X k : ℝ) * (cross X k z + triples X k z : ℝ) :=
    by exact_mod_cast h
  rcases Nat.eq_zero_or_pos (cross X k z) with e|e
  · rw [e,Nat.cast_zero] at ht ⊢
    positivity
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr e : (0 : ℝ) < cross X k z)
    nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (capacity X k))]

theorem lower_of_split (h : SplitBound) {δ : ℝ} (hd : 0 < δ) : Lower δ := by
  obtain ⟨s,c,B,hc,hB,hs⟩ := h
  refine ⟨c/(1+B),by positivity,?_⟩
  filter_upwards [hs,eventually_window hd s] with X hX hW
  obtain ⟨z,hz,hm,ht⟩ := hX
  have t : center X - s ≥ cols X (1-δ) := by omega
  apply le_trans _ (Nat.cast_le.mpr (capacity_antitone X t))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (1+B)]
  exact hm.trans (cross_le_capacity hz hB ht)

theorem target_of_counts (ht : TailBound) (hs : SplitBound) : Target :=
  target_iff.mpr fun _ hd _ => ⟨upper_of_tail ht hd, lower_of_split hs hd⟩

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

def strip (g : ℕ → V) (P : Finset ℕ) (d : V → ℕ) (W : ℕ) :=
  P.filter fun a => d (g a) < a ∧ a ≤ d (g a) + W

def share (g : ℕ → V) (P : Finset ℕ) (v : V) (z : ℕ) :=
  min (freq g (lo P z) v) (freq g (hi P z) v)

omit [Fintype V] in
theorem median_block (g : ℕ → V) {P : Finset ℕ} {X W : ℕ}
    (hp : P ⊆ Ioc X (2*X)) (hw : 0 < W) (v : V) :
    ∃ i : ℕ, i ≤ X/W ∧
      2 * freq g (lo P (X+i*W)) v ≤ freq g P v ∧
      freq g P v ≤ 2 * freq g (lo P (X+(i+1)*W)) v := by
  let p (i : ℕ) := freq g P v ≤ 2 * freq g (lo P (X+(i+1)*W)) v
  have last : p (X/W) := by
    have a := Nat.lt_mul_div_succ X hw
    rw [mul_comm W] at a
    have e : lo P (X+(X/W+1)*W) = P := filter_true_of_mem fun _ h =>
      (mem_Ioc.mp (hp h)).2.trans (by omega)
    unfold p
    rw [e]
    omega
  have he : ∃ i, p i := ⟨_,last⟩
  let i := Nat.find he
  refine ⟨i,Nat.find_min' he last,?_,Nat.find_spec he⟩
  by_cases hz : i = 0
  · have e : lo P X = ∅ := filter_eq_empty_iff.mpr fun _ h => not_le.mpr (mem_Ioc.mp (hp h)).1
    simp [hz,e,freq]
  · have t : ¬p (i-1) := Nat.find_min he (show i-1 < i by omega)
    unfold p at t
    rw [Nat.sub_add_cancel (by omega)] at t
    omega

omit [Fintype V] in
theorem strip_cover (g : ℕ → V) (P : Finset ℕ) (d : V → ℕ) (W : ℕ) (v : V) :
    freq g P v ≤ freq g (strip g P d W) v + freq g (lo P (d v)) v +
      freq g (hi P (d v + W)) v := by
  unfold freq
  refine le_trans ?_ (Nat.add_le_add_right (card_union_le _ _) _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro a h
  obtain ⟨ha,e⟩ := mem_filter.mp h
  by_cases b : a ≤ d v + W
  · apply mem_union.mpr
    left
    by_cases c : a ≤ d v
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,c⟩,e⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr
        ⟨mem_filter.mpr ⟨ha,by rw [e]; exact ⟨lt_of_not_ge c,b⟩⟩,e⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,b⟩,e⟩))

theorem median_cover (g : ℕ → V) {P : Finset ℕ} {X W : ℕ}
    (hp : P ⊆ Ioc X (2*X)) (hw : 0 < W) :
    ∃ d : V → ℕ, P.card ≤ (strip g P d W).card +
      2 * (X/W+2) * peak g P (cuts X) := by
  choose i bound left right using (median_block g hp hw)
  let z (j : ℕ) := X+j*W
  let d (v : V) := z (i v)
  let T := range (X/W+2)
  have point (v : V) : freq g P v ≤ freq g (strip g P d W) v +
      2 * ∑ j ∈ T, share g P v (z j) := by
    have a : i v ∈ T := mem_range.mpr (by have := bound v; omega)
    have b : i v+1 ∈ T := mem_range.mpr (by have := bound v; omega)
    have l := single_le_sum_of_canonicallyOrdered (f := fun j => share g P v (z j)) a
    have r := single_le_sum_of_canonicallyOrdered (f := fun j => share g P v (z j)) b
    have l' : 2*freq g (lo P (d v)) v ≤ freq g P v := left v
    have e : z (i v+1) = d v + W := by unfold d z; ring
    have r' : freq g P v ≤ 2*freq g (lo P (d v+W)) v := by rw [← e]; exact right v
    change share g P v (d v) ≤ _ at l
    rw [e] at r
    unfold share at l r ⊢
    have := split_freq g P (d v) v
    have := split_freq g P (d v+W) v
    have := strip_cover g P d W v
    omega
  refine ⟨d,?_⟩
  have s := sum_le_sum (s := univ) (fun v _ => point v)
  rw [sum_freq,sum_add_distrib,sum_freq,← mul_sum,sum_comm] at s
  have each (j : ℕ) : ∑ v, share g P v (z j) ≤ peak g P (cuts X) := by
    change cap g P (z j) ≤ _
    by_cases e : z j ≤ 2*X
    · exact le_sup (f := cap g P) (s := cuts X)
        (mem_Icc.mpr ⟨Nat.le_add_right _ _,e⟩)
    · have a : hi P (z j) = ∅ := filter_eq_empty_iff.mpr fun _ h c =>
        c ((mem_Ioc.mp (hp h)).2.trans (by omega))
      simp [a,cap,freq]
  have t := sum_le_sum (s := T) (fun j _ => each j)
  rw [sum_const,nsmul_eq_mul,show T.card = X/W+2 by exact card_range _] at t
  rw [mul_assoc 2]
  exact s.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 t) _)

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset
noncomputable section

abbrev Signs := ℕ → ℕ → ℝ

def Binary (b : Signs) (T : Finset ℕ) := ∀ p ∈ T, ∀ x, b p x = 1 ∨ b p x = -1

def label (b : Signs) (T : Finset ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact T.filter fun p => b p x = -1

def signal (b : Signs) (U : Finset ℕ) (x : ℕ) := ∏ p ∈ U, b p x

def Flat (b : Signs) (T : Finset ℕ) (X : ℕ) (E : ℝ) : Prop :=
  ∀ U ⊆ T, ∀ a J : ℕ, a+J ≤ 2*X →
    |(∑ x ∈ Ico a (a+J), signal b U x) - ∑ x ∈ range J, signal b U x| ≤ E

theorem label_mem (b : Signs) (T : Finset ℕ) (x : ℕ) : label b T x ∈ T.powerset :=
  mem_powerset.mpr (filter_subset _ _)

theorem label_iff {b : Signs} {T : Finset ℕ} (hb : Binary b T) (x y : ℕ) :
    label b T x = label b T y ↔ ∀ p ∈ T, b p x = b p y := by
  constructor
  · intro e p hp
    have t : p ∈ label b T x ↔ p ∈ label b T y := by rw [e]
    simp only [label,mem_filter,hp,true_and] at t
    rcases hb p hp x with h|h <;> rcases hb p hp y with g|g <;> norm_num [h,g] at t <;> norm_num [h,g]
  · intro h
    exact filter_congr fun p hp => by rw [h p hp]

theorem signal_abs {b : Signs} {T U : Finset ℕ} (hb : Binary b T) (hu : U ⊆ T) (x : ℕ) :
    |signal b U x| = 1 := by
  rw [signal,Finset.abs_prod]
  refine prod_eq_one fun p hp => ?_
  rcases hb p (hu hp) x with e|e <;> simp [e]

theorem label_kernel {b : Signs} {T : Finset ℕ} (hb : Binary b T) (x y : ℕ) :
    ∑ U ∈ T.powerset, signal b U x * signal b U y =
      if label b T x = label b T y then (2 : ℝ)^T.card else 0 := by
  simp only [signal,← prod_mul_distrib,← prod_one_add]
  split
  · rename_i e
    rw [← prod_const]
    refine prod_congr rfl fun p hp => ?_
    rw [(label_iff hb x y).mp e p hp]
    rcases hb p hp y with h|h <;> norm_num [h]
  · rename_i e
    rw [label_iff hb x y] at e
    push Not at e
    obtain ⟨p,hp,ne⟩ := e
    apply prod_eq_zero hp
    rcases hb p hp x with h|h <;> rcases hb p hp y with g|g <;> norm_num [h,g] at ne <;> norm_num [h,g]

theorem label_count {b : Signs} {T : Finset ℕ} (hb : Binary b T) (A : Finset ℕ) (y : ℕ) :
    ∑ U ∈ T.powerset, (∑ x ∈ A, signal b U x) * signal b U y =
      (2 : ℝ)^T.card * freq (label b T) A (label b T y) := by
  simp only [sum_mul]
  rw [sum_comm]
  simp_rw [label_kernel hb]
  rw [← sum_filter, sum_const,nsmul_eq_mul, mul_comm]
  rfl

theorem label_compare {b : Signs} {T : Finset ℕ} {X : ℕ} {E : ℝ} (hb : Binary b T)
    (h : Flat b T X E) (y a J : ℕ) (hu : a+J ≤ 2*X) :
    (freq (label b T) (Ico a (a+J)) (label b T y) : ℝ) ≤
      freq (label b T) (range J) (label b T y) + E := by
  apply sub_le_iff_le_add'.mp
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2^T.card)
  rw [mul_sub, ← label_count hb, ← label_count hb,← sum_sub_distrib]
  have t (U : Finset ℕ) (hU : U ∈ T.powerset) :
      (∑ x ∈ Ico a (a+J), signal b U x) * signal b U y -
        (∑ x ∈ range J, signal b U x) * signal b U y ≤ E := by
    rw [← sub_mul]
    apply le_trans (le_abs_self _)
    rw [abs_mul,signal_abs hb (mem_powerset.mp hU),mul_one]
    exact h _ (mem_powerset.mp hU) a J hu
  have s := sum_le_card_nsmul T.powerset _ _ t
  rw [card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at s
  exact s

theorem concentrated_count {b : Signs} {T A : Finset ℕ} {X J : ℕ} {E : ℝ}
    (hb : Binary b T) (h : Flat b T X E) (he : 0 ≤ E)
    (place : ∀ a ∈ A, ∃ l, l+J ≤ 2*X ∧ ∀ x ∈ A, label b T x = label b T a →
      x ∈ Ico l (l+J)) :
    (A.card : ℝ) ≤ J + (2 : ℝ)^T.card * E := by
  let g := label b T
  have t (B : Finset ℕ) : B.card = ∑ v ∈ T.powerset, freq g B v :=
    card_eq_sum_card_fiberwise (f := g) (fun x _ => label_mem b T x)
  have f (v : Finset ℕ) (_ : v ∈ T.powerset) :
      (freq g A v : ℝ) ≤ (freq g (range J) v : ℝ) + E := by
    by_cases hv : ∃ a ∈ A, g a = v
    · obtain ⟨a,ha,rfl⟩ := hv
      obtain ⟨l,hl,inc⟩ := place a ha
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (label_compare hb h a l J hl)
      intro x hx
      obtain ⟨xA,e⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨inc x xA e,e⟩
    · have empty : A.filter (fun a => g a = v) = ∅ :=
        filter_eq_empty_iff.mpr fun a ha e => hv ⟨a,ha,e⟩
      rw [freq,empty,card_empty,Nat.cast_zero]
      positivity
  have z := sum_le_sum f
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
    ← Nat.cast_sum,← Nat.cast_sum,← t,← t,card_range] at z
  exact z

theorem periodic_compare {f : ℕ → ℝ} {d : ℕ} (hd : 0 < d)
    (hp : Function.Periodic f d) (hf : ∀ x, |f x| = 1) (l J : ℕ) :
    |(∑ x ∈ Ico l (l+J), f x) - ∑ x ∈ range J, f x| ≤ 2 * (d : ℝ) := by
  let a := l % d
  have ha : a < d := Nat.mod_lt _ hd
  have shift (x : ℕ) : f (l+x) = f (a+x) := by
    have eq : l+x = (a+x)+(l/d)*d := by
      have h := Nat.mod_add_div l d
      rw [mul_comm d] at h
      unfold a
      omega
    rw [eq]
    exact hp.nat_mul (l/d) _
  have e : (∑ x ∈ Ico l (l+J), f x) - ∑ x ∈ range J, f x =
      (∑ x ∈ range a, f (J+x)) - ∑ x ∈ range a, f x := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp_rw [shift]
    have g := sum_range_add f a J
    rw [add_comm a J,sum_range_add] at g
    linarith
  have bound (g : ℕ → ℕ) : |∑ i ∈ range a, f (g i)| ≤ (d : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [hf,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr ha.le
  rw [e,two_mul]
  exact (abs_sub _ _).trans (add_le_add (bound (J+·)) (bound id))

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset
noncomputable section

def coefficient (b : Signs) (A : Finset ℕ) (w : ℕ → ℝ) (U : Finset ℕ) :=
  ∑ x ∈ A, w x * signal b U x

def cellMass (b : Signs) (T A : Finset ℕ) (w : ℕ → ℝ) (v : Finset ℕ) :=
  ∑ x ∈ A with label b T x = v, w x

def flip (p : ℕ) (U : Finset ℕ) : ℝ := if p ∈ U then -1 else 1

theorem spectral_identity (b : Signs) (T A : Finset ℕ) (w : ℕ → ℝ)
    (a : Finset ℕ → ℝ) :
    ∑ U ∈ T.powerset, a U * (coefficient b A w U)^2 =
      ∑ x ∈ A, ∑ y ∈ A, w x * w y *
        ∑ U ∈ T.powerset, a U * signal b U x * signal b U y := by
  simp only [coefficient,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun U _ => by ring

theorem parseval {b : Signs} {T : Finset ℕ} (hb : Binary b T) (A : Finset ℕ)
    (w : ℕ → ℝ) :
    ∑ U ∈ T.powerset, (coefficient b A w U)^2 =
      (2 : ℝ)^T.card * ∑ v ∈ T.powerset, (cellMass b T A w v)^2 := by
  have a := spectral_identity b T A w (fun _ => 1)
  simp only [one_mul,label_kernel hb] at a
  rw [a]
  have m : ∑ v ∈ T.powerset, (cellMass b T A w v)^2 =
      ∑ x ∈ A, w x * cellMass b T A w (label b T x) := by
    rw [← sum_fiberwise_of_maps_to (s := A) (fun x _ => label_mem b T x)]
    refine sum_congr rfl fun v _ => ?_
    rw [sq]
    conv_lhs => lhs; unfold cellMass
    rw [sum_mul]
    exact sum_congr rfl fun x h => by rw [(mem_filter.mp h).2]
  rw [m,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [cellMass,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : label b T x = label b T y
  · simp only [e,ite_true]; ring
  · simp [e,Ne.symm e]

theorem flip_kernel {b : Signs} {T : Finset ℕ} (hb : Binary b T) (p x y : ℕ) :
    0 ≤ ∑ U ∈ T.powerset, flip p U * signal b U x * signal b U y := by
  have e (U : Finset ℕ) : flip p U = ∏ q ∈ U, if q = p then (-1 : ℝ) else 1 :=
    (prod_ite_eq' U p (fun _ => (-1 : ℝ))).symm
  simp only [signal,e,← prod_mul_distrib,← prod_one_add]
  refine prod_nonneg fun q h => ?_
  rcases hb q h x with s|s <;> rcases hb q h y with t|t <;> rw [s,t] <;>
    split <;> norm_num

theorem edge_positive {b : Signs} {T A : Finset ℕ} {w : ℕ → ℝ}
    (hb : Binary b T) (hw : ∀ x ∈ A, 0 ≤ w x) :
    0 ≤ ∑ U ∈ T.powerset, ((T.card : ℝ)-2*(U.card : ℝ)) * (coefficient b A w U)^2 := by
  have e (U : Finset ℕ) (hu : U ∈ T.powerset) :
      (T.card : ℝ)-2*(U.card : ℝ) = ∑ p ∈ T, flip p U := by
    have h : T.filter (· ∈ U) = U := by
      ext p
      exact mem_filter.trans (and_iff_right_of_imp (fun a => mem_powerset.mp hu a))
    have f (p : ℕ) : flip p U = 1-2*(if p ∈ U then (1:ℝ) else 0) := by
      unfold flip
      split <;> norm_num
    simp only [f,sum_sub_distrib,← mul_sum,sum_boole,h,sum_const,nsmul_eq_mul,mul_one]
  calc
    _ ≤ ∑ p ∈ T, ∑ U ∈ T.powerset, flip p U * (coefficient b A w U)^2 := by
      refine sum_nonneg fun p _ => ?_
      rw [spectral_identity]
      exact sum_nonneg fun x hx => sum_nonneg fun y hy =>
        mul_nonneg (mul_nonneg (hw _ hx) (hw _ hy)) (flip_kernel hb p x y)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun U hu => by rw [← sum_mul,e U hu]

theorem truncated_energy {b : Signs} {T A : Finset ℕ} {w : ℕ → ℝ} {k : ℕ}
    (hb : Binary b T) (hw : ∀ x ∈ A, 0 ≤ w x) (hk : 0 < k) (ht : T.card ≤ k)
    (R : ℕ) (B : Finset ℕ → ℝ)
    (hn : ∀ U ∈ T.powerset, 0 ≤ B U)
    (low : ∀ U ⊆ T, 2*R*U.card ≤ (R+1)*k → (coefficient b A w U)^2 ≤ B U) :
    (2 : ℝ)^T.card * (∑ v ∈ T.powerset, (cellMass b T A w v)^2) ≤
      ((R : ℝ)+1) * ∑ U ∈ T.powerset, B U := by
  rw [← parseval hb]
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have rp : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  have tp : (T.card : ℝ) ≤ k := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ kp
  apply le_trans (le_add_of_nonneg_right (mul_nonneg rp (edge_positive hb hw)))
  rw [mul_sum,mul_sum,← sum_add_distrib,← mul_assoc,mul_sum]
  refine sum_le_sum fun U hu => ?_
  let t := (coefficient b A w U)^2
  have hp : 0 ≤ t := sq_nonneg _
  have l : ((T.card:ℝ) - 2 * U.card)*t ≤ ((k:ℝ) - 2 * U.card)*t :=
    mul_le_mul_of_nonneg_right (by linarith) hp
  have u := mul_le_mul_of_nonneg_left l rp
  by_cases e : 2*R*U.card ≤ (R+1)*k
  · have i : t ≤ B U := low U (mem_powerset.mp hu) e
    have j := mul_le_mul_of_nonneg_left i (by positivity : 0 ≤ (k:ℝ)*(R+1))
    have q : 0 ≤ (R:ℝ)*U.card*t := by positivity
    change _ * t + _ * (_ * t) ≤ _
    linarith
  · have v : ((R:ℝ)+1)*k ≤ 2*R*(U.card:ℝ) := by
      exact_mod_cast (show (R+1)*k ≤ 2*R*U.card by omega)
    have i := mul_le_mul_of_nonneg_right v hp
    exact le_trans (b := (0:ℝ)) (by change _ * t + _ * (_ * t) ≤ _; linarith)
      (mul_nonneg (by positivity) (hn _ hu))

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset
noncomputable section

theorem totient_exp (W : ℕ) :
    (W.totient : ℝ) ≤ W * Real.exp (-(∑ p ∈ W.primeFactors, 1/(p : ℝ))) := by
  have e := congrArg (fun a : ℚ => (a : ℝ)) (Nat.totient_eq_mul_prod_factors W)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
    Rat.cast_one,Rat.cast_inv] at e
  rw [e,← sum_neg_distrib,Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (Nat.cast_nonneg W)
  · intro p hp
    have t : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ t)
  · intro p _
    have a := Real.add_one_le_exp (-(1/(p : ℝ)))
    rw [one_div] at a ⊢
    linarith

theorem sparse_modulus (A : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ W : ℕ, 0 < W → D ∣ W → A * W.totient ≤ W := by
  have ex : ∃ S : Finset Nat.Primes, (A : ℝ) < ∑ p ∈ S, 1 / (p.val : ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) h)
  obtain ⟨S,hS⟩ := ex
  let D := ∏ p ∈ S, p.val
  have hD : 0 < D := prod_pos fun p _ => p.property.pos
  refine ⟨D,hD,?_⟩
  intro W hW hd
  have sub : S.image Subtype.val ⊆ W.primeFactors := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨q.property, (dvd_prod_of_mem Subtype.val hq).trans hd,hW.ne'⟩
  have t := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p : ℝ)) sub
    (fun _ _ _ => by positivity)
  have inj : Set.InjOn (fun p : Nat.Primes => p.val) S :=
    fun _ _ _ _ ha => Subtype.ext ha
  have eq : ∑ i ∈ S.image Subtype.val, 1 / (i : ℝ) = ∑ i ∈ S, 1 / (i.val : ℝ) :=
    sum_image inj
  rw [eq] at t
  let u := ∑ p ∈ W.primeFactors, 1/(p : ℝ)
  have e : (A : ℝ) ≤ Real.exp u :=
    le_trans (by have hu : (A : ℝ) < u := hS.trans_le t; linarith) (Real.add_one_le_exp u)
  have a : (A : ℝ) * W.totient ≤ W := calc
    _ ≤ Real.exp u * ((W : ℝ)*Real.exp (-u)) := mul_le_mul e (totient_exp W)
      (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = W := by rw [mul_left_comm, ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  exact_mod_cast a

end
end GoldbachResearchTail.PF06
