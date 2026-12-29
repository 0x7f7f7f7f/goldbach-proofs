import Mathlib

/- Each of the eight even moments is bounded by a kernel-checked interval.
   Log-convexity turns these bounds into a strict comparison on the full range.
   The entire-plane bound is proved independently by periodic trial fields. -/
namespace Moment175

def D : ℕ := 10^50
def B : ℕ := 2^9000
def valid (b : Bool) (k : ℕ) : Prop :=
  (b = true ∧ (k=25 ∨ k=26 ∨ k=49 ∨ k=50)) ∨
  (b = false ∧ (k=24 ∨ k=25 ∨ k=50 ∨ k=52))
def R (b : Bool) (k : ℕ) : ℕ :=
  if b = true ∧ k = 25 then 1243159252396946774 else
  if b = true ∧ k = 26 then 1232795730825006309 else
  if b = true ∧ k = 49 then 1117449594245158081 else
  if b = true ∧ k = 50 then 1114970516380117907 else
  if b = false ∧ k = 24 then 1299265867697781322 else
  if b = false ∧ k = 25 then 1285730979545018514 else
  if b = false ∧ k = 50 then 1133900780291211597 else
  if b = false ∧ k = 52 then 1128433611621968763 else 0
def floorM (b : Bool) (k : ℕ) : ℕ :=
  if b = true ∧ k = 25 then 126873603 else
  if b = true ∧ k = 26 then 135091562 else
  if b = true ∧ k = 49 then 743301267 else
  if b = true ∧ k = 50 then 806947179 else
  if b = false ∧ k = 24 then 34592506 else
  if b = false ∧ k = 25 then 35051459 else
  if b = false ∧ k = 50 then 61696863 else
  if b = false ∧ k = 52 then 65394227 else 0
noncomputable def shape (tri : Bool) : ℝ := if tri then Real.sqrt 3/2 else 1

def wT : Fin 13 → ℤ := ![-29037219, -288659218334855722974, 12435025379914585595399188384912, 2321340001453527244155723981645669597449, -1877853331634244372511156451390263553798048666, -6582872101129665134382676713163268523700717130777, 100000000000000000000000000000000000000000000000000, 6582872101129665134382676713163268523700717130777, -1877853331634244372511156451390263553798048666, -2321340001453527244155723981645669597449, 12435025379914585595399188384912, 288659218334855722974, -29037219]
def wS : Fin 13 → ℤ := ![-7, -7773044498987555, 14790346159617856525420255451, 52554851760064485552225283588734802675, -348734235620899549177526626520812778820335507, -4321391826377224977441773717172801127572810981063, 100000000000000000000000000000000000000000000000000, 4321391826377224977441773717172801127572810981063, -348734235620899549177526626520812778820335507, -52554851760064485552225283588734802675, 14790346159617856525420255451, 7773044498987555, -7]
def W (tri : Bool) : Fin 13 → ℤ := if tri then wT else wS

noncomputable def fg (a : ℝ) (n : ℤ) : ℝ :=
  (if (n*(n-1)/2) % 2 = 0 then (1:ℝ) else -1)*Real.exp (-Real.pi*a*(n:ℝ)^2)

noncomputable def amp (a : ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  ∑' v : Fin k → ℤ, if ∑ j, v j = s then ∏ j, fg a (v j) else 0

def coeffZ (w : Fin 13 → ℤ) (k m : ℕ) : ℤ :=
  ∑ v : Fin k → Fin 13, if (∑ j, (v j).val) = m then ∏ j, w (v j) else 0

def poly (w : Fin 13 → ℤ) : ℤ := ∑ j, w j * (B:ℤ)^j.val

def digit (N m : ℕ) : ℤ :=
  (((((N >>> (9000*m-1)) + 1) / 2 + 2^8999) % B : ℕ) : ℤ) - 2^8999

end Moment175

namespace Moment175

def code (w : Fin 13 → ℤ) : ℤ :=
  w 0 * (B:ℤ)^(0:ℕ) +
  w 1 * (B:ℤ)^(1:ℕ) +
  w 2 * (B:ℤ)^(2:ℕ) +
  w 3 * (B:ℤ)^(3:ℕ) +
  w 4 * (B:ℤ)^(4:ℕ) +
  w 5 * (B:ℤ)^(5:ℕ) +
  w 6 * (B:ℤ)^(6:ℕ) +
  w 7 * (B:ℤ)^(7:ℕ) +
  w 8 * (B:ℤ)^(8:ℕ) +
  w 9 * (B:ℤ)^(9:ℕ) +
  w 10 * (B:ℤ)^(10:ℕ) +
  w 11 * (B:ℤ)^(11:ℕ) +
  w 12 * (B:ℤ)^(12:ℕ)

def scale (k : ℕ) : ℕ := 10^(50*k-41)
def lo (N R0 k i : ℕ) : ℕ :=
  let m := i + 6*k - ((k+1)/2)
  let e := ((i-((k+1)/2))+(((k+1)/2)-i))^2
  let z := (digit N m).natAbs
  10^24 * R0^e * (z-scale k)^2 / (10^(18*e+100*k))

def hi (N R0 k i : ℕ) : ℕ :=
  let m := i + 6*k - ((k+1)/2)
  let e := ((i-((k+1)/2))+(((k+1)/2)-i))^2
  let z := (digit N m).natAbs
  10^24 * (R0+1)^e * (z+scale k)^2 / (10^(18*e+100*k)) + 1

def chunk (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => chunk f i + f i

def enc (b : Bool) (k : ℕ) : ℕ := (code (W b)).natAbs^k

def total (f : ℕ → ℕ → ℕ → ℕ → ℕ) (b : Bool) (k : ℕ) : ℕ :=
  chunk (f (enc b k) (R b k) k) k

end Moment175

namespace Moment175

theorem code_eq (w : Fin 13 → ℤ) : poly w = code w := by
  unfold poly code
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Fin.val_zero, Fin.val_succ, add_zero, add_assoc]
  rfl

theorem small (b : Bool) : ∀ j : Fin 13, (W b j).natAbs ≤ D := by
  cases b <;> decide +kernel

end Moment175

namespace Moment175

theorem packExpand (w : Fin 13 → ℤ) (k : ℕ) :
    poly w ^ k = ∑ v : Fin k → Fin 13,
      (∏ j, w (v j)) * (B:ℤ)^(∑ j, (v j).val) := by
  calc
    _ = ∏ _ : Fin k, ∑ i : Fin 13, w i * (B:ℤ)^i.val := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    _ = _ := by
      rw [Fintype.prod_sum]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem packBudget (w : Fin 13 → ℤ) (hw : ∀ j, (w j).natAbs ≤ D) (k : ℕ) (hk : k ≤ 52) :
    (∑ v : Fin k → Fin 13, |∏ j, w (v j)|) < (2:ℤ)^8999 := by
  have hD : 13*(D:ℤ) ≤ 2^170 := by norm_num [D]
  have hw' (i : Fin 13) : |w i| ≤ (D:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hw i
  calc
    _ ≤ ∑ _ : Fin k → Fin 13, (D:ℤ)^k := by
      apply Finset.sum_le_sum
      intro v _
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin k, (D:ℤ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun j _ => hw' (v j))
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (13*(D:ℤ))^k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    _ ≤ ((2:ℤ)^170)^k := pow_le_pow_left₀ (by positivity) hD k
    _ = (2:ℤ)^(170*k) := (pow_mul _ _ _).symm
    _ < _ := pow_lt_pow_right₀ (by norm_num) (by omega)

theorem packTerm (u b : ℤ) (s m : ℕ) :
    u*b^s = (if s < m then u*b^s else 0) +
      ((if s = m then u else 0) + (if m < s then u*b^(s-(m+1)) else 0)*b)*b^m := by
  rcases lt_trichotomy s m with hl | rfl | hg
  · simp [hl, hl.ne, not_lt_of_ge hl.le]
  · simp
  · simp only [not_lt_of_ge hg.le, ↓reduceIte, hg.ne', hg, zero_add]
    rw [mul_assoc _ b (b^m), ← pow_succ', mul_assoc, ← pow_add, Nat.sub_add_cancel hg]

theorem packParts {ι : Type} [Fintype ι] (u : ι → ℤ) (s : ι → ℕ) (b t : ℤ) (m : ℕ)
    (hb : 1 ≤ b) (hu : (∑ i, |u i|) < t) :
    ∃ l h : ℤ, (∑ i, u i * b^(s i)) = l + ((∑ i, if s i = m then u i else 0) + h*b)*b^m ∧
      |l| < t*b^(m-1) ∧ |∑ i, if s i = m then u i else 0| < t := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  refine ⟨∑ i, if s i < m then u i*b^(s i) else 0,
    ∑ i, if m < s i then u i*b^(s i-(m+1)) else 0, ?_, ?_, ?_⟩
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => packTerm (u i) b (s i) m)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hu (pow_pos hb0 (m-1)))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · rw [abs_mul, abs_of_pos (pow_pos hb0 _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by omega)) (abs_nonneg _)
    · rw [abs_zero]
      positivity
  · refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hu)
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> simp

theorem packRound (l v r : ℤ) (hr : 0 < r) (hl : |l| < r) :
    ((l + v * (2*r)) / r + 1) / 2 = v := by
  have h1 : -1 ≤ l/r := (Int.le_ediv_iff_mul_le hr).mpr (by
    rw [neg_one_mul]
    exact (abs_lt.mp hl).1.le)
  have h2 : l/r < 1 := (Int.ediv_lt_iff_lt_mul hr).mpr (by
    rw [one_mul]
    exact (abs_lt.mp hl).2)
  rw [← mul_assoc, Int.add_mul_ediv_right _ _ hr.ne']
  omega

theorem packCenter (c h b t : ℤ) (hb : b = 2*t) (hc : |c| < t) :
    (c + h*b + t) % b - t = c := by
  obtain ⟨hc₁, hc₂⟩ := abs_lt.mp hc
  rw [add_right_comm c, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem packCast (N m : ℕ) :
    digit N m = (((N:ℤ) / 2^(9000*m-1) + 1) / 2 + 2^8999) % (B:ℤ) - 2^8999 := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Int.natCast_mod, Int.natCast_add, Int.natCast_div,
    Int.natCast_add, Int.natCast_div, Int.natCast_pow, Int.natCast_pow, Int.natCast_one]
  rfl

theorem packPlace (m : ℕ) (hm : 0 < m) :
    (B:ℤ) = 2*2^8999 ∧ (B:ℤ)^m = 2 * (2:ℤ)^(9000*m-1) ∧
    (2:ℤ)^8999 * (B:ℤ)^(m-1) = (2:ℤ)^(9000*m-1) := by
  have hB : (B:ℤ) = (2:ℤ)^9000 := by rw [B, Int.natCast_pow]; rfl
  rw [hB]
  refine ⟨pow_succ' (2:ℤ) 8999, ?_, ?_⟩
  · rw [← pow_mul, ← pow_succ' (2:ℤ) (9000*m-1), Nat.sub_add_cancel (by omega)]
  · rw [← pow_mul, ← pow_add]
    congr 1
    omega

theorem centeredAbs (l c h b t r : ℤ) (hb : b = 2*t)
    (hr : 0 < r) (hl : |l| < r) (hc : |c| < t) :
    c.natAbs = (((|l + (c + h*b)*(2*r)| / r + 1) / 2 + t) % b - t).natAbs := by
  rcases le_or_gt 0 (l + (c+h*b)*(2*r)) with hh|hh
  · rw [abs_of_nonneg hh, packRound l _ _ hr hl, packCenter c h _ _ hb hc]
  · have h₁ : |-l| < r := by rwa [abs_neg]
    have h₂ : |-c| < t := by rwa [abs_neg]
    have hn : -(l+(c+h*b)*(2*r)) = -l + (-c+(-h)*b)*(2*r) := by ring
    rw [abs_of_neg hh, hn, packRound (-l) _ _ hr h₁, packCenter (-c) (-h) _ _ hb h₂,
      Int.natAbs_neg]

/-- Read the absolute coefficient from a centered base-2^9000 expansion. -/
theorem packCoeff (w : Fin 13 → ℤ) (hw : ∀ j, (w j).natAbs ≤ D) (k : ℕ) (hk : k ≤ 52)
    (m : ℕ) (hm : 0 < m) :
    (coeffZ w k m).natAbs = (digit ((poly w)^k).natAbs m).natAbs := by
  obtain ⟨hb, hp, ht⟩ := packPlace m hm
  have hb1 : 1 ≤ (B:ℤ) := by
    rw [B, Int.natCast_pow]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨l, h, hs, hl, hc⟩ := packParts
    (fun v : Fin k → Fin 13 => ∏ j, w (v j)) (fun v => ∑ j, (v j).val)
    (B:ℤ) ((2:ℤ)^8999) m hb1 (packBudget w hw k hk)
  have hsplit : poly w ^ k = l + (coeffZ w k m + h*(B:ℤ)) * (B:ℤ)^m :=
    (packExpand w k).trans hs
  rw [ht] at hl
  rw [packCast, Int.natCast_natAbs, hsplit, hp]
  exact centeredAbs l (coeffZ w k m) h _ _ _ hb (by positivity) hl hc

end Moment175

namespace Moment175
open MeasureTheory Real Filter Topology Set
open scoped Classical
noncomputable section

def major (n : ℤ) : ℝ := (1/10:ℝ)^n.natAbs

def tiny (n : ℤ) : ℝ := (1/10:ℝ)^(49 + (n.natAbs-7))

def cut (w : Fin 13 → ℤ) (n : ℤ) : ℝ :=
  if h : n.natAbs ≤ 6 then (w ⟨(n+6).toNat, by omega⟩ : ℝ)/D else 0

theorem cut_index (w : Fin 13 → ℤ) (j : Fin 13) :
    cut w ((j.val:ℤ)-6) = (w j : ℝ)/D := by
  have h : ((j.val:ℤ)-6).natAbs ≤ 6 := by omega
  rw [cut, dite_eq_left h]
  congr
  omega

theorem fg_bound (a : ℝ) (hq : Real.exp (-Real.pi*a) ≤ 1/10) (n : ℤ) :
    |fg a n| ≤ (1/10:ℝ)^(n.natAbs^2) := by
  have h : ((n.natAbs^2 : ℕ) : ℝ) = (n:ℝ)^2 := by
    have hh := congrArg (fun x : ℤ => (x:ℝ)) (Int.natAbs_sq n)
    simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using hh
  have he : |fg a n| = Real.exp (-Real.pi*a)^(n.natAbs^2) := by
    rw [fg, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, h, mul_comm _ (-π*a)]
    split <;> norm_num
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hq _

theorem fg_major (a : ℝ) (hq : Real.exp (-Real.pi*a) ≤ 1/10) (n : ℤ) :
    |fg a n| ≤ major n := by
  apply (fg_bound a hq n).trans
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_self_pow (by decide) _)

theorem fg_tiny (a : ℝ) (w : Fin 13 → ℤ) (hq : Real.exp (-Real.pi*a) ≤ 1/10)
    (hw : ∀ j : Fin 13, |fg a ((j.val:ℤ)-6) - (w j:ℝ)/D| ≤ 2/(D:ℝ)) (n : ℤ) :
    |fg a n - cut w n| ≤ tiny n := by
  by_cases h : n.natAbs ≤ 6
  · let j : Fin 13 := ⟨(n+6).toNat, by omega⟩
    have hj : (j.val:ℤ)-6 = n := by dsimp [j]; omega
    have ht := hw j
    rw [hj] at ht
    have he := cut_index w j
    rw [hj] at he
    rw [he]
    apply ht.trans
    rw [tiny, show n.natAbs-7 = 0 by omega]
    norm_num [D]
  · rw [cut, dite_eq_right h, sub_zero]
    apply (fg_bound a hq n).trans
    unfold tiny
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    have hl : 7 ≤ n.natAbs := by omega
    have hm := Nat.mul_le_mul_right n.natAbs hl
    rw [sq]
    omega

theorem sum_major : HasSum major (11/9) := by
  have h : HasSum (fun k : ℕ => (1/10:ℝ)^k) (1 - (1/10:ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h' := h.mul_right (1/10)
  rw [show (11/9:ℝ) = (1 - (1/10:ℝ))⁻¹ + (1 - (1/10:ℝ))⁻¹ * (1/10) by norm_num]
  refine (h.int_rec h').congr_fun ?_
  intro n
  cases n <;> simp [major, pow_succ]

theorem sum_tiny :
    HasSum tiny ((1/10:ℝ)^49 * (137/9)) := by
  let f := fun k : ℕ => (1/10:ℝ)^(k-7)
  have h : HasSum (fun k : ℕ => f (k+7)) ((1 - (1/10:ℝ))⁻¹) := by
    simpa only [f, Nat.add_sub_cancel] using
      (hasSum_geometric_of_lt_one (r := (1/10:ℝ)) (by norm_num) (by norm_num))
  have hp := (hasSum_nat_add_iff (f := f) 7).mp h
  have he : (∑ i ∈ Finset.range 7, f i) = 7 := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      dsimp only [f]
      rw [show k-7 = 0 by omega, pow_zero])]
    simp
  rw [he] at hp
  have hn := (hasSum_nat_add_iff' (f := f) 1).mpr hp
  have hsum : HasSum (fun n : ℤ => f n.natAbs) (137/9) := by
    have htotal := hp.int_rec hn
    have he' : (1 - (1/10:ℝ))⁻¹ + 7 + ((1 - (1/10:ℝ))⁻¹ + 7 - ∑ i ∈ Finset.range 1, f i) =
        (137/9:ℝ) := by norm_num [f]
    rw [he'] at htotal
    refine htotal.congr_fun ?_
    intro n
    cases n <;> rfl
  exact (hsum.mul_left ((1/10:ℝ)^49)).congr_fun fun n => pow_add _ _ _

theorem tensor (k : ℕ) (c : ℤ → ℝ) (r : ℝ) (hc : HasSum c r) :
    HasSum (fun v : Fin k → ℤ => ∏ j, c (v j)) (r^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← (Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)).hasSum_iff]
    have hp : Summable (fun a : ℤ × (Fin k → ℤ) => c a.1 * ∏ j, c (a.2 j)) :=
      summable_mul_of_summable_norm (f := c) (g := fun v : Fin k → ℤ => ∏ j, c (v j))
        hc.summable.norm ih.summable.norm
    simp only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    exact HasSum.mul (f := c) (g := fun v : Fin k → ℤ => ∏ j, c (v j)) hc ih hp

theorem mult_err {u v U V a b A C : ℝ}
    (hu : |u| ≤ a) (he : |u-v| ≤ b) (hv : |V| ≤ C) (hd : |U-V| ≤ C-A) :
    |v*V| ≤ (a+b)*C ∧ |u*U-v*V| ≤ (a+b)*C - a*A := by
  have ha := (abs_nonneg _).trans hu
  have hb := (abs_nonneg _).trans he
  constructor
  · rw [abs_mul]
    apply mul_le_mul _ hv (abs_nonneg _) (add_nonneg ha hb)
    have h := abs_sub_le v u 0
    rw [sub_zero, sub_zero, abs_sub_comm v] at h
    linarith
  · rw [show u*U-v*V = u*(U-V)+(u-v)*V by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hu hd (abs_nonneg _) ha
    have h2 := mul_le_mul he hv (abs_nonneg _) hb
    linarith

theorem prod_err {ι : Type} (s : Finset ι) (f g m e : ι → ℝ)
    (hf : ∀ i, |f i| ≤ m i) (he : ∀ i, |f i-g i| ≤ e i) :
    |∏ i ∈ s, g i| ≤ (∏ i ∈ s, (m i + e i)) ∧
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ (∏ i ∈ s, (m i + e i)) - ∏ i ∈ s, m i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact mult_err (hf i) (he i) ih.1 ih.2

def part (k : ℕ) (s : ℤ) (f : ℤ → ℝ) (v : Fin k → ℤ) : ℝ :=
  if ∑ j, v j = s then ∏ j, f (v j) else 0

theorem point_err (a : ℝ) (w : Fin 13 → ℤ) (hq : Real.exp (-Real.pi*a) ≤ 1/10)
    (hw : ∀ j : Fin 13, |fg a ((j.val:ℤ)-6) - (w j:ℝ)/D| ≤ 2/(D:ℝ))
    (k : ℕ) (s : ℤ) (v : Fin k → ℤ) :
    ‖part k s (fg a) v - part k s (cut w) v‖ ≤
      (∏ j, (major (v j) + tiny (v j))) - ∏ j, major (v j) := by
  have h := (prod_err Finset.univ (fun j => fg a (v j)) (fun j => cut w (v j))
    (fun j => major (v j)) (fun j => tiny (v j)) (fun j => fg_major a hq (v j))
    (fun j => fg_tiny a w hq hw (v j))).2
  rw [Real.norm_eq_abs, part, part]
  split
  · exact h
  · rw [sub_zero, abs_zero]
    exact (abs_nonneg _).trans h

theorem budget (k : ℕ) (hk : k ≤ 52) :
    ((11/9:ℝ) + (1/10:ℝ)^49 * (137/9))^k - (11/9:ℝ)^k ≤ 1/(10:ℝ)^41 := by
  let c : ℝ := 11/9
  let e : ℝ := (1/10:ℝ)^49 * (137/9)
  apply le_trans (le_abs_self _)
  apply (abs_pow_sub_pow_le (c+e) c k).trans
  have hp : 0 ≤ c := by unfold c; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have h : max |c+e| |c| ≤ 5/4 := by
    rw [abs_of_nonneg hp, abs_of_nonneg (add_nonneg hp he), max_eq_left (by linarith)]
    norm_num [c,e]
  rw [add_sub_cancel_left, abs_of_nonneg he]
  have hk' : (k:ℝ) ≤ 52 := by exact_mod_cast hk
  have hj : max |c+e| |c| ^ (k-1) ≤ (5/4:ℝ)^52 := by
    apply (pow_le_pow_left₀ (by positivity) h _).trans
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hk' he) hj (by positivity) (by positivity)).trans
  norm_num [e]

def pack {k : ℕ} (v : Fin k → Fin 13) : Fin k → ℤ :=
  fun j => ((v j).val : ℤ)-6

theorem pack_inj (k : ℕ) : Function.Injective (pack (k := k)) := by
  intro v w h
  funext j
  have he := congrFun h j
  unfold pack at he
  omega

theorem pack_valid {k : ℕ} (v : Fin k → ℤ) (hv : ∀ j, (v j).natAbs ≤ 6) :
    v ∈ Set.range (pack (k := k)) := by
  let u : Fin k → Fin 13 := fun j => ⟨(v j + 6).toNat, by have := hv j; omega⟩
  refine ⟨u,?_⟩
  funext j
  have := hv j
  dsimp [pack,u]
  omega

theorem outside_pack (w : Fin 13 → ℤ) (k : ℕ) (s : ℤ) :
    ∀ v ∉ Set.range (pack (k := k)), part k s (cut w) v = 0 := by
  intro v hv
  have hn : ¬ ∀ j, (v j).natAbs ≤ 6 := fun h => hv (pack_valid v h)
  obtain ⟨j,hj⟩ := not_forall.mp hn
  have h0 : cut w (v j) = 0 := by rw [cut, dite_eq_right hj]
  rw [part, Finset.prod_eq_zero (Finset.mem_univ j) h0, ite_self]

theorem pack_sum {k : ℕ} (v : Fin k → Fin 13) (s : ℤ) (hs : 0 ≤ s+6*(k:ℤ)) :
    (∑ j, pack v j) = s ↔ (∑ j, (v j).val) = (s+6*(k:ℤ)).toNat := by
  simp only [pack, Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  omega

theorem pack_val (w : Fin 13 → ℤ) {k : ℕ} (v : Fin k → Fin 13) (s : ℤ)
    (hs : 0 ≤ s+6*(k:ℤ)) :
    part k s (cut w) (pack v) =
      ((if (∑ j, (v j).val) = (s+6*(k:ℤ)).toNat then ∏ j, w (v j) else 0 : ℤ) : ℝ)
        / (D : ℝ)^k := by
  simp only [part, pack_sum v s hs]
  split
  · simp only [pack, cut_index, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Int.cast_prod]
  · rw [Int.cast_zero, zero_div]

theorem trunc_series (w : Fin 13 → ℤ) (k : ℕ) (s : ℤ) (hs : 0 ≤ s+6*(k:ℤ)) :
    HasSum (part k s (cut w)) ((coeffZ w k (s+6*(k:ℤ)).toNat:ℝ)/(D:ℝ)^k) := by
  rw [← (pack_inj k).hasSum_iff (outside_pack w k s)]
  have h : (∑ v : Fin k → Fin 13, part k s (cut w) (pack v)) =
      (coeffZ w k (s+6*(k:ℤ)).toNat:ℝ)/(D:ℝ)^k := by
    simp_rw [pack_val w _ s hs, ← Finset.sum_div, coeffZ, Int.cast_sum]
  rw [← h]
  exact hasSum_fintype _

/-- A uniform bound for replacing the signed Gaussian by thirteen integers at scale 10^50. -/
theorem approx (a : ℝ) (w : Fin 13 → ℤ) (hq : Real.exp (-Real.pi*a) ≤ 1/10)
    (hw : ∀ j : Fin 13, |fg a ((j.val:ℤ)-6) - (w j:ℝ)/D| ≤ 2/(D:ℝ))
    (k : ℕ) (hk : k ≤ 52) (s : ℤ) (hs : 0 ≤ s+6*(k:ℤ)) :
    |amp a k s - (coeffZ w k (s+6*(k:ℤ)).toNat:ℝ)/(D:ℝ)^k| ≤ 1/(10:ℝ)^41 := by
  have hi := trunc_series w k s hs
  have he := (tensor k _ _ (sum_major.add sum_tiny)).sub (tensor k _ _ sum_major)
  let e := fun v : Fin k → ℤ => part k s (fg a) v - part k s (cut w) v
  have hdiff : Summable e :=
    Summable.of_norm_bounded he.summable (point_err a w hq hw k s)
  have hsumm : Summable (part k s (fg a)) := by
    refine (hdiff.add hi.summable).congr ?_
    intro v
    exact sub_add_cancel _ _
  have hh := (hsumm.hasSum.sub hi).norm_le_of_bounded he (point_err a w hq hw k s)
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (budget k hk)

end
end Moment175

namespace Moment175

theorem scale_eq (k : ℕ) (hk : 1 ≤ k) :
    (scale k:ℝ) / (D:ℝ)^k = 1 / (10:ℝ)^41 := by
  simp only [scale, D, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add,
    Nat.sub_add_cancel (by omega : 41 ≤ 50*k), one_mul]

theorem close_abs (z : ℤ) (c : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (h : |c - (z:ℝ)/(D:ℝ)^k| ≤ 1/(10:ℝ)^41) :
    ((z.natAbs-scale k:ℕ):ℝ)/(D:ℝ)^k ≤ |c| ∧
    |c| ≤ ((z.natAbs+scale k:ℕ):ℝ)/(D:ℝ)^k := by
  have dp : (0:ℝ) < D := by simp [D]
  have ez : (z.natAbs:ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have u := (abs_abs_sub_abs_le_abs_sub _ _).trans h
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (D:ℝ)^k), ← ez, ← scale_eq k hk,
    abs_sub_le_iff] at u
  constructor
  · by_cases e : scale k ≤ z.natAbs
    · rw [Nat.cast_sub e, sub_div]
      linarith only [u.2]
    · rw [Nat.sub_eq_zero_of_le (by omega : z.natAbs ≤ scale k), Nat.cast_zero, zero_div]
      exact abs_nonneg _
  · rw [Nat.cast_add, add_div]
    linarith only [u.1]

theorem rnd (m n : ℕ) (hn : 0 < n) : (m:ℝ)/n ≤ ((m/n+1:ℕ):ℝ) := by
  apply (div_le_iff₀' (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  exact_mod_cast (Nat.lt_mul_div_succ m hn).le

theorem pow_form (L X e k : ℕ) :
    ((10^24 * L^e * X^2:ℕ):ℝ) / ((10^(18*e+100*k):ℕ):ℝ) =
    10^24 * (((L:ℝ)/10^18)^e * ((X:ℝ)/(D:ℝ)^k)^2) := by
  simp only [D, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, div_pow, ← pow_mul]
  rw [show 50*k*2 = 100*k by omega, pow_add]
  ring

theorem interval (z : ℤ) (c r : ℝ) (k e L : ℕ) (hk : 1 ≤ k)
    (hc : |c - (z:ℝ)/(D:ℝ)^k| ≤ 1/(10:ℝ)^41)
    (hr1 : (L:ℝ)/10^18 ≤ r) (hr2 : r ≤ ((L:ℝ)+1)/10^18) :
    ((10^24 * L^e * (z.natAbs-scale k)^2 / (10^(18*e+100*k)):ℕ):ℝ) ≤
      10^24 * (r^e*c^2) ∧
    10^24 * (r^e*c^2) ≤
      ((10^24 * (L+1)^e * (z.natAbs+scale k)^2 / (10^(18*e+100*k)) + 1:ℕ):ℝ) := by
  have dp : (0:ℝ) < D := by simp [D]
  have hr0 : 0 ≤ r := le_trans (by positivity) hr1
  obtain ⟨hl,hu⟩ := close_abs z c k hk hc
  rw [← sq_abs c]
  constructor
  · refine Nat.cast_div_le.trans ?_
    rw [pow_form]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hr1 e)
        (pow_le_pow_left₀ (by positivity) hl 2) (by positivity) (by positivity)) (by positivity)
  · refine le_trans ?_ (rnd _ _ (by positivity))
    rw [pow_form, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ hr0 hr2 e) (pow_le_pow_left₀ (abs_nonneg _) hu 2)
        (by positivity) (by positivity)) (by positivity)

end Moment175

namespace Moment175

noncomputable def summand (a : ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  Real.exp (2*Real.pi*a*(s:ℝ)^2/k) * (amp a k s)^2

noncomputable def normSum (b : Bool) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.Ico (-(((k+1)/2:ℕ):ℤ)) (((k/2:ℕ):ℤ)), summand (shape b) k s

theorem exponent_aux (a : ℝ) (k : ℕ) (i : ℕ) :
    Real.exp (2*Real.pi*a*((((i:ℤ)-(((k+1)/2):ℕ)):ℤ):ℝ)^2/k) =
      Real.exp (2*Real.pi*a/k)^(((i-((k+1)/2))+(((k+1)/2)-i))^2) := by
  rw [← Real.exp_nat_mul]
  apply congrArg Real.exp
  have eq : (((i-((k+1)/2))+(((k+1)/2)-i):ℕ):ℝ)^2 = ((i:ℝ)-(↑(((k+1)/2):ℕ):ℝ))^2 := by
    rcases le_total (((k+1)/2)) i with h|h
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
      ring
  rw [Nat.cast_pow, eq]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

theorem step (b : Bool) (k : ℕ) (hk : valid b k)
    (hq : Real.exp (-Real.pi*shape b) ≤ 1/10)
    (hr1 : (R b k:ℝ)/10^18 ≤ Real.exp (2*Real.pi*shape b/k))
    (hr2 : Real.exp (2*Real.pi*shape b/k) ≤ ((R b k:ℝ)+1)/10^18)
    (hw : ∀ j : Fin 13, |fg (shape b) ((j.val:ℤ)-6) - (W b j:ℝ)/D| ≤ 2/(D:ℝ))
    (i : ℕ) :
    (lo (enc b k) (R b k) k i:ℝ) ≤ 10^24*summand (shape b) k ((i:ℤ)-(((k+1)/2):ℕ)) ∧
    10^24*summand (shape b) k ((i:ℤ)-(((k+1)/2):ℕ)) ≤ (hi (enc b k) (R b k) k i:ℝ) := by
  have hkk : 1 ≤ k ∧ k ≤ 52 := by unfold valid at hk; omega
  have ha := approx (shape b) (W b) hq hw k (by omega) ((i:ℤ)-(((k+1)/2):ℕ)) (by omega)
  have em : ((i:ℤ)-(((k+1)/2):ℕ)+6*(k:ℤ)).toNat = i+6*k-((k+1)/2) := by omega
  rw [em] at ha
  let e := ((i-((k+1)/2))+(((k+1)/2)-i))^2
  have hv := interval _ _ _ _ e _ hkk.1 ha hr1 hr2
  rw [packCoeff (W b) (small b) k hkk.2 _ (by omega), Int.natAbs_pow, code_eq] at hv
  unfold summand
  rw [exponent_aux _ k i]
  exact hv

theorem enumerate (k : ℕ) (f : ℤ → ℝ) :
    (∑ s ∈ Finset.Ico (-(((k+1)/2:ℕ):ℤ)) (((k/2:ℕ):ℤ)), f s) =
    ∑ i ∈ Finset.range k, f ((i:ℤ)-(((k+1)/2):ℕ)) := by
  symm
  apply Finset.sum_bij (fun (i : ℕ) _ => ((i:ℤ)-(((k+1)/2):ℕ)))
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    omega
  · intro i _ j _ e
    omega
  · intro s hs
    rw [Finset.mem_Ico] at hs
    refine ⟨(s+(((k+1)/2):ℕ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  · intros
    rfl

theorem chunk_eq (f : ℕ → ℕ) (k : ℕ) : (chunk f k:ℝ) =
    ∑ i ∈ Finset.range k, (f i:ℝ) := by
  induction k with
  | zero => simp [chunk]
  | succ k ih => rw [chunk, Nat.cast_add, ih, Finset.sum_range_succ]

theorem sandwich (b : Bool) (k : ℕ) (hk : valid b k)
    (hq : Real.exp (-Real.pi*shape b) ≤ 1/10)
    (hr1 : (R b k:ℝ)/10^18 ≤ Real.exp (2*Real.pi*shape b/k))
    (hr2 : Real.exp (2*Real.pi*shape b/k) ≤ ((R b k:ℝ)+1)/10^18)
    (hw : ∀ j : Fin 13, |fg (shape b) ((j.val:ℤ)-6) - (W b j:ℝ)/D| ≤ 2/(D:ℝ))
    :
    (total lo b k:ℝ) ≤ 10^24*normSum b k ∧ 10^24*normSum b k ≤ (total hi b k:ℝ) := by
  unfold total normSum
  rw [chunk_eq, chunk_eq, enumerate k, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (step b k hk hq hr1 hr2 hw i).1,
    Finset.sum_le_sum fun i _ => (step b k hk hq hr1 hr2 hw i).2⟩

end Moment175

namespace Moment175

open Real

def rootCert (d : ℕ) : List ℕ → ℕ → Bool
  | [], m => m == 0
  | i :: is, m =>
    (Nat.ble (m ^ 2) ((2*d + i) * d) &&
     Nat.ble ((2*d + i + 2) * d) ((m+2)^2)) && rootCert d is i

theorem rootEst {d : ℕ} (hd : 0 < d) (xs : List ℕ) (m : ℕ) (h : rootCert d xs m = true) :
    (m:ℝ) / d ≤ sqrtTwoAddSeries 0 xs.length ∧
    sqrtTwoAddSeries 0 xs.length ≤ ((m:ℝ)+2) / d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  induction xs generalizing m with
  | nil =>
    have hm : m = 0 := by simpa [rootCert] using h
    simp only [hm, Nat.cast_zero, zero_div, List.length_nil, sqrtTwoAddSeries_zero, le_refl,
      true_and]
    positivity
  | cons i is ih =>
    simp only [rootCert, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨ha,hb⟩,h⟩ := h
    obtain ⟨h₁,h₂⟩ := ih i h
    have ha' : (m:ℝ)^2 ≤ (2*(d:ℝ)+i)*d := by exact_mod_cast ha
    have hb' : (2*(d:ℝ)+i+2)*d ≤ ((m:ℝ)+2)^2 := by exact_mod_cast hb
    rw [List.length_cons, sqrtTwoAddSeries]
    constructor
    · refine le_sqrt_of_sq_le (le_trans ?_ (add_le_add_right h₁ 2))
      field_simp
      linarith
    · rw [sqrt_le_left (by positivity)]
      refine le_trans (add_le_add_right h₂ 2) ?_
      field_simp
      linarith

-- The list records the preceding lower numerators, from the last step back to zero.
-- At each step both endpoints are certified by integer squares, at scale 10^150.
def rootData : List ℕ := [
    1999999999999999999999999999999999999999999999999999999999999999999994279937914160579246475425028564997221412755870045892039435330712165103438260316456,
    1999999999999999999999999999999999999999999999999999999999999999999977119751656642316985901700114259988885651023480183568157741322848660446472151531685,
    1999999999999999999999999999999999999999999999999999999999999999999908479006626569267943606800457039955542604093920734272630965291394642309394370380464,
    1999999999999999999999999999999999999999999999999999999999999999999633916026506277071774427201828159822170416375682937090523861165578577613669709581409,
    1999999999999999999999999999999999999999999999999999999999999999998535664106025108287097708807312639288681665502731748362095444662314444472154487278469,
    1999999999999999999999999999999999999999999999999999999999999999994142656424100433148390835229250557154726662010926993448381778649259922168228332359183,
    1999999999999999999999999999999999999999999999999999999999999999976570625696401732593563340917002228618906648043707973793527114597073997146679461361595,
    1999999999999999999999999999999999999999999999999999999999999999906282502785606930374253363668008914475626592174831895174108458388844924166975956244187,
    1999999999999999999999999999999999999999999999999999999999999999625130011142427721497013454672035657902506368699327580696433833564162665952033597741659,
    1999999999999999999999999999999999999999999999999999999999999998500520044569710885988053818688142631610025474797310322785735334397178172354210755205163,
    1999999999999999999999999999999999999999999999999999999999999994002080178278843543952215274752570526440101899189241291142941339837152826154064848637049,
    1999999999999999999999999999999999999999999999999999999999999976008320713115374175808861099010282105760407596756965164571765395323653492411808639610511,
    1999999999999999999999999999999999999999999999999999999999999904033282852461496703235444396041128423041630387027860658287062156895288974376022479439058,
    1999999999999999999999999999999999999999999999999999999999999616133131409845986812941777584164513692166521548111442633148257837191955973164696653708434,
    1999999999999999999999999999999999999999999999999999999999998464532525639383947251767110336658054768666086192445770532593178702540625103228494390068965,
    1999999999999999999999999999999999999999999999999999999999993858130102557535789007068441346632219074664344769783082130375072470527319782029301964039472,
    1999999999999999999999999999999999999999999999999999999999975432520410230143156028273765386528876298657379079132328521538012447946389033962398316375648,
    1999999999999999999999999999999999999999999999999999999999901730081640920572624113095061546115505194629516316529314086755610845179314629372640628986730,
    1999999999999999999999999999999999999999999999999999999999606920326563682290496452380246184462020778518065266117256356679420235017394413859320331693078,
    1999999999999999999999999999999999999999999999999999999998427681306254729161985809520984737848083114072261064469025581229310608871751997337406378710786,
    1999999999999999999999999999999999999999999999999999999993710725225018916647943238083938951392332456289044257876104797103317136321797459751626345858719,
    1999999999999999999999999999999999999999999999999999999974842900900075666591772952335755805569329825156177031504458743390463758643821365438518679684027,
    1999999999999999999999999999999999999999999999999999999899371603600302666367091809343023222277319300624708126018467853196978448281389884666287458722514,
    1999999999999999999999999999999999999999999999999999999597486414401210665468367237372092889109277202498832504083997486949888412423230305260553674672494,
    1999999999999999999999999999999999999999999999999999998389945657604842661873468949488371556437108809995330016498007134391147558455653486568676135208934,
    1999999999999999999999999999999999999999999999999999993559782630419370647493875797953486225748435239981320068584303523030092774026330194698087525139057,
    1999999999999999999999999999999999999999999999999999974239130521677482589975503191813944902993740959925280315813613859568411739364780753566477849409307,
    1999999999999999999999999999999999999999999999999999896956522086709930359902012767255779611974963839701121926876851717442297249610482610651955379286433,
    1999999999999999999999999999999999999999999999999999587826088346839721439608051069023118447899855358804498325465747336467593672863683984784525223532966,
    1999999999999999999999999999999999999999999999999998351304353387358885758432204276092473791599421435218163189196436813044849482202792613965360196327587,
    1999999999999999999999999999999999999999999999999993405217413549435543033728817104369895166397685740875370954120906726970994580780077253097589620441868,
    1999999999999999999999999999999999999999999999999973620869654197742172134915268417479580665590742963544974973846178504549524754622817768168739843871744,
    1999999999999999999999999999999999999999999999999894483478616790968688539661073669918322662362971854875758413185539564846841922531411165129061169155271,
    1999999999999999999999999999999999999999999999999577933914467163874754158644294679673290649451887430636769937555367005767254154767886139781873375313617,
    1999999999999999999999999999999999999999999999998311735657868655499016634577178718693162597807549900686860307232807965147200053347408227377552680325582,
    1999999999999999999999999999999999999999999999993246942631474621996066538308714874772650391230202452983930141112670933839735161803451601511157585838606,
    1999999999999999999999999999999999999999999999972987770525898487984266153234859499090601564920855415719543159353708907373899821834905478059780137439229,
    1999999999999999999999999999999999999999999999891951082103593951937064612939437996362406259684151323419334155863238381734946081277207064481514791394000,
    1999999999999999999999999999999999999999999999567804328414375807748258451757751985449625038748279862335920918627397562769333028110190693804209353705510,
    1999999999999999999999999999999999999999999998271217313657503230993033807031007941798500155179912547881032397300694824350111360462561749257149028810418,
    1999999999999999999999999999999999999999999993084869254630012923972135228124031767194000623708339768121709153860452469764913410199030581027732589696446,
    1999999999999999999999999999999999999999999972339477018520051695888540912496127068776002542652392298048109649964580636891141134376659626762755591068680,
    1999999999999999999999999999999999999999999889357908074080206783554163649984508275104010935714100801172807152222654672868364434795232704081291105219408,
    1999999999999999999999999999999999999999999557431632296320827134216654599938033100416055984528908948377125446719932696334256095798268663277625838768502,
    1999999999999999999999999999999999999999998229726529185283308536866618399752132401664419804875727692482851192148754863109798089059644650312226058985349,
    1999999999999999999999999999999999999999992918906116741133234147466473599008529606660813087664381153520995252899404696803571649410223098066228628601555,
    1999999999999999999999999999999999999999971675624466964532936589865894396034118426693394241241050751517428760467782697044355244004775003086817122007110,
    1999999999999999999999999999999999999999886702497867858131746359463577584136473707575847214300621205004879023793753345458516477365744137159299012097131,
    1999999999999999999999999999999999999999546809991471432526985437854310336545894843139712846585176002982139805936974298331412140578713051971367790574058,
    1999999999999999999999999999999999999998187239965885730107941751417241346183579577940035216463762939330538595939271857271553672610188667099953890801243,
    1999999999999999999999999999999999999992748959863542920431767005668965384734321597859082147823994595753824338819082051476082851553491991366569845620844,
    1999999999999999999999999999999999999970995839454171681727068022675861538937338969019389102799063797922016636268242116486951352808419567176307986622865,
    1999999999999999999999999999999999999883983357816686726908272090703446155750197117406524595245621830195575040943587985332404159346787687551135083799531,
    1999999999999999999999999999999999999535933431266746907633088362813784623014248330889589325772353536902436097704069055494691173717464106807500681007997,
    1999999999999999999999999999999999998143733725066987630532353451255138492272351103774212419727273605531919333679257505355609533470880057262017785358644,
    1999999999999999999999999999999999992574934900267950522129413805020553972535128898550531545114845748882476419725207786533700019724533470177881938363199,
    1999999999999999999999999999999999970299739601071802088517655220082215945272107329461036039751404223606690987862218177146636218730996018312968735961138,
    1999999999999999999999999999999999881198958404287208354070620880328864663193897081986701907677956543655325619985803715601264960355396164440904328460712,
    1999999999999999999999999999999999524795833617148833416282483521315472766463072554227731609469260562278079586437375667462459487083723049012152742222357,
    1999999999999999999999999999999998099183334468595333665129934085262116884852037837405710097995992451607338283465015891368442119539982118813546784708290,
    1999999999999999999999999999999992396733337874381334660519736341052080643404113277539378953887173045491191101080456908184865016537409772685770199512865,
    1999999999999999999999999999999969586933351497525338642078945364266132237551843956822132805999943952011385561267756214576511822336091346646542935030960,
    1999999999999999999999999999999878347733405990101354568315781457989483573173629373922403071219800612453156367062528469107332485727216692721814927971817,
    1999999999999999999999999999999513390933623960405418273263125846757208260154574241831561840399374274681690514939534939391147320534828589323436041744068,
    1999999999999999999999999999998053563734495841621673093052503623817216519979204905597440249905843374855104875612127333993938888968169768156315869264183,
    1999999999999999999999999999992214254937983366486692372210018283883001749691346634728847211635126923765236960800346977422855567857949092961393425155998,
    1999999999999999999999999999968857019751933465946769488840133753358177715157818736340768179734194887223301076865120961837721430910700149051164243376329,
    1999999999999999999999999999875428079007733863787077955361504898651442322910190104169138274396248392788385648277383185492078120780777587140999973263469,
    1999999999999999999999999999501712316030935455148311821461537758105472688103402957573360344006816308518338586798836511977374353760765268605330986978108,
    1999999999999999999999999998006849264123741820593247286094441648417145095815892484626892299276988074591340845835267222199840331989672895515932022501357,
    1999999999999999999999999992027397056494967282372989148350416449592649877700060406853022721139296478253185736826410860227870567729174917755286582065282,
    1999999999999999999999999968109588225979869129491956656964063493155711421784089057594627399348531613620356654363099156871517251269858947097879446564937,
    1999999999999999999999999872438352903919476517967827644854617089184636262877911059237022172605342297960442303460076759048750431876518029873131857748814,
    1999999999999999999999999489753411615677906071871326851392278221727194263376262038711703560980639247968915210378873391789894010559042049965629218229473,
    1999999999999999999999997959013646462711624287485567757150070726727164443322327544819126872379137760131026638991444550551870988705423139179296578798749,
    1999999999999999999999991836054585850846497149946436653895608344002856009303032371119890313350475179267497739854806277014863711387010371389542289024192,
    1999999999999999999999967344218343403385988599852396620307640369518595745415809500302055620577164166023436429221432442857061719532579062110172176840728,
    1999999999999999999999869376873373613543954400475986556833873374189125959906114819383760250401409509179018756462263980846557462736752762779105958225503,
    1999999999999999999999477507493494454175817618966347436988483834592112898486268529343830464114814438014943102273650309403876083874938457156732025641119,
    1999999999999999999997910029973977816703270748863809102401780743720366582183952450327804985246910326777238863791097119323580852900605353952053815937923,
    1999999999999999999991640119895911266813087363429946080772649459370989113353402585309628322911394915134255534177808689294275122841886393207985528005004,
    1999999999999999999966560479583645067252419341315139061739021516284831266209620117811388173884367323112217252963332960063855201472879621756716831373723,
    1999999999999999999866241918334580269010795566786232065330860251937978640104251793694981149769083677171559941476371448211068171498086716740858500257736,
    1999999999999999999464967673338321076061073491555741355319528859548392278564704573453288578474694126119084784979723932633144420026223682017424889336911,
    1999999999999999997859870693353284304530553556795974925196376300090525493925496215267101199864812737848158313471832641302650234804002787998517033290890,
    1999999999999999991439482773413137222702367676352051762252413912525428965978457580548251594030312944198355040819661781384825815288562787230697484891081,
    1999999999999999965757931093652548964091925892098639954063230040684542354553518952074708923998104586740805202624569980168617296580565147561697711685634,
    1999999999999999863031724374610197028886986555441481278424350154117462709497137377377877689851860655293874410659173239034820582823888241571467745735248,
    1999999999999999452126897498440806875856474014516347312551623970002081028897515068877390326481843774115534898886782249212841556189917785722465859348038,
    1999999999999997808507589993763527668362340742051587895000052990982294760582698436551743492820020966640095706341939979862295907625596443992708034706424,
    1999999999999991234030359975058913312432477910669911536760067027565840560353772240894741694496364162544607743738615243985918851630797640368618073790956,
    1999999999999964936121439900312495473459750637897030419226243460868048015292302509145211695109525633461721826707171531171272206520968918362654317946894,
    1999999999999859744485759602479457473516421086293467729704702364438089447298111589986282561926516413172327855192344966581163642518204719636054361876884,
    1999999999999438977943038429589439168904036019000060427759455068127957570228245385304952834135056622978790527292307757061284424580706315959468153258398,
    1999999999997755911772154033103505073007698443821045230054939422781847471370434578252913388455672967896733280236955856694553223982131009346613163182454,
    1999999999991023647088621168345994648883029202930628182361986727015669361877171337118226735330544977425814041894261254508567905761611951784719324292519,
    1999999999964094588354565248295568214759278374992551601709559185648751560475090410101901362212625956628610067269978026746035297447348786263105255725622,
    1999999999856378353419550191767700980520960666219031603906082782450252004755295100710655970845473203534812640342533581542463044530538886656057032331316,
    1999999999425513413698827944437283552178178915836570505421419415929129876728158310430959024534403737399582118947469641013036329871667991475652055203678,
    1999999997702053655125346615589108216801074832388564246835658276669692368085494426459047425765444343936496137404683628640693946893292069662836332906808,
    1999999990808214625781943866279212297917788606378905648061505653357151940783062550953678283094779170790728250291436595628157431953218879290849757890733,
    1999999963232858587616693830805819429010152102485560706750627578109197659442272877345353850625347541349156256216376458358647471307626027037573199590290,
    1999999852931435702289462961414775713896402311377845538129464291142688323835278344213794393823545120308556563073571681459411364064621989282491436171566,
    1999999411725764438320456435477531354232527798698603202783591983795314298926125248692655016899203774344886033571568880092860507983427891839310577564403,
    1999997646903403819858051420343052038096535845779530078447725058910223617156939593260880708132779703399784938434970883823331048916718937087354152399745,
    1999990587619152343023160251400239799105975267244375308221473973487646602226286704782019247656260815023596081008989582504999982931150752524799862040410,
    1999962350565202285313980875457135432347834501888670183880315390161642138953180131089012452054005144336964737664043973930216034008515773920076375044556,
    1999849403678289081843292982392766448701212937604435660488167346002967442773768266958700348317873675209525171342438364071365169855374821901937234693233,
    1999397637392408440231531299332344393700122162515459249288247575852763337509429550083803211055326146527371051148382791910671924403940930454181665723238,
    1997590912410344785429543209518201388886407229409223588685634147371219811904314807662378488532788342082328550602584103789876050609693628772346039303074,
    1990369453344393772489673906218959843150949737459714123667225931569780333789173075945058168539296780575448986236596396692283573019975521437821137552265,
    1961570560806460898252364472268478073947867461786672190005832177090613027099210127830129971706601526519789732559755156936262192169676340218297090381810,
    1847759065022573512256366378793576573644833251727284972230195462561070015002204717429679869700689192195926051564495766061738355159808402855066443999115,
    1414213562373095048801688724209698078569671875376948073176679737990732478462107038850387534327641572735013846230912297024924836055850737212644121497099,
    0]

theorem rootToPi {n : ℕ} {l u p q : ℝ}
    (h : l ≤ sqrtTwoAddSeries 0 n ∧ sqrtTwoAddSeries 0 n ≤ u)
    (hl : u ≤ 2 - (p / 2^(n+1)) ^ 2)
    (hu : 2 - ((q - 1 / 4^n) / 2^(n+1)) ^ 2 ≤ l)
    (hp : 1 / 4^n ≤ q) : p ≤ π ∧ π ≤ q := by
  constructor
  · apply le_of_lt
    apply pi_lower_bound_start n
    rw [Nat.cast_zero, zero_div]
    exact h.2.trans hl
  · apply le_of_lt
    apply pi_upper_bound_start n
    · rw [Nat.cast_zero, zero_div]
      exact hu.trans h.1
    · exact hp

theorem precisePi :
    (3141592653589793238462643383279502884197169399375105820974944592307:ℝ) / 10^66 ≤ π ∧ π ≤ (3141592653589793238462643383279502884197169399375105820974944592308:ℝ) / 10^66 := by
  have h := rootEst (d := 10^150) (by decide) rootData 1999999999999999999999999999999999999999999999999999999999999999999998569984478540144811618856257141249305353188967511473009858832678041275348328981209 rfl
  rw [show rootData.length = 115 from rfl] at h
  refine rootToPi h ?_ ?_ ?_ <;> norm_num

def xiFloor (b : Bool) : ℕ := if b then 104642271013512568303504514863970523016388437389965802436724130 else 120830486676530509171640130126134726315275746129811762345190176
def rFloor (b : Bool) : ℕ := if b then 11103133480351419740467176056184873870079180750843669852894 else 11284336116219687631138250634463766699654693645019583471881
def qFloor (b : Bool) : ℕ := if b then 65828721011296651343826767131632685237007171307771473672 else 43213918263772249774417737171728011275728109810633082980

theorem triangularBounds :
    (866025403784438646763723170752936183471402626905190314027903489725:ℝ)/10^66 ≤ sqrt 3 / 2 ∧ sqrt 3 / 2 ≤ (866025403784438646763723170752936183471402626905190314027903489726:ℝ)/10^66 := by
  constructor
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply le_sqrt_of_sq_le
    norm_num
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), sqrt_le_left (by positivity)]
    norm_num

theorem xiBounds (b : Bool) :
    (xiFloor b:ℝ)/10^63 ≤ π * shape b / 26 ∧
    π * shape b / 26 ≤ ((xiFloor b:ℝ)+1)/10^63 := by
  cases b
  · simp only [shape, Bool.false_eq_true, ite_false, mul_one, xiFloor]
    exact ⟨le_trans (by norm_num) (div_le_div_of_nonneg_right precisePi.1 (by norm_num)),
      le_trans (div_le_div_of_nonneg_right precisePi.2 (by norm_num)) (by norm_num)⟩
  · simp only [shape, ite_true, xiFloor]
    have lo := mul_le_mul precisePi.1 triangularBounds.1 (by positivity) pi_pos.le
    have hi := mul_le_mul precisePi.2 triangularBounds.2 (by positivity) (by positivity)
    exact ⟨le_trans (by norm_num) (div_le_div_of_nonneg_right lo (by norm_num)),
      le_trans (div_le_div_of_nonneg_right hi (by norm_num)) (by norm_num)⟩

-- Numerator of the first n Taylor terms over the common denominator n! d^n.
def partialNum (x d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (partialNum x d n + x^n) * d * (n+1)

theorem partialVal (x d n : ℕ) (hd : 0 < d) :
    (∑ i ∈ Finset.range n, ((x:ℝ)/d)^i / (i.factorial:ℝ)) =
    (partialNum x d n:ℝ) / ((n.factorial:ℝ)*(d:ℝ)^n) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  induction n with
  | zero => simp [partialNum]
  | succ n ih =>
    have hn : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Finset.sum_range_succ, ih, partialNum, Nat.factorial_succ, div_pow, pow_succ (d:ℝ)]
    push_cast
    field_simp

theorem expLower (x d n r u : ℕ) (hd : 0 < d) (hu : 0 < u)
    (h : r * (n.factorial * d ^ n) ≤ partialNum x d n * u) :
    (r:ℝ) / u ≤ exp ((x:ℝ) / d) := by
  have hl := sum_le_exp_of_nonneg (x := (x:ℝ)/d) (by positivity) n
  rw [partialVal x d n hd] at hl
  apply le_trans _ hl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem expUpper (x d n r u : ℕ) (hd : 0 < d) (hu : 0 < u) (hx : x ≤ d) (hn : 0 < n)
    (h : (partialNum x d n * n + x^n*(n+1))*u ≤ r * (n.factorial*d^n*n)) :
    exp ((x:ℝ) / d) ≤ (r:ℝ) / u := by
  have hx' : (x:ℝ)/d ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hx)
  have hl := exp_bound' (by positivity) hx' hn
  rw [partialVal x d n hd] at hl
  apply le_trans hl
  calc
    _ = ((partialNum x d n:ℝ)*n + (x:ℝ)^n*((n:ℝ)+1)) / ((n.factorial:ℝ)*d^n*n) := by
      rw [div_pow]
      field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h

theorem rCertLow (b : Bool) :
    rFloor b * (Nat.factorial 35 * (10^63)^35) ≤ partialNum (xiFloor b) (10^63) 35 * 10^58 := by
  cases b <;> exact Nat.le_of_ble_eq_true rfl

theorem rCertHigh (b : Bool) :
    (partialNum (xiFloor b+1) (10^63) 35 * 35 + (xiFloor b+1)^35*(35+1))*10^58 ≤
      (rFloor b+1) * (Nat.factorial 35*(10^63)^35*35) := by
  cases b <;> exact Nat.le_of_ble_eq_true rfl

theorem rBounds (b : Bool) :
    (rFloor b:ℝ)/10^58 ≤ exp (π * shape b / 26) ∧
    exp (π * shape b / 26) ≤ ((rFloor b:ℝ)+1)/10^58 := by
  have h₁ := expLower (xiFloor b) (10^63) 35 (rFloor b) (10^58) (by decide) (by decide)
    (rCertLow b)
  have h₂ := expUpper (xiFloor b+1) (10^63) 35 (rFloor b+1) (10^58) (by decide) (by decide)
    (by cases b <;> decide) (by decide) (rCertHigh b)
  norm_num at h₁ h₂
  have h := xiBounds b
  norm_num at h ⊢
  exact ⟨h₁.trans (exp_le_exp.mpr h.1), (exp_le_exp.mpr h.2).trans h₂⟩


theorem qBounds (b : Bool) :
    (qFloor b:ℝ)/10^57 ≤ exp (-π * shape b) ∧
    exp (-π * shape b) ≤ ((qFloor b:ℝ)+1)/10^57 := by
  have hpos : (0:ℝ) < rFloor b := by cases b <;> norm_num [rFloor]
  have eq : exp (-π * shape b) = (exp (π * shape b / 26)^26)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg]
    congr 1
    push_cast
    ring
  rw [eq]
  have lo := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (rBounds b).1 26)
  have hi := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (rBounds b).2 26)
  simp only [one_div] at lo hi
  refine ⟨le_trans ?_ hi, le_trans lo ?_⟩ <;> rw [div_pow, inv_div] <;>
    cases b <;> norm_num [qFloor, rFloor]

def signedTarget (n w : ℤ) : ℤ := if (n*(n-1)/2) % 2 = 0 then w else -w

-- Remove the sign before comparing integer endpoints for the power q^(n²).
def fitBounds (q : ℕ) (n w : ℤ) : Prop :=
  let N := n.natAbs^2
  (signedTarget n w - 2) * ((10:ℤ)^57)^N ≤ ((q:ℤ)^N)*D ∧
  ((q:ℤ)+1)^N*D ≤ (signedTarget n w + 2)*((10:ℤ)^57)^N

theorem checkBounds (b : Bool) (j : Fin 13) :
    fitBounds (qFloor b) ((j.val:ℤ)-6) (W b j) := by
  cases b <;> fin_cases j <;> unfold fitBounds <;> decide


theorem fitted (b : Bool) (n w : ℤ) (h : fitBounds (qFloor b) n w) :
    |fg (shape b) n - (w:ℝ)/D| ≤ 2/(D:ℝ) := by
  have hd : (0:ℝ) < D := by unfold D; positivity
  have eq : exp (-π*shape b*(n:ℝ)^2) = exp (-π*shape b)^(n.natAbs^2) := by
    rw [← exp_nat_mul, mul_comm (-π * shape b)]
    congr 2
    rw [Nat.cast_pow, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  obtain ⟨hl,hu⟩ := h
  have hl' : ((signedTarget n w:ℝ)-2)/D ≤ ((qFloor b:ℝ)/10^57)^(n.natAbs^2) := by
    rw [div_pow, div_le_div_iff₀ hd (by positivity)]
    exact_mod_cast hl
  have hu' : (((qFloor b:ℝ)+1)/10^57)^(n.natAbs^2) ≤ ((signedTarget n w:ℝ)+2)/D := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hd]
    exact_mod_cast hu
  have lo := hl'.trans (pow_le_pow_left₀ (by positivity) (qBounds b).1 _)
  have hi := (pow_le_pow_left₀ (by positivity) (qBounds b).2 _).trans hu'
  rw [sub_div] at lo
  rw [add_div] at hi
  rw [fg, eq, abs_le]
  by_cases hs : (n*(n-1)/2) % 2 = 0
  · simp only [signedTarget, ite_eq_left hs, one_mul] at lo hi ⊢
    constructor <;> linarith
  · simp only [signedTarget, ite_eq_right hs, neg_one_mul, Int.cast_neg, neg_div] at lo hi ⊢
    constructor <;> linarith

theorem scalar (b : Bool) :
    Real.exp (-Real.pi*shape b) ≤ 1/10 ∧
    ∀ j : Fin 13, |fg (shape b) ((j.val:ℤ)-6) - (W b j:ℝ)/D| ≤ 2/(D:ℝ) := by
  refine ⟨(qBounds b).2.trans ?_, fun j => fitted b _ _ (checkBounds b j)⟩
  cases b <;> norm_num [qFloor]

end Moment175


namespace Moment175

theorem validBounds (b : Bool) (k : ℕ) (hk : valid b k) :
    1 ≤ k ∧ (xiFloor b + 1) * 52 ≤ 10^63 * k := by
  rcases hk with ⟨rfl, rfl|rfl|rfl|rfl⟩|⟨rfl, rfl|rfl|rfl|rfl⟩ <;> decide

theorem momentLower (b : Bool) (k : ℕ) (hk : valid b k) :
    R b k * (Nat.factorial 24 * (10^63*k)^24) ≤
      partialNum (xiFloor b * 52) (10^63*k) 24 * 10^18 := by
  rcases hk with ⟨rfl, rfl|rfl|rfl|rfl⟩|⟨rfl, rfl|rfl|rfl|rfl⟩ <;> exact Nat.le_of_ble_eq_true rfl

theorem momentUpper (b : Bool) (k : ℕ) (hk : valid b k) :
    (partialNum ((xiFloor b + 1)*52) (10^63*k) 24 * 24 + ((xiFloor b + 1)*52)^24 * (24+1))*10^18 ≤
      (R b k+1) * (Nat.factorial 24 * (10^63*k)^24 * 24) := by
  rcases hk with ⟨rfl, rfl|rfl|rfl|rfl⟩|⟨rfl, rfl|rfl|rfl|rfl⟩ <;> exact Nat.le_of_ble_eq_true rfl

theorem coeffExp (b : Bool) (k : ℕ) (hk : valid b k) :
    (R b k:ℝ)/10^18 ≤ Real.exp (2*Real.pi*shape b/k) ∧
    Real.exp (2*Real.pi*shape b/k) ≤ ((R b k:ℝ)+1)/10^18 := by
  obtain ⟨h₁,h₂⟩ := validBounds b k hk
  have hkp : 0 < k := h₁
  have hlow := expLower (xiFloor b*52) (10^63*k) 24 (R b k) (10^18)
    (by positivity) (by decide) (momentLower b k hk)
  have hhigh := expUpper ((xiFloor b+1)*52) (10^63*k) 24 (R b k+1) (10^18)
    (by positivity) (by decide) h₂ (by decide) (momentUpper b k hk)
  have lo := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (xiBounds b).1 (by norm_num : (0:ℝ) ≤ 52)) (Nat.cast_nonneg (α:=ℝ) k)
  have hi := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (xiBounds b).2 (by norm_num : (0:ℝ) ≤ 52)) (Nat.cast_nonneg (α:=ℝ) k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hlow hhigh
  refine ⟨hlow.trans (Real.exp_le_exp.mpr ?_), (Real.exp_le_exp.mpr ?_).trans hhigh⟩
  · convert lo using 1 <;> ring
  · convert hi using 1 <;> ring

end Moment175

namespace Moment175

def minTotal (b : Bool) (k : ℕ) : ℕ :=
  if b = true ∧ k = 25 then 8348752622304985401788919 else
  if b = true ∧ k = 26 then 9065572038947350609696199 else
  if b = true ∧ k = 49 then 68476763754980085028532386 else
  if b = true ∧ k = 50 then 75094896641001572455560929 else
  if b = false ∧ k = 24 then 2396639136153908360610572 else
  if b = false ∧ k = 25 then 2478512487091054421928180 else
  if b = false ∧ k = 50 then 6169686350409207874755774 else
  if b = false ∧ k = 52 then 6668928862630660384049608 else 0

def maxTotal (b : Bool) (k : ℕ) : ℕ :=
  if b = true ∧ k = 25 then 8348752622304985551364456 else
  if b = true ∧ k = 26 then 9065572038947350784738259 else
  if b = true ∧ k = 49 then 68476763754980089609773288 else
  if b = true ∧ k = 50 then 75094896641001577680099274 else
  if b = false ∧ k = 24 then 2396639136153908370075958 else
  if b = false ∧ k = 25 then 2478512487091054432528932 else
  if b = false ∧ k = 50 then 6169686350409207987238048 else
  if b = false ∧ k = 52 then 6668928862630660516500977 else 0

end Moment175


namespace Moment175

def shapeInt (b : Bool) : ℕ :=
  if b then 866025403784438646763723170752936183471402626905190314027903489725 else 10^66

theorem shapeBounds (b : Bool) :
    (shapeInt b:ℝ)/10^66 ≤ shape b ∧ shape b ≤ ((shapeInt b:ℝ)+1)/10^66 := by
  cases b
  · norm_num [shapeInt,shape]
  · have h := triangularBounds
    norm_num [shapeInt,shape] at h ⊢
    exact h

theorem mCert (b : Bool) (k : ℕ) (hk : valid b k) :
    (floorM b k)^2 * 10^48 * 2 * k * (shapeInt b + 1) ≤ (minTotal b k * 10^8)^2 * 10^66 ∧
    (maxTotal b k * 10^8)^2 * 10^66 ≤ (floorM b k + 1)^2 * 10^48 * 2 * k * shapeInt b := by
  rcases hk with ⟨rfl, rfl|rfl|rfl|rfl⟩|⟨rfl, rfl|rfl|rfl|rfl⟩ <;> decide

theorem realBounds (b : Bool) (k : ℕ) (hk : valid b k) (x : ℝ)
    (hl : (minTotal b k:ℝ) ≤ 10^24*x) (hh : 10^24*x ≤ (maxTotal b k:ℝ)) :
    (floorM b k:ℝ)/10^8 ≤ x / Real.sqrt (2*(k:ℝ)*shape b) ∧
    x / Real.sqrt (2*(k:ℝ)*shape b) ≤ ((floorM b k:ℝ)+1)/10^8 := by
  have hk' : 0 < k := (validBounds b k hk).1
  have ha : 0 < shape b := by cases b <;> simp [shape]
  have hp : 0 < 2*(k:ℝ)*shape b := by positivity
  have l : (minTotal b k:ℝ) / 10^24 ≤ x := (div_le_iff₀' (by positivity)).mpr hl
  have u : x ≤ (maxTotal b k:ℝ) / 10^24 := (le_div_iff₀' (by positivity)).mpr hh
  have hx : 0 ≤ x := le_trans (by positivity) l
  have hL : (floorM b k:ℝ)^2 * 10^48 * 2 * k * ((shapeInt b:ℝ) + 1) ≤
      ((minTotal b k:ℝ) * 10^8)^2 * 10^66 := by exact_mod_cast (mCert b k hk).1
  have hU : ((maxTotal b k:ℝ) * 10^8)^2 * 10^66 ≤
      ((floorM b k:ℝ) + 1)^2 * 10^48 * 2 * k * (shapeInt b:ℝ) := by
    exact_mod_cast (mCert b k hk).2
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hp.le, mul_pow]
    calc
      _ ≤ (floorM b k:ℝ)^2 * (2*(k:ℝ)*(((shapeInt b:ℝ)+1)/10^66)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (shapeBounds b).2 (by positivity)) (by positivity)
      _ ≤ ((minTotal b k:ℝ)/10^24)^2 * (10^8:ℝ)^2 := by linarith only [hL]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) l 2) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
    calc
      _ ≤ ((maxTotal b k:ℝ)/10^24)^2 * (10^8:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx u 2) (by positivity)
      _ ≤ ((floorM b k:ℝ)+1)^2 * (2*(k:ℝ)*((shapeInt b:ℝ)/10^66)) := by linarith only [hU]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (shapeBounds b).1 (by positivity)) (by positivity)

end Moment175

namespace Moment175

theorem totals (b : Bool) (k : ℕ) (hk : valid b k) :
    total lo b k = minTotal b k ∧ total hi b k = maxTotal b k := by
  rcases hk with ⟨rfl, rfl|rfl|rfl|rfl⟩|⟨rfl, rfl|rfl|rfl|rfl⟩ <;> decide +kernel

end Moment175

namespace Moment175

theorem actual (b : Bool) (k : ℕ) (hk : valid b k) :
    (floorM b k:ℝ)/10^8 ≤ normSum b k / Real.sqrt (2*(k:ℝ)*shape b) ∧
    normSum b k / Real.sqrt (2*(k:ℝ)*shape b) ≤ ((floorM b k:ℝ)+1)/10^8 := by
  obtain ⟨hq,hw⟩ := scalar b
  obtain ⟨h₁,h₂⟩ := coeffExp b k hk
  have u := sandwich b k hk hq h₁ h₂ hw
  rw [(totals b k hk).1, (totals b k hk).2] at u
  exact realBounds b k hk _ u.1 u.2

end Moment175

namespace Moment175

open MeasureTheory

theorem moment_point {z p q u v x y : ℝ} (hz : 0 ≤ z)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hx : 0 < x) (hy : 0 < y) :
    z ^ (u * p + v * q) / (x ^ u * y ^ v) ≤ u * (z ^ p / x) + v * (z ^ q / y) := by
  have hp' := Real.rpow_nonneg hz p
  have hq' := Real.rpow_nonneg hz q
  have h := Real.geom_mean_le_arith_mean2_weighted hu hv
    (div_nonneg hp' hx.le) (div_nonneg hq' hy.le) huv
  rw [Real.div_rpow hp' hx.le, Real.div_rpow hq' hy.le, div_mul_div_comm,
    ← Real.rpow_mul hz, ← Real.rpow_mul hz, mul_comm p u, mul_comm q v,
    ← Real.rpow_add_of_nonneg hz (mul_nonneg hu hp.le) (mul_nonneg hv hq.le)] at h
  exact h

theorem logconvex_measure {X : Type} [MeasurableSpace X] (μ : Measure X)
    (g : X → ℝ) (hg : ∀ z, 0 ≤ g z) (A : ℝ) (hA : 0 < A)
    (I : ℝ → ℝ) (hi : ∀ p : ℝ, 0 < p → (∫ z, g z ^ p ∂μ) = I p * A)
    (hint : ∀ p : ℝ, 0 < p → Integrable (fun z => g z ^ p) μ)
    (hpos : ∀ p : ℝ, 0 < p → 0 < I p) :
    ConvexOn ℝ (Set.Ioi (0:ℝ)) (fun p => Real.log (I p)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro p hp q hq u v hu hv huv
  have hr : 0 < u * p + v * q := convex_Ioi (𝕜 := ℝ) (0:ℝ) hp hq hu hv huv
  have hx := hpos p hp
  have hy := hpos q hq
  have hu' := Real.rpow_pos_of_pos hx u
  have hv' := Real.rpow_pos_of_pos hy v
  have h₁ := ((hint p hp).div_const (I p)).const_mul u
  have h₂ := ((hint q hq).div_const (I q)).const_mul v
  have h := integral_mono ((hint _ hr).div_const ((I p) ^ u * (I q) ^ v))
    (h₁.add h₂) (fun z => moment_point (hg z) hp hq hu hv huv hx hy)
  simp only [Pi.add_apply] at h
  rw [integral_div, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    integral_div, integral_div, hi _ hr, hi _ hp, hi _ hq,
    mul_div_cancel_left₀ _ hx.ne', mul_div_cancel_left₀ _ hy.ne',
    ← add_mul, huv, one_mul, div_le_iff₀ (mul_pos hu' hv'), mul_comm A,
    mul_le_mul_iff_left₀ hA] at h
  have hout := Real.log_le_log (hpos _ hr) h
  rw [Real.log_mul hu'.ne' hv'.ne', Real.log_rpow hx, Real.log_rpow hy] at hout
  exact hout

theorem convex (f : ℝ → ℝ → ℂ) (a : ℝ) (ha : 0 < a)
    (hf : Continuous (Function.uncurry f)) (I : ℝ → ℝ)
    (hi : ∀ p : ℝ, I p = (∫ t in (0:ℝ)..(2*Real.pi),
      ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), ‖f t y‖^p)/(2*Real.pi*Real.sqrt a))
    (hp : ∀ p : ℝ, 0 < p → 0 < I p) :
    ConvexOn ℝ (Set.Ioi (0:ℝ)) (fun p => Real.log (I p)) := by
  let S := Set.Ioc (0:ℝ) (2 * Real.pi)
  let T := Set.Ioc (-Real.sqrt a / 2) (Real.sqrt a / 2)
  let μ : Measure (ℝ × ℝ) := (volume.prod volume).restrict (S ×ˢ T)
  let g : ℝ × ℝ → ℝ := fun z => ‖Function.uncurry f z‖
  have hint (p : ℝ) (hp' : 0 < p) : Integrable (fun z => g z ^ p) μ := by
    have hc : Continuous (fun z => g z ^ p) :=
      hf.norm.rpow_const (fun _ => Or.inr hp'.le)
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hA : 0 < 2 * Real.pi * Real.sqrt a := by positivity
  refine logconvex_measure μ g (fun _ => norm_nonneg _) _ hA I ?_ hint hp
  intro p hp'
  have h₁ : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have h₂ : -Real.sqrt a / 2 ≤ Real.sqrt a / 2 := by
    linarith [Real.sqrt_nonneg a]
  rw [hi p, div_mul_cancel₀ _ hA.ne', intervalIntegral.integral_of_le h₁]
  simp only [intervalIntegral.integral_of_le h₂]
  exact setIntegral_prod (μ := volume) (ν := volume) (s := S) (t := T)
    (fun z => g z ^ p) (hint p hp')

end Moment175

namespace Moment175

theorem cmpLine (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (x y z : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z-x)*f y ≤ (z-y)*f x + (y-x)*f z := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  rcases hyz.eq_or_lt with rfl | hyz
  · simp
  exact hf.secant_mono_aux1 hx ((hx.trans hxy).trans hyz) hxy hyz

theorem cmpLogs (S T : ℝ → ℝ) (hS : ConvexOn ℝ (Set.Ioi 0) S)
    (hT : ConvexOn ℝ (Set.Ioi 0) T)
    (hlow : 2*S 48+3*S 100+S 104+6*T 50+2*T 52+2*T 98 < 10*S 50+6*T 100)
    (hhigh : 2*S 48+S 104+2*T 52+2*T 98 < 4*S 50+3*T 100)
    (β : ℝ) (hl : 101/2 ≤ β) (hu : β ≤ 52) :
    2*T β - T (2*β) < 2*S β - S (2*β) := by
  have ht1 := cmpLine T hT 50 β 52 (by norm_num) (by linarith) hu
  have ht2 := cmpLine T hT 98 100 (2*β) (by norm_num) (by norm_num) (by linarith)
  have hs1 := cmpLine S hS 48 50 β (by norm_num) (by norm_num) (by linarith)
  have hs2 := cmpLine S hS 100 (2*β) 104 (by norm_num) (by linarith) (by linarith)
  have hp := sub_pos.mpr hlow
  have hq := sub_pos.mpr hhigh
  have ht := mul_nonneg (sub_nonneg.mpr hu) hp.le
  rcases hl.eq_or_lt with he | he
  · have hr := mul_pos (sub_pos.mpr (show β < 52 by linarith)) hp
    have hz := mul_nonneg (sub_nonneg.mpr hl) hq.le
    linarith only [hr, hz, ht1, ht2, hs1, hs2]
  · have hr := mul_pos (sub_pos.mpr he) hq
    linarith only [ht, hr, ht1, ht2, hs1, hs2]

theorem cmpTable (a b c d e f g h : ℝ)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha₁ : 35051459/10^8 ≤ a) (hb₁ : 806947179/10^8 ≤ b)
    (hc₁ : c ≤ 34592507/10^8) (hd₁ : d ≤ 61696864/10^8) (he₁ : e ≤ 65394228/10^8)
    (hf₁ : f ≤ 126873604/10^8) (hg₁ : g ≤ 135091563/10^8) (hh₁ : h ≤ 743301268/10^8) :
    2*Real.log c + 3*Real.log d + Real.log e + 6*Real.log f + 2*Real.log g + 2*Real.log h <
      10*Real.log a + 6*Real.log b ∧
    2*Real.log c + Real.log e + 2*Real.log g + 2*Real.log h < 4*Real.log a + 3*Real.log b := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha₁
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) hb₁
  have hl : c^2*d^3*e*f^6*g^2*h^2 < a^10*b^6 := by
    calc
      _ ≤ ((34592507:ℝ)/10^8)^2*(61696864/10^8)^3*(65394228/10^8)*
          (126873604/10^8)^6*(135091563/10^8)^2*(743301268/10^8)^2 := by gcongr
      _ < ((35051459:ℝ)/10^8)^10*(806947179/10^8)^6 := by norm_num
      _ ≤ _ := by gcongr
  have hu : c^2*e*g^2*h^2 < a^4*b^3 := by
    calc
      _ ≤ ((34592507:ℝ)/10^8)^2*(65394228/10^8)*(135091563/10^8)^2*(743301268/10^8)^2 := by gcongr
      _ < ((35051459:ℝ)/10^8)^4*(806947179/10^8)^3 := by norm_num
      _ ≤ _ := by gcongr
  have hl' := Real.log_lt_log (by positivity) hl
  have hu' := Real.log_lt_log (by positivity) hu
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at hl' hu'
  exact ⟨hl', hu'⟩

theorem compareMom (M : Bool → ℝ → ℝ) (hp : ∀ b p, 0 < p → 0 < M b p)
    (hc : ∀ b, ConvexOn ℝ (Set.Ioi (0:ℝ)) (fun p => Real.log (M b p)))
    (hm : ∀ b k, valid b k → (floorM b k:ℝ)/10^8 ≤ M b (2*(k:ℝ)) ∧
      M b (2*(k:ℝ)) ≤ ((floorM b k:ℝ)+1)/10^8)
    (β : ℝ) (hl : 101/2 ≤ β) (hu : β ≤ 52) :
    M true β ^ 2 / M true (2*β) < M false β ^ 2 / M false (2*β) := by
  have hLow := cmpTable (M false 50) (M true 100) (M false 48) (M false 100)
    (M false 104) (M true 50) (M true 52) (M true 98)
    (hp _ _ (by norm_num)) (hp _ _ (by norm_num)) (hp _ _ (by norm_num))
    (hp _ _ (by norm_num)) (hp _ _ (by norm_num)) (hp _ _ (by norm_num))
    (by have h := (hm false 25 (by simp [valid])).1; norm_num [floorM] at h ⊢; exact h)
    (by have h := (hm true 50 (by simp [valid])).1; norm_num [floorM] at h ⊢; exact h)
    (by have h := (hm false 24 (by simp [valid])).2; norm_num [floorM] at h ⊢; exact h)
    (by have h := (hm false 50 (by simp [valid])).2; norm_num [floorM] at h ⊢; exact h)
    (by have h := (hm false 52 (by simp [valid])).2; norm_num [floorM] at h ⊢; exact h)
    (by have h := (hm true 25 (by simp [valid])).2; norm_num [floorM] at h ⊢; exact h)
    (by have h := (hm true 26 (by simp [valid])).2; norm_num [floorM] at h ⊢; exact h)
    (by have h := (hm true 49 (by simp [valid])).2; norm_num [floorM] at h ⊢; exact h)
  have hβ : 0 < β := by linarith
  have htwo : 0 < 2*β := by positivity
  have hg := cmpLogs _ _ (hc false) (hc true) hLow.1 hLow.2 β hl hu
  have ht := hp true β hβ
  have hs := hp false β hβ
  have ht' := hp true (2*β) htwo
  have hs' := hp false (2*β) htwo
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) ht'.ne', Real.log_div (by positivity) hs'.ne',
    Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  exact hg

end Moment175

namespace Theta175

noncomputable def wave (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((n:ℝ)*t:ℝ):ℂ))

noncomputable def base (a y : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi*(1/2)*(n:ℝ)^2:ℝ):ℂ) -
    ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))

noncomputable def conv (k : ℕ) (c : ℤ → ℂ) (s : ℤ) : ℂ :=
  ∑' v : Fin k → ℤ, if ∑ j, v j = s then ∏ j, c (v j) else 0

noncomputable def amp (a : ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  ∑' v : Fin k → ℤ, if ∑ j, v j = s then
    ∏ j, (if (v j*(v j-1)/2) % 2 = 0 then (1:ℝ) else -1)*
      Real.exp (-Real.pi*a*(v j:ℝ)^2) else 0

noncomputable def mass (a : ℝ) (k : ℕ) (s : ℤ) (y : ℝ) : ℝ :=
  ‖conv k (base a y) s‖ ^ 2

end Theta175

namespace Jac175

open Theta175

noncomputable def z (a t y : ℝ) : ℂ :=
  ((t/(2*Real.pi) : ℝ) : ℂ) + ((y*Real.sqrt a : ℝ) : ℂ)*Complex.I

noncomputable def tau (a : ℝ) : ℂ := ⟨1/2,a⟩

theorem term (a : ℝ) (ha : 0 < a) (t y : ℝ) (n : ℤ) :
    base a y n * wave n t =
      Complex.exp ((-Real.pi*y^2 : ℝ) : ℂ) * jacobiTheta₂_term n (z a t y) (tau a) := by
  rw [base, wave, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  apply congrArg Complex.exp
  rw [sq (n:ℂ)]
  apply Complex.ext <;>
    simp only [z, tau, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im] <;> norm_num
  · linear_combination -Real.pi*(n:ℝ)^2 * Real.sq_sqrt ha.le
  · field_simp
    ring

theorem summ (a : ℝ) (ha : 0 < a) (y : ℝ) :
    Summable (fun n => ‖base a y n‖) := by
  have hs := (summable_jacobiTheta₂_term_iff (z a 0 y) (tau a)).mpr ha
  have he (n : ℤ) : base a y n =
      Complex.exp ((-Real.pi*y^2 : ℝ) : ℂ) * jacobiTheta₂_term n (z a 0 y) (tau a) := by
    simpa [wave] using term a ha 0 y n
  simp only [he]
  exact (hs.mul_left _).norm

theorem cont (a : ℝ) (ha : 0 < a) :
    Continuous (fun p : ℝ × ℝ => ∑' n : ℤ, base a p.2 n * wave n p.1) := by
  have hJ : Continuous (fun w : ℂ => jacobiTheta₂ w (tau a)) :=
    continuous_iff_continuousAt.mpr fun w =>
      (differentiableAt_jacobiTheta₂_fst w (τ := tau a) ha).continuousAt
  have hz : Continuous (fun p : ℝ × ℝ => z a p.1 p.2) := by
    unfold z
    fun_prop
  simp only [term a ha, tsum_mul_left]
  exact Continuous.mul (by fun_prop) (hJ.comp hz)

end Jac175

namespace Hor175

open Theta175 MeasureTheory AddCircle

theorem tensor (k : ℕ) (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) :
    HasSum (fun v : Fin k → ℤ => ∏ j, c (v j)) ((∑' n, c n)^k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', ← (Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)).hasSum_iff]
    have hp : Summable (fun a : ℤ × (Fin k → ℤ) => c a.1 * ∏ j, c (a.2 j)) :=
      summable_mul_of_summable_norm (f := c) (g := fun v : Fin k → ℤ => ∏ j, c (v j))
        hc ih.summable.norm
    simp only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have h₀ := HasSum.mul (f := c) (g := fun v : Fin k → ℤ => ∏ j, c (v j)) hc.of_norm.hasSum ih hp
    exact h₀

theorem grouped (k : ℕ) (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) :
    HasSum (conv k c) ((∑' n, c n)^k) := by
  have h := (tensor k c hc).tsum_fiberwise (fun v => ∑ j, v j)
  convert h using 1
  funext s
  rw [tsum_subtype _ (fun v : Fin k → ℤ => ∏ j, c (v j))]
  unfold Theta175.conv
  apply tsum_congr
  intro v
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]

theorem powerSeries (k : ℕ) (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) (t : ℝ) :
    (∑' n : ℤ, c n * wave n t)^k = ∑' s, conv k c s * wave s t := by
  have h : Summable (fun n => ‖c n * wave n t‖) := by
    simpa [norm_mul, wave, Complex.norm_exp] using hc
  rw [← (grouped k (fun n => c n * wave n t) h).tsum_eq]
  apply tsum_congr
  intro s
  unfold Theta175.conv
  rw [← tsum_mul_right]
  apply tsum_congr
  intro v
  by_cases hv : ∑ j, v j = s
  · rw [ite_eq_left hv, ite_eq_left hv, Finset.prod_mul_distrib, ← hv]
    congr 1
    simp only [wave, ← Complex.exp_sum, Int.cast_sum, Finset.sum_mul, Complex.ofReal_sum,
      Finset.mul_sum]
  · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]

theorem circle (T : ℝ) (hT : 0 < T) (d : ℤ → ℂ) (hd : Summable (fun n => ‖d n‖)) :
    let _ : Fact (0 < T) := ⟨hT⟩
    HasSum (fun n => ‖d n‖^2)
      (T⁻¹ * ∫ t in (0:ℝ)..T, ‖∑' n, fourier n (t : AddCircle T) • d n‖^2) := by
  let _ : Fact (0 < T) := ⟨hT⟩
  let g (x : AddCircle T) : ℂ := ∑' n, fourier n x • d n
  have hg : Continuous g := by
    apply continuous_tsum (f := fun n (x : AddCircle T) => fourier n x • d n)
      (fun _ => by fun_prop) hd
    intro n x
    simp
  have hl : MemLp g 2 haarAddCircle := hg.memLp_of_hasCompactSupport (.of_compactSpace _)
  have he : fourierCoeff g = d := fourierCoeff_tsum_fourier_smul hd
  have hp := hasSum_sq_fourierCoeff hl.toLp
  have hi : (∫ t : AddCircle T, ‖hl.toLp g t‖^2 ∂haarAddCircle) =
      (∫ t : AddCircle T, ‖g t‖^2 ∂haarAddCircle) := by
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with x hx
    rw [hx]
  rw [fourierCoeff_congr_ae hl.coeFn_toLp, he, hi, integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage T 0, zero_add] at hp
  exact hp

theorem parseval (k : ℕ) (_hk : 1 ≤ k) (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) :
    (∫ t in (0:ℝ)..(2*Real.pi), ‖∑' n : ℤ, c n * wave n t‖^(2*k:ℕ)) =
      (2*Real.pi)*(∑' s : ℤ, ‖conv k c s‖^2) ∧ Summable (fun s : ℤ => ‖conv k c s‖^2) := by
  have hT : 0 < 2 * Real.pi := by positivity
  let _ : Fact (0 < 2 * Real.pi) := ⟨hT⟩
  have hp := circle _ hT (conv k c) (grouped k c hc).summable.norm
  refine ⟨?_, hp.summable⟩
  rw [hp.tsum_eq, mul_inv_cancel_left₀ hT.ne']
  apply intervalIntegral.integral_congr
  intro t _
  have hw (n : ℤ) :
      fourier n (t : AddCircle (2 * Real.pi)) = wave n t := by
    rw [fourier_coe_apply]
    unfold Theta175.wave
    congr 1
    push_cast
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  dsimp only
  rw [Nat.mul_comm 2 k, pow_mul, ← norm_pow, powerSeries k c hc t]
  simp_rw [hw, smul_eq_mul, mul_comm (wave _ _)]

end Hor175

namespace Phase175

open Theta175

theorem tilt (k : ℕ) (s : ℤ) (f : ℤ → ℂ) (c d : ℂ) :
    ‖Theta175.conv k (fun n => Complex.exp (c + (n:ℂ)*d) * f n) s‖^2 =
      Real.exp (2*((k:ℝ)*c.re + (s:ℝ)*d.re)) * ‖Theta175.conv k f s‖^2 := by
  have he : Theta175.conv k (fun n => Complex.exp (c + (n:ℂ)*d) * f n) s =
      Complex.exp ((k:ℂ)*c + (s:ℂ)*d) * Theta175.conv k f s := by
    unfold Theta175.conv
    rw [← tsum_mul_left]
    apply tsum_congr
    intro v
    by_cases hv : ∑ j, v j = s
    · rw [ite_eq_left hv, ite_eq_left hv, Finset.prod_mul_distrib, ← Complex.exp_sum,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← Int.cast_sum, hv]
    · rw [ite_eq_right hv, ite_eq_right hv, mul_zero]
  rw [he, norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
  simp [Complex.mul_re]

theorem shift (a : ℝ) (k : ℕ) (s l : ℤ) (y : ℝ) :
    mass a k (s + (k:ℤ)*l) y = mass a k s (y + (l:ℝ)*Real.sqrt a) := by
  have hs : Theta175.conv k (base a y) (s + (k:ℤ)*l) =
      Theta175.conv k (fun n => base a y (n+l)) s := by
    unfold Theta175.conv
    rw [← (Equiv.addRight (fun _ : Fin k => l)).tsum_eq]
    apply tsum_congr
    intro v
    change (if (∑ j, (v j+l)) = s + (k:ℤ)*l then ∏ j, base a y (v j+l) else 0) = _
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_left_inj]
  let c := ((Real.pi/2*(l:ℝ)^2:ℝ):ℂ)*Complex.I
  let d := ((Real.pi*(l:ℝ):ℝ):ℂ)*Complex.I
  have he : (fun n => base a y (n+l)) = fun n : ℤ =>
      Complex.exp (c + (n:ℂ)*d) * base a (y+(l:ℝ)*Real.sqrt a) n := by
    funext n
    unfold base
    rw [← Complex.exp_add]
    congr 1
    dsimp only [c, d]
    push_cast
    ring
  unfold mass
  rw [hs, he, tilt]
  have hh (x : ℝ) : ((x:ℂ) * Complex.I).re = 0 := by simp
  rw [show c.re = 0 from hh _, show d.re = 0 from hh _]
  simp

theorem phase (n : ℤ) :
    Complex.exp ((((n*(n-1)/2:ℤ):ℂ)) * ((Real.pi:ℂ) * Complex.I)) =
      Complex.ofReal (if (n*(n-1)/2) % 2 = 0 then (1:ℝ) else -1) := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]
  simp only [Int.even_iff]
  split <;> simp

theorem value (a : ℝ) (ha : 0 < a) (k : ℕ) (s : ℤ) (y : ℝ) :
    mass a k s y =
      Real.exp (-2*Real.pi*((k:ℝ)*y^2+2*(s:ℝ)*Real.sqrt a*y)) * (amp a k s)^2 := by
  let f := fun n : ℤ => (if (n*(n-1)/2) % 2 = 0 then (1:ℝ) else -1)*
    Real.exp (-Real.pi*a*(n:ℝ)^2)
  let c := ((-Real.pi*y^2:ℝ):ℂ)
  let d := ((-2*Real.pi*Real.sqrt a*y:ℝ):ℂ) + ((Real.pi/2:ℝ):ℂ)*Complex.I
  have hcoef : Theta175.conv k (fun n => (f n : ℂ)) s = (amp a k s : ℂ) := by
    unfold Theta175.conv amp
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro v
    split
    · rw [Complex.ofReal_prod]
    · exact Complex.ofReal_zero.symm
  have he : base a y = (fun n : ℤ => Complex.exp (c+(n:ℂ)*d) * (f n:ℂ)) := by
    funext n
    have hm : 2*(n*(n-1)/2) = n*(n-1) := by
      apply Int.mul_ediv_cancel'
      rcases Int.emod_two_eq_zero_or_one n with hn | hn
      · exact dvd_mul_of_dvd_left (by omega) _
      · exact dvd_mul_of_dvd_right (by omega) _
    have hmc : 2*((n*(n-1)/2:ℤ):ℂ) = (n:ℂ)*((n:ℂ)-1) := by exact_mod_cast hm
    have hs : (Real.sqrt a:ℂ)^2 = (a:ℂ) := by exact_mod_cast Real.sq_sqrt ha.le
    dsimp only [base, f, c, d]
    rw [Complex.ofReal_mul (if (n*(n-1)/2) % 2 = 0 then (1:ℝ) else -1), ← phase,
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination -(Real.pi:ℂ)*Complex.I/2 * hmc - (Real.pi:ℂ)*(n:ℂ)^2 * hs
  have hcr : c.re = -Real.pi*y^2 := Complex.ofReal_re _
  have hdr : d.re = -2*Real.pi*Real.sqrt a*y := by
    dsimp only [d]
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
  unfold mass
  rw [he, tilt, hcr, hdr, hcoef, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [show 2*((k:ℝ)*(-Real.pi*y^2)+(s:ℝ)*(-2*Real.pi*Real.sqrt a*y)) =
    -2*Real.pi*((k:ℝ)*y^2+2*(s:ℝ)*Real.sqrt a*y) by ring]

end Phase175

namespace Tile175

theorem splitSum (k : ℕ) (hk : 1 ≤ k) (f : ℤ → ℝ) (hf : Summable f) :
    (∑' s : ℤ, f s) =
      ∑ s ∈ Finset.Ico (-(((k+1)/2:ℕ):ℤ)) (((k/2:ℕ):ℤ)), ∑' l : ℤ, f (s + (k:ℤ)*l) := by
  let a := -(((k+1)/2:ℕ):ℤ)
  let b := (((k/2:ℕ):ℤ))
  let S := Finset.Ico a b
  have hpos : 0 < (k:ℤ) := by omega
  have hlen : b = a + (k:ℤ) := by dsimp only [a, b]; omega
  have hr (n : ℤ) : a + (n-a) % (k:ℤ) ∈ S := by
    apply Finset.mem_Ico.mpr
    have hlo := Int.emod_nonneg (n-a) hpos.ne'
    have hhi := Int.emod_lt_of_pos (n-a) hpos
    omega
  let e : (↥S × ℤ) ≃ ℤ :=
    { toFun := fun x => x.1.val + (k:ℤ)*x.2
      invFun := fun n => (⟨a + (n-a) % (k:ℤ), hr n⟩, (n-a) / (k:ℤ))
      left_inv := by
        rintro ⟨s, l⟩
        obtain ⟨hs, hs'⟩ := Finset.mem_Ico.mp s.property
        have h0 : 0 ≤ s.val - a := by omega
        have h1 : s.val - a < (k:ℤ) := by omega
        have he : s.val + (k:ℤ)*l - a = s.val - a + (k:ℤ)*l := by omega
        refine Prod.ext (Subtype.ext ?_) ?_
        · change a + (s.val + (k:ℤ)*l - a) % (k:ℤ) = s.val
          rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
          omega
        · change (s.val + (k:ℤ)*l - a) / (k:ℤ) = l
          rw [he, Int.add_mul_ediv_left _ _ hpos.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
      right_inv := by
        intro n
        change a + (n-a) % (k:ℤ) + (k:ℤ)*((n-a) / (k:ℤ)) = n
        rw [add_assoc, Int.emod_add_mul_ediv]
        omega }
  have he : Summable (fun p => f (e p)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, he.tsum_prod, tsum_fintype]
  exact Finset.sum_coe_sort S (fun s => ∑' l : ℤ, f (s + (k:ℤ)*l))

end Tile175

namespace Vert175

open MeasureTheory
open scoped ENNReal

theorem period (T : ℝ) (hT : 0 < T) (g : ℝ → ℝ) (hg : Integrable g) :
    (∫ y in (-T/2)..(T/2), ∑' l : ℤ, g (y+(l:ℝ)*T)) = ∫ y, g y := by
  have hdom := isAddFundamentalDomain_Ioc hT (-T/2)
  rw [show -T/2+T = T/2 by ring] at hdom
  let F (u : AddSubgroup.zmultiples T) (y : ℝ) := g (u +ᵥ y)
  have hsum : (fun y : ℝ => ∑' l : ℤ, g (y+(l:ℝ)*T)) =
      fun y => ∑' u : AddSubgroup.zmultiples T, F u y := by
    funext y
    rw [← Equiv.tsum_eq (AddSubgroup.zmultiplesEquivInt hT.ne').symm.toEquiv (fun u => F u y)]
    apply tsum_congr
    intro n
    change g (y+(n:ℝ)*T) = g ((AddSubgroup.zmultiplesEquivInt hT.ne').symm n +ᵥ y)
    rw [AddSubgroup.vadd_def, vadd_eq_add, AddSubgroup.coe_zmultiplesEquivInt_symm_apply,
      zsmul_eq_mul, add_comm]
  rw [hsum, intervalIntegral.integral_of_le (by linarith)]
  refine Eq.trans ?_ (hdom.integral_eq_tsum'' g hg).symm
  apply integral_tsum (f := F)
  · intro u
    exact (hg.comp_add_left (u : ℝ)).aestronglyMeasurable.restrict
  · have he := hdom.lintegral_eq_tsum'' (fun y => ‖g y‖ₑ)
    exact he ▸ hg.hasFiniteIntegral.ne

theorem unfoldGauss (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) (s : ℤ) (m : ℝ) :
    let g := fun y : ℝ =>
      Real.exp (-2*Real.pi*((k:ℝ)*y^2+2*(s:ℝ)*Real.sqrt a*y)) * m^2
    IntervalIntegrable (fun y : ℝ => ∑' l : ℤ, g (y + (l:ℝ)*Real.sqrt a))
      MeasureTheory.volume (-Real.sqrt a/2) (Real.sqrt a/2) ∧
    (∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), ∑' l : ℤ, g (y+(l:ℝ)*Real.sqrt a)) =
      Real.exp (2*Real.pi*a*(s:ℝ)^2/k)*m^2/Real.sqrt (2*(k:ℝ)) := by
  intro g
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  let B := 2*Real.pi*(k:ℝ)
  let C := Real.exp (2*Real.pi*a*(s:ℝ)^2/k)*m^2
  let t := (s:ℝ)*Real.sqrt a/k
  have hB : 0 < B := by unfold B; positivity
  have hg : g = fun y => C * Real.exp (-B * (y+t)^2) := by
    funext y
    have he : -2*Real.pi*((k:ℝ)*y^2+2*(s:ℝ)*Real.sqrt a*y) =
        2*Real.pi*a*(s:ℝ)^2/k + -B*(y+t)^2 := by
      calc
        _ = 2*Real.pi*(Real.sqrt a)^2*(s:ℝ)^2/k + -B*(y+t)^2 := by
          unfold B t
          field_simp
          ring
        _ = _ := by rw [Real.sq_sqrt ha.le]
    unfold g C
    rw [he, Real.exp_add]
    ring
  have hgi : Integrable g := by
    rw [hg]
    exact ((integrable_exp_neg_mul_sq hB).comp_add_right t).const_mul C
  have heq : (∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), ∑' l : ℤ, g (y+(l:ℝ)*Real.sqrt a)) =
      Real.exp (2*Real.pi*a*(s:ℝ)^2/k)*m^2/Real.sqrt (2*(k:ℝ)) := by
    rw [period _ (Real.sqrt_pos_of_pos ha) g hgi, hg, integral_const_mul,
      integral_add_right_eq_self (fun y => Real.exp (-B*y^2)) t,
      integral_gaussian, show Real.pi/B = (2*(k:ℝ))⁻¹ by unfold B; field_simp,
      Real.sqrt_inv, div_eq_mul_inv C]
  refine ⟨?_,heq⟩
  by_cases hm : m = 0
  · simp [g, hm]
  · apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
    rw [heq]
    exact ne_of_gt (by positivity)

end Vert175

open Theta175

/-- The residue formula obtained by horizontal Parseval and vertical integration. -/
theorem Moment175.moment : (by
  classical
  exact (let U := fun (a σ t y : ℝ) => ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
let I := fun (a σ p : ℝ) =>
 (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
    ‖U a σ t y‖^p)/(2*Real.pi*Real.sqrt a)

∀ a : ℝ, 0 < a → ∀ k : ℕ, 1 ≤ k →
let coeff := fun s : ℤ => ∑' v : Fin k → ℤ, if ∑ j, v j = s then
 ∏ j, (if (v j*(v j-1)/2) % 2 = 0 then (1:ℝ) else -1)*
  Real.exp (-Real.pi*a*(v j:ℝ)^2) else 0
I a (1/2) (2*(k:ℝ)) =
 (∑ s ∈ Finset.Ico (-(((k+1)/2:ℕ):ℤ)) (((k/2:ℕ):ℤ)),
   Real.exp (2*Real.pi*a*(s:ℝ)^2/k)*(coeff s)^2)/Real.sqrt (2*(k:ℝ)*a))) := by
  classical
  intro U I a ha k hk coeff
  let h := Real.sqrt a
  let S := Finset.Ico (-(((k+1)/2:ℕ):ℤ)) (((k/2:ℕ):ℤ))
  let g := fun (s : ℤ) (y : ℝ) =>
    Real.exp (-2*Real.pi*((k:ℝ)*y^2+2*(s:ℝ)*h*y)) * (coeff s)^2
  let q := fun (s : ℤ) (y : ℝ) => ∑' l : ℤ, g s (y + (l:ℝ)*h)
  let F := fun t y : ℝ => ‖∑' n : ℤ, base a y n * wave n t‖^(2*k:ℕ)
  have cF : Continuous (Function.uncurry F) := (Jac175.cont a ha).norm.pow _
  have eqF (t y : ℝ) : ‖U a (1/2) t y‖^(2*(k:ℝ)) = F t y := by
    have e : U a (1/2) t y = ∑' n : ℤ, base a y n * wave n t := by
      apply tsum_congr
      intro n
      unfold base wave
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold F
    rw [e, show (2*(k:ℝ)) = ((2*k:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hor (y : ℝ) : (∫ t in (0:ℝ)..(2*Real.pi), F t y) =
      (2*Real.pi) * ∑ s ∈ S, q s y := by
    obtain ⟨h1,h2⟩ := Hor175.parseval k hk (base a y) (Jac175.summ a ha y)
    change _ = (2*Real.pi) * ∑' s : ℤ, mass a k s y at h1
    rw [Tile175.splitSum k hk (fun s => mass a k s y) h2] at h1
    refine h1.trans (congrArg ((2*Real.pi)*·) ?_)
    apply Finset.sum_congr rfl
    intro s _
    apply tsum_congr
    intro l
    exact (Phase175.shift a k s l y).trans (Phase175.value a ha k s _)
  have vert (s : ℤ) : IntervalIntegrable (q s) MeasureTheory.volume (-h/2) (h/2) ∧
      (∫ y in (-h/2)..(h/2), q s y) =
        Real.exp (2*Real.pi*a*(s:ℝ)^2/k)*(coeff s)^2/Real.sqrt (2*(k:ℝ)) :=
    Vert175.unfoldGauss a ha k hk s (coeff s)
  have hint : MeasureTheory.IntegrableOn (Function.uncurry F)
      (Set.uIoc 0 (2*Real.pi) ×ˢ Set.uIoc (-h/2) (h/2)) := by
    apply (cF.continuousOn.integrableOn_compact
      (isCompact_uIcc (a:=0) (b:=2*Real.pi) |>.prod (isCompact_uIcc (a:=-h/2) (b:=h/2)))).mono_set
    exact Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc
  unfold I
  simp_rw [eqF]
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
  simp_rw [hor]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun s _ => (vert s).1)]
  simp_rw [fun s => (vert s).2]
  rw [← Finset.sum_div, Real.sqrt_mul (show 0 ≤ 2*(k:ℝ) by positivity)]
  unfold S
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  field_simp

namespace Data141

open MeasureTheory
noncomputable section

def U (a σ t y : ℝ) : ℂ := ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))

def Z (p : ℝ × ℝ) : ℂ := (p.1:ℂ) + Complex.I*(p.2:ℂ)

def D (R : ℝ) := {p : ℝ × ℝ | p.1^2 + p.2^2 < R^2}

def rect (a : ℝ) := Set.Ioc 0 (2*Real.pi) ×ˢ Set.Ioc (-Real.sqrt a/2) (Real.sqrt a/2)

def shift (a : ℝ) (w v : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 + 2*Real.pi*Real.sqrt a*v.1, w.2 + v.2)

def trial (β : ℝ) (f : ℂ → ℂ) (v : ℝ × ℝ) : ℝ :=
  ((‖f (Z v)‖ * Real.exp (-Real.pi*(v.1^2+v.2^2)/2))^β-1)^2

def poly (n : ℕ) (c : Fin n → ℂ) (z : ℂ) : ℂ := ∑ i, c i * z^i.val

def opt (β R : ℝ) : ℝ := sInf {u : ℝ | ∃ n : ℕ, ∃ c : Fin n → ℂ,
  u = (∫ v in D R, trial β (poly n c) v) / (Real.pi * R^2)}

end

end Data141

open Data141 MeasureTheory

namespace Jac141

noncomputable def z (a t y : ℝ) : ℂ :=
  ((t/(2*Real.pi) : ℝ) : ℂ) + ((y*Real.sqrt a : ℝ) : ℂ)*Complex.I

noncomputable def tau (a σ : ℝ) : ℂ := ⟨σ,a⟩

theorem term (a σ t y : ℝ) (ha : 0 < a) (n : ℤ) :
    Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
      ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ)) =
      Complex.exp ((-Real.pi*y^2 : ℝ) : ℂ) * jacobiTheta₂_term n (z a t y) (tau a σ) := by
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  apply congrArg Complex.exp
  rw [sq (n:ℂ)]
  apply Complex.ext <;>
    simp only [z, tau, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im] <;> norm_num
  · linear_combination -Real.pi*(n:ℝ)^2 * Real.sq_sqrt ha.le
  · field_simp
    ring

theorem eqTheta (a σ t y : ℝ) (ha : 0 < a) :
    U a σ t y = Complex.exp ((-Real.pi*y^2 : ℝ) : ℂ) * jacobiTheta₂ (z a t y) (tau a σ) := by
  simp only [U, term a σ t y ha, tsum_mul_left, jacobiTheta₂]

theorem cont (a σ : ℝ) (ha : 0 < a) :
    Continuous (fun p : ℝ × ℝ => U a σ p.1 p.2) := by
  have hJ : Continuous (fun w : ℂ => jacobiTheta₂ w (tau a σ)) :=
    continuous_iff_continuousAt.mpr fun w =>
      (differentiableAt_jacobiTheta₂_fst w (τ := tau a σ) ha).continuousAt
  have hz : Continuous (fun p : ℝ × ℝ => z a p.1 p.2) := by
    unfold z
    fun_prop
  simp only [eqTheta a σ _ _ ha]
  exact Continuous.mul (by fun_prop) (hJ.comp hz)

noncomputable def scale (y : ℝ) (w : ℂ) : ℂ :=
  ((Real.pi/2:ℝ):ℂ) * w^2 + ((2*Real.pi*y:ℝ):ℂ) * Complex.I * w - ((Real.pi*y^2:ℝ):ℂ)

theorem scaleRe (y : ℝ) (v : ℝ × ℝ) :
    (scale y (Z v)).re + -Real.pi*(v.1^2+v.2^2)/2 = -Real.pi*(y+v.2)^2 := by
  rw [scale, sq (Z v)]
  simp only [Z, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem shiftZ (a t y : ℝ) (v : ℝ × ℝ) :
    z a (shift a (t,y) v).1 (shift a (t,y) v).2 = (Real.sqrt a:ℂ)*Z v + z a t y := by
  simp only [z, shift, Z]
  push_cast
  field_simp
  ring

theorem rep (a σ t y b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ v : ℝ × ℝ,
      ‖f (Z v)‖ * Real.exp (-Real.pi*(v.1^2+v.2^2)/2) =
        b * ‖U a σ (shift a (t,y) v).1 (shift a (t,y) v).2‖ := by
  have hJ : Differentiable ℂ (fun w : ℂ => jacobiTheta₂ w (tau a σ)) :=
    fun w => differentiableAt_jacobiTheta₂_fst w (τ := tau a σ) ha
  refine ⟨fun w => (b:ℂ) * Complex.exp (scale y w) *
    jacobiTheta₂ ((Real.sqrt a:ℂ)*w + z a t y) (tau a σ), ?_, ?_⟩
  · have hg : Differentiable ℂ (fun w : ℂ => (Real.sqrt a:ℂ)*w + z a t y) := by fun_prop
    apply Differentiable.mul _ (hJ.comp hg)
    unfold scale
    fun_prop
  · intro v
    rw [eqTheta _ _ _ _ ha, shiftZ]
    simp only [shift, norm_mul, Complex.norm_exp, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg hb.le]
    rw [← scaleRe, Real.exp_add]
    ring

theorem exists_nonzero (a σ : ℝ) (ha : 0 < a) :
    ∃ t ∈ Set.Ioo 0 (2*Real.pi), U a σ t 0 ≠ 0 := by
  have hT : 0 < 2 * Real.pi := by positivity
  let _ : Fact (0 < 2 * Real.pi) := ⟨hT⟩
  let d (n : ℤ) := jacobiTheta₂_term n 0 (tau a σ)
  have hd : Summable (fun n => ‖d n‖) :=
    ((summable_jacobiTheta₂_term_iff 0 (tau a σ)).mpr ha).norm
  let F (x : AddCircle (2 * Real.pi)) : ℂ := ∑' n, fourier n x • d n
  have hF : fourierCoeff F = d := fourierCoeff_tsum_fourier_smul hd
  have hv (t : ℝ) : F (t : AddCircle (2*Real.pi)) = U a σ t 0 := by
    rw [eqTheta _ _ _ _ ha]
    simp only [zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    unfold F jacobiTheta₂
    apply tsum_congr
    intro n
    unfold d
    rw [fourier_coe_apply, jacobiTheta₂_term, jacobiTheta₂_term, smul_eq_mul, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [z, zero_mul, Complex.ofReal_zero, mul_zero, zero_add, add_zero,
      Complex.ofReal_div]
    ring
  by_contra! hzero
  have hcoeff : fourierCoeff F 0 = 0 := by
    rw [fourierCoeff_eq_intervalIntegral _ 0 0, zero_add]
    have hi : (∫ t in (0:ℝ)..(2*Real.pi),
        fourier (-(0 : ℤ)) (t : AddCircle (2*Real.pi)) • F t) =
        ∫ _t in (0:ℝ)..(2*Real.pi), (0 : ℂ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hT.le
      intro t ht
      dsimp only
      rw [hv, hzero t ht, smul_zero]
    rw [hi]
    simp
  rw [hF] at hcoeff
  simp [d, jacobiTheta₂_term] at hcoeff

end Jac141

namespace Cell141

theorem period (a σ t y : ℝ) : U a σ (t + 2 * Real.pi) y = U a σ t y := by
  unfold U
  apply tsum_congr
  intro n
  rw [← mul_one (Complex.exp (Complex.I * ((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
      ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))),
      ← Complex.exp_int_mul_two_pi_mul_I n, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

theorem vertical (a σ t y : ℝ) :
    ‖U a σ t (y + Real.sqrt a)‖ = ‖U a σ (t + (-2 * Real.pi * σ)) y‖ := by
  have he : U a σ t (y + Real.sqrt a) =
      Complex.exp (((Real.pi * σ - t : ℝ) : ℂ) * Complex.I) *
        U a σ (t + (-2 * Real.pi * σ)) y := by
    unfold U
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun n : ℤ => Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+
        (n:ℝ)*(t + (-2 * Real.pi * σ)) : ℝ) : ℂ) -
        ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))), ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Equiv.coe_addRight]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem move (f : ℝ → ℝ) (l T b : ℝ) (hf : Function.Periodic f T) :
    (∫ t in l..l+T, f (t+b)) = ∫ t in l..l+T, f t := by
  rw [intervalIntegral.integral_comp_add_right, show l + T + b = l+b+T by ring]
  exact hf.intervalIntegral_add_eq _ _

theorem vol (R : ℝ) (hR : 0 < R) :
    volume.real (D R) = Real.pi * R^2 ∧ volume (D R) < ⊤ := by
  have hm : MeasurableSet (D R) :=
    isOpen_lt (by fun_prop) (by fun_prop) |>.measurableSet
  have hd : Complex.measurableEquivRealProd ⁻¹' D R = Metric.ball 0 R := by
    ext z
    change z.re^2 + z.im^2 < R^2 ↔ z ∈ Metric.ball (0 : ℂ) R
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg z) hR.le,
      Complex.sq_norm, Complex.normSq_apply, sq z.re, sq z.im]
  have hv := Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet
  rw [hd, Complex.volume_ball] at hv
  constructor
  · rw [measureReal_def, ← hv, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal, mul_comm]
    rfl
  · rw [← hv]
    finiteness

end Cell141

namespace Period141

theorem int (a : ℝ) (F : ℝ × ℝ → ℝ) (hc : Continuous F) : IntegrableOn F (rect a) :=
  (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem box (a : ℝ) (F : ℝ × ℝ → ℝ) (hc : Continuous F) :
    (∫ w in rect a, F w) =
      ∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), F (t,y) := by
  have h : -Real.sqrt a / 2 ≤ Real.sqrt a / 2 := by linarith [Real.sqrt_nonneg a]
  rw [Measure.volume_eq_prod, rect, setIntegral_prod F (int a F hc),
    intervalIntegral.integral_of_le (by positivity)]
  simp_rw [intervalIntegral.integral_of_le h]

theorem flip (a : ℝ) (F : ℝ × ℝ → ℝ) (hc : Continuous F) :
    (∫ w in rect a, F w) =
      ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), ∫ t in (0:ℝ)..(0+2*Real.pi), F (t,y) := by
  have h : -Real.sqrt a / 2 ≤ Real.sqrt a / 2 := by linarith [Real.sqrt_nonneg a]
  have k := int a F hc
  unfold IntegrableOn rect at k
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at k
  rw [Measure.volume_eq_prod, rect, ← Measure.prod_restrict, integral_prod_symm F k,
    intervalIntegral.integral_of_le h, zero_add]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

theorem avg (a σ : ℝ) (g : ℝ → ℝ)
    (h : Continuous (fun p : ℝ × ℝ => g ‖U a σ p.1 p.2‖)) (v : ℝ × ℝ) :
    (∫ w in rect a, g ‖U a σ (shift a w v).1 (shift a w v).2‖) =
      ∫ w in rect a, g ‖U a σ w.1 w.2‖ := by
  let f (y t : ℝ) := g ‖U a σ t y‖
  let H (y : ℝ) := ∫ t in (0:ℝ)..(0 + 2 * Real.pi), f y t
  have ht (y : ℝ) : Function.Periodic (f y) (2 * Real.pi) := by
    intro t
    unfold f
    rw [Cell141.period]
  have hy : Function.Periodic H (Real.sqrt a) := by
    intro y
    unfold H
    conv_lhs => enter [1,t]; unfold f; rw [Cell141.vertical]
    exact Cell141.move (f y) 0 (2 * Real.pi) (-2 * Real.pi * σ) (ht y)
  have hshift : Continuous (fun w => shift a w v) := by unfold shift; fun_prop
  rw [flip a (fun w => g ‖U a σ (shift a w v).1 (shift a w v).2‖) (h.comp hshift), flip a _ h]
  change (∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), ∫ t in (0:ℝ)..(0 + 2 * Real.pi),
      f (y+v.2) (t + 2*Real.pi*Real.sqrt a*v.1)) =
        ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), H y
  simp_rw [Cell141.move _ _ _ _ (ht _)]
  rw [show Real.sqrt a/2 = -Real.sqrt a/2 + Real.sqrt a by ring]
  exact Cell141.move H _ _ _ hy

end Period141

namespace Moment141

noncomputable def value (a σ p : ℝ) (w : ℝ × ℝ) := ‖U a σ w.1 w.2‖^p

noncomputable def mean (a σ p : ℝ) :=
  (∫ w in rect a, value a σ p w) / (2 * Real.pi * Real.sqrt a)

theorem cont (a σ p : ℝ) (ha : 0 < a) (hp : 0 < p) : Continuous (value a σ p) :=
  (Jac141.cont a σ ha).norm.rpow_const (fun _ => .inr hp.le)

theorem pos (a σ p : ℝ) (ha : 0 < a) (hp : 0 < p) :
    0 < mean a σ p := by
  unfold mean
  apply div_pos _ (by positivity)
  have hc := cont a σ p ha hp
  obtain ⟨t,ht,ht0⟩ := Jac141.exists_nonzero a σ ha
  have hn : 0 ≤ value a σ p := fun w => Real.rpow_nonneg (norm_nonneg _) _
  rw [integral_pos_iff_support_of_nonneg hn (Period141.int a _ hc),
    Measure.restrict_apply hc.isOpen_support.measurableSet]
  let S := Set.Ioo 0 (2*Real.pi) ×ˢ Set.Ioo (-Real.sqrt a/2) (Real.sqrt a/2)
  have hs : S ⊆ rect a := Set.prod_mono Set.Ioo_subset_Ioc_self Set.Ioo_subset_Ioc_self
  have ho : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  refine lt_of_lt_of_le ?_ (measure_mono (Set.inter_subset_inter_right _ hs))
  apply (hc.isOpen_support.inter ho).measure_pos volume
  refine ⟨(t,0), ?_, ht, ?_⟩
  · exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr ht0) p).ne'
  · have h := Real.sqrt_pos.mpr ha
    change -Real.sqrt a / 2 < 0 ∧ 0 < Real.sqrt a / 2
    constructor <;> linarith

end Moment141

namespace Avg141

theorem area (a : ℝ) (ha : 0 < a) :
    volume.real (rect a) = 2 * Real.pi * Real.sqrt a := by
  have hs := Real.sqrt_pos.mpr ha
  unfold rect
  rw [Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Ioc_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi),
    Real.volume_real_Ioc_of_le (by linarith : -Real.sqrt a/2 ≤ Real.sqrt a/2)]
  ring

theorem avg (a R m : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hvol : volume.real (D R) = Real.pi * R^2) (F : ℝ × ℝ → ℝ) (hc : Continuous F)
    (hav : ∀ v, (∫ w in rect a, F (shift a w v)) = ∫ w in rect a, F w)
    (hm : ∀ w, m ≤ (∫ v in D R, F (shift a w v)) / (Real.pi * R^2)) :
    m ≤ (∫ w in rect a, F w) / (2 * Real.pi * Real.sqrt a) := by
  let S := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-Real.sqrt a/2) (Real.sqrt a/2)
  let T := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hT : IsCompact T := isCompact_Icc.prod isCompact_Icc
  have hr : rect a ⊆ S := Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hd : D R ⊆ T := by
    rintro ⟨x,y⟩ h
    change x^2 + y^2 < R^2 at h
    change (-R ≤ x ∧ x ≤ R) ∧ (-R ≤ y ∧ y ≤ R)
    constructor <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  have hcont : Continuous (Function.uncurry (fun w v => F (shift a w v))) := by
    unfold Function.uncurry shift
    fun_prop
  have hi : Integrable (Function.uncurry (fun w v => F (shift a w v)))
      ((volume.restrict (rect a)).prod (volume.restrict (D R))) := by
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact (hS.prod hT)).mono_set (Set.prod_mono hr hd)
  have hp : 0 < Real.pi * R^2 := by positivity
  have hconst : IntegrableOn (fun _ => m * (Real.pi * R^2)) (rect a) :=
    integrableOn_const ((measure_mono hr).trans_lt hS.measure_lt_top).ne
  have hbound : (∫ _ in rect a, m * (Real.pi * R^2)) ≤
      ∫ w in rect a, ∫ v in D R, F (shift a w v) :=
    integral_mono hconst hi.integral_prod_left (fun w => (le_div_iff₀ hp).mp (hm w))
  rw [setIntegral_const, area a ha, smul_eq_mul, integral_integral_swap hi] at hbound
  simp_rw [hav, setIntegral_const, hvol, smul_eq_mul] at hbound
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt a)).mpr
  apply (mul_le_mul_iff_right₀ hp).mp
  convert hbound using 1
  ring

end Avg141

namespace Approx141

open Filter Topology

theorem nonneg (β R : ℝ) : 0 ≤ opt β R := by
  apply Real.sInf_nonneg
  rintro _ ⟨n, c, rfl⟩
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)

theorem bound (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) :
    opt β R ≤ (∫ v in D R, trial β f v) / (Real.pi * R^2) := by
  have hfin : volume (D R) < ⊤ := by
    apply measure_lt_top_mono (t := Set.Icc (-R, -R) (R, R)) _ measure_Icc_lt_top
    intro v hv
    change v.1^2 + v.2^2 < R^2 at hv
    have h₁ := abs_le.mp (abs_le_of_sq_le_sq
      (show v.1^2 ≤ R^2 by nlinarith [sq_nonneg v.2]) hR.le)
    have h₂ := abs_le.mp (abs_le_of_sq_le_sq
      (show v.2^2 ≤ R^2 by nlinarith [sq_nonneg v.1]) hR.le)
    exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  have hmeas : MeasurableSet (D R) :=
    (isOpen_lt (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1^2 + p.2^2))
      (continuous_const (y := R^2))).measurableSet
  let a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  let P := fun n : ℕ => poly n (fun i => a i.val)
  have hP (n : ℕ) (z : ℂ) : P n z = ∑ i ∈ Finset.range n, a i * z^i :=
    Fin.sum_univ_eq_sum_range (fun i => a i * z^i) n
  have hsum (z : ℂ) : HasSum (fun n => a n * z^n) (f z) := by
    convert! Complex.hasSum_taylorSeries_of_entire hf 0 z using 1
    funext n
    simp only [a, sub_zero, smul_eq_mul]
    ring
  let M := ∑' i : ℕ, ‖a i * (R:ℂ)^i‖
  have hM : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
  have hbound (n : ℕ) (v : ℝ × ℝ) (hv : v ∈ D R) : ‖P n (Z v)‖ ≤ M := by
    have hz : ‖Z v‖ ≤ R := by
      apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [Z, sq] using (show v.1^2 + v.2^2 ≤ R^2 from le_of_lt hv)
    rw [hP]
    calc
      _ ≤ ∑ i ∈ Finset.range n, ‖a i * (Z v)^i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range n, ‖a i * (R:ℂ)^i‖ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_mul (a i) ((Z v)^i), norm_mul (a i) ((R:ℂ)^i), norm_pow, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz i) (norm_nonneg _)
      _ ≤ M := (summable_norm_iff.mpr (hsum R).summable).sum_le_tsum _
        (fun _ _ => norm_nonneg _)
  have hlim : Tendsto (fun n => ∫ v in D R, trial β (P n) v)
      atTop (𝓝 (∫ v in D R, trial β f v)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (M^β+1)^2)
    · intro n
      have hc : Continuous (trial β (P n)) := by
        unfold trial P poly Z
        fun_prop (disch := positivity)
      exact hc.aestronglyMeasurable
    · exact integrableOn_const hfin.ne
    · intro n
      filter_upwards [ae_restrict_mem hmeas] with v hv
      have hex : Real.exp (-Real.pi*(v.1^2+v.2^2)/2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (by positivity))
          (by positivity)
      have hmul := (mul_le_of_le_one_right (norm_nonneg (P n (Z v))) hex).trans (hbound n v hv)
      have hp := Real.rpow_le_rpow (by positivity) hmul hβ.le
      unfold trial
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq,
        abs_of_nonneg (show 0 ≤ M^β + 1 by positivity)]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_pos zero_lt_one]
        exact add_le_add_left hp _)
    · apply ae_of_all
      intro v
      have hcv : Tendsto (fun n => P n (Z v)) atTop (𝓝 (f (Z v))) := by
        simp only [hP]
        exact (hsum (Z v)).tendsto_sum_nat
      exact ((((hcv.norm.mul_const (Real.exp (-Real.pi*(v.1^2+v.2^2)/2))).rpow_const
        (Or.inr hβ.le)).sub_const 1).pow 2)
  apply ge_of_tendsto (hlim.div_const (Real.pi * R^2))
  apply Eventually.of_forall
  intro n
  unfold opt
  refine csInf_le ?_ ⟨n, fun i => a i.val, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨m, b, rfl⟩
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)

end Approx141

namespace Loss141

theorem conv (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (n : ℕ) (c : Fin n → ℂ) :
    (∫ x in (-R)..R, ∫ y in (-R)..R, if x^2+y^2 < R^2 then trial β (poly n c) (x,y) else 0) =
      ∫ v in D R, trial β (poly n c) v := by
  let F := trial β (poly n c)
  let I := Set.Ioc (-R) R
  have hD : MeasurableSet (D R) :=
    (isOpen_lt (f := fun p : ℝ × ℝ => p.1^2 + p.2^2) (by fun_prop)
      (continuous_const (y := R^2))).measurableSet
  have hsub : D R ⊆ I ×ˢ I := by
    rintro ⟨x, y⟩ h
    change x^2+y^2 < R^2 at h
    change (-R < x ∧ x ≤ R) ∧ (-R < y ∧ y ≤ R)
    constructor <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  have hF : Continuous F := by
    unfold F trial poly Z
    fun_prop (disch := first | exact fun _ => Or.inr hβ.le | positivity)
  have hi : IntegrableOn ((D R).indicator F) (I ×ˢ I) (volume.prod volume) := by
    apply IntegrableOn.indicator _ hD
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have he := setIntegral_prod _ hi
  rw [setIntegral_indicator hD, Set.inter_eq_right.mpr hsub, ← Measure.volume_eq_prod] at he
  simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : x^2+y^2 < R^2 <;> simp [Set.indicator, D, h, F]

end Loss141

namespace Bound141
open Moment141

theorem square (a σ β b : ℝ) (ha : 0 < a) (hp : 0 < β) :
    (∫ w in rect a, (b * value a σ β w - 1)^2) / (2 * Real.pi * Real.sqrt a) =
      b^2 * mean a σ (2*β) - 2*b * mean a σ β + 1 := by
  have hh : 0 < 2 * β := by positivity
  have h1 : Integrable (value a σ β) (volume.restrict (rect a)) :=
    Period141.int a _ (cont a σ β ha hp)
  have h2 : Integrable (value a σ (2*β)) (volume.restrict (rect a)) :=
    Period141.int a _ (cont a σ _ ha hh)
  have h3 : Integrable (fun _ : ℝ × ℝ => (1:ℝ)) (volume.restrict (rect a)) :=
    Period141.int a _ continuous_const
  have he (w : ℝ × ℝ) : (b * value a σ β w - 1)^2 =
      b^2 * value a σ (2*β) w - 2*b * value a σ β w + 1 := by
    unfold value
    rw [show (2:ℝ) * β = β * ↑(2:ℕ) by push_cast; ring,
      Real.rpow_mul_natCast (norm_nonneg _)]
    ring
  simp_rw [he]
  have hs : Integrable (fun w => b^2 * value a σ (2*β) w - 2*b * value a σ β w)
      (volume.restrict (rect a)) := (h2.const_mul (b^2)).sub (h1.const_mul (2*b))
  rw [integral_add hs h3,
    integral_sub (h2.const_mul _) (h1.const_mul _),
    integral_const_mul, integral_const_mul, setIntegral_const, Avg141.area a ha,
    smul_eq_mul]
  unfold mean
  have hA : 0 < 2 * Real.pi * Real.sqrt a := by positivity
  field_simp

theorem unscale (a σ β b R : ℝ) (ha : 0 < a) (hp : 0 < β) (hb : 0 < b) (hr : 0 < R) :
    opt β R ≤ b^2 * mean a σ (2*β) - 2*b * mean a σ β + 1 := by
  rw [← square a σ β b ha hp]
  let F := fun w => (b * value a σ β w - 1)^2
  have hF : Continuous F :=
    ((continuous_const.mul (cont a σ β ha hp)).sub continuous_const).pow 2
  have hh : ∀ v, (∫ w in rect a, F (shift a w v)) = ∫ w in rect a, F w :=
    Period141.avg a σ (fun u => (b*u^β - 1)^2) hF
  apply Avg141.avg a R (opt β R) ha hr (Cell141.vol R hr).1 F hF hh
  rintro ⟨t,y⟩
  obtain ⟨f,hf,he⟩ := Jac141.rep a σ t y (b ^ β⁻¹) ha (Real.rpow_pos_of_pos hb _)
  have heq (v : ℝ × ℝ) : F (shift a (t,y) v) = trial β f v := by
    unfold F value trial
    rw [he, Real.mul_rpow (Real.rpow_nonneg hb.le _) (norm_nonneg _),
      Real.rpow_inv_rpow hb.le hp.ne']
  simp_rw [heq]
  exact Approx141.bound β R hp hr f hf

theorem optimal (a σ β R : ℝ) (ha : 0 < a) (hp : 0 < β) (hr : 0 < R) :
    opt β R ≤ 1 - mean a σ β ^ 2 / mean a σ (2*β) := by
  have hh := pos a σ (2*β) ha (by positivity)
  apply le_trans (unscale a σ β (mean a σ β / mean a σ (2*β)) R ha hp
    (div_pos (pos a σ β ha hp) hh) hr)
  apply le_of_eq
  field_simp
  ring

end Bound141

theorem Moment175.lattice : (by
  classical
  exact (let U := fun (a σ t y : ℝ) => ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
let I := fun (a σ p : ℝ) =>
 (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
    ‖U a σ t y‖^p)/(2*Real.pi*Real.sqrt a)
let G := fun (a σ p : ℝ) => I a σ p ^ 2 / I a σ (2*p)
let reduced := fun a σ : ℝ => 0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2

let Z := fun (x y : ℝ) => (x:ℂ)+Complex.I*(y:ℂ)
let loss := fun (β R : ℝ) (n : ℕ) (c : Fin n → ℂ) =>
 (∫ x in (-R)..R, ∫ y in (-R)..R, if x^2+y^2 < R^2 then
    ((‖∑ i, c i*(Z x y)^i.val‖ * Real.exp (-Real.pi*(x^2+y^2)/2))^β-1)^2 else 0)/
    (Real.pi*R^2)
let plane := fun β : ℝ => 1-Filter.liminf (fun R => sInf {u : ℝ |
  ∃ n : ℕ, ∃ c : Fin n → ℂ, u = loss β R n c}) Filter.atTop

∀ β a σ : ℝ, 0 < β → reduced a σ → 0 < I a σ (2*β) ∧ G a σ β ≤ plane β)) := by
  classical
  intro U I G reduced Z loss plane β a σ hp ha
  have hmean (p : ℝ) (h : 0 < p) : I a σ p = Moment141.mean a σ p := by
    unfold Moment141.mean
    rw [Period141.box a _ (Moment141.cont a σ p ha.1 h)]
    rfl
  have hh : 0 < 2 * β := by positivity
  have hlim : Filter.liminf (fun R => sInf {u : ℝ |
      ∃ n : ℕ, ∃ c : Fin n → ℂ, u = loss β R n c}) Filter.atTop =
      Filter.liminf (opt β) Filter.atTop := by
    apply Filter.liminf_congr
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with R hR
    have he (n : ℕ) (c : Fin n → ℂ) : loss β R n c =
        (∫ v in Data141.D R, trial β (Data141.poly n c) v) / (Real.pi * R^2) :=
      congrArg (fun x : ℝ => x / (Real.pi * R^2)) (Loss141.conv β R hp hR n c)
    unfold opt
    simp_rw [he]
  constructor
  · rw [hmean _ hh]
    exact Moment141.pos a σ _ ha.1 hh
  · unfold G plane
    rw [hlim, hmean _ hp, hmean _ hh, le_sub_comm]
    apply Filter.liminf_le_of_frequently_le
    · apply Filter.Eventually.frequently
      filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with R hr
      exact Bound141.optimal a σ β R ha.1 hp hr
    · exact Filter.isBoundedUnder_of_eventually_ge
        (Filter.Eventually.of_forall (Approx141.nonneg β))

theorem Conjectures.EdgePublic.GeoContinuousCounterexample : (by
  classical
  exact (let U := fun (a σ t y : ℝ) => ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
let I := fun (a σ p : ℝ) =>
 (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
    ‖U a σ t y‖^p)/(2*Real.pi*Real.sqrt a)
let G := fun (a σ p : ℝ) => I a σ p ^ 2 / I a σ (2*p)
let tri := Real.sqrt 3/2
let reduced := fun a σ : ℝ => 0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2

let Z := fun (x y : ℝ) => (x:ℂ)+Complex.I*(y:ℂ)
let loss := fun (β R : ℝ) (n : ℕ) (c : Fin n → ℂ) =>
 (∫ x in (-R)..R, ∫ y in (-R)..R, if x^2+y^2 < R^2 then
    ((‖∑ i, c i*(Z x y)^i.val‖ * Real.exp (-Real.pi*(x^2+y^2)/2))^β-1)^2 else 0)/
    (Real.pi*R^2)
let plane := fun β : ℝ => 1-Filter.liminf (fun R => sInf {u : ℝ |
  ∃ n : ℕ, ∃ c : Fin n → ℂ, u = loss β R n c}) Filter.atTop

∀ β : ℝ, 101/2 ≤ β → β ≤ 52 → G tri (1/2) β < G 1 (1/2) β ∧ G 1 (1/2) β ≤ plane β)) := by
  classical
  intro U I G tri reduced Z loss plane β hl hu
  have hb : 0 < β := by linarith
  have ha (b : Bool) : reduced (Moment175.shape b) (1/2) := by
    cases b <;> norm_num [reduced, Moment175.shape, div_pow, Real.sq_sqrt]
  let M := fun (b : Bool) (p : ℝ) => I (Moment175.shape b) (1/2) p
  have hp (b : Bool) (p : ℝ) (h : 0 < p) : 0 < M b p := by
    have v : 0 < I (Moment175.shape b) (1/2) (2*(p/2)) :=
      (Moment175.lattice (p/2) _ _ (by positivity) (ha b)).1
    rw [show 2*(p/2) = p by ring] at v
    exact v
  have hc (b : Bool) : ConvexOn ℝ (Set.Ioi (0:ℝ)) (fun p => Real.log (M b p)) :=
    Moment175.convex (U (Moment175.shape b) (1/2)) _ (ha b).1
      (Jac141.cont _ _ (ha b).1) (M b) (fun _ => rfl) (hp b)
  have hm (b : Bool) (k : ℕ) (hk : Moment175.valid b k) :
      (Moment175.floorM b k:ℝ)/10^8 ≤ M b (2*(k:ℝ)) ∧
      M b (2*(k:ℝ)) ≤ ((Moment175.floorM b k:ℝ)+1)/10^8 := by
    have he : M b (2*(k:ℝ)) = Moment175.normSum b k /
        Real.sqrt (2*(k:ℝ)*Moment175.shape b) :=
      Moment175.moment _ (ha b).1 k (Moment175.validBounds b k hk).1
    rw [he]
    exact Moment175.actual b k hk
  exact ⟨Moment175.compareMom M hp hc hm β hl hu,
    (Moment175.lattice β 1 (1/2) hb (ha false)).2⟩
