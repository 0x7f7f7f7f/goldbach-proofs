import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.PiecesCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from WindowStatistics in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-!
Ordinary words on the signed patch and their averages on a residue line.
The word expansion is the arbitrary even degree version of the fourth moment.
-/

open Finset Real Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge Orders

variable {t b C η θ : ℝ} {z : Triple} {T q s n k N : ℕ} {U : Finset Triple}
    {P : Label}

def wordVal (z : Triple) (w : Fin n → U) : Triple := ∑ i, moveBy z U (w i)

def relations (z : Triple) (U : Finset Triple) (n : ℕ) :=
  univ.filter fun w : Fin n → U => wordVal z w = 0

lemma word_eq (z : Triple) (w : Fin n → U) :
    wordVal z w = prod (∑ i, (w i).val) z := by
  apply ofTriple_inj
  simp only [wordVal,moveBy,map_sum,ofTriple_mul,sum_mul]

lemma word_zero (hz : z ≠ 0) (w : Fin n → U) (h : wordVal z w = 0) :
    (∑ i, (w i).val) = 0 := by
  apply prod_injective hz
  change prod _ z = prod 0 z
  rw [← word_eq,h]
  exact ofTriple_inj (by rw [ofTriple_mul,map_zero,zero_mul])

lemma relation_bound (hz : z ≠ 0) (hu : U.Nonempty)
    (hw : Cubic81.Word.Window t q (fun u : U => u.val.1)) (hq : Cubic81.Word.scaleGood t q)
    (hb : Cubic81.Word.Budget (2*k) q s U.card) :
    ((relations z U (2*k)).card:ℝ) ≤
      (64*(U.card:ℝ)*(2*k+1))^k := by
  obtain ⟨u,hu'⟩ := hu
  have : Nonempty U := ⟨⟨u,hu'⟩⟩
  let X : ℕ → (Fin (2*k) → U) → U :=
    fun i w => if h : i < 2*k then w ⟨i,h⟩ else ⟨u,hu'⟩
  have hb' : Cubic81.Word.Budget (2*k) q s (Fintype.card U) := by simpa only [Fintype.card_coe]
  have hi : ∀ x ∈ relations z U (2*k), ∀ y ∈ relations z U (2*k),
      (∀ i < 2*k, X i x = X i y) → x = y := by
    intro x _ y _ he
    funext i
    simpa only [X,dite_eq_left i.isLt,Fin.eta] using he i i.isLt
  have hh : ∀ x ∈ relations z U (2*k), ∑ i ∈ range (2*k), (X i x).val.1 = 0 := by
    intro w h
    rw [← Fin.sum_univ_eq_sum_range]
    have he (i : Fin (2*k)) : X i w = w i := by simp [X]
    simp only [he]
    simpa [Prod.fst_sum] using congrArg Prod.fst (word_zero hz w (mem_filter.mp h).2)
  simpa only [one_pow,one_mul,mul_one,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat] using
    hw.raw hq hb' le_rfl 1 rfl hi hh

def avoidWords (z : Triple) (U : Finset Triple) (n : ℕ) :=
  univ.biUnion fun w : Fin n → U =>
    if wordVal z w = 0 then ∅ else primeDivisors (ofTriple (wordVal z w))

lemma word_clean (hp : Prime P) (ha : P ∉ avoidWords z U n) (w : Fin n → U) :
    localMap P (wordVal z w) = 0 ↔ wordVal z w = 0 := by
  refine ⟨fun h => ?_,by intro h; rw [h,map_zero]⟩
  by_contra hn
  have hx : ofTriple (wordVal z w) ≠ 0 := fun he => hn (ofTriple_inj (by rw [he,map_zero]))
  refine ha (mem_biUnion.mpr ⟨w,mem_univ _,?_⟩)
  rw [ite_eq_right hn]
  exact (mem_primeDivisors hx).mpr ⟨Ideal.isPrime_of_prime hp,(localMap_zero hp _).mp h⟩

variable [NeZero N]

lemma signed_power (hs : Symmetric U) (hu : U.Nonempty) (z : Triple) (k : ℕ)
    (ξ : Freq N) :
    (↑(((U.card:ℝ)*|symbol z U ξ|)^(2*k)) : ℂ) =
      ∑ w : Fin (2*k) → U, ξ (reduce N (wordVal z w)) := by
  let t := fun u : U => ξ (reduce N (prod u.val z))
  let σ : U ≃ U :=
    { toFun := fun u => ⟨-u.val,hs _ u.property⟩
      invFun := fun u => ⟨-u.val,hs _ u.property⟩
      left_inv := fun u => Subtype.ext (neg_neg _)
      right_inv := fun u => Subtype.ext (neg_neg _) }
  have he : conj (∑ u, t u) = ∑ u, t u := by
    rw [map_sum]
    apply Fintype.sum_equiv σ
    intro u
    change conj (ξ (reduce N (prod u.val z))) = ξ (reduce N (prod (-u.val) z))
    rw [prod_negative,map_neg,AddChar.map_neg_eq_conj]
  have ht : (U.card:ℝ)*|symbol z U ξ| = ‖∑ u, t u‖ := by
    rw [← symbol_size hs]
    change (U.card:ℝ)*‖𝔼 u, t u‖ = _
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,norm_div,Complex.norm_natCast,
      mul_div_cancel₀ _ (by exact_mod_cast hu.card_pos.ne')]
  have hx : (↑(‖∑ u, t u‖^2):ℂ) = (∑ u, t u)^2 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,he,sq]
  rw [ht,pow_mul,Complex.ofReal_pow,hx,← pow_mul,Fintype.sum_pow]
  refine sum_congr rfl fun w _ => ?_
  rw [wordVal,map_sum,← Seven.sparse_char_sum]
  rfl

lemma line_moment (hn : T.factorial ∣ N) (hp : Prime P) (ht : P.absNorm ≤ T)
    (hs : Symmetric U) (hu : U.Nonempty) (ha : P ∉ avoidWords z U (2*k))
    (ξ : Freq N) :
    (𝔼 χ : AddChar (LocalField P) ℂ,
      ((U.card:ℝ)*|symbol z U (ξ + χ.compAddMonoidHom (gridMap N P))|)^(2*k)) =
      ((relations z U (2*k)).card:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect,Complex.ofReal_natCast]
  simp_rw [signed_power hs hu z k]
  rw [expect_sum_comm]
  simp only [AddChar.add_apply,AddChar.compAddMonoidHom_apply,← mul_expect,
    gridMap_small hn hp ht,AddChar.expect_apply_eq_ite,word_clean hp ha]
  calc
    _ = ∑ w : Fin (2*k) → U, if wordVal z w = 0 then (1:ℂ) else 0 := by
      refine sum_congr rfl fun w _ => ?_
      by_cases h : wordVal z w = 0 <;> simp [h]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl


lemma line_chance (hn : T.factorial ∣ N) (hp : Prime P) (ht : P.absNorm ≤ T)
    (hz : z ≠ 0) (hs : Symmetric U) (hu : U.Nonempty) (ha : P ∉ avoidWords z U (2*k))
    (hw : Cubic81.Word.Window t q (fun u : U => u.val.1)) (hq : Cubic81.Word.scaleGood t q)
    (hb : Cubic81.Word.Budget (2*k) q s U.card) (ξ : Freq N)
    {a v : ℝ} (hpos : 0 < a)
    (hsmall : 64*(2*(k:ℝ)+1) ≤ exp (-log v) * (U.card:ℝ)*a^2) :
    Seven.chance (fun χ : AddChar (LocalField P) ℂ =>
      a ≤ |symbol z U (ξ + χ.compAddMonoidHom (gridMap N P))|) ≤ exp (-(k:ℝ) * log v) := by
  have hd : 0 < (U.card:ℝ) := by exact_mod_cast hu.card_pos
  apply le_of_mul_le_mul_right _ (pow_pos (mul_pos hd hpos) (2*k))
  unfold Seven.chance
  rw [expect_mul]
  refine le_trans ?_ ((le_of_eq (line_moment hn hp ht hs hu ha ξ)).trans
    ((relation_bound hz hu hw hq hb).trans ?_))
  · refine expect_le_expect fun χ _ => ?_
    split
    · rename_i h
      rw [one_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h hd.le) _
    rw [zero_mul]
    positivity
  rw [neg_mul,← mul_neg,exp_nat_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_left hsmall hd.le]) _

omit [NeZero N] in
lemma word_bound (z : Triple) {R : ℝ} (h : ∀ u ∈ U, ‖prod u z‖ ≤ R)
    (w : Fin n → U) : ‖wordVal z w‖ ≤ n*R := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (s:=univ)
    (fun i _ => h (w i).val (w i).property)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

omit [NeZero N] in
lemma divisors_late : ∀ᶠ T : ℕ in atTop, ∀ x : Triple, x ≠ 0 → ‖x‖ ≤ T →
    ((primeDivisors (ofTriple x)).card:ℝ) ≤ (3*log T)^2 := by
  obtain ⟨C,hC,_,_,hm⟩ := coordinates_bound
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop (2/log 2))] with T hT hC' hl x hx hn
  have hx' : ofTriple x ≠ 0 := fun he => hx (ofTriple_inj (by rw [he,map_zero]))
  have hu : (2:ℝ)^(primeDivisors (ofTriple x)).card ≤ ((T:ℝ)*T)^6 := by
    have hp := primeDivisors_pow_card_le_norm hx'
    rw [Field.norm_eq] at hp
    have hp' : (2:ℝ)^(primeDivisors (ofTriple x)).card ≤ Supply.mass x := by
      unfold Supply.mass nval
      exact_mod_cast hp
    exact hp'.trans ((hm x).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul hC' hn (norm_nonneg _) (by positivity)) _))
  have hv := log_le_log (by positivity) hu
  rw [log_pow,log_pow,log_mul (by positivity) (by positivity),Nat.cast_ofNat] at hv
  change 2/log 2 ≤ log T at hl
  have hl' : 0 < log T := lt_of_lt_of_le (by positivity) hl
  apply le_of_mul_le_mul_right _ h₂
  nlinarith only [hv,mul_le_mul_of_nonneg_left ((div_le_iff₀ h₂).mp hl) hl'.le,hl']

omit [NeZero N] in
lemma avoid_card (z : Triple) {R : ℝ} (h : ∀ u ∈ U, ‖prod u z‖ ≤ R)
    (hs : (n:ℝ)*R ≤ T)
    (hd : ∀ x : Triple, x ≠ 0 → ‖x‖ ≤ T →
      ((primeDivisors (ofTriple x)).card:ℝ) ≤ (3*log T)^2) :
    ((avoidWords z U n).card:ℝ) ≤ (U.card:ℝ)^n * (3*log T)^2 := by
  unfold avoidWords
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  have hh : ((univ : Finset (Fin n → U)).card:ℝ) = (U.card:ℝ)^n := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
  rw [← hh,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun w _ => ?_
  split
  · simp only [card_empty,Nat.cast_zero]; exact sq_nonneg _
  exact hd _ (by assumption) ((word_bound z h w).trans hs)

end NineCM.Mid

end
end

section

/-!
The short test has length proportional to log L. Its words can all be
removed from the exceptional ideal set below the first charged scale.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge

def order (L : ℝ) := ⌈100000 * log L⌉₊
def radius (L : ℝ) := ⌈6 * log L⌉₊
def start (L : ℝ) := 10000000 * (log L)^2
def widthBound (L v : ℝ) := 2 * log L * log v
def lineCost (L v : ℝ) := exp (-4000 * log L * log v)

variable {L b C v : ℝ} {q d : ℕ}

lemma order_lo (L : ℝ) : 100000*log L ≤ order L := Nat.le_ceil _

lemma order_hi (hl : 1 ≤ log L) : (order L:ℝ) ≤ 100001*log L := by
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100000*log L)
  unfold order
  linarith

lemma log_power (n : ℕ) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C*(log L)^n ≤ L := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    tendsto_log_atTop.eventually
      ((tendsto_exp_div_pow_atTop n).eventually (eventually_ge_atTop C))]
    with L hL hl h
  rwa [exp_log hL,le_div_iff₀ (by positivity)] at h

lemma gap_late :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, (q:ℝ) ≤ 20*L →
    log (Cubic81.Word.gapSize (2*order L) q) ≤ (radius L:ℝ) := by
  filter_upwards [eventually_ge_atTop 20000001,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    log_power 1 1000000] with L hL hl hx q hq
  rw [pow_one] at hx
  have h₁ : 4*((2*order L:ℕ):ℝ)+8 ≤ L := by
    push_cast
    linarith only [order_hi hl,hl,hx]
  have h₂ : Cubic81.Word.ratio q ≤ L^2 := by
    unfold Cubic81.Word.ratio
    nlinarith only [hq,hL]
  have hp : 0 < Cubic81.Word.gapSize (2*order L) q := by
    unfold Cubic81.Word.gapSize Cubic81.Word.ratio
    positivity
  have hh : Cubic81.Word.gapSize (2*order L) q ≤ L^3 :=
    (mul_le_mul h₁ h₂ (by unfold Cubic81.Word.ratio;positivity) (by positivity)).trans_eq (by ring)
  refine (log_le_log hp hh).trans (le_trans ?_ (Nat.le_ceil (6*log L)))
  rw [log_pow,Nat.cast_ofNat]
  linarith only [hl]

private lemma budget_price {n m w : ℕ}
    (hb : 0 < b) (hL : 1 ≤ L) (hl : 1 ≤ log L)
    (hq : (q:ℝ) ≤ 20*L) (hd : b*L^2 ≤ (d:ℝ))
    (hw : (w:ℝ) ≤ 500000*log L) (hn : (n:ℝ) ≤ 500000*log L)
    (hm : (m:ℝ) ≤ 500000*log L)
    (hx : ((500000:ℝ)^55*20^9/b^5)*(log L)^55 ≤ L) :
    w^30 * q^9 * n^20 * m^5 ≤ d^5 := by
  have h₁ : (w:ℝ)^30*q^9*(n:ℝ)^20*(m:ℝ)^5 ≤ (d:ℝ)^5 := by
    calc
      _ ≤ (500000*log L)^30*(20*L)^9*(500000*log L)^20*(500000*log L)^5 := by gcongr
      _ = (((500000:ℝ)^55*20^9/b^5)*(log L)^55) * (b^5 * L^9) := by
        field_simp
      _ ≤ L*(b^5 * L^9) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (b*L^2)^5 := by ring
      _ ≤ _ := by gcongr
  exact_mod_cast h₁

lemma word_budget (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ q d : ℕ, (q:ℝ) ≤ 20*L → b*L^2 ≤ (d:ℝ) →
      Cubic81.Word.Budget (2*order L) q (radius L) d := by
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    log_power 55 (500000^55*20^9/b^5),gap_late] with L hL hl hx hg q d hq hd
  have hr : (radius L:ℝ) ≤ 7*log L := by
    unfold radius
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*log L),hl]
  refine ⟨hg q hq,budget_price hb hL hl hq hd ?_ ?_ ?_ hx⟩
  · unfold Cubic81.Word.width
    push_cast
    linarith only [hr,hl]
  · push_cast
    linarith only [order_hi hl,hl]
  · push_cast
    linarith only [order_hi hl,hl]

lemma avoid_price (hC : C ≤ L) (hd : (d:ℝ) ≤ C*L^2)
    (hL : 3 ≤ L) (hl : 1 ≤ log L) :
    (d:ℝ)^(2*order L)*(3*L)^2 ≤ exp (start L/2) := by
  have hd' : (d:ℝ) ≤ exp (3*log L) := by
    rw [show 3*log L = (↑(3:ℕ):ℝ)*log L by norm_num,exp_nat_mul,exp_log (by positivity)]
    exact hd.trans ((mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans_eq (by ring))
  have h₃ : 3*L ≤ exp (2*log L) := by
    rw [two_mul,exp_add,exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hd' (2*order L))
    (pow_le_pow_left₀ (by positivity) h₃ 2) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp,start]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right (order_hi hl) (by positivity : 0 ≤ log L),hl]

lemma order_reach {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ T : ℕ in atTop, ((2*order (log T):ℕ):ℝ)*(T:ℝ)^θ ≤ T := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := ((isLittleO_log_rpow_atTop (sub_pos.mpr hθ)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).def (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (log_power 1 300000),he,
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with T hT hx hh hl
  change 1 ≤ log (log T) at hl
  change ‖log T‖ ≤ 1*‖(T:ℝ)^(1-θ)‖ at hh
  change 300000 * log (log T)^1 ≤ log T at hx
  have hv : ((2*order (log T):ℕ):ℝ) ≤ (T:ℝ)^(1-θ) := by
    push_cast
    rw [pow_one] at hx
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),one_mul] at hh
    linarith only [hh,le_abs_self (log T),order_hi hl,hx,hl]
  exact (mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq
    (by rw [← rpow_add (by positivity : 0 < (T:ℝ)),sub_add_cancel,rpow_one])

lemma line_price (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℕ, b*L^2 ≤ (d:ℝ) → ∀ v : ℝ, (log L)^3 ≤ v →
    64*(2*(order L:ℝ)+1) ≤ exp (-log v) * (d:ℝ)*(v/(4*L))^2 := by
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually
    (eventually_ge_atTop (300000000/b)),tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with L hL h hl d hd v hv
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hh := (div_le_iff₀ hb).mp h
  have h₁ := mul_le_mul_of_nonneg_left hh (sq_nonneg (log L))
  have h₂ := mul_le_mul_of_nonneg_left hv hb.le
  calc
    _ ≤ b*v/16 := by nlinarith only [h₁,h₂,order_hi hl,hl]
    _ = exp (-log v) * (b*L^2)*(v/(4*L))^2 := by
      rw [exp_neg,exp_log hv']
      field_simp
      norm_num
    _ ≤ _ := by gcongr

lemma line_cover {m : ℝ} (hl : 1 ≤ log L) (hv : 1 ≤ v)
    (hm : m ≤ exp (widthBound L v)) :
    m * exp (-(order L:ℝ) * log v) ≤ lineCost L v := by
  apply (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans
  rw [← exp_add,lineCost,exp_le_exp,widthBound]
  have h := log_nonneg hv
  linarith only [mul_le_mul_of_nonneg_right (order_lo L) h,
    mul_nonneg (zero_le_one.trans hl) h]

def excluded (L : ℝ) (z : Triple) (U : Finset Triple) := avoidWords z U (2*order L)

structure Probe (T : ℕ) (L : ℝ) (z : Triple) (U : Finset Triple) : Prop where
  few : ((excluded L z U).card:ℝ) ≤ exp (start L/2)
  cuts : ∀ {N : ℕ} [NeZero N], T.factorial ∣ N →
    ∀ {P : Label}, Prime P → P.absNorm ≤ T → P ∉ excluded L z U →
    ∀ v : ℝ, (log L)^3 ≤ v → ∀ ξ : Freq N,
      Seven.chance (fun χ : AddChar (LocalField P) ℂ =>
        v/(4*L) ≤ |symbol z U (ξ + χ.compAddMonoidHom (gridMap N P))|) ≤
      exp (-(order L:ℝ) * log v)

theorem probe_late (hb : 0 < b) (C : ℝ) {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ T : ℕ in atTop, ∀ {t η : ℝ} {z γ : Triple} {q : ℕ} {U : Finset Triple},
      z ≠ 0 → Piece t b C η θ z T q γ U → Probe T (log T) z U := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (word_budget hb),ht.eventually (line_price hb),
    ht.eventually (eventually_ge_atTop C),ht.eventually (eventually_ge_atTop 3),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    order_reach hθ,divisors_late] with T hbudget hprice hc hL hl hr hd t η z γ q U hz h
  change 3 ≤ log T at hL
  change 1 ≤ log (log T) at hl
  have hu : U.Nonempty := card_pos.mp ((Nat.cast_pos (α:=ℝ)).mp
    (lt_of_lt_of_le (by positivity) h.lower))
  refine ⟨(avoid_card z h.small hr hd).trans (avoid_price hc h.upper hL hl),?_⟩
  intro N inst hn P hp ht ha v hv ξ
  have hv' : 0 < v := lt_of_lt_of_le (by positivity : 0 < (log (log T))^3) hv
  exact line_chance hn hp ht hz h.neg hu ha h.window h.scale
    (hbudget q U.card h.q_le h.lower) ξ (by positivity) (hprice U.card h.lower v hv)

end NineCM.Mid

end
end
