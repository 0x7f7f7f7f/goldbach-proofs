import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BandMiddle
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BoxControl
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.FieldSupply
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.BandsReal
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.UnitPrimes
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part015
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.WordLengths
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.TransferGrid
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.RealWindows

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from the mini-fleet pure quartic 2 project (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
The middle range for a localized unit block, with a fixed upper cutoff.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid
open Quartic7.Supply Edge

def slice (N : ℕ) [NeZero N] (P U : Finset Quad) (z : Quad) (a r : ℝ) : ℝ :=
  𝔼 ξ : Freq N, if a ≤ |symbol z U ξ| ∧ |symbol z U ξ| < r then
    |symbol z U ξ| * ‖wave P ξ‖^2 else 0

def Estimate (b C η θ : ℝ) (z : Quad) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧
  ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ K : ℝ, 0 < K ∧
  ∀ᶠ T : ℕ in atTop, ∀ {t : ℝ} {q : ℕ} {γ : Quad} {U : Finset Quad},
    Piece t b C η θ z T q γ U →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
    slice N (primeBox T) (Piece.shift γ U) z ((log (log T))^3 / log T) r ≤ ε * mass T ∧
    tail N (primeBox T) (Piece.shift γ U) z r ≤ K * mass T

end Quartic7.Mid

end
end

section

/-!
Translations by the central unit on the primal and dual cubic grids.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

variable {t b C η θ : ℝ} {z γ : Quad} {T q N : ℕ} {U : Finset Quad}

lemma unit_ne (hγ : (normForm γ).natAbs = 1) : γ ≠ 0 := by
  intro he
  rw [he] at hγ
  exact (by decide : (normForm 0).natAbs ≠ 1) hγ

lemma left_mul_injective (hγ : (normForm γ).natAbs = 1) :
    Function.Injective (prod γ) := by
  intro x y he
  apply prod_injective (unit_ne hγ)
  change prod x γ = prod y γ
  rw [prod_comm x,prod_comm y,he]

lemma shift_card (hγ : (normForm γ).natAbs = 1) (U : Finset Quad) :
    (Piece.shift γ U).card = U.card := card_image_of_injective _ (left_mul_injective hγ)

lemma shift_sym (γ : Quad) (hs : Symmetric U) : Symmetric (Piece.shift γ U) := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  refine mem_image.mpr ⟨-x,hs x hx,?_⟩
  rw [prod_comm,prod_negative,prod_comm]

lemma log_size_late (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ {t C θ : ℝ} {z γ : Quad} {q : ℕ} {U : Finset Quad},
      Piece t b C η θ z T q γ U →
      log T ≤ ((Piece.shift γ U).card:ℝ) ∧
      (∀ u : Piece.shift γ U, ‖moveBy z (Piece.shift γ U) u‖ ≤ T / log T) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hp := ((isLittleO_log_rpow_atTop hη).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).def (by norm_num : (0:ℝ)<1)
  filter_upwards [ht.eventually (eventually_ge_atTop (1/b)),hp,eventually_gt_atTop 0]
    with T hl hs hT t C θ z γ q U h
  change 1/b ≤ log T at hl
  change ‖log T‖ ≤ 1*‖(T:ℝ)^η‖ at hs
  have hl' : 0 < log T := lt_of_lt_of_le (by positivity) hl
  rw [Real.norm_of_nonneg hl'.le,Real.norm_of_nonneg (by positivity),one_mul] at hs
  constructor
  · rw [shift_card h.center]
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hl) hl'.le
    exact le_trans (by nlinarith only [h₁] : log T ≤ b*(log T)^2) h.lower
  intro u
  refine (h.moved _ u.property).trans ?_
  rw [le_div_iff₀ hl']
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
  rw [← rpow_add (by positivity : 0 < (T:ℝ)),sub_add_cancel,rpow_one]

variable [NeZero N]

def pull (ρ : Grid N ≃+ Grid N) : Freq N ≃+ Freq N where
  toFun ξ := ξ.compAddMonoidHom ρ.toAddMonoidHom
  invFun ξ := ξ.compAddMonoidHom ρ.symm.toAddMonoidHom
  left_inv ξ := by
    ext x
    change ξ (ρ (ρ.symm x)) = _
    rw [ρ.apply_symm_apply]
  right_inv ξ := by
    ext x
    change ξ (ρ.symm (ρ x)) = _
    rw [ρ.symm_apply_apply]
  map_add' ξ ψ := by ext x; rfl

lemma pull_symbol (hγ : (normForm γ).natAbs = 1) (U : Finset Quad)
    (z : Quad) (ξ : Freq N) :
    symbol z U (pull (Residue.unitAction N hγ) ξ) = symbol z (Piece.shift γ U) ξ := by
  rw [symbol,symbol,Piece.shift,expect_eq_sum_div_card,expect_eq_sum_div_card,
    sum_image (left_mul_injective hγ).injOn,card_image_of_injective _ (left_mul_injective hγ)]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  change (ξ (Residue.unitAction N hγ (reduce N (prod u z)))).re = _
  rw [Residue.unitAction_reduce,prod_assoc]

lemma pull_sub (hγ : (normForm γ).natAbs = 1) (U : Finset Quad)
    (z : Quad) (ξ ψ : Freq N) :
    symbol z U (pull (Residue.unitAction N hγ) ξ - pull (Residue.unitAction N hγ) ψ) =
      symbol z (Piece.shift γ U) (ξ-ψ) := by
  rw [← map_sub,pull_symbol]

lemma unit_inverse (hγ : (normForm γ).natAbs = 1) (x : Quad) :
    ∃ y : Quad, prod γ y = x := by
  obtain ⟨δ,hδ,_⟩ := inverse_exists hγ
  refine ⟨prod δ x,?_⟩
  rw [← prod_assoc,prod_comm γ,hδ]
  exact ofQuad_inj (by rw [ofQuad_mul,ofQuad_one,one_mul])

lemma shift_avoid (hn : T.factorial ∣ N) (hγ : (normForm γ).natAbs = 1)
    {P : Label} (hp : Prime P) (ht : P.absNorm ≤ T)
    (x : Quad) (hx : x ∈ primeBox T) :
    gridMap N P ((Residue.unitAction N hγ).symm (reduce N x)) ≠ 0 := by
  obtain ⟨y,rfl⟩ := unit_inverse hγ x
  rw [← Residue.unitAction_reduce N hγ,AddEquiv.symm_apply_apply,gridMap_small hn hp ht]
  obtain ⟨_,hg,hh⟩ := primeBox_mem.mp hx
  intro he
  apply localMap_ne hp _ hg (ht.trans_lt ((Nat.le_self_pow (by decide : 2 ≠ 0) T).trans_lt hh))
  rw [localMap_zero hp,ofQuad_mul]
  exact P.mul_mem_left _ ((localMap_zero hp y).mp he)

end Quartic7.Mid

end
end

section

/-!
Individual residue counts for the translated patch. Exceptional ideals have
uniformly bounded reciprocal mass, including those dividing the fixed target.
-/

open Finset Real Filter
open Seven (oneDegreePrimes mem_oneDegreePrimes prime_of_prime_norm)
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid
open Quartic7.Field Supply Edge Fejer Orders

variable {t b C η θ : ℝ} {z γ : Quad} {T q : ℕ} {U : Finset Quad}

def rejected (z : Quad) (T : ℕ) :=
  primeDivisors (ofQuad z) ∪ ((oneDegreePrimes K (log T)).filter fun P =>
    (orderOf (residueUnit P turn):ℝ) ≤ (P.absNorm:ℝ)^(1/4:ℝ))

lemma rejected_bound (z : Quad) : ∃ B : ℝ, ∀ T, stepMass (rejected z T) ≤ B := by
  let γ : ℝ := 1/4
  let C₀ := 18 * (2:ℝ)^(2*γ) * (1:ℝ)^(-(1-2*γ)) / (1-(2:ℝ)^(-(1-2*γ)))
  refine ⟨stepMass (primeDivisors (ofQuad z)) + C₀, fun T => ?_⟩
  let s := (oneDegreePrimes K (log T)).filter fun P =>
    (orderOf (residueUnit P turn):ℝ) ≤ (P.absNorm:ℝ)^γ
  have hp (P : Label) (hP : P ∈ s) := prime_of_prime_norm K
    ((mem_oneDegreePrimes K).mp (mem_filter.mp hP).1).1
  refine (Sieve.inv_union_le (primeDivisors (ofQuad z)) s).trans (add_le_add le_rfl ?_)
  exact smallOrder_tail (s:=s) (fun P hP =>
    ⟨Ideal.isPrime_of_prime (hp P hP),(hp P hP).ne_zero⟩)
    zero_lt_one (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    (fun P hP => Sieve.norm_one (hp P hP)) (fun _ hP => (mem_filter.mp hP).2)

lemma spread_bound {d L X P M R : ℝ} (hb : 0 < b) (hl : 1 ≤ L) (hd : 1 ≤ d)
    (hp : 0 < P) (hR : P ≤ R) (hm : 0 ≤ M) (hM : M+1 ≤ d*L)
    (hx : b*L^2 ≤ X) :
    2 * (M+1) * (1+M/R) ≤ 2*d^2/b * (P⁻¹ + 1/L) * X := by
  have hr := hp.trans_le hR
  have hd' : 0 < d := by linarith
  have hl' : 0 < L := by linarith
  calc
    _ ≤ 2 * (d*L) * (d+d*L/P) := by
      gcongr
      linarith
    _ = 2*d^2/b * (P⁻¹ + 1/L) * (b*L^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

lemma absolute_interval {x : ℤ} {X : ℝ} (h : |(x:ℝ)| ≤ X) :
    - (⌈X⌉₊:ℤ) ≤ x ∧ x ≤ -(⌈X⌉₊:ℤ) + ((2*⌈X⌉₊:ℕ):ℤ) := by
  have he := abs_le.mp (h.trans (Nat.le_ceil X))
  have h₁ : -(⌈X⌉₊:ℤ) ≤ x := by exact_mod_cast he.1
  have h₂ : x ≤ (⌈X⌉₊:ℤ) := by exact_mod_cast he.2
  omega

lemma shape_fibre_le (h : Piece t b C η θ z T q γ U) {P : Label}
    (hp : Prime P) (hz : ofQuad z ∉ P) (r : O ⧸ P) :
    (((shape z (Piece.shift γ U)).filter fun x =>
      Ideal.Quotient.mk P (ofQuad x) = r).card:ℝ) ≤
      2 * (((2*⌈C*log T⌉₊:ℕ):ℝ)+1) * (1+((2*⌈C*log T⌉₊:ℕ):ℝ) /
        (orderOf (residueUnit P turn):ℝ)) := by
  obtain ⟨V,hV,hbox⟩ := h.source
  obtain ⟨δ,hδ,_⟩ := inverse_exists h.center
  let g := fromPair γ δ ((prod_comm _ _).trans hδ)
  have hc := unit_fiber_card_le V (2*⌈C*log T⌉₊) (-(⌈C*log T⌉₊:ℤ)) (-(⌈C*log T⌉₊:ℤ))
    (fun u hu => ⟨absolute_interval (hbox u hu).1,absolute_interval (hbox u hu).2⟩)
    P (Ideal.isPrime_of_prime hp) hp.ne_zero (ofQuad z) hz g r
  let f := fun u => prod (prod γ (unitVec u)) z
  let V' := V.filter fun u =>
    Ideal.Quotient.mk P (ofQuad z * (g:O) * (unitMap u:O)) = r
  refine le_trans (b:=((V'.image f).card:ℝ)) ?_ ((Nat.cast_le.mpr card_image_le).trans hc)
  refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  rw [hV] at hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  refine mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,?_⟩,rfl⟩
  rw [ofQuad_mul,ofQuad_mul,unitVec_eval] at hx'
  change Ideal.Quotient.mk P (ofQuad z * ofQuad γ * (unitMap u:O)) = r
  rwa [mul_assoc,mul_comm (ofQuad z)]

theorem piece_dispersion (hb : 0 < b) (hc : 0 < C) (hz : z ≠ 0)
    (hl : 1 ≤ log T) (hT : 0 < (T:ℝ)) (h : Piece t b C η θ z T q γ U) :
    Dispersion T (2*(2*C+3)^2/b) (rejected z T) (shape z (Piece.shift γ U)) := by
  intro P he hn ht r
  have hp := prime_of_prime_norm K hn
  have hz' : ofQuad z ≠ 0 := fun hx => hz (ofQuad_inj (by rw [hx,map_zero]))
  have hf : ofQuad z ∉ P := fun hx => he (mem_union_left _
    ((mem_primeDivisors hz').mpr ⟨Ideal.isPrime_of_prime hp,hx⟩))
  have ho : (P.absNorm:ℝ)^(1/4:ℝ) ≤ (orderOf (residueUnit P turn):ℝ) := by
    by_contra! hu
    exact he (mem_union_right _ (mem_filter.mpr ⟨(mem_oneDegreePrimes K).mpr
      ⟨hn,by rw [exp_log hT];exact_mod_cast ht⟩,hu.le⟩))
  rw [rpow_neg (by positivity : 0 ≤ (P.absNorm:ℝ))]
  refine (shape_fibre_le h hp hf r).trans
    (spread_bound hb hl (by linarith) (rpow_pos_of_pos (Sieve.norm_pos hp) _)
      ho (by positivity) ?_ ?_)
  · push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ C*log T by positivity),hl]
  rw [shape_card hz,shift_card h.center]
  exact h.lower



theorem pre_piece_late (hb : 0 < b) (hc : 0 < C) (hη : 0 < η) (hz : z ≠ 0)
    {Z : ℝ} (hZ : 0 < Z) :
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ {t θ : ℝ} {q : ℕ} {γ : Quad} {U : Finset Quad}, Piece t b C η θ z T q γ U →
      ∀ {N : ℕ} [NeZero N], 6*T < N → T.factorial ∣ N →
      ∀ a : ℝ, 1/(log (log T))^400/10 ≤ a → a ≤ 1 →
        WaveWide N (primeBox T) (Piece.shift γ U) z a ((log (log T))^2)
          (Z*(log (log T))^2/sqrt a*mass T) →
        a * tail N (primeBox T) (Piece.shift γ U) z a ≤
          X * mass T * Seven.Aux.fourthRoot a := by
  obtain ⟨B,hB⟩ := rejected_bound z
  obtain ⟨X,hX,h⟩ := pre_wave_late B (by positivity : 0 < 2*(2*C+3)^2/b) hZ
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨X,hX,?_⟩
  filter_upwards [h,log_size_late hb hη,ht.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with T hT hs hl hp t θ q γ U hU N inst hN hn
  obtain ⟨hu,hu'⟩ := hs hU
  exact hT _ (hB T) hN hn _ hu (shift_sym γ hU.neg) z hz hu'
    (piece_dispersion hb hc hz hl (by positivity) hU)

end Quartic7.Mid

end
end

section

/-!
Ordinary words on the signed patch and their averages on a residue line.
The word expansion is the arbitrary even degree version of the fourth moment.
-/

open Finset Real Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic7.Mid
open Quartic7.Field Supply Edge Orders

variable {t b C η θ : ℝ} {z : Quad} {T q s n k N : ℕ} {U : Finset Quad}
    {P : Label}

def wordVal (z : Quad) (w : Fin n → U) : Quad := ∑ i, moveBy z U (w i)

def relations (z : Quad) (U : Finset Quad) (n : ℕ) :=
  univ.filter fun w : Fin n → U => wordVal z w = 0

lemma word_eq (z : Quad) (w : Fin n → U) :
    wordVal z w = prod (∑ i, (w i).val) z := by
  apply ofQuad_inj
  simp only [wordVal,moveBy,map_sum,ofQuad_mul,sum_mul]

lemma word_zero (hz : z ≠ 0) (w : Fin n → U) (h : wordVal z w = 0) :
    (∑ i, (w i).val) = 0 := by
  apply prod_injective hz
  change prod _ z = prod 0 z
  rw [← word_eq,h]
  exact ofQuad_inj (by rw [ofQuad_mul,map_zero,zero_mul])

lemma relation_bound (hz : z ≠ 0) (hu : U.Nonempty)
    (hw : Word.Window t q (fun u : U => u.val)) (hq : Word.scaleGood t q)
    (hb : Word.Budget (2*k) q s U.card) :
    ((relations z U (2*k)).card:ℝ) ≤
      (64*(U.card:ℝ)*(2*k+1))^k := by
  obtain ⟨u,hu'⟩ := hu
  have : Nonempty U := ⟨⟨u,hu'⟩⟩
  let X : ℕ → (Fin (2*k) → U) → U :=
    fun i w => if h : i < 2*k then w ⟨i,h⟩ else ⟨u,hu'⟩
  have hb' : Word.Budget (2*k) q s (Fintype.card U) := by simpa only [Fintype.card_coe]
  have hi : ∀ x ∈ relations z U (2*k), ∀ y ∈ relations z U (2*k),
      (∀ i < 2*k, X i x = X i y) → x = y := by
    intro x _ y _ he
    funext i
    simpa only [X,dite_eq_left i.isLt,Fin.eta] using he i i.isLt
  have hh : ∀ x ∈ relations z U (2*k), ∑ i ∈ range (2*k), (X i x).val = 0 := by
    intro w h
    rw [← Fin.sum_univ_eq_sum_range]
    have he (i : Fin (2*k)) : X i w = w i := by simp [X]
    simp only [he]
    exact word_zero hz w (mem_filter.mp h).2
  simpa only [one_pow,one_mul,mul_one,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat] using
    hw.raw hq hb' le_rfl 1 rfl hi hh

def avoidWords (z : Quad) (U : Finset Quad) (n : ℕ) :=
  univ.biUnion fun w : Fin n → U =>
    if wordVal z w = 0 then ∅ else primeDivisors (ofQuad (wordVal z w))

lemma word_clean (hp : Prime P) (ha : P ∉ avoidWords z U n) (w : Fin n → U) :
    localMap P (wordVal z w) = 0 ↔ wordVal z w = 0 := by
  refine ⟨fun h => ?_,by intro h; rw [h,map_zero]⟩
  by_contra hn
  have hx : ofQuad (wordVal z w) ≠ 0 := fun he => hn (ofQuad_inj (by rw [he,map_zero]))
  refine ha (mem_biUnion.mpr ⟨w,mem_univ _,?_⟩)
  rw [ite_eq_right hn]
  exact (mem_primeDivisors hx).mpr ⟨Ideal.isPrime_of_prime hp,(localMap_zero hp _).mp h⟩

variable [NeZero N]

lemma signed_power (hs : Symmetric U) (hu : U.Nonempty) (z : Quad) (k : ℕ)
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
    (hw : Word.Window t q (fun u : U => u.val)) (hq : Word.scaleGood t q)
    (hb : Word.Budget (2*k) q s U.card) (ξ : Freq N)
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
lemma word_bound (z : Quad) {R : ℝ} (h : ∀ u ∈ U, ‖prod u z‖ ≤ R)
    (w : Fin n → U) : ‖wordVal z w‖ ≤ n*R := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (s:=univ)
    (fun i _ => h (w i).val (w i).property)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

omit [NeZero N] in
lemma divisors_late : ∀ᶠ T : ℕ in atTop, ∀ x : Quad, x ≠ 0 → ‖x‖ ≤ T →
    ((primeDivisors (ofQuad x)).card:ℝ) ≤ (4*log T)^2 := by
  obtain ⟨C,hC,_,_,hm⟩ := coordinates_bound
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop (1/log 2))] with T hT hC' hl x hx hn
  have hx' : ofQuad x ≠ 0 := fun he => hx (ofQuad_inj (by rw [he,map_zero]))
  have hu : (2:ℝ)^(primeDivisors (ofQuad x)).card ≤ ((T:ℝ)*T)^4 := by
    have hp := primeDivisors_pow_card_le_norm hx'
    rw [Field.norm_eq] at hp
    have hp' : (2:ℝ)^(primeDivisors (ofQuad x)).card ≤ Supply.mass x := by
      unfold Supply.mass nval
      exact_mod_cast hp
    exact hp'.trans ((hm x).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul hC' hn (norm_nonneg _) (by positivity)) _))
  have hv := log_le_log (by positivity) hu
  rw [log_pow,log_pow,log_mul (by positivity) (by positivity),Nat.cast_ofNat] at hv
  change 1/log 2 ≤ log T at hl
  have hl' : 0 < log T := lt_of_lt_of_le (by positivity) hl
  apply le_of_mul_le_mul_right _ h₂
  nlinarith only [hv,mul_le_mul_of_nonneg_left ((div_le_iff₀ h₂).mp hl) hl'.le,hl']

omit [NeZero N] in
lemma avoid_card (z : Quad) {R : ℝ} (h : ∀ u ∈ U, ‖prod u z‖ ≤ R)
    (hs : (n:ℝ)*R ≤ T)
    (hd : ∀ x : Quad, x ≠ 0 → ‖x‖ ≤ T →
      ((primeDivisors (ofQuad x)).card:ℝ) ≤ (4*log T)^2) :
    ((avoidWords z U n).card:ℝ) ≤ (U.card:ℝ)^n * (4*log T)^2 := by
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

end Quartic7.Mid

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
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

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
    log (Word.gapSize (2*order L) q) ≤ (radius L:ℝ) := by
  filter_upwards [eventually_ge_atTop 20000001,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    log_power 1 1000000] with L hL hl hx q hq
  rw [pow_one] at hx
  have h₁ : 4*((2*order L:ℕ):ℝ)+8 ≤ L := by
    push_cast
    linarith only [order_hi hl,hl,hx]
  have h₂ : Word.ratio q ≤ L^2 := by
    unfold Word.ratio
    nlinarith only [hq,hL]
  have hp : 0 < Word.gapSize (2*order L) q := by
    unfold Word.gapSize Word.ratio
    positivity
  have hh : Word.gapSize (2*order L) q ≤ L^3 :=
    (mul_le_mul h₁ h₂ (by unfold Word.ratio;positivity) (by positivity)).trans_eq (by ring)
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
      Word.Budget (2*order L) q (radius L) d := by
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    log_power 55 (500000^55*20^9/b^5),gap_late] with L hL hl hx hg q d hq hd
  have hr : (radius L:ℝ) ≤ 7*log L := by
    unfold radius
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*log L),hl]
  refine ⟨hg q hq,budget_price hb hL hl hq hd ?_ ?_ ?_ hx⟩
  · unfold Word.width
    push_cast
    linarith only [hr,hl]
  · push_cast
    linarith only [order_hi hl,hl]
  · push_cast
    linarith only [order_hi hl,hl]

lemma avoid_price (hC : C ≤ L) (hd : (d:ℝ) ≤ C*L^2)
    (hL : 4 ≤ L) (hl : 1 ≤ log L) :
    (d:ℝ)^(2*order L)*(4*L)^2 ≤ exp (start L/2) := by
  have hd' : (d:ℝ) ≤ exp (3*log L) := by
    rw [show 3*log L = (↑(3:ℕ):ℝ)*log L by norm_num,exp_nat_mul,exp_log (by positivity)]
    exact hd.trans ((mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans_eq (by ring))
  have h₃ : 4*L ≤ exp (2*log L) := by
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

def excluded (L : ℝ) (z : Quad) (U : Finset Quad) := avoidWords z U (2*order L)

structure Probe (T : ℕ) (L : ℝ) (z : Quad) (U : Finset Quad) : Prop where
  few : ((excluded L z U).card:ℝ) ≤ exp (start L/2)
  cuts : ∀ {N : ℕ} [NeZero N], T.factorial ∣ N →
    ∀ {P : Label}, Prime P → P.absNorm ≤ T → P ∉ excluded L z U →
    ∀ v : ℝ, (log L)^3 ≤ v → ∀ ξ : Freq N,
      Seven.chance (fun χ : AddChar (LocalField P) ℂ =>
        v/(4*L) ≤ |symbol z U (ξ + χ.compAddMonoidHom (gridMap N P))|) ≤
      exp (-(order L:ℝ) * log v)

theorem probe_late (hb : 0 < b) (C : ℝ) {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ T : ℕ in atTop, ∀ {t η : ℝ} {z γ : Quad} {q : ℕ} {U : Finset Quad},
      z ≠ 0 → Piece t b C η θ z T q γ U → Probe T (log T) z U := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (word_budget hb),ht.eventually (line_price hb),
    ht.eventually (eventually_ge_atTop C),ht.eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    order_reach hθ,divisors_late] with T hbudget hprice hc hL hl hr hd t η z γ q U hz h
  change 4 ≤ log T at hL
  change 1 ≤ log (log T) at hl
  have hu : U.Nonempty := card_pos.mp ((Nat.cast_pos (α:=ℝ)).mp
    (lt_of_lt_of_le (by positivity) h.lower))
  refine ⟨(avoid_card z h.small hr hd).trans (avoid_price hc h.upper hL hl),?_⟩
  intro N inst hn P hp ht ha v hv ξ
  have hv' : 0 < v := lt_of_lt_of_le (by positivity : 0 < (log (log T))^3) hv
  exact line_chance hn hp ht hz h.neg hu ha h.window h.scale
    (hbudget q U.card h.q_le h.lower) ξ (by positivity) (hprice U.card h.lower v hv)

end Quartic7.Mid

end
end

section

/-!
Sparsity on every residue line implies the full family of sector estimates
for the charged scalar form. Only the first contraction needs the restriction.
-/

open Finset Function Seven
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic7.Mid

section General
variable {α β Γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [AddCommGroup Γ]
    {a : β → ℂ} {δ : ℝ}

lemma kernel_sum {f : β → ℂ} (h : (∑ v, if f v ≠ 0 then ‖a v‖^2 else 0) ≤ δ) :
    ‖∑ v, conj (a v)*f v‖^2 ≤ δ * ∑ v, ‖f v‖^2 := by
  let b := fun v => if f v ≠ 0 then ‖a v‖ else 0
  have he : (∑ v, b v ^ 2) ≤ δ := by simpa [b,ite_pow] using h
  have hx : ‖∑ v, conj (a v)*f v‖ ≤ ∑ v, b v * ‖f v‖ := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun v _ => ?_)
    by_cases hv : f v = 0 <;> simp [b,hv]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ b (fun v => ‖f v‖)).trans
      (mul_le_mul_of_nonneg_right he (by positivity)))

lemma kernel_swap (ha : ∑ v, ‖a v‖^2 = 1) (i : α) (f : MaskSpace α β) :
    (∑ w, ‖a (w i)‖^2 * ∑ v, ‖f (update w i v)‖^2) = ‖f‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ w, (∑ v, ‖a v‖^2) * ‖f w‖^2 := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (maskSwap i) _ _ (fun _ => rfl)
    _ = _ := by simp only [ha,one_mul]

lemma sparse_kernel (ha : ∑ v, ‖a v‖^2 = 1) (χ : β → AddChar Γ ℂ)
    (Ω : AddChar Γ ℂ → Prop) (κ : AddChar Γ ℂ)
    (hm : ∀ ξ, (∑ v, if Ω (ξ+χ v) then ‖a v‖^2 else 0) ≤ δ)
    (i : α) (f : MaskSpace α β)
    (hf : ∀ w, f w ≠ 0 → Ω (maskFrequency χ κ w)) :
    ‖maskKernel i a a f‖^2 ≤ δ*‖f‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← kernel_swap ha i f,mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mask_kernel_apply,norm_mul,mul_pow,mul_left_comm δ]
  refine mul_le_mul_of_nonneg_left (kernel_sum ?_) (sq_nonneg _)
  refine le_trans ?_ (hm (maskFrequency χ κ w - χ (w i)))
  refine sum_le_sum fun v _ => ?_
  by_cases hv : f (update w i v) = 0
  · simp only [hv,ne_eq,not_true_eq_false,ite_false]
    split <;> positivity
  have he : maskFrequency χ κ (update w i v) = maskFrequency χ κ w - χ (w i) + χ v := by
    apply add_right_cancel (b:=χ (w i))
    rw [mask_frequency_update]
    abel
  have hh := hf _ hv
  rw [he] at hh
  simp [hv,hh]

variable {n : ℕ}

lemma sector_any (ha : ∑ v, ‖a v‖^2 = 1) (j : ℕ) (f : Sector β n) :
    sectorEnergy a j f ≤ (n:ℝ)^j * ‖f‖^2 := by
  have he : ∑ v, conj (a v) * a v = 1 := by
    simp_rw [mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum,ha,Complex.ofReal_one]
  induction j generalizing f with
  | zero => simp [sectorEnergy,jointEnergy]
  | succ j ih =>
    have hi (i : Fin n) (_ : i ∈ univ) :
        sectorEnergy a j (maskKernel i a a f) ≤ (n:ℝ)^j * ‖f‖^2 :=
      (ih _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((mask_kernel_plane i he).contract f) 2)
        (by positivity))
    simpa only [sectorEnergy,jointEnergy,Nat.cast_zero,zero_mul,zero_add,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ',mul_assoc] using sum_le_sum hi

lemma sector_sparse (ha : ∑ v, ‖a v‖^2 = 1) (χ : β → AddChar Γ ℂ)
    (Ω : AddChar Γ ℂ → Prop) (κ : AddChar Γ ℂ)
    (hm : ∀ ξ, (∑ v, if Ω (ξ+χ v) then ‖a v‖^2 else 0) ≤ δ)
    (f : Sector β n) (hf : ∀ w, f w ≠ 0 → Ω (maskFrequency χ κ w))
    (j : ℕ) (hj : 0 < j) :
    sectorEnergy a j f ≤ (n:ℝ)^j * (δ*‖f‖^2) := by
  obtain _|j := j
  · omega
  have hi (i : Fin n) (_ : i ∈ univ) :
      sectorEnergy a j (maskKernel i a a f) ≤ (n:ℝ)^j * (δ*‖f‖^2) :=
    (sector_any ha _ _).trans
      (mul_le_mul_of_nonneg_left (sparse_kernel ha χ Ω κ hm i f hf) (by positivity))
  simpa only [sectorEnergy,jointEnergy,Nat.cast_zero,zero_mul,zero_add,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ',mul_assoc] using sum_le_sum hi

end General


section Lines

variable {P Γ : Type*} [AddCommGroup Γ] (F : P → Type*)
    [∀ p, AddCommGroup (F p)] (π : ∀ p, Γ →+ F p)
    [Fintype P] [∀ p, Fintype (F p)]

def LineSparse (Ω : AddChar Γ ℂ → Prop) (δ : ℝ) : Prop :=
  ∀ p ξ, chance (fun χ : AddChar (F p) ℂ => Ω (ξ + χ.compAddMonoidHom (π p))) ≤ δ

variable {F π} {Ω : AddChar Γ ℂ → Prop} {δ ε : ℝ}

lemma nonzero_mass {G : Type*} [AddCommGroup G] [Fintype G]
    (V : AddChar G ℂ → Prop) {w : ℝ} (hw : 0 ≤ w) (hv : chance V ≤ δ) :
    (∑ χ : {χ : AddChar G ℂ // χ ≠ 0}, if V χ.val then w else 0) ≤
      δ * Fintype.card G * w := by
  rw [← sum_subtype (p:=fun χ : AddChar G ℂ => χ ≠ 0) (F:=inferInstance)
    (univ.erase 0) (by simp) (fun χ => if V χ then w else 0)]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun χ _ _ => by split <;> linarith)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,chance_set]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity)) hw

variable [∀ p, Nontrivial (F p)]

lemma LineSparse.label (h : LineSparse F π Ω δ) (hδ : 0 ≤ δ)
    (hB : 0 < sieveB F) (ξ : AddChar Γ ℂ) :
    (∑ v, if Ω (ξ+sieveLift F π v) then ‖sieveAmplitude F v‖^2 else 0) ≤ 2*δ := by
  have hp (p : P) : (Fintype.card (F p):ℝ) ≤ 2*(Fintype.card (F p)-1:ℝ) := by
    have ht : 2 ≤ (Fintype.card (F p):ℝ) := by
      exact_mod_cast (Fintype.one_lt_card (α:=F p))
    linarith
  simp_rw [sieve_amplitude_sq F hB]
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ p, (2*δ) * sieveW F p / sieveB F := by
      refine sum_le_sum fun p _ => ?_
      refine (nonzero_mass (w:=sieveW F p ^ 2 / sieveB F) _ (by positivity) (h p ξ)).trans ?_
      have h₁ := mul_le_mul_of_nonneg_left (hp p) hδ
      refine (mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ sieveW F p ^ 2 / sieveB F by positivity)).trans_eq ?_
      conv_rhs => rw [← sieve_weight_id F p]
      ring
    _ = _ := by rw [← sum_div,← mul_sum,← sieveB,mul_div_cancel_right₀ _ hB.ne']

theorem LineSparse.sector (h : LineSparse F π Ω δ) (hδ : 0 ≤ δ)
    (hB : 0 < sieveB F) {H k : ℕ}
    (hs : ∀ j : ℕ, 0 < j → j ≤ k → (sieveB F*H)^j*(2*δ) ≤ ε^2) (κ : AddChar Γ ℂ) :
    SectorEstimate F π Ω κ H k ε := by
  intro n hn f hf j hj hj'
  have hh := sector_sparse (sieve_amplitude_norm F hB) (sieveLift F π) Ω κ
    (h.label hδ hB) f hf j hj
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ sieveB F ^ j)).trans ?_
  rw [← mul_assoc,← mul_pow,← mul_assoc]
  have he : (sieveB F*n)^j*(2*δ) ≤ (sieveB F*H)^j*(2*δ) := by gcongr
  exact mul_le_mul_of_nonneg_right (he.trans (hs j hj hj')) (sq_nonneg _)

end Lines
end Quartic7.Mid

end
end

section

/-!
The residue families on a finite set of prime ideals. They provide exact
joint surjectivity for the CRT map, with a uniform bound on the divisors
of each nonzero vector in the sampling box.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid
open Quartic7.Field Supply Edge Orders

abbrev family (J : Finset Label) (p : J) := LocalField p.val
abbrev residues (N : ℕ) [NeZero N] (J : Finset Label) (p : J) : Grid N →+ family J p :=
  gridMap N p.val

variable {J : Finset Label} {T N : ℕ} [NeZero N]

lemma family_nontrivial (hp : ∀ P ∈ J, Prime P) (p : J) : Nontrivial (family J p) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [field_card (hp _ p.property)]
  exact two_le_absNorm_of_prime (hp _ p.property)

lemma family_charge (hp : ∀ P ∈ J, Prime P) (p : J) :
    Seven.charge (family J) p = log (p.val.absNorm:ℝ) := by
  rw [Seven.charge,field_card (hp _ p.property)]

lemma family_weight (hp : ∀ P ∈ J, Prime P) (p : J) :
    Seven.sieveW (family J) p = 1 / ((p.val.absNorm:ℝ)-1) := by
  rw [Seven.sieveW,field_card (hp _ p.property),one_div]

lemma family_mass (hp : ∀ P ∈ J, Prime P) :
    Seven.sieveB (family J) = ∑ P ∈ J, 1 / ((P.absNorm:ℝ)-1) := by
  simp only [Seven.sieveB,family_weight hp]
  rw [univ_eq_attach J,sum_attach J (fun P => 1 / ((P.absNorm:ℝ)-1))]

lemma family_price (hp : ∀ P ∈ J, Prime P) :
    (∑ p, Seven.sieveW (family J) p * Seven.charge (family J) p) =
      ∑ P ∈ J, log (P.absNorm:ℝ) / ((P.absNorm:ℝ)-1) := by
  simp only [family_weight hp,family_charge hp,one_div,← div_eq_inv_mul]
  rw [univ_eq_attach J,sum_attach J (fun P => log (P.absNorm:ℝ) / ((P.absNorm:ℝ)-1))]

lemma family_divisors (hn : T.factorial ∣ N) (hp : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T)
    {x : Quad} (hx : x ≠ 0) :
    (Seven.sieveBad (family J) (residues N J) (reduce N x)).card ≤
      (primeDivisors (ofQuad x)).card := by
  have hne : ofQuad x ≠ 0 := fun he => hx (ofQuad_inj (by rw [he,map_zero]))
  refine card_le_card_of_injOn Subtype.val (fun p h => ?_) Subtype.val_injective.injOn
  obtain ⟨hP,hT⟩ := hp _ p.property
  have he : gridMap N p.val (reduce N x) = 0 := (mem_filter.mp h).2
  rw [gridMap_small hn hP hT,localMap_zero hP] at he
  exact (mem_primeDivisors hne).mpr ⟨Ideal.isPrime_of_prime hP,he⟩

theorem residues_late : ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N], T.factorial ∣ N →
    ∀ {J : Finset Label}, (∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) →
      Fock.Residues (family J) (residues N J) T (4*log T) := by
  filter_upwards [divisors_late] with T hT N inst hn J hp
  exact ⟨grid_surjective hn hp, fun x hx h => (Nat.cast_le.mpr
    (family_divisors hn hp hx)).trans (hT x hx h)⟩

end Quartic7.Mid

end
end

section

/-!
Ramps above finite unions of translates. Taking a maximum preserves the
Lipschitz constant regardless of the number of translates.
-/

open Finset Filter Seven
open Real (log exp exp_pos exp_add exp_neg exp_le_exp)
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

variable {T N : ℕ} [NeZero N] {L v S D : ℝ} {z γ : Quad} {U : Finset Quad}
    {W : Finset (Freq N)}

def peak (L v : ℝ) (z : Quad) (U : Finset Quad) (W : Finset (Freq N)) :=
  peakSignal W (fun ξ => (4*L/v)*|symbol z U ξ|)

def ramp (L v : ℝ) (z : Quad) (U : Finset Quad) (W : Finset (Freq N)) (ξ : Freq N) :=
  maskRamp (peak L v z U W ξ)

def stepSize (z : Quad) (U : Finset Quad) (ψ : Freq N) :=
  𝔼 u ∈ U, ‖ψ (reduce N (prod u z)) - 1‖

omit [NeZero N] in
lemma step_nonneg (z : Quad) (U : Finset Quad) (ψ : Freq N) :
    0 ≤ stepSize z U ψ := expect_nonneg (fun _ _ => norm_nonneg _)

lemma symbol_step (z : Quad) (U : Finset Quad) (ξ ψ : Freq N) :
    |symbol z U ξ - symbol z U (ξ+ψ)| ≤ stepSize z U ψ := by
  rw [symbol,symbol,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_expect fun u _ => ?_)
  rw [abs_sub_comm,← Complex.sub_re,AddChar.add_apply]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [← mul_sub_one,norm_mul,AddChar.norm_apply,one_mul]

lemma peak_step_size (hL : 0 < L) (hv : 0 < v)
    (z : Quad) (U : Finset Quad) (W : Finset (Freq N)) (ξ ψ : Freq N) :
    |peak L v z U W ξ - peak L v z U W (ξ+ψ)| ≤ 4*L/v * stepSize z U ψ := by
  refine peak_step W _ ψ (mul_nonneg (by positivity) (step_nonneg _ _ _)) (fun χ => ?_) ξ
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 4*L/v)]
  exact mul_le_mul_of_nonneg_left
    ((abs_abs_sub_abs_le_abs_sub _ _).trans (symbol_step _ _ _ _)) (by positivity)

lemma ramp_lipschitz (hL : 0 < L) (hv : 1 ≤ v)
    (z : Quad) (U : Finset Quad) (W : Finset (Freq N)) (ξ ψ : Freq N) :
    |ramp L v z U W (ξ+ψ) ^ 2 - ramp L v z U W ξ ^ 2| ≤
      8*L * (𝔼 u ∈ U, ‖ψ (reduce N (prod u z)) - 1‖) := by
  rw [abs_sub_comm]
  refine (ramp_sq_lip _ _).trans
    ((mul_le_mul_of_nonneg_left (peak_step_size hL (by linarith : 0 < v) z U W ξ ψ)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (div_le_self (by positivity) hv)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)) (step_nonneg _ _ _)

omit [NeZero N] in
lemma peak_found (hL : 0 < L) (hv : 0 < v) {a : ℝ} (ha : 0 < a)
    {ξ : Freq N} (h : a ≤ peak L v z U W ξ) :
    ∃ χ ∈ W, a*v/(4*L) ≤ |symbol z U (ξ-χ)| := by
  obtain ⟨χ,hχ,he⟩ := upper_some (show 0 < peak L v z U W ξ from ha.trans_le h)
  refine ⟨χ,hχ,?_⟩
  unfold peak peakSignal at h
  rw [he] at h
  change a ≤ 4*L/v*|symbol z U (ξ-χ)| at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hv] at h
  rw [div_le_iff₀ (by positivity),mul_comm |symbol z U (ξ-χ)|]
  exact h

omit [NeZero N] in
lemma ramp_covers (hL : 0 < L) (hv : 0 < v)
    {ξ χ : Freq N} (hχ : χ ∈ W) (h : v/L/2 ≤ |symbol z U (ξ-χ)|) :
    ramp L v z U W ξ = 1 := by
  refine ramp_eq_one (le_trans ?_ (upper_ge (fun y => 4*L/v*|symbol z U (ξ-y)|) hχ))
  exact (le_of_eq (by field_simp;ring : (2:ℝ) = 4*L/v*(v/L/2))).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

lemma ramp_shift (hL : 0 < L) (hv : 0 < v) (hγ : (normForm γ).natAbs = 1)
    (ξ : Freq N) :
    (if ∃ χ ∈ W, v/L/2 ≤ |symbol z (Piece.shift γ U) (ξ-χ)| then (1:ℝ) else 0) ≤
      ramp L v z U (W.image (pull (Residue.unitAction N hγ)))
        (pull (Residue.unitAction N hγ) ξ) ^ 2 := by
  split
  · rename_i h
    obtain ⟨χ,hχ,hh⟩ := h
    rw [← pull_sub hγ U] at hh
    rw [ramp_covers hL hv (mem_image_of_mem _ hχ) hh,one_pow]
  exact sq_nonneg _

set_option maxHeartbeats 600000 in
lemma peak_line (h : Probe T L z U) (hL : 0 < L) (hl : 1 ≤ log L)
    (hv : 1 ≤ v) (hv' : (log L)^3 ≤ v) (hn : T.factorial ∣ N)
    (hW : (W.card:ℝ) ≤ exp (widthBound L v))
    {P : Label} (hp : Prime P) (ht : P.absNorm ≤ T) (he : P ∉ excluded L z U)
    (ξ : Freq N) :
    chance (fun χ : AddChar (LocalField P) ℂ =>
      1 ≤ peak L v z U W (ξ + χ.compAddMonoidHom (gridMap N P))) ≤ lineCost L v := by
  refine (chance_cover (V:=exp (-(order L:ℝ) * log v)) _ W (fun d (χ : AddChar (LocalField P) ℂ) =>
    v/(4*L) ≤ |symbol z U (ξ-d + χ.compAddMonoidHom (gridMap N P))|) ?_
    (fun d _ => h.cuts (N:=N) (P:=P) hn hp ht he v hv' (ξ-d))).trans (line_cover hl hv hW)
  intro χ hh
  obtain ⟨d,hd,hh'⟩ := peak_found hL (by linarith : 0 < v) zero_lt_one hh
  exact ⟨d,hd,by simpa only [one_mul,add_sub_right_comm] using hh'⟩

lemma peak_chance (hL : 0 < L) (hv : 0 < v)
    {E : ℝ} (h : chance (fun ξ : Freq N => v/(16*L) ≤ |symbol z U ξ|) ≤ E) :
    chance (fun ξ => 1/4 ≤ peak L v z U W ξ) ≤ W.card * E := by
  refine chance_cover _ W (fun d ξ => v/(16*L) ≤ |symbol z U (ξ-d)|) ?_
    (fun d _ => (chance_shift (fun ξ : Freq N => v/(16*L) ≤ |symbol z U ξ|) d).trans_le h)
  intro ξ hx
  obtain ⟨d,hd,hh⟩ := peak_found hL hv (by norm_num : (0:ℝ)<1/4) hx
  exact ⟨d,hd,by rw [show v/(16*L) = (1:ℝ)/4*v/(4*L) by ring];exact hh⟩

def allowance (L : ℝ) := (4*L)/1000

lemma lip_price {θ : ℝ} (hθ : θ ≤ 1/10000000) :
    ∀ᶠ T : ℕ in atTop, 2 * (4 * log T * (2 * Real.pi * (T:ℝ)^θ)) ≤
      exp (allowance (log T)/2000) := by
  let d := (4:ℝ)/1000/2000 - θ
  have hd : 0 < d := by unfold d;linarith
  have he := (((isLittleO_log_rpow_atTop hd).const_mul_left (16*Real.pi)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).def (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_gt_atTop 0,he] with T hT hh
  change ‖16*Real.pi*log T‖ ≤ 1*‖(T:ℝ)^d‖ at hh
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),one_mul] at hh
  have h₁ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hh)
    (show 0 ≤ (T:ℝ)^θ by positivity)
  rw [← Real.rpow_add (by positivity : 0 < (T:ℝ))] at h₁
  conv_rhs at h₁ => rw [Real.rpow_def_of_pos (by positivity)]
  rw [show log T * (d+θ) = allowance (log T)/2000 by unfold d allowance;ring] at h₁
  linarith only [h₁]

lemma peak_lattice {θ : ℝ} (hL : 0 < L) (hv : 1 ≤ v) (hu : U.Nonempty)
    (hs : ∀ u ∈ U, ‖prod u z‖ ≤ (T:ℝ)^θ)
    (hcost : 2 * (4 * L * (2 * Real.pi * (T:ℝ)^θ)) ≤ exp (allowance L/2000))
    (W : Finset (Freq N)) (i : Fin 4) (ξ : Freq N) :
    |peak L v z U W ξ - peak L v z U W (ξ + Fock.step N i)| ≤
      exp (allowance L/2000)/N/2 := by
  have he : stepSize z U (Fock.step N i) ≤ 2*Real.pi*(T:ℝ)^θ/N := by
    apply expect_le hu
    intro u h
    exact (Fock.step_small i _).trans (by gcongr; exact hs u h)
  refine (peak_step_size hL (by linarith : 0 < v) z U W ξ _).trans ?_
  refine (mul_le_mul (div_le_self (by positivity) hv) he
    (step_nonneg _ _ _) (by positivity)).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,mul_comm _ (2:ℝ)]
  exact div_le_div_of_nonneg_right hcost (by positivity)

section Masks

variable {P : Type} (F : P → Type) [∀ p, AddCommGroup (F p)]
    (q : ∀ p, Grid N →+ F p) [Fintype P] [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]

omit [∀ p, Nontrivial (F p)] in
lemma charged_lattice {A : ℝ} (Q : ℝ) (f : Freq N → ℝ)
    (h : ∀ i ξ, |f ξ - f (ξ + Fock.step N i)| ≤ exp (A/2000)/N/2) (p : P)
    (ξ : Freq N) (i : Fin 4) :
    |chargedMask F q Q f p (ξ+Fock.step N i) - chargedMask F q Q f p ξ| ≤
      exp (A/2000)/N := by
  rw [abs_sub_comm]
  apply (ramp_lip _ _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (peak_step _ f _ (by positivity) (h i) ξ)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma charged_expect {A : ℝ} (hS : ∀ p, charge F p ≤ S) {f : Freq N → ℝ}
    {u : ℝ} (hu : 0 ≤ u) (hf : chance (fun ξ => 1/4 ≤ f ξ) ≤ u)
    (he : exp (2*(A+S) + sieveB F) * u ≤ exp (-50*S))
    (p : P) :
    (𝔼 ξ, chargedMask F q A f p ξ ^ 4) ≤ exp (-50*S) := by
  obtain ⟨Z,hZ,hc⟩ := charged_rare F q A S f hf hu he
  have hh : (𝔼 ξ, chargedMask F q A f p ξ ^ 4) ≤ chance (fun ξ => ξ ∈ Z) := by
    refine expect_le_expect fun ξ _ => ?_
    split
    · have ht : |chargedMask F q A f p ξ| ≤ 1 := ramp_bound _
      exact (le_abs_self _).trans ((abs_pow _ _).le.trans (pow_le_one₀ (abs_nonneg _) ht))
    rename_i hn
    have ht : chargedMask F q A f p ξ = 0 := by
      by_contra hz
      have hi := charged_agree F q A hS f p ξ hz
      rw [hZ ξ hn] at hi
      exact zero_ne_one hi
    rw [ht,zero_pow (by decide)]
  refine hh.trans (le_of_mul_le_mul_right ?_
    (show 0 < (Fintype.card (Grid N):ℝ) by positivity))
  rw [← chance_set]
  refine le_trans ?_ hc
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  simpa only [mem_filter,mem_univ,true_and] using hx

end Masks
end Quartic7.Mid

end
end

section

/-!
Price of the high prime band after removing all divisors of nonzero short sums.
-/

open Finset Real Filter
open Seven (oneDegreeBand mem_oneDegreeBand sieveW sieveB charge sieveSaving)
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

variable {T N : ℕ} {L v S D E : ℝ} {z : Quad} {U : Finset Quad}
    {J : Finset Label}

def select (L S : ℝ) (z : Quad) (U : Finset Quad) : Finset Label :=
  oneDegreeBand K (start L) S \ excluded L z U

lemma select_bounds {P : Label} (h : P ∈ select L S z U) :
    Prime P ∧ P ∉ excluded L z U ∧ exp (start L) < P.absNorm ∧
      (P.absNorm:ℝ) ≤ exp S := by
  obtain ⟨hP,he⟩ := mem_sdiff.mp h
  exact ⟨Sieve.band_prime hP,he,((mem_oneDegreeBand K).mp hP).2⟩

lemma select_prime (P : Label) (h : P ∈ select L S z U) : Prime P :=
  (select_bounds h).1

lemma select_grid (hS : S ≤ L) (hL : L = log T) (ht : 0 < (T:ℝ))
    (P : Label) (h : P ∈ select L S z U) : Prime P ∧ P.absNorm ≤ T := by
  obtain ⟨hp,_,_,hu⟩ := select_bounds h
  exact ⟨hp,Nat.cast_le.mp (hu.trans ((exp_le_exp.mpr (hS.trans_eq hL)).trans_eq (exp_log ht)))⟩

lemma select_charge (p : select L S z U) :
    start L ≤ charge (family (select L S z U)) p ∧ charge (family (select L S z U)) p ≤ S := by
  obtain ⟨hp,_,hl,hu⟩ := select_bounds p.property
  rw [family_charge select_prime]
  exact ⟨(le_log_iff_exp_le (Sieve.norm_pos hp)).mpr hl.le,
    (log_le_iff_le_exp (Sieve.norm_pos hp)).mpr hu⟩

lemma selected_cost (h : Probe T L z U) (hr : 0 ≤ start L) (S : ℝ) :
    (∑ P ∈ oneDegreeBand K (start L) S \ select L S z U,
      1 / ((P.absNorm:ℝ)-1)) ≤ 2 := by
  let X := oneDegreeBand K (start L) S \ select L S z U
  have hx : X ⊆ excluded L z U := by
    intro P hP
    by_contra hn
    exact (mem_sdiff.mp hP).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hP).1,hn⟩)
  have hc : (X.card:ℝ) ≤ exp (start L) :=
    (Nat.cast_le.mpr (card_le_card hx)).trans (h.few.trans (exp_le_exp.mpr (by linarith)))
  have hp : ∀ P ∈ X, Prime P := fun P hP => Sieve.band_prime (mem_sdiff.mp hP).1
  change (∑ P ∈ X, 1 / ((P.absNorm:ℝ)-1)) ≤ 2
  refine (Sieve.cost_sum_le hp).trans (le_trans ?_ (le_of_eq (mul_one (2:ℝ))))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ _ ∈ X, 1/exp (start L) := sum_le_sum fun P hP =>
      one_div_le_one_div_of_le (exp_pos _)
        (((mem_oneDegreeBand K).mp (mem_sdiff.mp hP).1).2.1.le)
    _ ≤ 1 := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one (exp_pos _)];exact hc

structure Tariff (L S D E : ℝ) (J : Finset Label) : Prop where
  mass : |sieveB (family J) - log (S / start L)| ≤ E
  total : 4 * (∑ p, sieveW (family J) p * charge (family J) p) ≤ D*S

theorem tariff_late : ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ᶠ L : ℝ in atTop,
    ∀ S ≥ start L, ∀ {T : ℕ} {z : Quad} {U : Finset Quad}, Probe T L z U →
      Tariff L S D E (select L S z U) := by
  obtain ⟨C,hC,h⟩ := Sieve.mertens_selCost
  obtain ⟨D,hD,hw⟩ := Sieve.prime_log_weight_le
  obtain ⟨R,hR⟩ := eventually_atTop.mp hw
  have ht : Tendsto start atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 10000000)
  refine ⟨4*D,C+2,by positivity,by positivity,?_⟩
  filter_upwards [ht.eventually h,ht.eventually (eventually_ge_atTop R),
    ht.eventually (eventually_ge_atTop 0)] with L hm hr hl S hs T z U hp
  constructor
  · rw [family_mass select_prime]
    have hc := selected_cost hp hl S
    have hx : select L S z U ⊆ oneDegreeBand K (start L) S := sdiff_subset
    have hd := sum_le_sum_of_subset_of_nonneg hx
      (f:=fun P => 1/((P.absNorm:ℝ)-1))
      (fun P hP _ => one_div_nonneg.mpr (sub_nonneg.mpr (Sieve.norm_one (Sieve.band_prime hP)).le))
    rw [sum_sdiff_eq_sub hx] at hc
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hm S hs)
    rw [abs_le]
    exact ⟨by linarith only [h₁,hc],by linarith only [h₂,hd]⟩
  · rw [family_price select_prime,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hR S (hr.trans hs) _ fun _ hP => ⟨(select_bounds hP).1,(select_bounds hP).2.2.2⟩)
      (by norm_num)

lemma Tariff.saving (h : Tariff L S D E J) (hr : 0 < start L) (hs : 0 < S) :
    (sieveSaving (sieveB (family J)))⁻¹ ≤ 64 * exp E * start L / S := by
  have hh := (abs_le.mp h.mass).1
  rw [sieveSaving,inv_div]
  calc
    _ = 64 * exp (-sieveB (family J)) := by rw [exp_neg,div_eq_mul_inv]
    _ ≤ 64 * exp (E - log (S/start L)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hh])) (by norm_num)
    _ = _ := by rw [exp_sub,exp_log (by positivity),div_div_eq_mul_div]; ring

end Quartic7.Mid

end
end

section

/-!
Uniform inequalities for the charged scalar test. The length of the
creation polynomial depends on the height v tested on the line.
-/

open Finset Real Filter
open Seven (sieveB sieveW charge sieveSaving sievePenalty)
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid

def particles (L : ℝ) := ⌈3*L⌉₊
def degree (v : ℝ) := ⌈20*log v⌉₊
def smallError (L v : ℝ) := exp (-100*log L*log v)
def tiny (L : ℝ) := exp (-10 * log L)

structure Regime (L v S : ℝ) : Prop where
  time : 100 ≤ log L
  spare : 1000000000*log L ≤ L
  floor : (log L)^3 ≤ v
  ceiling : v ≤ L
  early : start L ≤ S
  late : S ≤ allowance L/1000

structure Rates (L v S B : ℝ) : Prop extends Regime L v S where
  saving : 6 ≤ B
  cost : B ≤ 2*log v

variable {L v S B : ℝ}

namespace Regime
variable (h : Regime L v S)
include h

lemma log_one : 1 ≤ log L := by linarith only [h.time]
lemma large : 1000000 ≤ L := by linarith only [h.time,h.spare]
lemma positive : 0 < L := by linarith only [h.large]
lemma first : 3 ≤ v := by
  linarith only [h.time,h.floor,le_self_pow₀ h.log_one (by decide : 3 ≠ 0)]
lemma vpos : 0 < v := by linarith only [h.first]
lemma vlog : 1 ≤ log v := (le_log_iff_exp_le h.vpos).mpr (exp_one_lt_three.le.trans h.first)
lemma vlog_le : log v ≤ log L := log_le_log h.vpos h.ceiling
lemma allowance_pos : 0 < allowance L := by unfold allowance; linarith only [h.large]
lemma start_big : 1000 * log (4*L) ≤ start L := by
  rw [log_mul (by norm_num) h.positive.ne',start]
  nlinarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),h.time]

lemma start_lower : 1000 * log L ≤ start L := by
  unfold start
  nlinarith only [h.time]
lemma start_pos : 0 < start L := by linarith only [h.time,h.start_lower]
lemma spos : 0 < S := h.start_pos.trans_le h.early
lemma sle : S ≤ L := by
  have h₁ := h.late
  unfold allowance at h₁
  linarith only [h₁,h.large]
lemma band : widthBound L v ≤ S := by
  unfold widthBound
  apply le_trans _ h.early
  unfold start
  nlinarith only [mul_le_mul_of_nonneg_left h.vlog_le (zero_le_one.trans h.log_one),
    sq_nonneg (log L)]
lemma particle_bound : (particles L:ℝ) ≤ 4*L := by
  unfold particles
  linarith only [Nat.ceil_lt_add_one (by linarith only [h.large] : 0 ≤ 3*L),h.large]
lemma particle_allowance : allowance L ≤ (particles L:ℝ) :=
  le_trans (by unfold allowance;linarith only [h.large] : allowance L ≤ 3*L) (Nat.le_ceil _)

omit h in
lemma degree_low (v : ℝ) : 20*log v ≤ degree v := Nat.le_ceil _
lemma degree_pos : 0 < degree v := (Nat.cast_pos (α:=ℝ)).mp (by
  linarith only [Regime.degree_low v,h.vlog])
lemma degree_bound : (degree v:ℝ) ≤ 21*log v := by
  unfold degree
  linarith only [Nat.ceil_lt_add_one (by linarith only [h.vlog] : 0 ≤ 20*log v),h.vlog]
lemma degree_small : (degree v:ℝ)+1 ≤ L := by
  linarith only [h.degree_bound,h.vlog_le,h.time,h.spare]
lemma small : smallError L v ≤ 1 := by
  rw [smallError,exp_le_one_iff]
  nlinarith only [h.time,h.vlog]
lemma scaled_line : 4 * log L ≤ S := by linarith only [h.early,h.start_lower,h.time]

end Regime

namespace Rates
variable (h : Rates L v S B)
include h

lemma pos : 0 < B := by linarith only [h.saving]
lemma cap : B+1 ≤ L := by linarith only [h.cost,h.vlog_le,h.time,h.spare]
lemma capS : B ≤ S := by linarith only [h.cost,h.vlog_le,h.scaled_line,h.time]
lemma rank : 4*B ≤ (degree v:ℝ)+1 := by
  linarith only [h.cost,Regime.degree_low v,h.vlog]

lemma gain : 1 ≤ sieveSaving B := by
  rw [sieveSaving,one_le_div (by norm_num)]
  have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  calc
    (64:ℝ) = 2^6 := by norm_num
    _ ≤ exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he _
    _ ≤ exp B := by rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat,mul_one]; exact h.saving

lemma gain_limit : sieveSaving B ≤ exp (allowance L/1000) :=
  (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 64)).trans
    (exp_le_exp.mpr (h.capS.trans h.late))

lemma penalty_limit : sievePenalty B (degree v) ≤ (4*L)^32 := by
  have he : exp (2*B) ≤ L^4 := by
    nth_rw 1 [← exp_log h.positive]
    rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    linarith only [h.cost,h.vlog_le]
  have hL : 1 ≤ L := by linarith only [h.large]
  have hb := h.pos
  unfold sievePenalty
  calc
    _ ≤ L*L^2*L^4*L := by
      gcongr
      · linarith only [h.large]
      · exact h.degree_small
      · linarith only [h.cap]
    _ = L^8 := by ring
    _ ≤ L^32 := pow_le_pow_right₀ hL (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

lemma err_small :
    (degree v+1:ℝ)^2 * (B+1)^(degree v) * smallError L v ≤ 1 := by
  have hb := h.pos
  have hl := h.positive
  have he : (degree v+1:ℝ)^2 * (B+1)^(degree v) ≤ L^2 * L^(degree v) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) h.degree_small _)
      (pow_le_pow_left₀ (by positivity) h.cap _) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_log hl]
  simp only [log_exp,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
  have h₁ := mul_le_mul_of_nonneg_right h.degree_bound (zero_le_one.trans h.log_one)
  have h₂ := mul_le_mul_of_nonneg_left h.vlog (zero_le_one.trans h.log_one)
  nlinarith only [h₁,h₂,h.time]

lemma err_rare :
    6 * (degree v+1:ℝ) * (((particles L:ℝ)+degree v) * tiny L) * exp B ≤ 1 := by
  have hl := h.positive
  have ht : exp B ≤ L^2 := by
    rw [← exp_log hl,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    exact h.cost.trans (by linarith only [h.vlog_le])
  have he : (particles L:ℝ)+degree v ≤ 5*L := by
    linarith only [h.particle_bound,h.degree_small]
  have hw : 0 < tiny L := exp_pos _
  calc
    _ ≤ 6*L*(5*L*tiny L)*L^2 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.degree_small (by norm_num))
        (mul_le_mul_of_nonneg_right he hw.le) (by positivity) (by positivity))
        ht (by positivity) (by positivity)
    _ = 30*L^4 * exp (-10*log L) := by rw [tiny];ring
    _ ≤ L*L^4 * exp (-10*log L) := by gcongr; linarith only [h.large]
    _ ≤ 1 := by
      rw [← exp_log hl]
      simp only [log_exp,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
      linarith only [h.time]

lemma reduction (i : ℕ) (hi : i ≤ degree v) :
    (B*particles L)^i * (2*lineCost L v) ≤ smallError L v ^ 2 := by
  have hl := h.positive
  have hb := h.pos
  have h₀ : B * particles L ≤ exp (3*log L) := by
    rw [show 3*log L = (↑(3:ℕ):ℝ)*log L by norm_num,exp_nat_mul,exp_log hl]
    calc
      _ ≤ L*(4*L) := mul_le_mul (by linarith only [h.cap]) h.particle_bound
        (by positivity) hl.le
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right (by linarith only [h.large] : 4 ≤ L) (sq_nonneg L)
        linarith only [h₁]
  have h₁ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  unfold lineCost smallError
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₀ i)
    (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  have h₂ := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hi).trans h.degree_bound)
    (zero_le_one.trans h.log_one)
  have h₃ := mul_le_mul_of_nonneg_left h.vlog (zero_le_one.trans h.log_one)
  linarith only [h₂,h₃,h.time]

lemma screen {D : ℝ} {m : ℝ} (hm : m ≤ exp (widthBound L v)) :
    exp (2*(D*S+S) + B) * (m * exp (-(2*D+60)*S)) ≤ exp (-50*S) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [h.spos,h.band,h.capS]

end Rates

variable {P : Type} {F : P → Type} [∀ p, AddCommGroup (F p)]
    [Fintype P] [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]

omit [Fintype P] in
lemma small_weight (h : Regime L v S) (p : P) (hl : start L ≤ charge F p) :
    sieveW F p ≤ tiny L := by
  have hp : 2 ≤ (Fintype.card (F p):ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F p)
  have h₁ : 2 ≤ exp (start L - 10*log L) := by
    exact (by linarith only [h.start_lower,h.time] : (2:ℝ) ≤ start L - 10*log L + 1).trans
      (add_one_le_exp _)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h₁
  have h₂ := (exp_le_exp.mpr hl).trans_eq (Seven.charge_eq F p)
  rw [sieveW,tiny,neg_mul,exp_neg]
  exact inv_anti₀ (exp_pos _) (by linarith only [h₁,h₂,hp])

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
lemma charged_scale (h : Rates L v S (sieveB F))
    (hc : ∀ p, start L ≤ charge F p ∧ charge F p ≤ S) :
    Fock.Scale F (4*L) (allowance L) S (sieveSaving (sieveB F))
      (sievePenalty (sieveB F) (degree v)) := by
  have hp := h.pos
  refine ⟨by linarith only [h.large],le_rfl,?_,h.start_big.trans h.early,h.late,
    fun p => ⟨h.start_big.trans (hc p).1,(hc p).2⟩,?_,h.gain,h.gain_limit,?_,h.penalty_limit⟩
  · unfold allowance
    linarith only [h.large]
  · linarith only [h.capS,h.late,h.spos]
  unfold sievePenalty
  positivity

end Quartic7.Mid

end
end

section

/-!
The scalar charged estimate for the smoothed indicator and its line masks.
-/

open Finset Filter
open Seven (sieveB sieveW charge sieveSaving sievePenalty chargedMask maskRamp
  charged_covers charged_fixed ramp_bound ramp_support ramp_lip charged_form_lower chance)
open Real (log exp exp_pos)
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

variable {T N : ℕ} [NeZero N] {L v S D E θ : ℝ} {z : Quad} {U : Finset Quad}
    {W : Finset (Freq N)}

section Scalar

variable {P : Type} {F : P → Type} [∀ p, AddCommGroup (F p)] (q : ∀ p, Grid N →+ F p)
    [Fintype P] [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]

omit [NeZero N] in
set_option maxHeartbeats 600000 in
lemma scalar_lower (h : Rates L v S (sieveB F)) (hD : 0 < D)
    (hprice : 4 * (∑ p, sieveW F p * charge F p) ≤ D*S)
    (hc : ∀ p, start L ≤ charge F p) {f : Freq N → ℝ}
    (hline : LineSparse F q (fun ξ => 1 ≤ f ξ) (lineCost L v)) :
    Fock.ScalarLocal F q (allowance L) (sieveSaving (sieveB F))
      (sievePenalty (sieveB F) (degree v)) (fun ξ => maskRamp (f ξ)) (chargedMask F q (D*S) f) := by
  intro β u hu
  have hp := h.spos
  have hε : smallError L v ≤ 1 := h.small
  have hδ : 0 ≤ lineCost L v := (exp_pos _).le
  have hs := hline.sector hδ h.pos (H:=particles L) (k:=degree v)
    (ε:=smallError L v) (fun j _ hj => h.reduction j hj) β
  refine charged_form_lower F q (by positivity) hprice u β (fun ξ => 1 ≤ f ξ)
    (fun ξ => maskRamp (f ξ)) (chargedMask F q (D*S) f) h.pos
    (show 0 ≤ tiny L from (exp_pos _).le) (fun p => small_weight h.toRegime p (hc p))
    ?_ (fun _ => ramp_bound _) (fun _ hx => (ramp_support hx).le) (charged_covers F q _ f)
    hs h.degree_pos (exp_pos _).le hε h.err_small h.rank h.err_rare
  intro y hy
  have hlo : 1 ≤ start L := by linarith only [h.time,h.start_lower]
  exact Seven.charge_limit F h.particle_allowance (fun p => hlo.trans (hc p)) _
    ((Seven.mem_chargeSet F _ _).mpr (hu y hy))

lemma scalar_data (h : Rates L v S (sieveB F)) (hD : 0 < D)
    (hprice : 4 * (∑ p, sieveW F p * charge F p) ≤ D*S)
    (hc : ∀ p, start L ≤ charge F p ∧ charge F p ≤ S)
    (hline : LineSparse F q (fun ξ => 1 ≤ peak L v z U W ξ) (lineCost L v))
    (hW : (W.card:ℝ) ≤ exp (widthBound L v))
    (hhaar : chance (fun ξ : Freq N => v/(16*L) ≤ |symbol z U ξ|) ≤ exp (-(2*D+60)*S))
    (hstep : ∀ i ξ, |peak L v z U W ξ - peak L v z U W (ξ + Fock.step N i)| ≤
      exp (allowance L/2000)/N/2) :
    Fock.ScalarSymbols F q (allowance L) S (sieveSaving (sieveB F))
      (sievePenalty (sieveB F) (degree v)) (ramp L v z U W)
      (chargedMask F q (D*S) (peak L v z U W)) := by
  refine ⟨fun _ => ramp_bound _,fun _ _ => ramp_bound _,charged_fixed F q _ _,
    charged_expect F q (fun p => (hc p).2) (by positivity)
      (peak_chance h.positive h.vpos hhaar) (h.screen hW),
    scalar_lower q h hD hprice (fun p => (hc p).1) hline,?_,charged_lattice F q _ _ hstep⟩
  intro ξ i
  rw [abs_sub_comm]
  exact (ramp_lip _ _).trans ((hstep i ξ).trans (div_le_self (by positivity) (by norm_num)))

end Scalar

lemma selected_sparse (h : Probe T L z U) (g : Regime L v S)
    (hn : T.factorial ∣ N) (hl : L = log T) (ht : 0 < (T:ℝ))
    (hW : (W.card:ℝ) ≤ exp (widthBound L v)) :
    LineSparse (family (select L S z U)) (residues N (select L S z U))
      (fun ξ => 1 ≤ peak L v z U W ξ) (lineCost L v) := by
  intro p ξ
  have hx := select_grid g.sle hl ht p.val p.property
  exact peak_line h g.positive g.log_one (by linarith only [g.first]) g.floor hn
    hW hx.1 hx.2 (select_bounds p.property).2.1 ξ

structure Height (L v S E : ℝ) : Prop extends Regime L v S where
  lower : 6 + E ≤ log (S/start L)
  upper : log (S/start L) + E ≤ 2*log v

lemma Height.rates {J : Finset Label} (h : Height L v S E) (hj : Tariff L S D E J) :
    Rates L v S (sieveB (family J)) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hj.mass
  exact ⟨h.toRegime,by linarith only [h₁,h.lower],by linarith only [h₂,h.upper]⟩

def Haar (N : ℕ) [NeZero N] (L v S D : ℝ) (z : Quad) (U : Finset Quad) : Prop :=
  chance (fun ξ : Freq N => v/(16*L) ≤ |symbol z U ξ|) ≤ exp (-(2*D+60)*S)

theorem selected_data (h : Height L v S E) (hD : 0 < D)
    (hprobe : Probe T L z U) (hj : Tariff L S D E (select L S z U))
    (hn : T.factorial ∣ N) (hl : L = log T) (ht : 0 < (T:ℝ))
    (hW : (W.card:ℝ) ≤ exp (widthBound L v))
    (hu : U.Nonempty) (hs : ∀ u ∈ U, ‖prod u z‖ ≤ (T:ℝ)^θ)
    (hcost : 2 * (4 * L * (2 * Real.pi * (T:ℝ)^θ)) ≤ exp (allowance L/2000))
    (hhaar : Haar N L v S D z U) :
    let F := family (select L S z U)
    let q := residues N (select L S z U)
    let r := sieveSaving (sieveB F)
    let c := sievePenalty (sieveB F) (degree v)
    Fock.Scale F (4*L) (allowance L) S r c ∧
      Fock.ScalarSymbols F q (allowance L) S r c (ramp L v z U W)
        (chargedMask F q (D*S) (peak L v z U W)) := by
  have hnt : ∀ p, Nontrivial (family (select L S z U) p) := family_nontrivial select_prime
  have g := h.rates hj
  refine ⟨charged_scale g select_charge,?_⟩
  exact scalar_data (residues N _) g hD hj.total select_charge
    (selected_sparse hprobe h.toRegime hn hl ht hW) hW hhaar
    (peak_lattice h.positive (by linarith only [h.first]) hu hs hcost W)

end Quartic7.Mid

end
end

section

/-!
Apply the finite row inverse on the small unit block and undo the central
translation on the test frequencies.
-/

open Finset Filter
open Seven (sieveB sieveSaving)
open Real (log exp sqrt)
open scoped Classical BigOperators
noncomputable section
namespace Quartic7.Mid
open Quartic7.Field Supply Edge

variable {T N M : ℕ} [NeZero N] {L v S D E θ : ℝ} {z γ : Quad} {U : Finset Quad}
    {W : Finset (Freq N)}

def lost (T M : ℕ) (L θ : ℝ) :=
  8*L * sqrt (16*(T:ℝ)^θ/(2*M+1)) * (primeBox T).card +
    (box4 M).card * ((box4 (2*T)).card:ℝ) * exp (-0.018*allowance L)

lemma recover (h : Height L v S E) (hD : 0 < D)
    (hprobe : Probe T L z U) (hj : Tariff L S D E (select L S z U))
    (hn : T.factorial ∣ N) (hl : L = log T) (ht : 0 < (T:ℝ))
    (hγ : (normForm γ).natAbs = 1) (hN : 4*T<N)
    (hM : M ≤ T) (hw : ∀ w ∈ box4 M, ‖prod γ w‖ ≤ T)
    (hW : (W.card:ℝ) ≤ exp (widthBound L v))
    (hu : U.Nonempty) (hs : ∀ u ∈ U, ‖prod u z‖ ≤ (T:ℝ)^θ)
    (hcost : 2 * (4 * L * (2 * Real.pi * (T:ℝ)^θ)) ≤ exp (allowance L/2000))
    (hhaar : Haar N L v S D z U)
    (hq : Fock.Residues (family (select L S z U)) (residues N (select L S z U)) T (4*L)) :
    region (primeBox T) (fun ξ => ∃ χ ∈ W, v/L/2 ≤ |symbol z (Piece.shift γ U) (ξ-χ)|) ≤
      (64*exp E * start L / S)*(primeBox T).card + lost T M L θ := by
  let ρ := Residue.unitAction N hγ
  let W' := W.image (pull ρ)
  let J := select L S z U
  have hnt : ∀ p, Nontrivial (family J p) := family_nontrivial select_prime
  have hw' : (W'.card:ℝ) ≤ exp (widthBound L v) :=
    (Nat.cast_le.mpr card_image_le).trans hW
  obtain ⟨hscale,hdata⟩ := selected_data h hD hprobe hj hn hl ht hw' hu hs hcost hhaar
  have hav : ∀ (p : J) (x : Quad), x ∈ primeBox T →
      residues N J p (ρ.symm (reduce N x)) ≠ 0 := by
    intro p
    obtain ⟨hp,hp'⟩ := select_grid h.sle hl ht _ p.property
    exact shift_avoid hn hγ hp hp'
  have hlip := ramp_lipschitz h.positive (by linarith only [h.first] : 1 ≤ v) z U W'
  have hout := Fock.restore_scalar (ρ:=ρ) hscale (by rw [hl]) hq hdata hγ
    (Residue.unitAction_reduce N hγ) (prime_sub T) hN hM hw hav hlip hs
    (by positivity) (by have := h.positive; positivity)
  refine le_trans (b:=𝔼 ξ : Freq N,
    ramp L v z U W' (pull ρ ξ)^2 * ‖wave (primeBox T) ξ‖^2) ?_ (hout.trans ?_)
  · refine expect_le_expect fun ξ _ => ?_
    have he := mul_le_mul_of_nonneg_right
      (ramp_shift (z:=z) (U:=U) (W:=W) h.positive h.vpos hγ ξ)
      (sq_nonneg ‖wave (primeBox T) ξ‖)
    simp only [ite_mul,one_mul,zero_mul] at he
    split_ifs at he ⊢ <;> exact he
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (hj.saving h.start_pos h.spos)
    (by positivity)) le_rfl

end Quartic7.Mid

end
end
