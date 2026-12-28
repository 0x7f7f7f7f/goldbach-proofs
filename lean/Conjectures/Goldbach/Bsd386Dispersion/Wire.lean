import Conjectures.Goldbach.Bsd386Dispersion.Bad
import Conjectures.Goldbach.Bsd386Dispersion.Volume071
import Conjectures.Goldbach.Bsd386Dispersion.Volume010
import Conjectures.Goldbach.Bsd386Dispersion.Volume031
import Conjectures.Goldbach.Bsd386Dispersion.Volume035
import Conjectures.Goldbach.Bsd386Dispersion.Volume017
import Conjectures.Goldbach.Bsd386Dispersion.Volume084
import Conjectures.Goldbach.Bsd386Dispersion.Volume009
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/

noncomputable section
/- Adapted from BSD/P7/Graph/Shear, lines 27–34 and 149–155.
OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
See licence in Bsd386Dispersion.lean. Only these estimates are needed here. -/
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open NumberField Arch Filter

variable {p : Plan} {c C : ℝ} {n : ℕ}

lemma Jet.eval_le (m : Jet p C) {t : ℝ} (ht : |t| ≤ 1) (i) :
    ‖m.eval t i‖ ≤ p.u * C := by
  rw [show (p.u : ℝ) * C = ∑ _ : Fin p.u, C by simp]
  unfold eval Matrix.mulVec dotProduct
  refine norm_sum_le_of_le _ fun j _ =>
    (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (m.norm_A i j))
  rw [norm_algebraMap', norm_pow]
  exact pow_le_one₀ (abs_nonneg t) ht

variable {pal : Palette p n c} (P : Layout pal C)

/-- Bound on an embedded Frobenius value. -/
lemma embed_val {q : Nat.Primes} (j) {T : ℝ} (hq : size q ≤ T) (hc : c ≤ C) (hC : 0 ≤ C) :
    ‖embed (pal.val q) j‖ ≤ C * T ^ p.α j := by
  rw [embed_norm]
  exact (pal.bound q j).trans (mul_le_mul hc
    (rpow_le_rpow (size_pos q).le hq (p.α_nonneg j))
    (rpow_nonneg (size_pos q).le _) hC)

end CurveBSD.BSD.P7.Graph
end
section
/- BXOAITagRadix with unused declarations omitted and local symbols made explicit. -/
open CurveBSD.BSD
open P7 NumberField

noncomputable section
namespace BX.Tag.Word
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem ideal_five :
    Ideal.absNorm (Ideal.span {(5 : 𝓞 ℚ)}) = 5 := by
  simpa only [Nat.cast_ofNat, RingOfIntegers.rank, Module.finrank_self, pow_one]
    using (Ideal.absNorm_span_natCast (S := 𝓞 ℚ) 5)

def base : Radix where
  E := ℚ
  π := 5
  ne := by norm_num
  pp := by
    rw [ideal_five]
    exact (show Nat.Prime 5 from by decide).isPrimePow

theorem base_q : base.q = 5 := ideal_five

theorem norm_of_int (j : InfinitePlace ℚ) (x : ℤ) :
    j (((x : 𝓞 ℚ) : ℚ)) = |(x:ℝ)| := by
  change j (algebraMap (𝓞 ℚ) ℚ (x:𝓞 ℚ)) = _
  rw [map_intCast, j.map_intCast]
  exact (Int.norm_cast_real x).symm

variable {p : Radix} (hπ : p.π = 5)

include hπ in
theorem radix_five (n : ℕ) : p.t n = 5 := by rw [Radix.t,hπ,map_ofNat]

include hπ in
theorem modulus (n : ℕ) : (((5^n : ℕ) : p.W n)) = 0 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← radix_five hπ n, Radix.t_pow]

def digit (n : ℕ) : ZMod (5^n) →+* p.W n :=
  ZMod.castHom (ringChar.dvd (modulus hπ n)) _

def put (n : ℕ) : ℤ_[5] →+* p.W n := (digit hπ n).comp (PadicInt.toZModPow n)

theorem put_factors {s n : ℕ} (hs : s ≤ n) {x y : ℤ_[5]}
    (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) : put hπ s x = put hπ s y := by
  unfold put
  simp only [RingHom.comp_apply]
  apply congrArg (digit hπ s)
  rw [← PadicInt.cast_toZModPow s n hs x, h, PadicInt.cast_toZModPow s n hs y]

theorem reduce {s n : ℕ} (hs : s ≤ n) (x : ℤ_[5]) :
    p.red hs (put hπ n x) = put hπ s x := by
  let a : ℕ := (PadicInt.toZModPow n x).val
  have h : PadicInt.toZModPow n x = PadicInt.toZModPow n (a:ℤ_[5]) := by
    rw [map_natCast]
    exact (ZMod.natCast_zmod_val _).symm
  rw [put_factors hπ le_rfl h, put_factors hπ hs h, map_natCast, map_natCast, map_natCast]

theorem put_int (s : ℕ) (x : ℤ) : put hπ s (x:ℤ_[5]) = p.wd s (x:𝓞 p.E) := by
  rw [map_intCast,map_intCast]

theorem put_pi (s : ℕ) : put hπ s 5 = p.t s := by rw [map_ofNat,radix_five hπ]

end BX.Tag.Word
end
end

section
/- BXOAIFive with unused declarations omitted and local symbols made explicit. -/
open CurveBSD.BSD.P6.Patch
open Matrix
noncomputable section
namespace BX.Five

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {f : G → ℂ} {χ : G →* ℂ}

def Test (f : G → ℂ) (χ : G →* ℂ) (p : ℕ) : Prop :=
  ∃ g : G, f g = (A p : ℂ) ∧ χ g = (p : ℂ)

theorem test_data (j : ℤ_[5] →+* ℂ) (hj : Function.Injective j)
    (R : G →* Matrix (Fin 2) (Fin 2) ℤ_[5])
    (hf : ∀ g, f g = j (R g).trace)
    (hd : ∀ g, j (R g).det = χ g)
    (h31 : Test f χ 31) (h29 : Test f χ 29) :
    ∃ u v : G, (R u).trace = -3 ∧ (R u).det = 31 ∧ (R v).trace = -7 ∧ (R v).det = 29 := by
  obtain ⟨u,hu,hdu⟩ := h31
  obtain ⟨v,hv,hdv⟩ := h29
  rw [frobenius31] at hu
  rw [frobenius29] at hv
  exact ⟨u,v,hj (by rw [← hf,hu,map_neg,map_ofNat]; norm_num),hj (by rw [hd,hdu,map_ofNat]; norm_num),
    hj (by rw [← hf,hv,map_neg,map_ofNat]; norm_num),hj (by rw [hd,hdv,map_ofNat]; norm_num)⟩

end BX.Five
end
end

section
/- BXOAITagProbe with unused declarations omitted and local symbols made explicit. -/
/- Adapted from BSDSpec.Trace.Est.DirectProof, lines 94–218, fixed revision
0364b3e06d1c3b91010358658966a9ae79491f15. The scope and hypotheses have
been restricted to a single scale. For the licence and upstream source link see Bsd386Dispersion.lean. -/

noncomputable section
open CurveBSD
open BSDSpec.Trace.Est BSDSpec.Trace.Sums BSD.P7
open Real MeasureTheory Filter
open scoped ContDiff

namespace BX.Tag.Probe

/-- Single-pivot wages. -/
def single {u : ℕ} (W : ℝ) (i j : Fin u) : ℝ := if i = j then W else 0

lemma solo (α Z : ℝ) {d : ℝ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℕ, ∃ W a b : ℝ, 0 < u ∧ 0 < b ∧
    ∀ i : Fin u, Budget α Z d a b (single W i) (fun _ => α - 1/2 + ε) := by
  obtain ⟨W,hW,h⟩ := exists_between (show (0:ℝ) < min (ε/2) (1/d) by positivity)
  have hdW : d*W < 1 := by
    rw [mul_comm, ← lt_div_iff₀ hd]
    exact (lt_min_iff.mp h).2
  obtain ⟨a,ha,h'⟩ := exists_between
    (show (0:ℝ) < min (min ε 1) (d*W/(|Z|+1)) by positivity)
  obtain ⟨⟨haε,ha1⟩,haW⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).mp h'
  have hZa : Z*a < d*W := by
    refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (by positivity : 0 < |Z|+1)).mp haW)
    rw [mul_comm]
    gcongr
    linarith [le_abs_self Z]
  obtain ⟨b,hb,gap⟩ := exists_between ha
  obtain ⟨u,hu,depth⟩ := exists_depth (sub_pos.mpr gap) 0
  refine ⟨u,W,a,b,hu,hb,fun i => ⟨hu,hb,gap,ha1,depth,hZa.trans hdW,
    fun j => ?_, fun j => ?_, ?_, fun j _ => ?_⟩⟩
  · unfold single; split <;> positivity
  · unfold single; split <;> simp [hdW]
  · simpa [single] using hZa
  · unfold single; split <;> linarith [(lt_min_iff.mp h).1]

/-- If single hits are forbidden in all slots, one big response is impossible.
Pick the biggest jet as pivot; its size dominates that of the constant coefficient,
which is the response. No conditioning issue here: just one active slot. -/
lemma small_of_single {u : ℕ} {W a b C s X : ℝ} {c : ℕ → ℂ}
    {real : Prop} {ψ : ℝ → ℂ} (hu : 0 < u)
    (hn : ∀ i : Fin u, ¬ Hits c real X a b (single W i) (fun _ => s) C)
    (h : Ready real u C (X ^ b) ψ) :
    ‖test c X ψ‖ < X ^ s := by
  let o : Fin u := ⟨0, hu⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin u => ‖jet c X a ψ j.val‖) ⟨o, Finset.mem_univ _⟩
  rw [← jet_zero _ _ a]
  apply lt_of_le_of_lt (hi o (Finset.mem_univ _))
  by_contra! big
  apply hn i
  intro j hj
  have : i = j := by_contradiction fun ne => by simp [single, ne] at hj
  subst j
  refine ⟨ψ,h,big, fun j => hi j (Finset.mem_univ _), fun j hp ne => ?_⟩
  simp [single, ne] at hp

lemma unit_ready {K : Set ℝ} (hK : IsCompact K) (real : Prop) (u : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ), 1 ≤ Y → ∀ ψ,
      ContDiff ℝ ∞ ψ → Function.support ψ ⊆ K →
      (real → ∀ t, (ψ t : ℂ).im = 0) →
      (∀ j ≤ u, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ 1) →
      Ready real u C Y ψ := by
  obtain ⟨A,hA⟩ := hK.bddBelow
  obtain ⟨B,hB⟩ := hK.bddAbove
  refine ⟨max (max 1 √(volume.real K)) (max (-A) B), by positivity,
    fun Y hY ψ h hk him hb => ⟨h, hk.trans ?_, him, ?_, ?_⟩⟩
  · intro x hx
    refine ⟨le_trans ?_ (hA hx), (hB hx).trans ?_⟩
    · exact neg_le.mp (le_max_of_le_right (le_max_left ..))
    · exact le_max_of_le_right (le_max_right ..)
  · apply le_max_of_le_left
    apply le_max_of_le_right
    apply sqrt_le_sqrt
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
    · rw [← one_mul (volume.real K)]
      refine le_trans (le_abs_self _) ?_
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const
        hK.measure_lt_top fun t _ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (by simpa using hb 0 (Nat.zero_le _) t)
    · intro t ht; simp [show ψ t = 0 from by_contradiction fun ne => ht (hk ne)]
  · exact fun j hj t => (hb j hj t).trans (one_le_mul_of_one_le_of_one_le
      (le_max_of_le_left (le_max_left ..)) (one_le_rpow hY (by positivity)))

/-- A response bound for unit tests implies the general bound, even if
we restricted to real-valued tests (for real coefficients). -/
private lemma unit_bound {real : Prop} {c : ℕ → ℂ} {X B : ℝ} {K : Set ℝ} {u : ℕ}
    (hc : real → ∀ n, (c n).im = 0) (hX : 0 < X) (hB : 0 ≤ B) (hk : IsCompact K)
    (h : ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → Function.support ψ ⊆ K →
      (real → ∀ t, (ψ t).im = 0) →
      (∀ j ≤ u, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ 1) → ‖test c X ψ‖ < B)
    {ψ : ℝ → ℂ} (hp : ContDiff ℝ ∞ ψ) (hs : Function.support ψ ⊆ K)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ j ≤ u, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ R) :
    ‖test c X ψ‖ ≤ B * R := by
  by_contra! big
  have hn : 0 < ‖test c X ψ‖ := lt_of_le_of_lt (by positivity) big
  let z := (B : ℂ) / test c X ψ
  let φ t := z * ψ t
  have hp' : ContDiff ℝ ∞ φ := contDiff_const.mul hp
  have hs' : Function.support φ ⊆ K :=
    fun _ ht => hs (right_ne_zero_of_mul ht)
  have ht : test c X φ = B := by
    rw [test_scale]; exact div_mul_cancel₀ _ (norm_pos_iff.mp hn)
  have hb' (j : ℕ) (hj : j ≤ u) (t) : ‖iteratedDeriv j φ t‖ ≤ 1 := by
    rw [iteratedDeriv_const_mul_field, norm_mul]
    unfold z
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB,
      div_mul_eq_mul_div, div_le_one hn]
    exact (mul_le_mul_of_nonneg_left (hb j hj t) hB).trans big.le
  have : ¬ ‖(B : ℂ)‖ < B := by rw [Complex.norm_real, Real.norm_of_nonneg hB]; exact lt_irrefl _
  by_cases r : real
  · let L := Complex.ofRealCLM.comp Complex.reCLM
    have ht' : test c X (L ∘ φ) = B := by
      rw [test_map L (hc r) hX hk hs', ht]
      rfl
    rw [← ht'] at this
    apply this
    refine h _ (L.contDiff.comp hp') (supp_map L hs') (fun _ _ => rfl)
      (fun j hj t => ?_)
    rw [D_map L hp']
    change ‖((iteratedDeriv j φ t).re : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hb' j hj t)
  · rw [← ht] at this
    exact this (h φ hp' hs' (fun hr => False.elim (r hr)) hb')

theorem fixed_gate :
    ∃ u : ℕ, ∃ W a b C : ℝ, 0 < u ∧ 0 < b ∧ 1 ≤ C ∧
    (∀ i : Fin u, Budget 3 252 1 a b (single W i) (fun _ => 11/4)) ∧
    ∀ᶠ X : ℝ in atTop, ∀ d : ℕ → ℂ, GrowthAt d 3 9 → (∀ n, (d n).im = 0) →
      (∀ i : Fin u, ¬ Kicks True (single W i) (fun _ => 11/4) X (X ^ a) C (test d X)) →
      ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → Function.support ψ ⊆ Set.Icc (-2) 2 →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ u, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ R) →
        ‖test d X ψ‖ ≤ X ^ (11/4 : ℝ) * R := by
  obtain ⟨u,W,a,b,hu,hb,hh⟩ := solo 3 252 (d:=1) one_pos (by norm_num : (0:ℝ)<1/4)
  rw [show (3:ℝ) - 1/2 + 1/4 = 11/4 by norm_num] at hh
  obtain ⟨C,hC,hr⟩ := unit_ready (isCompact_Icc (a:=(-2:ℝ)) (b:=2)) True u
  refine ⟨u,W,a,b,fee u C,hu,hb,fee_one_le u C,hh,?_⟩
  have hi := eventually_all.mpr (fun i => accurate (hh i) hC 9 True)
  filter_upwards [eventually_ge_atTop (1:ℝ),hi] with X hx ha
  intro d hd him hblock ψ hp hs R hR hd'
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hn (i : Fin u) : ¬ Hits d True X a b (single W i) (fun _ => 11/4) C := by
    intro hit
    exact hblock i (trigger hC.le hx hu (hh i).gap.le hit (ha i d hd (fun _ => him)))
  refine unit_bound (real:=True) (u:=u) (fun _ => him) hx0 (by positivity)
    isCompact_Icc ?_ hp hs hR hd'
  intro φ hp' hs' him' hd''
  exact small_of_single hu hn (hr _ (one_le_rpow hx hb.le) φ hp' hs' him' hd'')

end BX.Tag.Probe
end
end

section
/- BXOAITagPlain with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD
open BSDSpec.Trace.Est BSDSpec.Trace.Sums BSD.P7
open Real MeasureTheory Filter Finset
open scoped ContDiff
namespace BX.Tag.Probe

def seq (f : ℕ → ℝ) (n : ℕ) : ℂ := (((n:ℝ)^3 * f n : ℝ) : ℂ)

theorem test_box (f : ℕ → ℝ) (T : ℕ) (ψ : ℝ → ℂ)
    (hz : ∀ n : ℕ, 3*T < n → ψ (Real.log ((n:ℝ)/T)) = 0) :
    test (seq f) T ψ = priceTest f T ψ := by
  have hu : ∀ n ∈ Icc 2 (3*T), 2 ≤ n := fun n h => (mem_Icc.mp h).1
  have h' : ∀ n : ℕ, 2 ≤ n → n ∉ Icc 2 (3*T) → ψ (logAt T n) = 0 :=
    fun n h hn => hz n (lt_of_not_ge fun hv => hn (mem_Icc.mpr ⟨h,hv⟩))
  rw [test_eq_sum (seq f) (Icc 2 (3*T)) hu h', priceTest]
  refine sum_congr rfl fun n hn => ?_
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (hu n hn))
  unfold seq price
  rw [← Complex.ofReal_mul]
  have he : weight n * ((n:ℝ)^3 * f n) = (n:ℝ)^2 * Real.log n * f n := by
    unfold weight
    field_simp
  rw [he]
  rfl

theorem growth_3 {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 9) : GrowthAt (seq f) 3 9 := by
  intro n _
  have he : (n:ℝ)^(3:ℝ) = (n:ℝ)^3 := by
    convert Real.rpow_natCast (n:ℝ) 3 using 2
  rw [he,seq,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (n:ℝ)^3),mul_comm]
  exact mul_le_mul_of_nonneg_right (hf n) (by positivity)

theorem gates_to_box :
    ∃ u : ℕ, ∃ W a b C : ℝ, 0 < u ∧ 0 < b ∧ 1 ≤ C ∧
    (∀ i : Fin u, Budget 3 252 1 a b (single W i) (fun _ => 11/4)) ∧
    ∀ᶠ T : ℕ in atTop, ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 9) →
      (∀ i : Fin u, ¬ Kicks True (single W i) (fun _ => 11/4) T ((T:ℝ) ^ a) C (test (seq f) T)) →
      BoxTest u f T := by
  obtain ⟨u,W,a,b,C,hu,hb,hC,H,F⟩ := fixed_gate
  refine ⟨u,W,a,b,C,hu,hb,hC,H,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually F] with T hT
  intro f hf hn ψ hp hs hz R hR hdev
  rw [← test_box f T ψ hz]
  exact hT _ (growth_3 hf) (fun n => Complex.ofReal_im _) hn ψ hp hs R hR hdev

end BX.Tag.Probe
end
end

section
/- BXOAITagGoal with unused declarations omitted and local symbols made explicit. -/
/- Prime reindexing follows BSDSpec.Trace.Est.DirectProof, lines 66–85,
   at revision 0364b3e06d1c3b91010358658966a9ae79491f15. -/

noncomputable section
open CurveBSD
open BSDSpec.Trace.Est BSDSpec.Trace.Sums BSD.P7
open Filter Finset
open scoped Classical
namespace BX.Tag.Probe

def atPrime (m n : ℕ) (p : Nat.Primes) : ℂ := seq (row m n) p

theorem at_prime_eq (m n : ℕ) (X : ℝ) :
    test (seq (row m n)) X = primeTest (atPrime m n) X := by
  funext ψ
  let g i := (weight i : ℂ) * seq (row m n) i * ψ (logAt X i)
  calc
    _ = ∑ᶠ i : ℕ, ∑ᶠ _ : i.Prime, g i := by
      unfold test
      refine finsum_congr fun i => ?_
      by_cases h : i.Prime
      · have h' : i ∈ Set.Ici 2 := h.two_le
        simp [h, h', g]
      · have hz : seq (row m n) i = 0 := by simp [seq, row, BX.Fast.centered, h]
        simp [hz, g]
    _ = ∑ᶠ p : Nat.Primes, g p := (finsum_subtype_eq_finsum_cond _).symm
    _ = _ := rfl

def Escapes (Bad : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ X m n : ℕ → ℕ, (∀ k, k+25 ≤ X k) → (∀ k, Squarefree (m k)) →
    (∀ k, (m k : ℝ) ≤ (X k : ℝ)^(1/((k:ℝ)+1))) →
    (∀ k, (n k).Coprime (m k)) → ∃ k, ¬ Bad (X k) (m k) (n k)

theorem uniform_of_escapes {Bad : ℕ → ℕ → ℕ → Prop} (h : Escapes Bad) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℕ in atTop, ∀ m : ℕ, Squarefree m →
    (m:ℝ) ≤ (T:ℝ)^δ → ∀ n : ℕ, n.Coprime m → ¬ Bad T m n := by
  by_contra! hn
  have force (k : ℕ) := ((hn (1/((k:ℝ)+1)) (by positivity)).and_eventually
    (eventually_ge_atTop (k+25))).exists
  choose X hX using force
  choose m hm hmb n hnm hh using fun k => (hX k).1
  obtain ⟨k,hk⟩ := h X m n (fun k => (hX k).2) hm hmb hnm
  exact hk (hh k)

def strike {u : ℕ} (i : Fin u) (W a C : ℝ) (T m n : ℕ) : Prop :=
  Kicks True (single W i) (fun _ => 11/4) T ((T:ℝ)^a) C (primeTest (atPrime m n) T)

def Obstruction : Prop :=
  ∀ {u : ℕ} {W a b C : ℝ} (i : Fin u),
    Budget 3 252 1 a b (single W i) (fun _ => 11/4) → 1 ≤ C → Escapes (strike i W a C)

theorem via_gate (ob : Obstruction) : BX.target := by
  obtain ⟨u,W,a,b,C,hu,_,hC,H,F⟩ := gates_to_box
  choose δ hδ hno using fun i => uniform_of_escapes (ob i (H i) hC)
  letI : Nonempty (Fin u) := ⟨⟨0,hu⟩⟩
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  obtain ⟨A,hA,h⟩ := box_to_plain u
  apply via_boxes (beta_pos u) (beta_le u) (hδ i) hA
  filter_upwards [F,h,eventually_all.mpr hno,eventually_ge_atTop (1:ℕ)] with T ht ht' hv hT
  intro m hm hmq n hn
  refine ht' _ (row_le m n) (ht _ (row_le m n) ?_)
  intro j
  rw [at_prime_eq]
  exact hv j m hm (hmq.trans (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hT) (hmin j (mem_univ j)))) n hn

end BX.Tag.Probe
end
end

section
/- BXOAITagLift with unused declarations omitted and local symbols made explicit. -/
open CurveBSD.BSD
open CurveBSD.BSD.P6.Patch
noncomputable section
namespace BX.Five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {f : G → ℂ} {χ : G →* ℂ}

theorem broad_comm (j : ℤ_[5] →+* ℂ) (hj : Function.Injective j)
    (R : G →* Matrix (Fin 2) (Fin 2) ℤ_[5]) (hc : Continuous R)
    (hf : ∀ g, f g = j (R g).trace)
    (hd : ∀ g, j (R g).det = χ g)
    (h31 : Test f χ 31) (h29 : Test f χ 29) :
    ∀ x : Matrix (Fin 2) (Fin 2) ℤ_[5], x.det = 1 → ∃ g ∈ (commutator G).topologicalClosure, R g = x := by
  obtain ⟨u,v,hu,hdu,hv,hdv⟩ := test_data j hj R hf hd h31 h29
  obtain ⟨hu',hdu',hn,hv',hdv'⟩ := local_data (R u) (R v) hu hdu hv hdv
  have hres := hit (Rise.red.toMonoidHom.comp R) u v hu' hdu' hn hv' hdv'
  exact Rise.derive (Fintype.card_fin 2) le_rfl R hc hres

end

theorem cyc_lift (R : GalAbs ℚ →* Matrix (Fin 2) (Fin 2) ℤ_[5])
    (h : ∀ x : Matrix (Fin 2) (Fin 2) ℤ_[5], x.det = 1 →
      ∃ g ∈ (commutator (GalAbs ℚ)).topologicalClosure, R g = x)
    (hd : ∀ g, (R g).det = (Common.cyc ℚ ⟨5, by decide⟩ g).val)
    (m : ℕ) [NeZero m] (hm : Squarefree m) (J : ℕ) (g₀ : GalAbs ℚ)
    (hg : PadicInt.toZModPow 1 (R g₀).det = 1) :
    ∃ g, (R g).map (PadicInt.toZModPow J) = (R g₀).map (PadicInt.toZModPow J) ∧
      Common.cycMod ℚ m g = 1 := by
  refine lift_tag R h (Common.cycMod ℚ) Plate.cycMod_rat_surjective
    (Common.cycMod_open_ker ℚ) (fun g d => Common.cycMod_cast g d) ?_ m hm J g₀ hg
  intro g k
  rw [hd]
  exact Common.cyc_toZModPow g ⟨5, by decide⟩ k

end BX.Five
end
end

section
/- BXOAITagPlan with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD
open BSDSpec.Trace.Est BSD.P7
open NumberField Filter
open scoped Topology

namespace BX.Tag.Probe

structure Batch (r u : ℕ) where
  X : ℕ → ℕ
  m : ℕ → ℕ
  hx : ∀ k, k + 25 ≤ X k
  hs : ∀ k, (m k : ℝ) ≤ (X k:ℝ) ^ (1/((k:ℝ)+1))
  hpos : 0 < r
  hr : r ≤ 84
  W : ℝ
  a : ℝ
  b : ℝ
  i : Fin u
  ok : Budget 3 252 1 a b (single W i) (fun _ => 11/4)

namespace Batch
variable {r u : ℕ} (s : Batch r u)

theorem one_lt (k : ℕ) : (1:ℝ) < s.X k := by
  exact_mod_cast (show 1 < s.X k by have := s.hx k; omega)

theorem five_le (k : ℕ) : (Word.base.q:ℝ) ≤ s.X k := by
  rw [Word.base_q]
  exact_mod_cast (show 5 ≤ s.X k by have := s.hx k; omega)

theorem score_eq (k : ℕ) :
    Real.log (s.X k) / Real.log Word.base.q = Scale.score s.X k := by
  rw [Word.base_q,Scale.score,Nat.cast_ofNat]

theorem pay : 252*s.a < s.W := by simpa [single] using s.ok.total

theorem W_lt : s.W < 1 := by simpa [single] using s.ok.cap s.i

theorem W_pos : 0 < s.W := lt_trans (mul_pos (by norm_num) s.ok.apos) s.pay

def theta : ℝ := (s.W-252*s.a)/85

theorem theta_pos : 0 < s.theta := div_pos (sub_pos.mpr s.pay) (by norm_num)

theorem theta_le : s.theta ≤ 1 := by
  unfold theta
  linarith [s.W_lt, s.ok.apos]

def spend : ℝ := (r:ℝ) * (s.a*3+s.theta)

theorem spend_lt : s.spend < s.W := by
  have hr' : (r:ℝ) ≤ 84 := by exact_mod_cast s.hr
  have h := mul_le_mul_of_nonneg_right hr'
    (add_nonneg (mul_nonneg s.ok.apos.le (by norm_num : (0:ℝ) ≤ 3)) s.theta_pos.le)
  unfold spend
  apply lt_of_le_of_lt h
  unfold theta
  linarith [s.pay]

def width (k : ℕ) : ℕ := ⌊s.W * Scale.score s.X k⌋₊
def coeff (k : ℕ) (j : Fin u) : ℕ := if s.i = j then s.width k else 0

theorem spent :
    (r:ℝ) * (∑ j : InfinitePlace Word.base.E, j.mult * (s.a * (3:ℝ) + s.theta)) = s.spend := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  change (r:ℝ) * ((Module.finrank ℚ ℚ:ℝ) * _) = _
  rw [Module.finrank_self,Nat.cast_one,one_mul]
  rfl

theorem allocation (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, (s.spend + (s.W - s.spend) - ε) * Scale.score s.X k ≤
      ∑ j, (s.coeff k j:ℝ) := by
  filter_upwards [(Scale.score_tendsto s.X s.hx).eventually
      (eventually_ge_atTop (1/ε))] with k hk
  have h : 1 ≤ ε * Scale.score s.X k := (div_le_iff₀' he).mp hk
  simp only [coeff,Nat.cast_ite,Nat.cast_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  unfold width
  linarith [Nat.lt_floor_add_one (s.W * Scale.score s.X k)]

abbrev plan (loss : ℕ) : Plan where
  toRadix := Word.base
  r := r
  u := u
  r_pos := s.hpos
  u_pos := s.ok.many
  loss := loss
  star := (default : InfinitePlace ℚ)
  α := fun _ => 3
  α_nonneg := fun _ => by norm_num
  a := s.a
  θ := s.theta
  σ := s.W
  a_pos := s.ok.apos
  a_lt := s.ok.below
  θ_pos := s.theta_pos
  θ_le := s.theta_le
  σ_pos := s.W_pos
  σ_lt := s.W_lt
  X := fun k => s.X k
  B := Scale.B s.X s.m
  R := fun k => (s.X k:ℝ)^s.a
  X_ge := s.five_le
  X_tendsto := Scale.cast_tendsto s.X s.hx
  B_ge := Scale.two_le_B s.X s.m
  slow := Scale.log_B s.X s.m s.hx s.hs
  score_le' := fun k => by rw [s.score_eq]; exact Scale.score_le_B s.X s.m k
  R_ge := fun k => Real.one_le_rpow (s.one_lt k).le s.ok.apos.le
  R_tendsto := (tendsto_rpow_atTop s.ok.apos).comp (Scale.cast_tendsto s.X s.hx)
  R_bound := ⟨1, le_rfl, fun _ => (one_mul _).symm.le⟩
  e := s.coeff
  e_le' := fun k j => by
    rw [s.score_eq]
    unfold coeff
    split
    · exact le_rfl
    · exact Nat.zero_le _
  margin := s.W - s.spend
  margin_pos := sub_pos.mpr s.spend_lt
  budget' := fun ε he => by
    simp only [s.spent,s.score_eq]
    exact s.allocation ε he

end Batch
end BX.Tag.Probe
end
end

section
/- BXOAITagSeeds with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD.BSD
namespace BX.Tag.Design
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable (ρ : GalAbs ℚ →* M ℤ_[5]) {r : ℕ} (h : Fin r → GalAbs ℚ)

/-- The same full-rank family works before the cut, the labels and the
precision are chosen. The new points preserve all inverse matrix entries. -/
def Seeds (u : ℕ) : Prop :=
  ∃ p : Fin (r+u) → GalAbs ℚ,
    (Matrix.of (fun j i => augmentColumn ρ h u (p i) j)).det ≠ 0 ∧
    ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ J : ℕ,
      ∃ t : Fin (r+u) → GalAbs ℚ, ∀ i,
        (ρ (t i)⁻¹).map (PadicInt.toZModPow J) =
          (ρ (p i)⁻¹).map (PadicInt.toZModPow J) ∧ Common.cycMod ℚ m (t i) = 1

theorem get_seeds
    (hit : ∀ x : M ℤ_[5], x.det = 1 →
        ∃ g ∈ (commutator (GalAbs ℚ)).topologicalClosure, ρ g = x)
    (hd : ∀ g, (ρ g).det = (Common.cyc ℚ ⟨5, by decide⟩ g).val)
    (h31 : ∃ g, (ρ g).det = 31)
    (lin : ∀ c : Fin r → ℚ_[5], (∀ g, (∑ i, c i *
      (value (F := ℤ_[5]) (ρ g * ρ (h i)) : ℚ_[5])) = 0) → c = 0)
    (u : ℕ) : Seeds ρ h u := by
  obtain ⟨p,hp,hD⟩ := augment_pivots ρ h hit h31 lin u
  refine ⟨p,hD,?_⟩
  intro m _ hm J
  choose t ht hs using fun i => BX.Five.cyc_lift ρ hit hd m hm J (p i)⁻¹ (hp i)
  refine ⟨fun i => (t i)⁻¹, fun i => ?_⟩
  simp only [inv_inv,ht i,map_inv,hs i, inv_one, and_self]

theorem get_seeds_of_tests
    {f : GalAbs ℚ → ℂ} {χ : GalAbs ℚ →* ℂ}
    (j : ℤ_[5] →+* ℂ) (hj : Function.Injective j) (hc : Continuous ρ)
    (hf : ∀ g, f g = j (ρ g).trace)
    (hd : ∀ g, j (ρ g).det = χ g)
    (h31 : BX.Five.Test f χ 31) (h29 : BX.Five.Test f χ 29)
    (hdet : ∀ g, (ρ g).det = (Common.cyc ℚ ⟨5, by decide⟩ g).val)
    (lin : ∀ c : Fin r → ℚ_[5], (∀ g, (∑ i, c i *
      (value (F := ℤ_[5]) (ρ g * ρ (h i)) : ℚ_[5])) = 0) → c = 0)
    (u : ℕ) : Seeds ρ h u := by
  obtain ⟨g,_,_,dg,_,_⟩ := BX.Five.test_data j hj ρ hf hd h31 h29
  exact get_seeds ρ h (BX.Five.broad_comm j hj ρ hc hf hd h31 h29) hdet ⟨g,dg⟩ lin u

end BX.Tag.Design
end
end

section
/- BXOAITagTable with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD.BSD
open scoped Matrix
namespace BX.Tag.Design

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem unit_seven : IsUnit (7 : ℤ_[5]) := by
  apply PadicInt.isUnit_iff.mpr
  simpa only [Nat.cast_ofNat] using
    (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 7)).mpr (by decide)

section AnyGroup
variable {G : Type*} [Group G] {ρ : G →* M ℤ_[5]} {r : ℕ} (T : Table ρ r)

def Table.pick (g : G) : Fin r → ℤ_[5] :=
  (↑(unit_seven.unit⁻¹) : ℤ_[5]) • T.row g

theorem Table.pick_dot (g : G) : T.pick g ⬝ᵥ column ρ T.h g = 1 := by
  rw [Table.pick,smul_dotProduct,T.dot,← map_mul,inv_mul_cancel,map_one,unit_value,
    smul_eq_mul]
  exact Units.inv_mul unit_seven.unit

theorem Table.pick_map {S : Type*} [CommRing S] (φ : ℤ_[5] →+* S) (g : G) :
    (φ ∘ T.pick g) ⬝ᵥ (φ ∘ column ρ T.h g) = 1 := by
  simpa only [dotProduct, map_sum, map_mul, map_one,Function.comp_apply] using
    congrArg φ (T.pick_dot g)

theorem map_column {h : Fin r → G} {g g' : G} {S : Type*} [CommRing S] (φ : ℤ_[5] →+* S)
    (he : (ρ g⁻¹).map φ = (ρ g'⁻¹).map φ) (i : Fin r) :
    φ (column ρ h g i) = φ (column ρ h g' i) := by
  simp only [column, map_value, Matrix.map_mul, he]

theorem map_augment {h : Fin r → G} {g g' : G} {S : Type*} [CommRing S] (φ : ℤ_[5] →+* S)
    (he : (ρ g⁻¹).map φ = (ρ g'⁻¹).map φ) (u : ℕ) (i : Fin (r+u)) :
    φ (augmentColumn ρ h u g i) = φ (augmentColumn ρ h u g' i) := by
  unfold augmentColumn
  cases finSumFinEquiv.symm i with
  | inl j => exact map_column φ he j
  | inr j =>
    simp only [Sum.elim_inr, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, he]
end AnyGroup

variable (ρ : GalAbs ℚ →* M ℤ_[5])

theorem table_of_tests
    {f : GalAbs ℚ → ℂ} {χ : GalAbs ℚ →* ℂ}
    (j : ℤ_[5] →+* ℂ) (hj : Function.Injective j) (hc : Continuous ρ)
    (hf : ∀ g, f g = j (ρ g).trace)
    (hd : ∀ g, j (ρ g).det = χ g)
    (h31 : BX.Five.Test f χ 31) (h29 : BX.Five.Test f χ 29)
    (hdet : ∀ g, (ρ g).det = (Common.cyc ℚ ⟨5, by decide⟩ g).val) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 84 ∧ ∃ T : Table ρ r, ∀ u, Seeds ρ T.h u := by
  obtain ⟨r,hr,h84,⟨T⟩⟩ := get_table ρ hc
  exact ⟨r,hr,h84,T,get_seeds_of_tests ρ T.h j hj hc hf hd h31 h29 hdet T.lin⟩

end BX.Tag.Design
end
end

section
/- BXOAITagSpread with unused declarations omitted and local symbols made explicit. -/
open CurveBSD.BSD
open P7
open scoped Matrix
noncomputable section
namespace BX.Tag.Design

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G : Type*} [Group G] (ρ : G →* M ℤ_[5])
  {p : Plan} (n : ℕ) (hπ : p.π = 5) (h : Fin p.r → G)
  (a : Fin p.N → G)

def pivotMatrix : Matrix (Fin p.N) (Fin p.N) ℤ_[5] :=
  Matrix.of (fun j i => augmentColumn ρ h p.u (a i) j)

def modCol (g : G) : Fin p.r → p.W (p.M n) :=
  Word.put hπ (p.M n) ∘ column ρ h g

def powers (u : ℕ) (g : G) (i : Fin u) : ℤ_[5] := (ρ g⁻¹).det ^ i.val

theorem get_spread
    (D : Matrix (Fin p.N) (Fin p.N) ℤ_[5])
    (hd : D * pivotMatrix ρ (p:=p) h a = (5:ℤ_[5])^p.loss • (1:Matrix (Fin p.N) (Fin p.N) ℤ_[5]))
    (hb : p.loss ≤ p.b n)
    {Y : Type} (g : Fin p.N × Y → G)
    (hg : ∀ y, (ρ (g y)⁻¹).map (PadicInt.toZModPow (p.loss+1)) =
      (ρ (a y.1)⁻¹).map (PadicInt.toZModPow (p.loss+1))) :
    ∃ sp : Spread (p:=p) (n:=n) (fun y => modCol ρ n hπ h (g y)),
      ∀ y i, sp.aug y i = (Word.put hπ (p.b n) (ρ (g y)⁻¹).det)^i.val := by
  let φ := Word.put hπ (p.b n)
  have hv (y : Fin p.N × Y) (j : Fin p.N) :
      PadicInt.toZModPow (p.loss+1) (augmentColumn ρ h p.u (g y) j) =
      PadicInt.toZModPow (p.loss+1) (pivotMatrix ρ (p:=p) h a j y.1) :=
    map_augment (ρ:=ρ) (h:=h) _ (hg y) p.u j
  choose k hk h5 using fun y : Fin p.N × Y =>
    Mod.near_col (ι:=Fin p.N) (pivotMatrix ρ (p:=p) h a) p.loss D hd y.1 (augmentColumn ρ h p.u (g y)) (hv y)
  have ht : φ ((5 : ℤ_[5])^p.loss) = (p.t (p.b n)) ^ p.trim n := by
    rw [map_pow, Plan.trim, min_eq_left hb, Word.put_pi]
  refine ⟨{
    aug := fun y => φ ∘ powers ρ p.u (g y)
    D := Join.read p.r p.u φ D
    D_surj := ?_
    k := fun y => φ ∘ k y
    D_aug := ?_
    parity := ?_
  },?_⟩
  · intro i
    refine ⟨(φ ∘ column ρ h (a i), φ ∘ powers ρ p.u (a i)),?_⟩
    rw [← ht]
    exact Join.eval_single (φ:=φ) (D:=D) (column ρ h (a i)) (powers ρ p.u (a i)) i ((5:ℤ_[5])^p.loss)
      (Mod.exact_col (ι:=Fin p.N) (pivotMatrix ρ (p:=p) h a) p.loss D hd i)
  · intro y
    have hred : p.red (p.b_le_M n) ∘ modCol ρ n hπ h (g y) =
        φ ∘ column ρ h (g y) := by
      funext i
      exact Word.reduce hπ _ _
    rw [hred,← ht]
    exact Join.eval (φ:=φ) (D:=D) (column ρ h (g y)) (powers ρ p.u (g y))
      (k y) ((5:ℤ_[5])^p.loss) (hk y)
  · intro y j
    rw [← Word.put_pi hπ]
    exact Join.map_indicator φ (h5 y j)
  · intro y i
    exact map_pow φ _ _

end BX.Tag.Design
end
end

section
/- BXOAITagBatch with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD
open BSDSpec.Trace.Est BSD BSD.P7
open NumberField Filter
open scoped Topology Matrix

namespace BX.Tag.Probe.Batch
variable {r u : ℕ} (s : Batch r u) (l : ℕ)

theorem mesh : (s.plan l).K = 11 := by
  let p := s.plan l
  apply le_antisymm
  · unfold Plan.K
    have hu : Finset.univ.sup' Finset.univ_nonempty (s.plan l).α ≤ 3 :=
      Finset.sup'_le _ _ (fun _ _ => le_rfl)
    linarith only [hu]
  · exact le_trans (show 11 ≤ 8+(s.plan l).α (s.plan l).star by
      change (11:ℝ) ≤ 8+3; norm_num) ((s.plan l).K_bound _)

theorem precision (k : ℕ) : ((s.plan l).M k : ℝ) ≤ 12 * (s.plan l).B k := by
  let p := s.plan l
  have h : deg p.E = 1 := Module.finrank_self ℚ
  refine (p.M_bound k).trans ?_
  rw [h,Nat.cast_one,one_mul,show p.K=11 from s.mesh l]
  exact mul_le_mul (by linarith [p.σ_lt] : p.σ + 11 ≤ 12)
    (p.score_le k) (p.score_pos k).le (by norm_num)

theorem active_fee (k : ℕ) (j : Fin u) (h : 0 < (s.plan l).e k j) :
    0 < single s.W s.i j ∧ (s.plan l).fee k j ≤ (s.plan l).X k ^ single s.W s.i j := by
  have he : s.i = j := by
    change 0 < s.coeff k j at h
    by_contra hn
    simp [coeff,hn] at h
  rw [single, if_pos he]
  let p := s.plan l
  refine ⟨s.W_pos,(p.fee_le k j).trans ?_⟩
  have hp := zero_lt_one.trans p.one_lt_real
  rw [← Real.log_le_log_iff (pow_pos hp _) (Real.rpow_pos_of_pos (p.X_pos k) _),
    Real.log_pow, Real.log_rpow (p.X_pos k), ← p.score_mul k, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p.b_bound k) p.log_pos.le

theorem active_speed (j : Fin u) (h : 0 < single s.W s.i j) :
    (s.plan l).α (s.plan l).star - 1/2 + (s.plan l).a/2 + single s.W s.i j < 11/4 :=
  s.ok.target j h

theorem loss_eventually : ∀ᶠ k in atTop, l ≤ (s.plan l).b k :=
  (s.plan l).b_tendsto.eventually (eventually_ge_atTop l)

end BX.Tag.Probe.Batch

namespace BX.Tag.Design
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {ρ : GalAbs ℚ →* M ℤ_[5]} {r u : ℕ}

structure Columns (ρ : GalAbs ℚ →* M ℤ_[5]) (h : Fin r → GalAbs ℚ) (u : ℕ) where
  point : Fin (r+u) → GalAbs ℚ
  l : ℕ
  D : Matrix (Fin (r+u)) (Fin (r+u)) ℤ_[5]
  mul : D * (Matrix.of (fun j i => augmentColumn ρ h u (point i) j)) =
    (5:ℤ_[5])^l • (1:Matrix (Fin (r+u)) (Fin (r+u)) ℤ_[5])
  lift : ∀ (m : ℕ) [NeZero m], Squarefree m → ∀ J : ℕ,
      ∃ t : Fin (r+u) → GalAbs ℚ, ∀ i,
        (ρ (t i)⁻¹).map (PadicInt.toZModPow J) =
          (ρ (point i)⁻¹).map (PadicInt.toZModPow J) ∧ Common.cycMod ℚ m (t i) = 1

theorem Seeds.columns {h : Fin r → GalAbs ℚ} (a : Seeds ρ h u) :
    Nonempty (Columns ρ h u) := by
  obtain ⟨p,hp,hl⟩ := a
  obtain ⟨l,D,hD⟩ := Mod.clear_inverse _ hp
  exact ⟨⟨p,l,D,hD,hl⟩⟩

end BX.Tag.Design
end
end

section
/- BXOAITagRows with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD.BSD
open P7
open scoped Matrix

namespace BX.Tag.Layer.Data
open Design
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G H : Type*} [Group G] [Group H] {m L : ℕ}
    {ρ : G →* M ℤ_[5]} {τ : G →* (ZMod m)ˣ} {res : G →* H} (A : Data ρ τ L res)

def rep : H → G := Function.surjInv A.onto

@[simp] theorem rep_ok (g : H) : res (A.rep g) = g :=
  Function.surjInv_eq A.onto g

include A in
theorem congruent {J : ℕ} (hJ : J ≤ L) {g h : G} (e : res g = res h) :
    (ρ g).map (PadicInt.toZModPow J) = (ρ h).map (PadicInt.toZModPow J) := by
  rw [← A.proj_val J hJ, e,A.proj_val]

include A in
theorem congruent_val {J : ℕ} (hJ : J ≤ L) {g h : G} (e : IsConj (res g) (res h)) :
    PadicInt.toZModPow J (Design.value (ρ g)) = PadicInt.toZModPow J (Design.value (ρ h)) := by
  obtain ⟨z,hz⟩ := isConj_iff.mp e
  obtain ⟨k,rfl⟩ := A.onto z
  have eq : res (k*g*k⁻¹) = res h := by rw [map_mul,map_mul,map_inv,hz]
  have he := A.congruent hJ eq
  rw [map_value, map_value _ (ρ h), ← he, ← map_value, ← map_value]
  have hv : Design.value (ρ (k*g*k⁻¹)) = Design.value (ρ g) := by
    rw [map_mul]
    have hp : ρ k⁻¹ * ρ (k*g) = ρ g := by rw [← map_mul,inv_mul_cancel_left]
    have htr : (ρ (k*g) * ρ k⁻¹).trace = (ρ g).trace := by
      rw [Matrix.trace_mul_comm, hp]
    have hdet : (ρ (k*g) * ρ k⁻¹).det = (ρ g).det := by
      rw [Matrix.det_mul,mul_comm,← Matrix.det_mul,hp]
    simp only [Design.value,htr,hdet]
  rw [hv]

variable {p : Plan} (n : ℕ) (hπ : p.π = 5) (T : Table ρ p.r)

def col (x : H) := modCol ρ n hπ T.h (A.rep x)
def pck (x : H) := Word.put hπ (p.M n) ∘ T.pick (A.rep x)
def row (x : H) := Word.put hπ (p.M n) ∘ T.row (A.rep x)

theorem pick_dot (x : H) : A.pck n hπ T x ⬝ᵥ A.col n hπ T x = 1 :=
  T.pick_map _ _

theorem paired (hL : p.M n ≤ L) {g : G} (x y : H) (e : IsConj (res g) (x⁻¹*y)) :
    A.row n hπ T y ⬝ᵥ A.col n hπ T x = Word.put hπ (p.M n) (Design.value (ρ g)) := by
  have es : IsConj (res g) (res ((A.rep x)⁻¹ * A.rep y)) := by simpa only
    [map_mul, map_inv, rep_ok] using e
  have h := Word.put_factors hπ le_rfl (A.congruent_val hL es)
  rw [h, map_mul ρ (A.rep x)⁻¹, ← T.dot]
  simp only [row,col,modCol,dotProduct,Function.comp_apply,map_sum,map_mul]

theorem row_parity {J : ℕ} (hJ : J ≤ L) (he : 1 + T.e ≤ J)
    {z : H} (hz : z ∈ A.low J hJ) (i j : Fin p.r) :
    p.t (p.M n) ∣ A.row n hπ T (res (T.h i) * z) j - (if j = i then 1 else 0) := by
  let x := A.rep (res (T.h i) * z)
  have re : A.proj J hJ (res x) = A.proj J hJ (res (T.h i)) := by
    have z1 : A.proj J hJ z = 1 := hz
    rw [show res x = _ from A.rep_ok _,map_mul,z1,mul_one]
  rw [A.proj_res,A.proj_res] at re
  have hρ : (ρ x).map (PadicInt.toZModPow (1+T.e)) =
      (ρ (T.h i)).map (PadicInt.toZModPow (1+T.e)) :=
    congrArg Units.val (D_eq_of_le ρ he re)
  have hx := T.congr 1 _ _ hρ j
  rw [T.hit] at hx
  simp only [@eq_comm _ i j] at hx
  have hv : (5:ℤ_[5]) ∣ T.row x j - (if j = i then 1 else 0) := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton, pow_one] at hx
    exact hx
  rw [← Word.put_pi hπ]
  exact Join.map_indicator _ hv

end BX.Tag.Layer.Data
end
end

section
/- BXOAITagChi with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD.BSD
open P7 P2
open scoped Matrix

namespace BX.Tag.Layer.Data
open Design
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G H : Type*} [Group G] [Group H] {m L : ℕ}
    {ρ : G →* M ℤ_[5]} {τ : G →* (ZMod m)ˣ} {res : G →* H} (A : Data ρ τ L res)
    {p : Plan} (n : ℕ) (hπ : p.π = 5) (hL : p.M n ≤ L)

def character : H →* (p.W (p.M n))ˣ :=
  (Units.map ((Word.digit hπ (p.M n)).toMonoidHom.comp Matrix.detMonoidHom)).comp
    (A.proj (p.M n) hL)

theorem character_res (g : G) :
    (A.character n hπ hL (res g)).val = Word.put hπ (p.M n) (ρ g).det := by
  change Word.digit hπ (p.M n) (A.proj (p.M n) hL (res g)).val.det = _
  rw [A.proj_val, Word.put, RingHom.comp_apply, RingHom.map_det (PadicInt.toZModPow (p.M n))]
  rfl

theorem character_inv (g : G) :
    p.red (p.b_le_M n) ((A.character n hπ hL (res g))⁻¹).val =
      Word.put hπ (p.b n) (ρ g⁻¹).det := by
  rw [← map_inv,← map_inv,A.character_res,Word.reduce hπ]

variable {J : ℕ} (hJ : J ≤ L)

theorem product_near (h : G) (z : H) (hz : z ∈ A.low J hJ) (x : G)
    (hx : res x = res h * z) :
    (ρ x⁻¹).map (PadicInt.toZModPow J) = (ρ h⁻¹).map (PadicInt.toZModPow J) := by
  have h1 : A.proj J hJ z = 1 := hz
  rw [← A.proj_val J hJ, ← A.proj_val J hJ, map_inv, map_inv, map_inv, map_inv,
    hx, map_mul, h1, mul_one]

theorem near_low {l : ℕ} (hl : l ≤ J) (h : G) (z : H) (hz : z ∈ A.low J hJ)
    (x : G) (hx : res x = res h * z) {y : G}
    (hh : (ρ h⁻¹).map (PadicInt.toZModPow J) =
      (ρ y⁻¹).map (PadicInt.toZModPow J)) :
    (ρ x⁻¹).map (PadicInt.toZModPow l) = (ρ y⁻¹).map (PadicInt.toZModPow l) := by
  have hD : D ρ J x⁻¹ = D ρ J y⁻¹ :=
    Units.ext ((A.product_near hJ h z hz x hx).trans hh)
  exact congrArg Units.val (D_eq_of_le ρ hl hD)

end BX.Tag.Layer.Data
end
end

section
/- BXOAITagLevel with unused declarations omitted and local symbols made explicit. -/
/- The proof that the fixed field is totally complex is adapted from
BSDSpec.Trace.Template.Colors 36-52. The conjugation calculation specializes
BSD.Common.Conj 9-23 to order five. Both are from OpenAI/math at
0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0, retained locally. -/

noncomputable section
open CurveBSD.BSD
open NumberField P2

namespace BX.Tag.Layer
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem fifth : Common.cycMod ℚ 5 qbarConj = -1 := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) 5
  apply Units.ext
  change _ = -1
  rw [Common.cycMod_unique _ hζ, ZMod.val_neg_one]
  have inj : Function.Injective qbarComplex := qbarComplex.injective
  apply inj
  rw [qbarComplex_qbarConj, map_pow]
  have h := hζ.map_of_injective inj
  rw [← Complex.inv_eq_conj (h.norm'_eq_one (by decide))]
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_succ, h.pow_eq_one]

private theorem imaginary (L : FiniteGaloisIntermediateField ℚ Qbar)
    (h : qbarConj ∉ L.toIntermediateField.fixingSubgroup) : IsTotallyComplex L := by
  let : IsGalois ℚ L := L.isGalois
  let : NumberField L := NumberField.of_module_finite ℚ L
  constructor
  intro w
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hw
  let i := (Complex.ofRealHom.comp (InfinitePlace.embedding_of_isReal hw)).toRatAlgHom
  let j := qbarComplex.comp L.val
  obtain ⟨σ,e⟩ := normal_embedding_trans i j
  apply h
  refine (IntermediateField.mem_fixingSubgroup_iff ..).mpr fun x hx => qbarComplex.injective ?_
  refine (qbarComplex_qbarConj x).trans ?_
  change (starRingEnd ℂ) (j ⟨x,hx⟩) = j ⟨x,hx⟩
  specialize e ⟨x,hx⟩
  exact (congrArg (starRingEnd ℂ) e.symm).trans ((Complex.conj_ofReal _).trans e)

variable (ρ : GQ →* Design.M ℤ_[5]) (m : ℕ) [NeZero m] (L : ℕ)

def label := Common.cycMod ℚ m

theorem not_conj (hl : 1 ≤ L)
    (hd : ∀ g, (ρ g).det = (Common.cyc ℚ ⟨5, by decide⟩ g).val) :
    qbarConj ∉ (pair ρ (label m) L).ker := by
  intro h
  have hv : D ρ L qbarConj = D ρ L 1 := by
    rw [map_one]
    exact congrArg Prod.fst (show pair ρ (label m) L qbarConj = 1 from h)
  have he : (ρ qbarConj).map (PadicInt.toZModPow 1) = 1 := by
    have h1 := D_eq_of_le ρ hl hv
    rw [map_one] at h1
    exact congrArg Units.val h1
  have hu : PadicInt.toZModPow 1 (ρ qbarConj).det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, he,Matrix.det_one]
  rw [hd] at hu
  have hred : PadicInt.toZModPow 1 ((Common.cyc ℚ ⟨5,by decide⟩ qbarConj).val) =
      (Common.cycMod ℚ 5 qbarConj).val :=
    Common.cyc_toZModPow qbarConj ⟨5,by decide⟩ 1
  have bad : (Common.cycMod ℚ 5 qbarConj).val = 1 := hred.symm.trans hu
  rw [fifth] at bad
  exact (by decide : (-1 : ZMod 5) ≠ 1) bad

theorem realize (hl : 1 ≤ L) (hc : Continuous ρ)
    (hd : ∀ g, (ρ g).det = (Common.cyc ℚ ⟨5, by decide⟩ g).val) :
    ∃ F : Level, Nonempty (Data ρ (label m) L F.res) := by
  have ho : IsOpen ((pair ρ (label m) L).ker : Set GQ) := by
    rw [pair,MonoidHom.ker_prod]
    exact ((isOpen_discrete ({1} : Set (Mat L)ˣ)).preimage
      (D_continuous ρ L hc)).inter (Common.cycMod_open_ker ℚ m)
  obtain ⟨A,he⟩ := GalAbs.exists_quotient_ker_eq _ ho
  rw [GalAbs.quotient_ker_val] at he
  have ht := not_conj ρ m L hl hd
  let F : Level := ⟨A, imaginary A (he.symm ▸ ht)⟩
  exact ⟨F,⟨descend ρ (label m) L F.res F.surjective_res (F.ker_res.trans he)⟩⟩

end BX.Tag.Layer
end
end

section
/- BXOAITagColors with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD.BSD
open P7 P2
open scoped Matrix

namespace BX.Tag.Layer.Data
open Design
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {m L : ℕ} [NeZero m] {F : Level} {ρ : GQ →* M ℤ_[5]}
    (A : Data ρ (label m) L F.res) {c : ℝ} {J : ℕ} (hJ : J ≤ L)

def side {I : Type} (t : I → GQ) (hc : (5:ℝ) ^ (4*J) ≤ c) : Colors F I c where
  idx := ↥(A.low J hJ)
  fintype := Fintype.ofFinite _
  color := fun i z => F.res (t i) * z.val
  inj := fun _ _ _ e => Subtype.ext (mul_left_cancel e)
  dense := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
    exact_mod_cast A.card_low J hJ

def limited {I : Type} (t : I → GQ) (hc : (5:ℝ) ^ (4*J) * m ≤ c) : Colors F I c where
  idx := ↥(A.low J hJ ⊓ A.tag.ker : Subgroup F.G)
  fintype := Fintype.ofFinite _
  color := fun i z => F.res (t i) * z.val
  inj := fun _ _ _ e => Subtype.ext (mul_left_cancel e)
  dense := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
    exact_mod_cast A.card_both J hJ

theorem limited_tag {I : Type} (t : I → GQ) (hc : (5:ℝ) ^ (4*J) * m ≤ c)
    (ht : ∀ i, Common.cycMod ℚ m (t i) = 1)
    (i : I) (z : (A.limited hJ t hc).idx) :
    A.tag ((A.limited hJ t hc).color i z) = 1 := by
  change A.tag (F.res (t i) * z.val) = 1
  have hz : A.tag z.val = 1 := z.property.2
  rw [map_mul, A.tag_res,hz, mul_one]
  exact ht i

variable {p : Plan} (n : ℕ) (hπ : p.π = 5) (T : Table ρ p.r)

include hJ in
theorem spread_side (hc : (5:ℝ) ^ (4*J) ≤ c)
    (a : Columns ρ T.h p.u) (hl : p.loss = a.l)
    (hlJ : a.l + 1 ≤ J) (hb : p.loss ≤ p.b n)
    (hL : p.M n ≤ L) (hm : Squarefree m) :
    ∃ (src : Colors F (Fin p.N) c)
      (sp : Spread (p:=p) (n:=n) (fun y => A.col n hπ T (src.color y.1 y.2))),
      (∃ sub : Colors F (Fin p.N) (c*m), ∀ i (z : sub.idx),
        A.tag (sub.color i z) = 1 ∧ ∃ z' : src.idx, src.color i z' = sub.color i z) ∧
      (∀ y i, sp.aug y i =
        p.red (p.b_le_M n) (↑((A.character n hπ hL (src.color y.1 y.2))⁻¹)) ^ (i : ℕ)) := by
  obtain ⟨t,ht⟩ := a.lift m hm J
  let src := A.side hJ t hc
  let g := fun y : Fin p.N × src.idx => A.rep (src.color y.1 y.2)
  have near (y : Fin p.N × src.idx) :
      (ρ (g y)⁻¹).map (PadicInt.toZModPow (p.loss+1)) =
        (ρ (a.point y.1)⁻¹).map (PadicInt.toZModPow (p.loss+1)) :=
    A.near_low hJ (hl.symm ▸ hlJ) (t y.1) y.2.val y.2.property (g y)
      (A.rep_ok _) (ht y.1).1
  let mat : Matrix (Fin p.N) (Fin p.N) ℤ_[5] := a.D
  have mul : mat * pivotMatrix ρ (p:=p) T.h a.point =
      (5:ℤ_[5])^p.loss • (1:Matrix (Fin p.N) (Fin p.N) ℤ_[5]) := by
    rw [hl]
    exact a.mul
  obtain ⟨sp,hsp⟩ := get_spread ρ n hπ T.h a.point mat mul hb g near
  refine ⟨src, sp, ?_, ?_⟩
  · have hd : (5:ℝ) ^ (4*J) * m ≤ c * m := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    refine ⟨A.limited hJ t hd,fun i z => ⟨A.limited_tag hJ t hd (fun j => (ht j).2) i z,?_⟩⟩
    exact ⟨⟨z.val,z.property.1⟩, rfl⟩
  · intro y i
    rw [hsp]
    have hg : F.res (g y) = src.color y.1 y.2 := A.rep_ok _
    have hch := A.character_inv n hπ hL (g y)
    rw [hg] at hch
    rw [hch]

end BX.Tag.Layer.Data
end
end

section
/- BXOAITagValue with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD.BSD
open NumberField
open scoped Classical
namespace BX.Tag.Layer
open Fast

def signalAt (a : ℤ) (p : ℕ) : ℤ :=
  a ^ 6 - 8 * a ^ 4 * (p:ℤ) + 20 * a ^ 2 * (p:ℤ) ^ 2 - 9 * (p:ℤ) ^ 3

def raw (m : ℕ) (q : Nat.Primes) : ℤ :=
  if q ∈ Scale.bad m then 0 else signalAt (BX.A q) q

def mark {m : ℕ} (n : ℕ) (u : (ZMod m)ˣ) : ℝ :=
  if u.val = n then 1 else 0

theorem mark_bound {m : ℕ} (n : ℕ) (u : (ZMod m)ˣ) : |mark n u| ≤ 1 := by
  unfold mark
  split <;> simp

theorem eval_prime (q : Nat.Primes) (hq : 23 < q.val) :
    (signalAt (BX.A q) q : ℝ) = (q.val:ℝ)^3 * centered q := by
  have hpos : (0:ℝ) < q.val := by exact_mod_cast q.property.pos
  have a : arg q = (BX.A q:ℝ)^2 / q.val := by
    rw [arg,if_pos ⟨q.property,hq⟩,t]
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), div_pow,
      Real.sq_sqrt hpos.le]
  rw [signalAt,centered,if_pos ⟨q.property,hq⟩,a,BX.Fast.h]
  push_cast
  field_simp
  ring

theorem raw_bound (m : ℕ) [NeZero m] (q : Nat.Primes) :
    |(raw m q : ℝ)| ≤ 9 * (q.val:ℝ)^3 := by
  rw [raw]
  split
  · simp only [Int.cast_zero,abs_zero]
    positivity
  · rename_i h
    have h' := lt_of_not_ge fun e => h ((Scale.mem_bad q m (NeZero.one_le)).mpr (.inl e))
    have hb : |centered q| ≤ 9 := by
      have hi := row_le 1 q q
      rw [row, if_pos (Nat.ModEq.refl _)] at hi
      exact hi
    rw [eval_prime q h',abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q.val:ℝ)^3),mul_comm]
    gcongr

theorem at_prime {m n : ℕ} [NeZero m] (hn : n.Coprime m) (q : Nat.Primes)
    (u : (ZMod m)ˣ) (hu : ¬ q.val ∣ m → u.val = q.val) :
    Probe.atPrime m n q = (mark n u : ℂ) * ((raw m q : ℤ) : ℂ) := by
  have h0 : 1 ≤ m := NeZero.one_le
  have hmp (h : q.val ≡ n [MOD m]) : ¬q.val ∣ m := by
    have he : q.val.Coprime m := (Nat.ModEq.gcd_eq h).trans hn
    exact q.property.coprime_iff_not_dvd.mp he
  rw [Probe.atPrime,Probe.seq,row,raw]
  by_cases hbad : q ∈ Scale.bad m
  · rw [if_pos hbad,Int.cast_zero,mul_zero]
    rcases (Scale.mem_bad q m h0).mp hbad with hle|hdiv
    · have hc : centered q = 0 := if_neg (fun h => (not_lt_of_ge hle) h.2)
      rw [hc,ite_self,mul_zero,Complex.ofReal_zero]
    · rw [if_neg (fun hx => hmp hx hdiv),mul_zero,Complex.ofReal_zero]
  have hgood := not_or.mp (mt (Scale.mem_bad q m h0).mpr hbad)
  rw [if_neg hbad,mark,hu hgood.2]
  by_cases he : q.val ≡ n [MOD m]
  · rw [if_pos he, if_pos (ZMod.natCast_eq_natCast_iff _ _ _ |>.mpr he),
        Complex.ofReal_one,one_mul,← eval_prime q (lt_of_not_ge hgood.1),Complex.ofReal_intCast]
  · rw [if_neg he,if_neg (fun h => he ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)),
       Complex.ofReal_zero, zero_mul,mul_zero, Complex.ofReal_zero]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem eval_raw {m : ℕ} [NeZero m] {q : Nat.Primes} (hq : q ∉ Scale.bad m)
    (g : Design.M ℤ_[5]) (ht : g.trace = BX.A q) (hd : g.det = q.val) :
    Design.value g = (raw m q : ℤ_[5]) := by
  rw [Design.value,ht,hd,raw,if_neg hq,signalAt]
  push_cast
  rfl

end BX.Tag.Layer
end
end

section
/- BXOAITagFrob with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD.BSD
open P7 P2 NumberField
open scoped Matrix
namespace BX.Tag.Layer

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {m L : ℕ} [NeZero m] {F : Level} {ρ : GQ →* Design.M ℤ_[5]}

structure Input (ρ : GQ →* Design.M ℤ_[5]) : Prop where
  cont : Continuous ρ
  det : ∀ g, (ρ g).det = (Common.cyc ℚ ⟨5, by decide⟩ g).val
  tr : ∀ q : Nat.Primes, 23 < q.val → (ρ (ratPlace q).arithFrob).trace = BX.A q
  inertia : ∀ q : Nat.Primes, 23 < q.val → ∀ g ∈ (ratPlace q).inertia, ρ g = 1

theorem out {q : Nat.Primes} (h : q ∉ Scale.bad m) : 23 < q.val ∧ ¬q.val ∣ m := by
  have he := not_or.mp (mt (Scale.mem_bad q m NeZero.one_le).mpr h)
  exact ⟨lt_of_not_ge he.1,he.2⟩

theorem Input.determinant (H : Input ρ) (q : Nat.Primes) (hq : 23 < q.val) :
    (ρ (ratPlace q).arithFrob).det = (q.val:ℤ_[5]) := by
  have neq : (ratPlace q).p ≠ (⟨5, by decide⟩ : Nat.Primes) := by
    intro he
    have : q.val = 5 := congrArg Subtype.val he
    omega
  rw [H.det]
  exact Common.cyc_arithFrob (ratPlace q) neq

theorem Input.raw_eq (H : Input ρ) (q : Nat.Primes) (hq : q ∉ Scale.bad m) :
    Design.value (ρ (ratPlace q).arithFrob) = (raw m q : ℤ_[5]) :=
  eval_raw hq _ (H.tr q (out hq).1) (H.determinant q (out hq).1)

namespace Data
variable (A : Data ρ (label m) L F.res)

include A in
theorem unram (H : Input ρ) (q : Nat.Primes) (hq : q ∉ Scale.bad m) :
    F.Unram q := by
  intro g hg
  rw [A.ker_eq,pair_ker,H.inertia q (out hq).1 g hg]
  refine ⟨?_,Common.cycMod_inertia (ratPlace q) (out hq).2 hg⟩
  exact (PadicInt.toZModPow L).mapMatrix.map_one

include A in
theorem disc (H : Input ρ) :
    F.logRootDisc ≤ (∑ q ∈ Scale.bad m, Real.log (q.val:ℝ)) + Real.log (Module.finrank ℚ F) ∧
    Module.finrank ℚ F ≤ 5 ^ (4*L) * m := by
  exact ⟨F.logRootDisc_le (Scale.bad m) (A.unram H), F.card_G.symm.le.trans A.card_le⟩

theorem at_res {n : ℕ} (hn : n.Coprime m) (q : Nat.Primes) :
    Probe.atPrime m n q = (mark n (A.tag (F.res (ratPlace q).arithFrob)) : ℂ)
      * ((raw m q : ℤ) : ℂ) := by
  rw [A.tag_res]
  exact at_prime hn q _ (fun h => Common.cycMod_arithFrob (ratPlace q) h)

end Data
end BX.Tag.Layer
end
end

section
/- BXOAITagRoom with unused declarations omitted and local symbols made explicit. -/
/- Based on the source and volume bounds of P7.Graph.Comb in OpenAI/math,
   0364b3e06d1c3b91010358658966a9ae79491f15. The replacement of the
   source and the transfer to a larger parameter are specific to this proof. -/
noncomputable section
open CurveBSD.BSD
open P7 P2 P7.Graph Real
namespace BX.Tag.Room

variable {F : Level} {I J Y U Z : Type} [Fintype Y] [Fintype Z] [Fintype U]
    {s : Sides F I Y} {s' : Sides F I U} {t : Sides F J Z}
    {R L X C D : ℝ}

theorem refit (h : Geom s t R L X C) (hd : C ≤ D) (hL : D^3 < L)
    (hs : ∀ i, ∃ j, s'.cell i = s.cell j)
    (hr : ∀ i, s'.ρ i ≤ D * R) : Geom s' t R L X D := by
  have hf : 1/X^D ≤ 1/X^C := one_div_le_one_div_of_le
    (Real.rpow_pos_of_pos h.band.x0 C) (Real.rpow_le_rpow_of_exponent_le h.band.x1 hd)
  refine ⟨⟨h.band.cr.trans hd,h.band.rr,hL,h.band.upper⟩,?_,?_,?_,?_,h.sep,hr,
    fun z => (h.rho_snk z).trans (mul_le_mul_of_nonneg_right hd (sqrt_nonneg _)),
    fun j => (h.rho_sq j).trans hd, fun j => (h.vol j).trans hd,?_⟩
  · intro i
    obtain ⟨j,e⟩ := hs i
    rw [e]
    exact h.src j
  · intro z u hu
    obtain ⟨hl,hh⟩ := h.snk z u hu
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      h.band.l0.le h.band.c0 hd) (by norm_num)) hl,hh.trans (by gcongr; exact h.band.l0.le)⟩
  · intro i
    obtain ⟨j,e⟩ := hs i
    rw [e]
    exact ⟨hf.trans (h.fine_src j).1,(h.fine_src j).2⟩
  · intro z
    exact ⟨hf.trans (h.fine_snk z).1,(h.fine_snk z).2⟩
  · intro i z q
    obtain ⟨j,e⟩ := hs i
    rw [e]
    exact h.align j z q

theorem share_bound {c : ℝ} (P : Comb I) (sub : Colors F I c)
    (d : c ≤ D) (hc : 0 < D) (hr : 0 < R) (hp : P.SourceOk R X C) :
    ∀ i, (P.sides sub).ρ i ≤ D*R := by
  intro i
  have h : 1 ≤ D * (R * P.norming sub i.1) := calc
    1 ≤ c * Comb.share sub := Comb.enough _
    _ ≤ D * Comb.share sub := mul_le_mul_of_nonneg_right d (Comb.share_pos sub).le
    _ ≤ D * (R * P.norming sub i.1) := by
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      rw [← div_le_iff₀' hr]
      simpa only [mul_one_div] using
        (mul_le_mul_of_nonneg_left (hp.wide i.1) (Comb.share_pos sub).le).trans
          (P.norming_ge sub i.1)
  change P.d _ / P.norming sub i.1 ≤ _
  rw [hp.trivial,div_le_iff₀ (P.norming_pos _ _),mul_assoc]
  exact h

theorem change_color {c c' : ℝ} (P : Comb I) (col : Colors F I c) (sub : Colors F I c')
    (cover : ∀ i z, ∃ z', col.color i z' = sub.color i z) :
    ∀ i, ∃ j, (P.sides sub).cell i = (P.sides col).cell j := by
  rintro ⟨i,t,z⟩
  obtain ⟨a,ha⟩ := cover i z
  refine ⟨(i,t,a),?_⟩
  exact congrArg (fun g => Cell.mk (P.slot (i,t)) g) ha.symm

end BX.Tag.Room
end
end

section
/- BXOAITagRefit with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD.BSD
open P7 P2 P7.Graph Real
namespace BX.Tag.Room
variable {p : Plan} {n : ℕ} {w c C D c' : ℝ} {pal : Palette p n c}

structure Subset (pal : Palette p n c) (c' : ℝ) (tag : pal.F.G → Prop) where
  col : Colors pal.F (Fin p.N) c'
  lift : ∀ i z, ∃ z', pal.src.color i z' = col.color i z
  good : ∀ i z, tag (col.color i z)

variable (recp : Recipe p n w c C) {ψ : Fin p.u → ℝ → ℂ}
    (ht : TestBounds c (p.R n) ψ) {tag : pal.F.G → Prop}
    (S : Subset pal c' tag) (hC : C ≤ D) (hc : c' ≤ D)
    (hN : D^3 < nearL p n)

include recp ht S hC hc hN in
theorem fit :
    ∃ P : Layout pal D, Fits ψ P ∧ ∀ y, tag (P.s.cell y).g := by
  let O := recp.layout ht pal
  let s := recp.sourceRow.sides S.col
  have cells : ∀ i, ∃ j, s.cell i = O.s.cell j :=
    change_color recp.sourceRow pal.src S.col S.lift
  have weight : ∀ i, s.ρ i ≤ D * p.R n :=
    share_bound recp.sourceRow S.col hc (recp.bn.c0.trans_le hC) (p.R_pos n) recp.source_ok
  have src : s.Colored pal.src := by
    intro y
    exact S.lift y.1 y.2.2
  let P : Layout pal D := {
    Y := recp.sourceRow.Vert S.col
    Zn := O.Zn
    Zf := O.Zf
    s := s
    nside := O.nside
    fside := O.fside
    gn := refit O.gn hC hN cells weight
    gf := refit O.gf hC (hN.trans_le recp.bn.upper) cells weight
    src := src
    snk := O.snk
    tiled := O.tiled
  }
  have old : Fits ψ O := recp.fits ht pal
  refine ⟨P,⟨old.covers,old.mesh,fun i z => ?_⟩,fun y => S.good y.1 y.2.2⟩
  exact (old.thick i z).trans (mul_le_mul_of_nonneg_left hC (O.fside.pos (0,z)).le)

end BX.Tag.Room
end
end

section
/- BXOAITagPalette with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD.BSD
open P7 P2 NumberField Filter
open scoped Matrix Classical

namespace BX.Tag.Layer
open Design

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

structure Tagged (p : Plan) (k : ℕ) (c : ℝ) (m : ℕ) where
  pal : Palette p k c
  tag : pal.F.G →* (ZMod m)ˣ
  restrict : Room.Subset pal (c*m) (fun x => tag x = 1)
  agree : ∀ n, n.Coprime m → ∀ (ι : p.E →+* ℂ) (q : Nat.Primes),
    Probe.atPrime m n q = (mark n (tag (pal.F.res (ratPlace q).arithFrob)) : ℂ)
      * ι (pal.val q)

theorem Tagged.on_edge {p : Plan} {k m : ℕ} {c : ℝ} (T : Tagged p k c m)
    {n : ℕ} (hn : n.Coprime m) (ι : p.E →+* ℂ) (q : Nat.Primes)
    {x y : T.pal.F.G} (hx : T.tag x = 1)
    (h : IsConj (T.pal.F.res (ratPlace q).arithFrob) (x⁻¹*y)) :
    Probe.atPrime m n q = (mark n (T.tag y) : ℂ) * ι (T.pal.val q) := by
  obtain ⟨z,hz⟩ := isConj_iff.mp h
  have hg := congrArg T.tag hz
  rw [map_mul,map_mul,map_inv,map_mul,map_inv,hx,inv_one,one_mul,
    mul_right_comm (T.tag z),mul_inv_cancel,one_mul] at hg
  rw [T.agree n hn ι q,hg]

variable {r u : ℕ} {ρ : GQ →* M ℤ_[5]}
  (s : Probe.Batch r u) (H : Input ρ) (T : Table ρ r) (a : Columns ρ T.h u)
  (k : ℕ) {J : ℕ} {c : ℝ}

include H in
theorem equip (hm : Squarefree (s.m k)) (he : 1 + T.e ≤ J) (ha : a.l + 1 ≤ J)
    (hc : (5:ℝ)^(4*J) ≤ c) (hc9 : 9 ≤ c)
    (hl : a.l ≤ (s.plan a.l).b k)
    (hbad : ((Scale.bad (s.m k)).card:ℝ) ≤ c * (s.plan a.l).B k)
    (hdisc : ∀ d : ℕ, d ≤ 5^(4*((s.plan a.l).M k+J))*s.m k →
      (∑ q ∈ Scale.bad (s.m k), Real.log (q.val:ℝ)) + Real.log d ≤ c * (s.plan a.l).B k) :
    Nonempty (Tagged (s.plan a.l) k c (s.m k)) := by
  let p := s.plan a.l
  let m := s.m k
  letI : NeZero m := ⟨hm.ne_zero⟩
  let L := p.M k + J
  have hL : p.M k ≤ L := Nat.le_add_right _ _
  have hJ : J ≤ L := Nat.le_add_left _ _
  have hπ : p.π = 5 := rfl
  obtain ⟨F,⟨A⟩⟩ := realize ρ m L ((Nat.le_add_right 1 T.e).trans (he.trans hJ)) H.cont H.det
  have hm' : Squarefree m := hm
  obtain ⟨src,sp,⟨sub,ok⟩,aug⟩ :=
    A.spread_side hJ k hπ T hc a rfl ha hl hL hm'
  obtain ⟨hd,hd'⟩ := A.disc H
  let pal : Palette p k c := {
    bad := Scale.bad m
    bad_card := hbad
    val := fun q => (raw m q : 𝓞 p.E)
    zero := by intro q hq; simp only [raw,if_pos hq,Int.cast_zero]
    bound := by
      intro q j
      have hb := (raw_bound m q).trans (mul_le_mul_of_nonneg_right hc9
        (by positivity : 0 ≤ (q.val:ℝ)^3))
      change j (((raw m q : 𝓞 ℚ) : ℚ)) ≤ c * (q.val:ℝ) ^ (3:ℝ)
      refine le_trans (Word.norm_of_int j (raw m q)).le ?_
      rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      exact hb
    F := F
    disc := hd.trans (hdisc _ hd')
    unram := A.unram H
    chi := A.character k hπ hL
    cyclo := by
      intro q hq
      rw [A.character_res, H.determinant q (out hq).1,map_natCast]
    col := A.col k hπ T
    pick := A.pck k hπ T
    pick_dot := A.pick_dot k hπ T
    row := A.row k hπ T
    dot := by
      intro q hq x y hy
      rw [A.paired k hπ T hL x y hy,H.raw_eq q hq,Word.put_int]
    src := src
    snk := A.side hJ T.h hc
    parity := fun i z j => A.row_parity k hπ T hJ he z.property i j
    spread := sp
    aug := aug
  }
  refine ⟨pal, A.tag, ⟨sub,fun i z => (ok i z).2,fun i z => (ok i z).1⟩,?_⟩
  intro n hn ι q
  change Probe.atPrime m n q = (mark n (A.tag (F.res (ratPlace q).arithFrob)) : ℂ)
      * ι (algebraMap (𝓞 p.E) p.E (raw m q : 𝓞 p.E))
  rw [map_intCast,map_intCast]
  exact A.at_res hn q

end BX.Tag.Layer
end
end

section
/- BXOAITagFees with unused declarations omitted and local symbols made explicit. -/

/- Numerical interfaces and local budget calculations adapted from P7.Graph
Budget 217–316, Setup 16–23 and 53–124, Shear 113–118, Allocation 129–145 and
176, Sample 155–158 and 250–296, OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15.
Apache-2.0, original texts and licence retained locally. Here both the layout
constant and its logarithmic allowance can vary along a batch. -/


noncomputable section
open CurveBSD
open BSD.P7 BSD.P7.Graph NumberField Arch Filter Real
open scoped Topology

namespace BX.Tag.Probe.Batch

private theorem paired {p : Plan} {n : ℕ} {D W k : ℝ}
    (hD : 8 ≤ D) (hr : 4 ≤ p.R n) (hcube : D^3 < p.R n)
    (hu : nearL p n ≤ p.X n) (hl : log (D*p.X n) ≤ W)
    (hk : 1 ≤ k) (hB : 200*k*D^4 ≤ p.B n) (hW : W = k*p.B n)
    (hfar : 1 ≤ farH p n ∧ √(p.R n)*√(p.X n) ≤ 2*farH p n)
    (hn : p.nearErr n ≤ 1) (hf : p.farErr n ≤ 1) :
    Budget (p.R n) (nearL p n) (p.X n) D W (nearH p n) (p.nearErr n) ∧
    Budget (p.R n) (p.X n) (p.X n) D W (farH p n) (p.farErr n) := by
  subst W
  have hlt : D^3 < nearL p n :=
    hcube.trans_le (le_mul_of_one_le_right (p.R_pos n).le (one_le_pow₀ (p.one_le_B n)))
  have b : Band (p.R n) (nearL p n) (p.X n) D := ⟨hD,hr,hlt,hu⟩
  have w1 := one_le_mul_of_one_le_of_one_le hk (p.one_le_B n)
  have hnlog := (log_le_log (mul_pos b.c0 b.l0)
    (mul_le_mul_of_nonneg_left hu b.c0.le)).trans hl
  refine ⟨⟨b,w1,hnlog,nearH_ge ..,nearH_le ..,?_,hn⟩,
    ⟨⟨hD,hr,hlt.trans_le hu,le_rfl⟩,w1,hl,hfar.1,farH_le ..,?_,hf⟩⟩
  · have := p.B_pos n
    have := p.R_pos n
    rw [nearH, Plan.nearErr]
    field_simp
    linarith only [hB, p.B_pos n, le_self_pow₀ (p.one_le_B n) (by decide : 2 ≠ 0)]
  · have := p.B_pos n
    have := p.R_pos n
    have := p.X_pos n
    rw [Plan.farErr, sqrt_div (p.R_pos n).le,
      div_le_iff₀ (zero_lt_one.trans_le hfar.1)]
    calc
      _ = (200*k*D^4) * (p.B n * p.R n / 200) := by ring
      _ ≤ p.B n * (p.B n * p.R n / 200) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (p.B n^2 * (√(p.R n) / √(p.X n))/100) * (√(p.R n) * √(p.X n) / 2) := by
        field_simp
        rw [sq_sqrt (p.R_pos n).le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr hfar.2) (by positivity)

private theorem count_bound {p : Plan} {n : ℕ} {c : ℝ} (h : c ≤ p.B n) :
    c*p.B n ≤ √(nearL p n) := by
  calc
    _ ≤ p.B n ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h (p.B_pos n).le
    _ ≤ _ := by
      apply le_sqrt_of_sq_le
      rw [← pow_mul]
      exact (pow_le_pow_right₀ (p.one_le_B n) (by decide : 2*2 ≤ 10)).trans
        (le_mul_of_one_le_left (pow_nonneg (p.B_pos n).le _) (p.R_ge n))

/-- All bounds use the same index and the same varying layout price D. -/
structure Fees (p : Plan) (n : ℕ) (c D W K A : ℝ) (w : Fin p.u → ℝ) : Prop where
  cr : 8 ≤ D
  cover : 1+c ≤ D
  advance : p.loss ≤ p.b n
  digits : (p.M n:ℝ) ≤ 12*p.B n
  allowance : A ≤ W
  log_le : log (D*p.X n) ≤ W
  energy : K*(c*p.B n+(log 3+D*log (p.X n))) ≤ W
  modulus : (p.slack * p.X n ^ (-p.K)) * (D*p.X n)^2 < 1
  near : Budget (p.R n) (nearL p n) (p.X n) D W (nearH p n) (p.nearErr n)
  far : Budget (p.R n) (p.X n) (p.X n) D W (farH p n) (p.farErr n)
  count : c*p.B n ≤ √(nearL p n)
  fact : D ≤ p.B n
  slope : D*p.B n^10 + 1 ≤ p.B n^11
  err : D*p.X n * (1/p.X n^6 + 1/p.X n^6) * (p.B n^11+1+1)^p.u *
    (p.slack * p.X n) ≤ 1
  size : ∀ j, D * (D * nearL p n)^(p.α j) * (p.slack * p.X n ^ (-p.κ j)) ≤ 1
  units : p.u * D ≤ p.B n
  kick : p.u * D * p.slack ≤ p.B n
  period : ∀ j, D * (D*p.X n) ^ p.α j * (p.slack * p.X n ^ (1-p.K)) ≤ 1/p.X n ^ 2
  period_total : ((∑ i, ‖embed (intBasis p.E i)‖)+1) * (D*p.X n * (1/p.X n ^ 2)) ≤ 1
  active : ∀ i, 0 < p.e n i → 0 < w i
  error : ∀ i, 0 < p.e n i →
    (p.X n)^(-(11/4:ℝ)) * (log 4 * (D*p.X n) *
      ((D/p.X n) * (c * (D*p.X n) ^ p.α p.star) *
        (c * (√(p.X n) * p.X n) * (1/(p.X n)^p.K)))) + c * p.X n ^ (-(2:ℝ)) ≤
      D / ((p.q : ℝ)^p.b n)^2
  speed : ∀ i, 0 < p.e n i →
    (p.slack * D * D ^ p.α p.star) * p.X n ^ p.α p.star *
      p.fee n i * ((p.X n)^(-(11/4:ℝ)) * D) ≤ p.vel n

namespace Fees
variable {p : Plan} {n : ℕ} {c D W K A : ℝ} {w : Fin p.u → ℝ}
  (h : Fees p n c D W K A w)
include h

theorem count_far : c*p.B n ≤ √(p.X n) :=
  h.count.trans (sqrt_le_sqrt h.near.upper)

theorem speed_inv : ‖(p.speed n).arch⁻¹‖ * (D*p.X n)^2 < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (p.speed_inv n) (sq_nonneg _)) h.modulus

end Fees

private theorem price_error {p : Plan} {n : ℕ} {c D T : ℝ}
    (hc : 1 ≤ c) (hD : 1+c ≤ D) (h : T ≤ (p.X n)^(-(2:ℝ))) :
    T + c * p.X n ^ (-(2:ℝ)) ≤ D / ((p.q : ℝ)^p.b n)^2 := by
  refine (add_le_add h le_rfl).trans ?_
  rw [rpow_neg (p.X_pos n).le, rpow_two, ← one_add_mul, ← div_eq_mul_inv]
  have := zero_lt_one.trans p.one_lt_real
  have : 0 ≤ D := by linarith only [hc,hD]
  exact div_le_div₀ this hD (by positivity)
    (pow_le_pow_left₀ (by positivity) (p.pow_b_le n) 2)

private theorem price_speed {p : Plan} {n : ℕ} {D : ℝ}
    (hD : 0 < D) (ha : p.α p.star = 3)
    (h : p.slack * D^4 * (p.X n)^(3:ℝ) * (p.X n)^p.σ * ((p.X n)^(-(11/4:ℝ))*D)
      ≤ √(p.X n / (1*p.R n)) / p.B n^4)
    (i : Fin p.u) (hi : p.fee n i ≤ p.X n ^ p.σ) :
    (p.slack * D * D ^ p.α p.star) * p.X n ^ p.α p.star *
      p.fee n i * ((p.X n)^(-(11/4:ℝ)) * D) ≤ p.vel n := by
  have hx := p.X_pos n
  have hb := p.B_pos n
  have ht := zero_lt_one.trans_le p.slack_ge
  have hk : p.slack * D * D ^ p.α p.star = p.slack * D^4 := by
    rw [ha, Real.rpow_ofNat]
    ring
  rw [hk, ha]
  refine le_trans ?_ (h.trans ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity))
      (by positivity)
  · rw [one_mul, Plan.vel, show p.B n ^ 4 = p.B n * p.B n ^ 3 by ring]
    exact div_le_div_of_nonneg_left (sqrt_nonneg _) (mul_pos (p.score_pos n) (pow_pos hb _))
      (mul_le_mul_of_nonneg_right (p.score_le n) (by positivity))

variable {r u : ℕ} (s : Batch r u) (l : ℕ)

theorem fees (hm : ∀ k, 1 ≤ s.m k) (c C K A : ℝ) (hc : 1 ≤ c)
    (hC : 8 ≤ C) (hCc : 1+c ≤ C) (hK : 0 < K) (hA : 1 ≤ A) :
    ∀ᶠ n in atTop, Fees (s.plan l) n c (C*(s.m n:ℝ)) (Scale.W s.X s.m n)
      K A (single s.W s.i) := by
  let p := s.plan l
  let G := ∑ i, ‖embed (intBasis p.E i)‖
  have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have ht : 0 < p.slack := zero_lt_one.trans_le p.slack_ge
  have hC1 : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 8).trans hC
  have hspeed : 3-1/2+s.a/2+s.W < (11/4:ℝ) := by
    have h := s.active_speed l s.i (by simpa [single] using s.W_pos)
    rw [show single s.W s.i s.i = s.W by simp [single]] at h
    exact h
  filter_upwards [
    Scale.guards s.X s.m s.hx s.hs hm C hC K hK p.slack ht c hc A hA,
    Scale.costs s.X s.m s.hx s.hs C hC1 u p.slack ht s.a s.theta s.theta_pos,
    Scale.pay s.X s.m s.hx s.hs C hC1 p.slack ht c hc G hG s.a s.W (11/4)
      s.ok.apos s.W_pos hspeed,
    Scale.cube_lt s.X s.m s.hx s.hs C hC1 s.a s.ok.apos,
    Scale.band_le s.X s.m s.hx s.hs s.a s.ok.below,
    p.R_tendsto.eventually (eventually_ge_atTop 4), farH_ge p,
    p.nearErr_tendsto.eventually (ge_mem_nhds zero_lt_one),
    p.farErr_tendsto.eventually (ge_mem_nhds zero_lt_one),
    s.loss_eventually l] with n hg hu hp hcube hband hr hfar hn hf hl
  obtain ⟨hD,hA',hlog,henergy,hy,hB,hW,hmod⟩ := hg
  obtain ⟨hfact,hslope,herr,hsize,hkick⟩ := hu
  obtain ⟨hperiod,htotal,herror,hspeed⟩ := hp
  let D := C*(s.m n:ℝ)
  have hD0 : 0 < D := (by norm_num : (0:ℝ) < 8).trans_le hD
  have hcover : 1+c ≤ D := hCc.trans (le_mul_of_one_le_right
    (zero_le_one.trans hC1) (by exact_mod_cast hm n))
  have hcD : c ≤ D := by linarith only [hcover]
  have hmesh : p.K = 11 := s.mesh l
  obtain ⟨near,far⟩ := paired (p := p) (n := n) (D := D)
    hD hr hcube hband hlog hy hB hW hfar hn hf
  rw [max_eq_right p.slack_ge] at hkick
  change (u:ℝ)*D*p.slack ≤ p.B n at hkick
  change Fees p n c D (Scale.W s.X s.m n) K A (single s.W s.i)
  refine ⟨hD,hcover,hl,s.precision l n,hA',hlog,henergy,?_,near,far,
    count_bound (p := p) (n := n) (hcD.trans hfact),hfact,hslope,herr,
    fun _ => hsize,?_,hkick,?_,htotal,?_,?_,?_⟩
  · rw [hmesh]; exact hmod
  · exact (le_mul_of_one_le_right (by positivity) p.slack_ge).trans hkick
  · intro j
    rw [hmesh]
    exact hperiod
  · exact fun i hi => (s.active_fee l n i hi).1
  · intro i hi
    apply price_error (p := p) (n := n) hc hcover
    rw [hmesh]
    exact herror
  · intro i hi
    refine price_speed (p := p) (n := n) hD0 rfl hspeed i ?_
    obtain ⟨_,hfee⟩ := s.active_fee l n i hi
    refine hfee.trans (Real.rpow_le_rpow_of_exponent_le (p.one_le_X n) ?_)
    change single s.W s.i i ≤ s.W
    unfold single
    split
    · exact le_rfl
    · exact s.W_pos.le

end BX.Tag.Probe.Batch
end
end

section
/- BXOAITagSupply with unused declarations omitted and local symbols made explicit. -/
open CurveBSD
open BSD BSD.P2 BSD.P7 BSD.P7.Graph NumberField Filter
open scoped Matrix Classical
noncomputable section
namespace BX.Tag.Probe

theorem enlarge {u : ℕ} {w s : Fin u → ℝ} {X R c C : ℝ} {f : (ℝ → ℂ) → ℂ}
    {p : Prop} (h : Kicks True w s X R c f) (hc : c ≤ C) (hr : 0 ≤ R) (hx : 0 < X) :
    Kicks p w s X R C f := by
  obtain ⟨P,Q,ψ,d⟩ := h
  refine ⟨P,Q,ψ,d.mul,d.inv,fun i j => (d.norm_P i j).trans hc,fun i j =>
    (d.norm_Q i j).trans hc,fun _ => d.real_P trivial,fun _ => d.real_Q trivial,
    fun _ => d.real_ψ trivial,?_,?_,fun i => (d.integral i).trans hc,?_,?_⟩
  · exact fun i => (d.support i).trans (Set.Icc_subset_Icc (neg_le_neg hc) hc)
  · exact fun i x => (d.sup i x).trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
  · exact fun i x y => (d.lip i x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) dist_nonneg)
  · exact fun i hi t ht => (d.response i hi t ht).trans
      (mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hx _).le)

namespace Batch
open Layer Design
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {r u : ℕ} {ρ : GQ →* M ℤ_[5]} (s : Batch r u) (H : Input ρ)
  (T : Table ρ r) (a : Columns ρ T.h u)

include H T in
theorem supplied (hm : ∀ k, Squarefree (s.m k)) (d : ℝ) :
    ∃ c, max 1 d ≤ c ∧ ∀ᶠ k in atTop, Nonempty (Tagged (s.plan a.l) k c (s.m k)) := by
  let J := max (1+T.e) (a.l+1)
  have hpos : ∀ k, 1 ≤ s.m k := fun k => Nat.one_le_iff_ne_zero.mpr (hm k).ne_zero
  obtain ⟨C,hC,h⟩ := Scale.bad_bound s.X s.m hpos J (s.plan a.l).M (s.precision a.l)
  let c := max (max 1 d) (max C (max ((5:ℝ)^(4*J)) 9))
  have h1 : max 1 d ≤ c := le_max_left _ _
  have hc : max C (max ((5:ℝ)^(4*J)) 9) ≤ c := le_max_right _ _
  obtain ⟨hc0,hc'⟩ := max_le_iff.mp hc
  obtain ⟨hc1,hc2⟩ := max_le_iff.mp hc'
  refine ⟨c,h1,?_⟩
  filter_upwards [s.loss_eventually a.l] with k hk
  have bound := mul_le_mul_of_nonneg_right hc0 ((s.plan a.l).B_pos k).le
  exact equip s H T a k (hm k) (le_max_left _ _) (le_max_right _ _) hc1 hc2 hk
    ((h k).1.trans bound) (fun e he => ((h k).2 e he).trans bound)

end Batch
end BX.Tag.Probe
end
end

section
/- BXOAITagAlloc with unused declarations omitted and local symbols made explicit. -/

/- Adapted from OAI/NumberTheory/BirchSwinnertonDyer/BSD/P7/Graph/Allocation.lean,
lines 10–264 at OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15.
Apache-2.0. The original file is in BSD-0364b3e06.zip, with LICENSE retained
beside the local sources. Local changes: omit the graph exclusion and its
dependencies, use one indexed Fees witness in Layout.period_bound, and
retain the local declarations in the source namespace. -/

noncomputable section
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open NumberField Arch Filter

variable {p : Plan} {c C : ℝ} {n : ℕ}
variable {pal : Palette p n c} (P : Layout pal C)

open scoped Classical
namespace Layout

/-! ## Frobenius values by time cell -/

abbrev Time : Type := Set.range (fun z => (P.fside.cell (0,z) : Slot))

def time (z : P.Zf) : P.Time := ⟨_, z, rfl⟩

/-- An edge carrying q reaches t. -/
def Sends (y : Fin p.N × P.Y) (t : P.Time) (q : Nat.Primes) : Prop :=
  ∃ z, P.time z = t ∧ P.gf.Edge pal.bad y (0,z) q

/-- Either the Frobenius value of the prime sent or zero. -/
def signal (t : P.Time) (y : Fin p.N × P.Y) : 𝓞 p.E :=
  if h : ∃ q, P.Sends y t q then pal.val h.choose else 0

variable {y : Fin p.N × P.Y} {t t' : P.Time} {q q' : Nat.Primes}

lemma prime_unique (h : P.Sends y t q) (h' : P.Sends y t q') : q = q' := by
  obtain ⟨z,rfl,h⟩ := h
  obtain ⟨z',he,h'⟩ := h'
  refine P.gf.hit_unique h.hit ?_
  rw [show (P.fside.cell (0,z) : Slot) = P.fside.cell (0,z') from congrArg Subtype.val he.symm]
  exact h'.hit

lemma time_unique (h : P.Sends y t q) (h' : P.Sends y t' q) : t = t' := by
  obtain ⟨z,rfl,h⟩ := h
  obtain ⟨z',rfl,h'⟩ := h'
  apply Subtype.ext
  refine (P.tiled z z').resolve_right (fun hd => ?_)
  exact Set.disjoint_left.mp hd (h.hit _ (P.s.cell y).mid_box) (h'.hit _ (P.s.cell y).mid_box)

lemma signal_eq {z} (h : P.gf.Edge pal.bad y (0,z) q) :
    P.signal (P.time z) y = pal.val q := by
  have hs : P.Sends y (P.time z) q := ⟨z,rfl,h⟩
  have hex := Exists.intro q hs
  rw [signal, dite_eq_left hex, P.prime_unique hex.choose_spec hs]

lemma sent_size (h : P.Sends y t q) : size q ≤ C*p.X n := by
  obtain ⟨_,_,h⟩ := h
  exact h.size_le

lemma signal_le (hc : c ≤ C) (t y j) :
    ‖embed (P.signal t y) j‖ ≤ C * (C*p.X n) ^ p.α j := by
  have := P.gf.band.c0
  have := p.X_pos n
  unfold signal
  split
  · rename_i h
    exact embed_val _ (P.sent_size h.choose_spec) hc P.gf.band.c0.le
  · rw [map_zero, Pi.zero_apply, norm_zero]
    positivity

lemma few (y) :
    (Finset.univ.filter (fun t => ∃ q, P.Sends y t q)).card ≤ (primes (C*p.X n)).card := by
  choose! f hf using fun t (h : t ∈ Finset.univ.filter (fun t => ∃ q, P.Sends y t q)) =>
    (Finset.mem_filter.mp h).2
  refine Finset.card_le_card_of_injOn f (fun t ht =>
    mem_primes.mpr (P.sent_size (hf t ht))) (fun t ht t' ht' he => ?_)
  exact P.time_unique (hf t ht) (he.symm ▸ hf t' ht')

/-! ## Periods and local directions -/

abbrev Phase := P.Time × Fin (deg p.E)

/-- Periods: one phase per time cell and integral basis element. -/
def per (a : P.Phase) (y : Fin p.N × P.Y) : 𝓞 p.E :=
  intBasis p.E a.2 * P.signal a.1 y

def usable (z : P.Zf) (a : P.Phase) : Prop :=
  ∃ row, ∀ y, 0 < P.gf.flow pal.bad y (0,z) →
    row ⬝ᵥ pal.col (P.s.cell y).g = p.wd _ (P.per a y)

lemma usable_time (z i) : P.usable z (P.time z, i) := by
  refine ⟨p.wd (p.M n) (intBasis p.E i) • pal.row (P.fside.cell (0,z)).g, fun y he => ?_⟩
  obtain ⟨q,hq⟩ := P.gf.edge_of_pos he
  unfold per
  rw [smul_dotProduct, pal.dot q hq.1 _ _ (hq.conj (pal.unram q hq.1)), map_mul]
  simp only [P.signal_eq hq, smul_eq_mul]

/-- Arbitrary archimedean multiple of the vector at the chosen time cell. -/
def direction (z : P.Zf) (x : Arch p.E) :=
  fun y => x * embed (P.signal (P.time z) y)

lemma direction_mem (z x) :
    P.direction z x ∈ Submodule.span ℝ
      ((fun a y => embed (P.per a y) / p.unit n) '' {a | P.usable z a}) := by
  have he : P.direction z x =
      ∑ i, coords p.E (x * p.unit n) i •
        (fun y => embed (P.per (P.time z,i) y) / p.unit n) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, per, map_mul, div_eq_mul_inv,
      ← smul_mul_assoc, ← Finset.sum_mul, expansion, direction]
    rw [mul_right_comm x, mul_assoc, show p.unit n * (p.unit n)⁻¹ = 1 from
      funext (fun j => mul_inv_cancel₀ (p.unit_ne n j)), mul_one]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, P.usable_time z i, rfl⟩))

private lemma sum_per (y) :
    (∑ a, ‖embed (P.per a y) / p.unit n‖) ≤
      (∑ i, ‖embed (intBasis p.E i)‖) * ∑ t, ‖embed (P.signal t y) / p.unit n‖ := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum (fun t _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [per, map_mul, mul_div_assoc]
  exact norm_mul_le ..

lemma period_bound {W K A : ℝ} {w : Fin p.u → ℝ}
    (fees : BX.Tag.Probe.Batch.Fees p n c C W K A w) (y : Fin p.N × P.Y) :
    ∑ a, ‖embed (P.per a y) / p.unit n‖ ≤ 1 := by
  let G := ∑ i, ‖embed (intBasis p.E i)‖
  have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hc : c ≤ C := (le_add_of_nonneg_left zero_le_one).trans fees.cover
  have hC := P.gf.band.c0
  have h := fees.period
  have h' : (G+1) * (C*p.X n * (1/p.X n ^ 2)) ≤ 1 := fees.period_total
  have hx := p.X_pos n
  have he : 0 ≤ 1/p.X n ^ 2 := by positivity
  refine (P.sum_per y).trans (le_trans ?_ h')
  refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
  have hf := (Nat.cast_le (α:=ℝ)).mpr (P.few y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf.trans (card_primes (by positivity))) he)
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum (fun t _ => ?_)
  split
  · rw [pi_norm_le_iff_of_nonneg he]
    intro j
    rw [div_eq_mul_inv, Pi.mul_apply, norm_mul]
    exact (mul_le_mul (P.signal_le hc t y j)
      ((norm_le_pi_norm _ _).trans (p.unit_inv n)) (norm_nonneg _) (by positivity)).trans (h j)
  · rename_i hn
    rw [signal, dite_eq_right hn, map_zero, div_eq_mul_inv, zero_mul, norm_zero]

end Layout

/-! ## Velocities and the allocation bound -/

/-- Responses for the plan's allocations at this layout.
`a` already includes division by normalization (so its norm bound would be
the reciprocal of the strength). In `reaches`, only positive-flow terms
matter, where `Layout.signal_eq` applies. -/
structure Responses (P : Layout pal C) where
  m : Jet p C
  a : Fin p.u → P.Zf → PlaceField p.star
  reaches : ∀ i, 0 < p.e n i → ∀ y,
    ‖(∑ z, P.gf.flow pal.bad y (0,z) • (embed (P.signal (P.time z) y) p.star * a i z)) -
      m.eval (P.coord y) i p.star‖ ≤ C / ((p.q : ℝ)^p.b n)^2

def overhead (p : Plan) (C : ℝ) := p.slack * C * C ^ p.α p.star

lemma overhead_pos (p : Plan) (hc : 0 < C) : 0 < overhead p C := by
  have := zero_lt_one.trans_le p.slack_ge
  unfold overhead
  positivity

variable {P}

namespace Responses
variable (d : Responses P)

def ratio (p : Plan) (n : ℕ) (i) :=
  (p.main n).arch / (p.rowGen n i).arch

/-- Local velocities after dividing by the grid unit.
At star, for active responses, this is the local response term times
the main-to-row ratio. Otherwise it is zero. -/
def ω (i z) :=
  P.direction z (Pi.single p.star
    (if 0 < p.e n i then d.a i z * ratio p n i p.star else 0))

lemma ω_off (i z y) {j} (hj : j ≠ p.star) : d.ω i z y j = 0 := by
  rw [ω, Layout.direction, Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul]

lemma ω_star {i} (hi : 0 < p.e n i) (z y) :
    d.ω i z y p.star =
      (embed (P.signal (P.time z) y) p.star * d.a i z) * ratio p n i p.star := by
  rw [ω, Layout.direction, Pi.mul_apply, Pi.single_eq_same, ite_eq_left hi,
    mul_comm, ← mul_assoc]

def Affordable : Prop := ∀ i, 0 < p.e n i → ∀ z,
  overhead p C * (p.X n ^ p.α p.star) * p.fee n i * ‖d.a i z‖ ≤ p.vel n

lemma ω_le (hc : c ≤ C) (h : d.Affordable) (i z y) : ‖d.ω i z y‖ ≤ p.vel n := by
  have hv := (p.vel_pos n).le
  rw [pi_norm_le_iff_of_nonneg hv]
  intro j
  by_cases hj : j = p.star
  · subst j
    by_cases hi : 0 < p.e n i
    · rw [d.ω_star hi, norm_mul, norm_mul]
      have hC := P.gf.band.c0
      have hx := p.X_pos n
      refine (mul_le_mul
        (mul_le_mul_of_nonneg_right (P.signal_le hc _ _ _) (norm_nonneg _))
        ((norm_le_pi_norm (ratio p n i) p.star).trans (p.main_row n i))
        (norm_nonneg _) (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (h i hi z)
      rw [mul_rpow hC.le hx.le, overhead]
      ring
    rwa [ω, Layout.direction, Pi.mul_apply, Pi.single_eq_same, ite_eq_right hi, zero_mul, norm_zero]
  rwa [d.ω_off _ _ _ hj, norm_zero]

def shortfall (i y) :=
  (∑ z, P.gf.flow pal.bad y (0,z) • d.ω i z y) -
    d.m.eval (P.coord y) i * (ratio p n i)

lemma kick_star {i} (hi : 0 < p.e n i) (y) :
    ‖d.shortfall i y p.star‖ ≤ (C*p.slack) / (p.q : ℝ) ^ p.b n := by
  simp only [shortfall, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply,
    Pi.smul_apply, d.ω_star hi, ← smul_mul_assoc _ _ (ratio p n i p.star),
    ← Finset.sum_mul, ← sub_mul, norm_mul]
  have hq := pow_pos (zero_lt_one.trans p.one_lt_real) (p.b n)
  have hs := zero_le_one.trans p.slack_ge
  have := P.gf.band.c0
  refine (mul_le_mul (d.reaches i hi y)
    ((norm_le_pi_norm _ _).trans ((p.main_row n i).trans
      (mul_le_mul_of_nonneg_left (p.fee_le n i) hs))) (norm_nonneg _) (by positivity)).trans ?_
  apply le_of_eq
  field_simp

lemma kick {i} (hi : 0 < p.e n i) (y) :
    ‖d.shortfall i y‖ ≤ p.u * C * p.slack := by
  have := P.gf.band.c0
  have hs := zero_le_one.trans p.slack_ge
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  by_cases hj : j = p.star
  · subst j
    refine (d.kick_star hi y).trans ((div_le_self (by positivity)
      (one_le_pow₀ p.one_lt_real.le)).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.u_pos)) hs))
  simp only [shortfall, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply,
    Pi.smul_apply, d.ω_off _ _ _ hj, smul_zero, Finset.sum_const_zero, zero_sub, norm_neg, norm_mul]
  exact mul_le_mul ((norm_le_pi_norm _ _).trans (d.m.eval_le (P.coord_le y) i))
    (p.main_row_off n i hj) (norm_nonneg _) (by positivity)

end Responses



end CurveBSD.BSD.P7.Graph
end
end

section
/- BXOAITagSample with unused declarations omitted and local symbols made explicit. -/
/- Adapted from OpenAI/math, BSD/P7/Graph/Sample.lean, lines 10–256 and 298–348,
   commit 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
   Changes: real contraction on the far end, a separate prime sequence, and
   a compatibility test on the actual covered edges. All estimates are pointwise
   at one supplied scale. The original license is kept with the local sources. -/
noncomputable section
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open NumberField Arch Filter

lemma logs {x : ℝ} (hx : 0 ≤ x) :
    ∑ q ∈ primes x, log (size q) ≤ log 4 * x := by
  refine le_trans (le_of_eq ?_) (Chebyshev.theta_le_log4_mul_x hx)
  unfold Chebyshev.theta
  refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
  · exact fun q h => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp h,q.2⟩
  · exact fun _ _ _ _ => Subtype.ext
  · exact fun q h => ⟨⟨q,(Finset.mem_filter.mp h).2⟩,
      Finset.mem_preimage.mpr (Finset.mem_filter.mp h).1,rfl⟩
  · exact fun _ _ => rfl

variable {p : Plan} {c C : ℝ} {n : ℕ}
variable {pal : Palette p n c} (P : Layout pal C)

namespace Layout

variable (ψ : Fin p.u → ℝ → ℂ)

def sample (i) (z : P.Zf) := ψ i ((P.fside.cell (0,z)).mid - log (p.X n))

def coeff (i z) := (P.fside.ρ (0,z))⁻¹ • P.sample ψ i z

def target (i y) (q : Nat.Primes) :=
  ψ i ((P.s.cell y).mid + log (size q) - log (p.X n))

def project (i y q) :=
  ∑ z, P.gf.k q y (0,z) • P.sample ψ i z

structure Transfer (ι : p.E →+* ℂ) (v : Nat.Primes → ℂ) where
  b : P.Zf → ℝ
  abs : ∀ z, |b z| ≤ 1
  bound : ∀ q, ‖v q‖ ≤ ‖ι (pal.val q)‖
  edge : ∀ y z q, P.gf.Edge pal.bad y (0,z) q →
    v q = (b z : ℂ) * ι (pal.val q)

variable {ι : p.E →+* ℂ} {v : Nat.Primes → ℂ} (U : P.Transfer ι v)

def signed (i z) := (U.b z : ℂ) * P.coeff ψ i z

def output (i y) :=
  ∑ z, P.gf.flow pal.bad y (0,z) • (ι (P.signal (P.time z) y) * P.signed ψ U i z)

def attempt (d : Nat.Primes → ℂ) (i y) :=
  primeTest d (p.X n) (fun r => ψ i (r - log (1 + P.coord y / p.R n)))

lemma output_eq (i y) :
    P.output ψ U i y =
      ∑ q ∈ primes (C*p.X n), weight q • (v q * P.project ψ i y q) := by
  unfold output Geom.flow Geom.step
  simp only [Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset Finset.sdiff_subset ?_)
  · intro q hq
    rw [project, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rcases (P.gf.k_nonneg q y (0,z)).eq_or_lt with hk|hk
    · simp [← hk]
    have had : P.gf.Edge pal.bad y (0,z) q := ⟨(Finset.mem_sdiff.mp hq).2,hk⟩
    rw [P.signal_eq had, U.edge _ _ _ had, signed, mul_left_comm (ι (pal.val q)),
      ← mul_assoc (U.b z : ℂ) (ι (pal.val q)), coeff, mul_comm (P.fside.ρ _),
      mul_smul, mul_smul, mul_smul_comm, smul_inv_smul₀ (P.fside.pos _).ne', mul_smul_comm]
  · intro q hq hn
    have hb : q ∈ pal.bad := by simpa [hq] using hn
    have hz := U.bound q
    rw [pal.zero q hb] at hz
    have hz' : v q = 0 := norm_le_zero_iff.mp (by simpa using hz)
    simp [hz']

variable {ψ} (f : Fits ψ P)
include f

lemma coeff_le (i z) : ‖P.coeff ψ i z‖ ≤ C := by
  rw [coeff, norm_smul, norm_inv, Real.norm_of_nonneg (P.fside.pos _).le,
    inv_mul_le_iff₀ (P.fside.pos _)]
  exact f.thick _ _
lemma signed_le (i z) : ‖P.signed ψ U i z‖ ≤ C := by
  rw [signed,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (U.abs z)).trans (P.coeff_le f i z)

variable (h : TestBounds c (p.R n) ψ)
include h

lemma reaches {i y q} (hn : P.target ψ i y q ≠ 0) (g : pal.F.G) :
    ∃ z, (P.fside.cell (0,z)).g = g ∧
      (P.s.cell y).Hit (P.fside.cell (0,z)) (log (size q)) := by
  obtain ⟨z,he,hz⟩ := f.covers g ((P.s.cell y).mid + log (size q))
    (abs_le.mpr (h.support i hn))
  exact ⟨z,he,P.gf.align _ _ _ ⟨_, (P.s.cell y).mid_box, hz⟩⟩

lemma attempt_eq (i y) :
    P.attempt ψ v i y =
      ∑ q ∈ primes (C*p.X n), weight q • (v q * P.target ψ i y q) := by
  calc
    _ = ∑ᶠ q : Nat.Primes, weight q • (v q * P.target ψ i y q) := by
      refine finsum_congr (fun q => ?_)
      dsimp only
      rw [P.coord_eq, log_exp, log_div (size_pos q).ne' (p.X_pos n).ne', target,
        sub_neg_eq_add, add_comm, add_sub_assoc, mul_assoc, Complex.real_smul]
      rfl
    _ = _ := finsum_eq_sum_of_support_subset _ (by
      intro q hn
      have ht : P.target ψ i y q ≠ 0 := fun e => hn (by simp only [e,mul_zero,smul_zero])
      obtain ⟨_,_,hz⟩ := P.reaches f h ht 1
      exact mem_primes.mpr (P.gf.hit_bounds hz).2)

lemma difference (i y q) :
    P.project ψ i y q - P.target ψ i y q =
      ∑ z, P.gf.k q y (0,z) • (P.sample ψ i z - P.target ψ i y q) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  by_cases hn : P.target ψ i y q = 0
  · rw [hn, smul_zero]; rfl
  · rw [(P.gf.k_sum q y 0).2 (P.reaches f h hn), one_smul]; rfl

variable (hc : 0 ≤ c)
include hc

lemma lip {y q z} (hk : 0 < P.gf.k q y (0,z)) (i) :
    ‖P.sample ψ i z - P.target ψ i y q‖ ≤
      c * (√(p.R n) * p.R n) * (1/(p.X n)^p.K) := by
  rw [sample, target, ← dist_eq_norm]
  have := p.R_pos n
  refine (h.lip i _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [dist_sub_right, Real.dist_eq]
  let t := P.fside.cell (0,z)
  exact (t.abs_sub_le t.mid_box (t.sub (P.gf.hit_of_pos hk _ (P.s.cell y).mid_box))).trans
    (f.mesh z)

lemma weighted_error (i y q) :
    weight q * ‖P.project ψ i y q - P.target ψ i y q‖ ≤
      (log (size q) * (C/p.X n)) *
        (c * (√(p.R n) * p.R n) * (1/(p.X n)^p.K)) := by
  rw [P.difference f h]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (weight_pos q).le).trans ?_
  have hl := log_pos (one_lt_size q)
  have := p.X_pos n
  have := p.R_pos n
  have := P.gf.band.c0
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) (P.gf.k_sum q y 0).1)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum (fun z _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (P.gf.k_nonneg ..), mul_left_comm]
  rcases (P.gf.k_nonneg q y (0,z)).eq_or_lt with hk|hk
  · rw [← hk, zero_mul, zero_mul]
  have hw : weight q ≤ log (size q) * (C/p.X n) := by
    rw [weight, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    rw [← inv_div]
    exact inv_anti₀ (by positivity) (P.gf.hit_bounds (P.gf.hit_of_pos hk)).1
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hw (P.lip f h hc hk i) (norm_nonneg _) (by positivity)) hk.le

def err (p : Plan) (n : ℕ) (c C : ℝ) :=
  log 4 * (C*p.X n) *
    ((C/p.X n) * (c * (C*p.X n) ^ p.α p.star) *
      (c * (√(p.X n) * p.X n) * (1/(p.X n)^p.K)))

lemma output_error (hι : InfinitePlace.mk ι = p.star) (i y) :
    ‖P.output ψ U i y - P.attempt ψ v i y‖ ≤ err p n c C := by
  have := p.X_pos n
  have := p.R_pos n
  have := P.gf.band.c0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (logs (by positivity)) (by positivity))
  rw [P.output_eq, P.attempt_eq f h, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun q hq => ?_)
  have hv : ‖v q‖ ≤ c * (C*p.X n)^p.α p.star := by
    refine (U.bound q).trans ?_
    change InfinitePlace.mk ι (pal.val q) ≤ _
    rw [hι]
    exact (pal.bound q p.star).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (size_pos q).le (mem_primes.mp hq) (p.α_nonneg _)) hc)
  rw [← smul_sub, ← mul_sub, norm_smul, norm_mul, Real.norm_of_nonneg (weight_pos q).le,
    mul_left_comm]
  refine (mul_le_mul hv (P.weighted_error f h hc i y q)
    (mul_nonneg (weight_pos q).le (norm_nonneg _)) (by positivity)).trans ?_
  rw [mul_left_comm]
  simp only [mul_assoc]
  have := log_pos (one_lt_size q)
  have := r_le_x P.gn.band
  gcongr

end Layout

section

variable (φ : PlaceField p.star →ₐ[ℝ] ℂ)
variable (hφ : ∀ x, ‖φ x‖ = ‖x‖)
variable (A D : Matrix (Fin p.u) (Fin p.u) ℂ)
include hφ

private lemma lift_matrix (hC : 1 ≤ C)
    (ha : ∀ i j, ‖A i j‖ ≤ C) (h : ∀ i j, A i j ∈ Set.range φ) :
    ∃ M : Matrix (Fin p.u) (Fin p.u) (Arch p.E),
      (∀ i j, φ (M i j p.star) = A i j) ∧
      (∀ k, k ≠ p.star → ∀ i j, M i j k = if i = j then 1 else 0) ∧
      (∀ i j, ‖M i j‖ ≤ C) := by
  classical
  choose a he using h
  let M := Matrix.of fun i j =>
    Function.update (fun k => if i = j then (1 : PlaceField k) else 0) p.star (a i j)
  have hon (i j) : φ (M i j p.star) = A i j := by simp [M,he]
  have hoff (k) (hk : k ≠ p.star) (i j) : M i j k = if i = j then 1 else 0 := by simp [M,hk]
  refine ⟨M,hon,hoff,fun i j => (pi_norm_le_iff_of_nonneg (zero_le_one.trans hC)).mpr fun k => ?_⟩
  by_cases hk : k = p.star
  · subst k
    rw [← hφ, hon]
    exact ha ..
  rw [hoff k hk]
  split
  · rwa [norm_one]
  rw [norm_zero]
  exact zero_le_one.trans hC

private lemma lift_jet (hC : 1 ≤ C) (hinv : D * A = 1)
    (ha : ∀ i j, ‖A i j‖ ≤ C) (hd : ∀ i j, ‖D i j‖ ≤ C)
    (h : ∀ i j, A i j ∈ Set.range φ) (h' : ∀ i j, D i j ∈ Set.range φ) :
    ∃ m : Jet p C, ∀ (t : ℝ) i, φ (m.eval t i p.star) = ∑ j, A i j * (t : ℂ)^j.val := by
  obtain ⟨M,hM,hM',hm⟩ := lift_matrix φ hφ A hC ha h
  obtain ⟨N,hN,hN',hn⟩ := lift_matrix φ hφ D hC hd h'
  have hone (i j : Fin p.u) (k) :
      (1 : Matrix _ _ (Arch p.E)) i j k = if i=j then 1 else 0 := by
    rw [Matrix.one_apply]
    split <;> rfl
  have hmul : N * M = 1 := by
    ext i j k
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, hone]
    by_cases hk : k = p.star
    · subst k
      apply (show Function.Injective φ from φ.injective)
      simp only [map_sum, map_mul, hN, hM, apply_ite φ, map_one, map_zero]
      rw [← Matrix.mul_apply, hinv, Matrix.one_apply]
    · simp [hM' k hk, hN' k hk]
  refine ⟨⟨M,N,hmul,hm,hn⟩, fun t i => ?_⟩
  simp only [Jet.eval, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.mul_apply,
    map_sum, map_mul, hM]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change A i j * φ (algebraMap ℝ (PlaceField p.star) (t^j.val)) = _
  rw [φ.commutes, map_pow]
  rfl

end

variable {w s : Fin p.u → ℝ}

structure Strong (p : Plan) (n : ℕ) (c C : ℝ) (w s : Fin p.u → ℝ) : Prop where
  active : ∀ i, 0 < p.e n i → 0 < w i
  error : ∀ i, 0 < p.e n i →
    (p.X n)^(-s i) * Layout.err p n c C + c * p.X n ^ (-(2:ℝ)) ≤
      C / ((p.q : ℝ)^p.b n)^2
  speed : ∀ i, 0 < p.e n i →
    overhead p C * p.X n ^ p.α p.star * p.fee n i * ((p.X n)^(-s i) * C) ≤ p.vel n

variable {ψ : Fin p.u → ℝ → ℂ} {ι : p.E →+* ℂ}
variable {A D : Matrix (Fin p.u) (Fin p.u) ℂ}
variable {v : Nat.Primes → ℂ} (U : P.Transfer ι v)
variable (t : TestData p.star.IsReal w s (p.X n) (p.R n) c
  (primeTest v (p.X n)) A D ψ)

include t in
private lemma test_bounds : TestBounds c (p.R n) ψ :=
  ⟨t.support,t.sup,t.integral,t.lip⟩

include t U in
lemma Layout.payment (f : Fits ψ P)
    (hι : InfinitePlace.mk ι = p.star)
    (hc : 1 ≤ c) (hC : c ≤ C) (h : Strong p n c C w s) :
    ∃ d : Responses P, d.Affordable := by
  obtain ⟨φ,hφ,hφ',hr⟩ := arch_lift _ _ hι
  obtain ⟨m,hm⟩ := lift_jet φ hφ' A D (hc.trans hC) t.inv
    (fun i j => (t.norm_P i j).trans hC)
    (fun i j => (t.norm_Q i j).trans hC)
    (fun i j => (hr _).mpr (fun h => t.real_P h i j))
    (fun i j => (hr _).mpr (fun h => t.real_Q h i j))
  let r i := p.X n ^ (-s i)
  have rp i : 0 < r i := rpow_pos_of_pos (p.X_pos n) _
  have hent i z : r i • P.signed ψ U i z ∈ Set.range φ := by
    refine (hr _).mpr (fun h => ?_)
    simp [Layout.signed, Layout.coeff, Layout.sample, t.real_ψ h]
  choose a ha using hent
  refine ⟨⟨m,a,?_⟩,?_⟩
  · intro i hi y
    rw [← hφ', map_sub, hm, map_sum]
    have hout :
        (∑ z, φ (P.gf.flow pal.bad y (0,z) •
          (embed (P.signal (P.time z) y) p.star * a i z))) =
        r i • P.output ψ U i y := by
      rw [Layout.output, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [show ∀ (r : ℝ) x, φ (r • x) = r • φ x from map_smul φ.toLinearMap,
        map_mul, hφ, ha, mul_smul_comm, smul_comm]
    rw [hout]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (r i • P.attempt ψ v i y) _).trans
      (le_trans (add_le_add ?_ (t.response i (h.active i hi) _ (P.coord_le y))) (h.error i hi))
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (rp i).le]
    exact mul_le_mul_of_nonneg_left
      (P.output_error U f (test_bounds t) (zero_le_one.trans hc) hι _ _) (rp i).le
  · intro i hi z
    have hx := p.X_pos n
    have ho := overhead_pos p P.gf.band.c0
    have := p.fee_ge n i
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (h.speed i hi)
    change ‖a i z‖ ≤ _
    rw [← hφ', ha, norm_smul, Real.norm_of_nonneg (rp i).le]
    exact mul_le_mul_of_nonneg_left (P.signed_le U f _ _) (rp i).le

end CurveBSD.BSD.P7.Graph
end
end

section
/- BXOAITagPaid with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD.BSD
open P2 P7 P7.Graph NumberField
namespace BX.Tag.Layer.Tagged

variable {p : Plan} {k m n : ℕ} {c C D W K A w₀ : ℝ} {w : Fin p.u → ℝ}
   (T : Tagged p k c m)

def at_sink (P : Layout T.pal D) (good : ∀ y, T.tag (P.s.cell y).g = 1)
    (hn : n.Coprime m) (ι : p.E →+* ℂ) : P.Transfer ι (Probe.atPrime m n) where
  b z := mark n (T.tag (P.fside.cell (0,z)).g)
  abs _ := mark_bound _ _
  bound := by
    intro q
    rw [T.agree n hn ι q,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (mark_bound _ _)
  edge y z q he := T.on_edge hn ι q (good y) (he.conj (T.pal.unram q he.1))

theorem paid (f : Probe.Batch.Fees p k c D W K A w)
    (recp : Recipe p k w₀ c C) (hC : C ≤ D) (hc : c*(m:ℝ) ≤ D)
    (hn : n.Coprime m)
    (h : Kicks p.star.IsReal w (fun _ => 11/4) (p.X k) (p.R k) c
      (primeTest (Probe.atPrime m n) (p.X k))) :
    ∃ P : Layout T.pal D, ∃ d : Responses P, d.Affordable := by
  obtain ⟨B,Q,ψ,t⟩ := h
  have ht : TestBounds c (p.R k) ψ := ⟨t.support,t.sup,t.integral,t.lip⟩
  obtain ⟨P,hf,good⟩ := Room.fit recp ht T.restrict hC hc f.near.lower
  exact ⟨P, P.payment (T.at_sink P good hn p.star.embedding) t hf
    (InfinitePlace.mk_embedding _) recp.hc (by linarith only [f.cover])
    ⟨f.active,f.error,f.speed⟩⟩

end BX.Tag.Layer.Tagged
end
end

section
/- BXOAITagGate with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open CurveBSD
open BSD BSD.P2 BSD.P7 BSD.P7.Graph NumberField Filter
open scoped Matrix Classical

namespace BX.Tag.Probe
open Layer Design

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def Ban : Prop :=
  ∃ K A : ℝ, 0 < K ∧ 1 ≤ A ∧ ∀ p : Plan, ∀ᶠ k in atTop,
    ∀ {c D W : ℝ} {w : Fin p.u → ℝ}, 1 ≤ c → Batch.Fees p k c D W K A w →
    ∀ {pal : Palette p k c}, ∀ P : Layout pal D, ∀ d : Responses P, ¬ d.Affordable

variable {r u : ℕ} {ρ : GQ →* M ℤ_[5]} (s : Batch r u)
  (H : Input ρ) (T : Table ρ r) (a : Columns ρ T.h u)

include H T a in
theorem Batch.escape (ban : Ban) (hm : ∀ k, Squarefree (s.m k)) (n : ℕ → ℕ)
    (hn : ∀ k, (n k).Coprime (s.m k)) (d : ℝ) :
    ∃ k, ¬ strike s.i s.W s.a d (s.X k) (s.m k) (n k) := by
  obtain ⟨K,A,hK,hA,block⟩ := ban
  obtain ⟨c,hc,hSup⟩ := s.supplied H T a hm d
  obtain ⟨hc1,hcd⟩ := max_le_iff.mp hc
  obtain ⟨w₀,C,hC,hRec⟩ := Recipe.eventually (s.plan a.l) hc1 (max 8 (1+c))
  obtain ⟨hC8,hCc⟩ := max_le_iff.mp hC
  have hm1 : ∀ k, 1 ≤ s.m k := fun k => Nat.one_le_iff_ne_zero.mpr (hm k).ne_zero
  have hfee := s.fees a.l hm1 c C K A hc1 hC8 hCc hK hA
  obtain ⟨k,⟨Tg⟩,hr,hf,hban⟩ :=
    (hSup.and (hRec.and (hfee.and (block (s.plan a.l))))).exists
  refine ⟨k,fun h => ?_⟩
  have ht := enlarge (p := (s.plan a.l).star.IsReal)
    (R := (s.plan a.l).R k) (X := (s.plan a.l).X k)
    h hcd ((s.plan a.l).R_pos k).le ((s.plan a.l).X_pos k)
  have h1 : C ≤ C * (s.m k:ℝ) :=
    le_mul_of_one_le_right (by linarith only [hC8]) (Nat.one_le_cast.mpr (hm1 k))
  have h2 : c * (s.m k:ℝ) ≤ C * (s.m k:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hCc]) (Nat.cast_nonneg _)
  obtain ⟨P,b,hb⟩ := Tg.paid hf hr h1 h2 (hn k) ht
  exact hban hc1 hf P b hb

include H in
theorem by_table (T : Table ρ r) (hr : 1 ≤ r) (h84 : r ≤ 84)
    (hs : ∀ u, Seeds ρ T.h u) (ban : Ban) : Obstruction := by
  intro u W a b C i hbud _ X m n hx hm hmq hn
  let t : Batch r u := ⟨X,m,hx,hmq,hr,h84,W,a,b,i,hbud⟩
  obtain ⟨a'⟩ := (hs u).columns
  exact t.escape H T a' ban hm n hn C

include H in
theorem by_input (j : ℤ_[5] →+* ℂ) (hj : Function.Injective j) (ban : Ban) : BX.target := by
  let f : GQ → ℂ := fun g => j (ρ g).trace
  let χ : GQ →* ℂ := j.toMonoidHom.comp (Matrix.detMonoidHom.comp ρ)
  have test (q : Nat.Primes) (hq : 23 < q.val) : BX.Five.Test f χ q.val := by
    refine ⟨(ratPlace q).arithFrob,?_,?_⟩
    · change j (ρ _).trace = _
      rw [H.tr q hq,map_intCast]
    · change j (ρ _).det = _
      rw [H.determinant q hq,map_natCast]
  obtain ⟨t,ht,h84,T',hs⟩ := table_of_tests ρ (f := f) (χ := χ)
    j hj H.cont (fun _ => rfl) (fun _ => rfl)
    (test ⟨31,by decide⟩ (by decide)) (test ⟨29,by decide⟩ (by decide)) H.det
  exact via_gate (by_table H T' ht h84 hs ban)

end BX.Tag.Probe
end
end

section
/- BXOAITagEnd with unused declarations omitted and local symbols made explicit. -/

open CurveBSD.BSD
open P2 P7 NumberField
open scoped Matrix
noncomputable section

namespace BX.Tag.Probe

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def Curve : Prop := ∃ ρ : GQ →* Design.M ℤ_[5], Layer.Input ρ

theorem from_curve (h : Curve) (ban : Ban) : BX.target := by
  obtain ⟨ρ,H⟩ := h
  letI : Algebra ℚ_[5] ℂ := Common.padicComplex ⟨5,by decide⟩
  exact by_input H ((algebraMap ℚ_[5] ℂ).comp (algebraMap ℤ_[5] ℚ_[5]))
    ((algebraMap ℚ_[5] ℂ).injective.comp (IsFractionRing.injective ℤ_[5] ℚ_[5])) ban

theorem tagged_exact (h : Curve) (ban : Ban) : (by
  classical
  exact
    let A := fun p : ℕ => ((p:ℤ) - (((Finset.range p ×ˢ Finset.range p).filter fun v =>
      (v.2^2+v.1) % p=(v.1^3+1) % p).card:ℤ))
    let t := fun p : ℕ => (A p:ℝ)/(2*Real.sqrt p)
    let z := fun p : ℕ => (t p:ℂ)+(Real.sqrt (1-(t p)^2):ℂ)*Complex.I
    let B := fun p k : ℕ => 2*((z p)^k).re
    let U := fun m : ℕ => if IsPrimePow m ∧ 23 < m.minFac then
      (B m.minFac (m.factorization m.minFac))^2*Real.log m.minFac else 0
    let R := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), U m*U (n-m)
    ∃ M : ℕ, ∀ X : ℕ, M≤X →
     (((Finset.Icc X (2*X)).filter fun n => Even n ∧ R n < (n:ℝ)/8).card)^2 ≤ X) :=
  from_curve h ban

end BX.Tag.Probe
end
end
