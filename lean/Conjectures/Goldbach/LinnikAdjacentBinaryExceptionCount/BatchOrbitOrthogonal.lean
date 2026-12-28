import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitPeriod
import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Int.Interval

section FileOrbitOrthogonal

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {f g : Signal} {m n : ℤ} {q : ℕ}

lemma pairing_star (hf : Seed f) (hg : Seed g) (q : ℕ) :
    pairing q f g = star (pairing q g f) := by
  rw [pairing,pairing,fold_swap hf hg.conj,Complex.star_def,← integral_conj]
  simp only [← Complex.star_def,fold_star,star_mul,star_star,mul_comm]

lemma pairing_right (he : fold q f = fold q g) (k : Signal) : pairing q k f = pairing q k g := by
  simp only [pairing,fold_star,he]

lemma pairing_left (hf : Seed f) (hg : Seed g) {k : Signal} (hk : Seed k)
    (he : fold q f = fold q g) : pairing q f k = pairing q g k := by
  rw [pairing_star hf hk,pairing_right he,pairing_star hg hk]

lemma pairing_scale (q : ℕ) (a b : ℂ) (f g : Signal) :
    pairing q (a • f) (b • g) = (a * star b) * pairing q f g := by
  simp only [pairing,fold_star,fold_smul]
  simp only [Pi.smul_apply,smul_eq_mul,star_mul]
  rw [← integral_const_mul]
  congr 1
  funext
  ring

lemma reflect_move (t : ℝ) : embed reflect * move t = move t * embed reflect := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed_apply,reflect,frameOf,move,Matrix.mul_apply, Fin.sum_univ_two]

lemma period_move (t : ℝ) (f : Signal) :
    period (pull (move t) f) = pull (move t) (period f) := by
  funext x
  simp only [period,periodAt,pull, ← act_mul, ← move_add, add_comm t]

lemma fold_zero_move (t : ℝ) (hg : Seed g) :
    fold 0 (pull (move t) g) = pull (move t) (fold 0 g) := by
  funext x
  change _ = fold 0 g (act (move t) x)
  rw [period_zero (hg.pull _) x, period_move, period_zero hg]
  simp only [pull,← act_mul,reflect_move]

lemma pairing_move (t : ℝ) (hg : Seed g) (f : Signal) :
    pairing 0 (pull (move t) f) (pull (move t) g) = pairing 0 f g := by
  simp only [pairing,fold_star,fold_zero_move t hg]
  exact integral_act _ (fun x => f x * star (fold 0 g x))

lemma Tone.moved (h : Tone n f) (hf : Seed f) (q : ℕ) (t : ℝ) :
    fold q (pull (move t) f) = fold q (wave (n*t) • f) := by
  apply fold_by_period q (hf.pull _) (hf.smul _)
  rw [period_move]
  funext x
  rw [pull,h]
  simp only [period,periodAt,Pi.smul_apply,smul_eq_mul,tsum_mul_left]


lemma wave_half : wave (1/2) ≠ 1 := by
  have h := wave_residue 2 1
  norm_num at h
  rw [h]
  intro he
  apply one_ne_zero (α := ZMod 2)
  apply ZMod.injective_stdAddChar
  rwa [AddChar.map_zero_eq_one]

theorem pairing_orthogonal (hf : Seed f) (hg : Seed g) (hm : Tone m f) (hn : Tone n g)
    (h : m ≠ n) : pairing 0 f g = 0 := by
  let t := (1/2:ℝ) / (m-n:ℝ)
  have ht : wave (m*t) * star (wave (n*t)) = wave (1/2) := by
    have hh : (m-n:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    rw [wave_star,← wave_add, ← sub_eq_add_neg, ← sub_mul]
    unfold t
    rw [mul_div_cancel₀ _ hh]
  have he := pairing_move t hg f
  rw [pairing_left (hf.pull _) (hf.smul _) (hg.pull _) (hm.moved hf 0 t),
    pairing_right (hn.moved hg 0 t),pairing_scale,ht] at he
  by_contra hz
  exact wave_half (mul_right_cancel₀ hz (he.trans (one_mul _).symm))

lemma pairing_zero (hf : Seed f) (hg : Seed g) : pairing 0 f g = groupSum 0 f g := by
  rw [pairing_equation hf hg,tsum_eq_single 0]
  · simp
  intro c hc
  simp [hc]

lemma raw_eq (hf : Seed f) (h : Narrow f) : form (tag 0) f f = raw f := by
  rw [tag_form]
  have he := form_eq_re 0 hf hf
  rw [pairing_zero hf hf,group_zero h h,tag_form] at he
  rw [he,← show (∫ x, (f x * star (f x)).re) = (∫ x, f x * star (f x)).re
    from integral_re (hf.mul hf.conj).integrable]
  simp only [raw,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

variable {α : Type*} {U : Finset α} {v : α → Signal}

lemma form_right_sum (w : ℕ → ℝ) (hf : Seed f) (hv : ∀ i ∈ U, Seed (v i)) :
    form w f (∑ i ∈ U, v i) = ∑ i ∈ U, form w f (v i) := by
  rw [form_swap hf (seed_sum _ hv),form_seed_sum _ _ _ hv hf]
  exact sum_congr rfl fun i hi => form_swap (hv i hi) hf w

lemma narrow_sum (hu : ∀ i ∈ U, Narrow (v i)) : Narrow (∑ i ∈ U, v i) := by
  intro x hx
  by_contra h
  apply hx
  rw [Finset.sum_apply]
  exact sum_eq_zero fun i hi => not_ne_iff.mp fun hv => h (hu i hi x hv)

lemma raw_sum (hv : ∀ i ∈ U, Seed (v i)) (hu : ∀ i ∈ U, Narrow (v i))
    {ω : α → ℤ} (ht : ∀ i ∈ U, Tone (ω i) (v i)) (hi : Set.InjOn ω U) :
    raw (∑ i ∈ U, v i) = ∑ i ∈ U, raw (v i) := by
  have h := seed_sum U hv
  rw [← raw_eq h (narrow_sum hu), form_seed_sum _ _ _ hv h]
  apply sum_congr rfl
  intro i hi'
  rw [form_right_sum _ (hv i hi') hv, sum_eq_single_of_mem i hi',raw_eq (hv _ hi') (hu _ hi')]
  intro j hj hne
  have hneq : ω i ≠ ω j := fun he => hne (hi hj hi' he.symm)
  rw [form_eq_re _ (hv i hi') (hv j hj),
    pairing_orthogonal (hv i hi') (hv j hj) (ht i hi') (ht j hj) hneq]
  rfl

end
end AdjacentPair.Projective

end FileOrbitOrthogonal

section FileOrbitStrip

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {f g : Signal} {r B M : ℝ} {n : ℤ}

structure SupportAt (f : Signal) (r B M : ℝ) : Prop where
  scale : 0 < r
  width : 1 ≤ B
  amp : 0 ≤ M
  meas : Measurable f
  bound : ∀ x, f x ≠ 0 → 1 ≤ area x ∧ area x ≤ B ∧ r/B ≤ x.1 1 ∧ x.1 1 ≤ r*B ∧
    |x.2 1| ≤ r*B ∧ ‖f x‖ ≤ M

def Periodic (f : Signal) := ∀ (j : ℤ) x, f (act (move j) x) = f x
def Vertical (f : Signal) := ∀ (t : ℝ) x, f (act (move t) x) = f x

def trim (f : Signal) : Signal := {x | Strip x}.indicator f

lemma strip_meas : MeasurableSet {x | Strip x} := by
  rw [show {x | Strip x} = {x : Space | 0 < x.1 1} ∩
    {x | 0 ≤ horiz x} ∩ {x | horiz x < 1} by
      ext x; exact ⟨fun h => ⟨⟨h.pos,h.left⟩,h.right⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩]
  unfold horiz
  exact ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

lemma trim_off {x : Space} (h : ¬Strip x) (f : Signal) : trim f x = 0 :=
  Set.indicator_of_notMem h f

lemma trim_on {x : Space} (h : Strip x) (f : Signal) : trim f x = f x :=
  Set.indicator_of_mem h f

lemma trim_narrow (f : Signal) : Narrow (trim f) :=
  fun _ h => Classical.byContradiction fun hn => h (trim_off hn f)

lemma SupportAt.pos (hf : SupportAt f r B M) {x : Space} (hx : f x ≠ 0) : 0 < x.1 1 :=
  lt_of_lt_of_le (div_pos hf.scale (zero_lt_one.trans_le hf.width)) (hf.bound x hx).2.2.1

lemma move_bottom (x : Space) (t : ℝ) :
    (act (move t) x).1 1 = x.1 1 ∧ (act (move t) x).2 1 = x.2 1 := by
  simp [move,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

lemma horiz_move {x : Space} (hx : 0 < x.1 1) (t : ℝ) :
    horiz (act (move t) x) = horiz x + t := by
  unfold horiz
  simp [move,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  field_simp

lemma SupportAt.trimmed (h : SupportAt f r B M) : SupportAt (Projective.trim f) r B M := by
  refine ⟨h.scale,h.width,h.amp,h.meas.indicator strip_meas,?_⟩
  intro x hx
  have ht := trim_on (trim_narrow _ _ hx) f
  rw [ht] at hx ⊢
  exact h.bound x hx


lemma SupportAt.period (h : SupportAt f r B M) (hp : Periodic f) :
    period (trim f) = f := by
  funext x
  rw [Projective.period,periodAt]
  by_cases hx : 0 < x.1 1
  · rw [tsum_eq_single (-⌊horiz x⌋)]
    · rw [mul_one]
      have ht : Strip (act (move ((-⌊horiz x⌋:ℤ):ℝ)) x) := by
        refine ⟨by rwa [(move_bottom _ _).1],?_,?_⟩
        · rw [horiz_move hx, Int.cast_neg]
          linarith [Int.floor_le (horiz x)]
        · rw [horiz_move hx, Int.cast_neg]
          linarith [Int.lt_floor_add_one (horiz x)]
      rw [trim_on ht,hp]
    intro j hj
    rw [mul_one]
    apply trim_off
    intro hs
    have hl := hs.left
    have hu := hs.right
    rw [horiz_move hx] at hl hu
    apply hj
    have hh : ⌊horiz x⌋ = -j := by
      rw [Int.floor_eq_iff,Int.cast_neg]
      constructor <;> linarith
    omega
  have he (j : ℤ) : trim f (act (move (j*1)) x) = 0 := by
    apply trim_off
    intro hs
    exact hx (by simpa only [(move_bottom _ _).1] using hs.pos)
  simp only [he,tsum_zero,show f x = 0 from not_ne_iff.mp fun t => hx (h.pos t)]

lemma SupportAt.shell (h : SupportAt f r B M) (hp : Periodic f) :
    Shell (trim f) r B M :=
  ⟨h.scale,h.width,h.amp,by rw [h.period hp]; exact h.bound⟩

lemma SupportAt.bounds (h : SupportAt f r B M) {x : Space} (hx : f x ≠ 0)
    (ht : Strip x) :
    |x.1 0| ≤ r*B ∧ |x.1 1| ≤ r*B ∧
      |x.2 0 - x.1 0 * x.2 1 / x.1 1| ≤ B^2/r ∧ |x.2 1| ≤ r*B ∧ ‖f x‖ ≤ M := by
  obtain ⟨ha,hb,hl,hu,hd,hv⟩ := h.bound _ hx
  have hi := ht.pos
  have hr := h.scale
  have hB := zero_lt_one.trans_le h.width
  have hu₀ : 0 ≤ x.1 0 := by simpa using (le_div_iff₀ hi).mp ht.left
  have hu₁ := (div_lt_iff₀ hi).mp ht.right
  refine ⟨by rw [abs_of_nonneg hu₀]; linarith,by rwa [abs_of_pos hi],?_,hd,hv⟩
  rw [abs_sub_comm,div_sub' hi.ne',← area,abs_div,abs_of_pos hi,
    abs_of_pos (zero_lt_one.trans_le ha)]
  apply (show area x / x.1 1 ≤ B / (r/B) by gcongr).trans
  exact le_of_eq (by field_simp)

lemma SupportAt.seed (h : SupportAt f r B M) (ht : Narrow f) : Seed f := by
  have hr := h.scale
  have hb := h.width
  refine ⟨h.meas,1+M+r*B+B^2/r,?_,?_⟩
  · have := h.amp
    linarith [show 0 ≤ r*B+B^2/r by positivity]
  intro x hx
  obtain ⟨hu,hv,hw,hd,hh⟩ := h.bounds hx (ht x hx)
  have h₀ : 0 ≤ M := h.amp
  have h₁ : 0 ≤ r*B := by positivity
  have h₂ : 0 ≤ B^2/r := by positivity
  have ht' : |x.1 0 * x.2 1 / x.1 1| ≤ r*B := by
    have hz : |horiz x| ≤ 1 := by rw [abs_of_nonneg (ht x hx).left]; exact (ht x hx).right.le
    rw [mul_div_right_comm,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hd
  have hc := (abs_sub_abs_le_abs_sub (x.2 0) (x.1 0*x.2 1/x.1 1)).trans hw
  refine ⟨(h.bound x hx).1, ?_,by linarith⟩
  intro i
  fin_cases i <;> constructor <;> simp only [Fin.zero_eta,Fin.mk_one] <;> linarith


lemma SupportAt.raw_le (h : SupportAt f r B M) (ht : Narrow f) :
    raw f ≤ 16 * B^5 * r^2 * M^2 := by
  have hr := h.scale
  have hb := h.width
  have hm := h.amp
  have hh (x : Space) (hx : ‖f x‖^2 ≠ 0) :
      |x.1 0| ≤ r*B ∧ |x.1 1| ≤ r*B ∧
      |x.2 0 - x.1 0 * x.2 1 / x.1 1| ≤ B^2/r ∧ |x.2 1| ≤ r*B ∧ ‖‖f x‖^2‖ ≤ M^2 := by
    have hne : f x ≠ 0 := fun he => hx (by simp [he])
    obtain ⟨hu,hv,hw,hd,hh⟩ := h.bounds hne (ht x hne)
    refine ⟨hu,hv,hw,hd,?_⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
  have hb' := (h.seed ht).squared.envelope
    (by positivity) (by positivity) (by positivity) (by positivity) (sq_nonneg _) hh
  apply (le_abs_self (raw f)).trans
  rw [← Real.norm_eq_abs]
  apply hb'.trans
  exact le_of_eq (by field_simp; ring)

def tune (n : ℤ) (f : Signal) : Signal := fun x => wave (n*horiz x) * f x

lemma SupportAt.tuned (h : SupportAt f r B M) (n : ℤ) : SupportAt (tune n f) r B M := by
  have hh : Measurable horiz := by unfold horiz; fun_prop
  refine ⟨h.scale,h.width,h.amp,
    (wave_continuous.measurable.comp (measurable_const.mul hh)).mul h.meas,?_⟩
  intro x hx
  have hv : f x ≠ 0 := fun he => hx (by simp [tune,he])
  simpa only [tune,norm_mul,wave_norm,one_mul] using h.bound x hv

lemma Vertical.tune_shift (hv : Vertical f) (h : SupportAt f r B M) (n : ℤ)
    (t : ℝ) (x : Space) :
    tune n f (act (move t) x) = wave (n*t) * tune n f x := by
  rw [tune,tune,hv]
  by_cases he : f x = 0
  · simp [he]
  rw [horiz_move (h.pos he),mul_add,wave_add]
  ring

lemma Vertical.periodic (hv : Vertical f) (h : SupportAt f r B M) (n : ℤ) :
    Periodic (tune n f) := by
  intro j x
  rw [hv.tune_shift h n, ← Int.cast_mul,wave_int,one_mul]

lemma Vertical.tone (hv : Vertical f) (h : SupportAt f r B M) (n : ℤ) :
    Tone n (trim (tune n f)) := by
  intro t x
  rw [(h.tuned n).period (hv.periodic h n)]
  exact hv.tune_shift h n t x

end
end AdjacentPair.Projective

end FileOrbitStrip

section FileOrbitWeil

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

lemma kl_eq_complete (q : ℕ) [NeZero q] (m n : ℤ) :
    kl q m n = completeKloosterman q (m : ZMod q) n := by
  rw [kl_units,completeKloosterman_eq_sum_units]

lemma kl_weil (q : ℕ) (m n : ℤ) :
    ‖kl q m n‖ ≤ q.divisors.card * Real.sqrt (q.gcd (m.natAbs.gcd n.natAbs)) * Real.sqrt q := by
  by_cases h : q = 0
  · simp [h,kl]
  have : NeZero q := ⟨h⟩
  rw [kl_eq_complete]
  refine completeKloosterman_weil_of_primitive_prime_power ?_ q m n
  intro p k hp a d ht
  by_cases he : p = 2
  · subst p
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using completeKloosterman_two_power_primitive_weil k a d ht
  exact completeKloosterman_odd_prime_power_primitive_weil p k he a d ht

lemma kl_weil_left (q : ℕ) (m n : ℤ) :
    ‖kl q m n‖ ≤ q.divisors.card * Real.sqrt (q.gcd m.natAbs) * Real.sqrt q := by
  apply (kl_weil _ _ _).trans
  by_cases h : q = 0
  · simp [h]
  have hd := Nat.dvd_gcd (Nat.gcd_dvd_left q (m.natAbs.gcd n.natAbs))
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left m.natAbs n.natAbs))
  have hp := Nat.gcd_pos_of_pos_left m.natAbs (Nat.pos_of_ne_zero h)
  gcongr
  exact Nat.le_of_dvd hp hd


end
end AdjacentPair.Projective

end FileOrbitWeil

section FileOrbitDivisor

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


lemma sum_inv_sqrt (n : ℕ) :
    (∑ i ∈ Icc 1 n, (Real.sqrt i)⁻¹) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he (k : ℕ) : Icc 1 k = Ico 1 (k+1) := by ext; simp
    rw [he, sum_Ico_succ_top (by omega : 1 ≤ n+1), ← he]
    have h1 : Real.sqrt n ≤ Real.sqrt (n+1 : ℕ) := by gcongr; omega
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h1)
    have h3 := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
    have h4 := Real.sq_sqrt (show 0 ≤ (↑(n+1:ℕ):ℝ) by positivity)
    apply (add_le_add_left ih _).trans
    rw [← le_sub_iff_add_le',inv_le_iff_one_le_mul₀ (by positivity)]
    push_cast at *
    nlinarith

lemma sum_gap {q d : ℕ} (hq : q ≠ 0) (hd : d ≠ 0) {H : ℝ} (hH : 0 ≤ H)
    (T : Finset ℤ) (hs : ∀ c ∈ T, c ≠ 0 ∧ q*d ∣ c.natAbs ∧ (c.natAbs:ℝ) ≤ H) :
    (∑ c ∈ T, Real.sqrt d / Real.sqrt c.natAbs) ≤ 4 * Real.sqrt H / q := by
  let N := ⌊H/(↑(q*d : ℕ):ℝ)⌋₊
  let j (c : ℤ) := c.natAbs / (q*d)
  have ht (c : ℤ) (hc : c ∈ T) : c.natAbs = q*d*j c :=
    (Nat.mul_div_cancel' (hs c hc).2.1).symm
  have hj (c : ℤ) (hc : c ∈ T) : j c ∈ Icc 1 N := by
    rw [mem_Icc]
    constructor
    · have hh := ht c hc
      have hz : c ≠ 0 := (hs c hc).1
      by_contra! he
      rw [show j c = 0 by omega,mul_zero] at hh
      omega
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity),mul_comm,← Nat.cast_mul, ← ht c hc]
    exact (hs c hc).2.2
  let g : (ℕ × Bool) → ℝ := fun t => (Real.sqrt q)⁻¹ * (Real.sqrt t.1)⁻¹
  let F : ℤ → ℕ × Bool := fun c => (j c,decide (0 ≤ c))
  have hi : Set.InjOn F T := by
    intro a ha b hb he
    have he' : j a = j b := congrArg Prod.fst he
    have he'' : decide (0 ≤ a) = decide (0 ≤ b) := congrArg Prod.snd he
    have ht' := ht a ha
    rw [he',← ht b hb] at ht'
    simp only [decide_eq_decide] at he''
    omega
  have hw (c : ℤ) (hc : c ∈ T) :
      Real.sqrt d / Real.sqrt c.natAbs = g (F c) := by
    rw [ht c hc]
    simp only [g,F,Nat.cast_mul,Real.sqrt_mul (by positivity : 0 ≤ (q:ℝ)),
      Real.sqrt_mul (by positivity : 0 ≤ (q:ℝ)*d)]
    have hh : Real.sqrt d ≠ 0 := by positivity
    rw [div_eq_mul_inv,mul_inv,mul_inv]
    field_simp
  apply (sum_congr rfl hw).le.trans
  rw [← sum_image hi]
  apply le_trans (b := ∑ t ∈ Icc 1 N ×ˢ (univ : Finset Bool), g t)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => by unfold g; positivity)
    exact image_subset_iff.mpr fun c hc => mem_product.mpr ⟨hj _ hc,mem_univ _⟩
  rw [sum_product]
  simp only [g, sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_inv_sqrt N)
    (by positivity : 0 ≤ (Real.sqrt q)⁻¹)) (by norm_num : (0:ℝ) ≤ 2)).trans
  have hN : (N:ℝ) ≤ H/q := by
    apply (Nat.floor_le (by positivity : 0 ≤ H/(↑(q*d : ℕ):ℝ))).trans
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)
    rw [Nat.cast_mul]
    exact div_le_div_of_nonneg_left hH (by positivity) (le_mul_of_one_le_right (by positivity) hd')
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ (Real.sqrt q)⁻¹)) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Real.sqrt_div hH]
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring


def ratioWeight (m : ℕ) (c : ℤ) := Real.sqrt (c.natAbs.gcd m) / Real.sqrt c.natAbs

lemma sum_ratio {q m : ℕ} (hq : q ≠ 0) (hm : m ≠ 0) (hc : q.Coprime m)
    {H : ℝ} (hH : 0 ≤ H) (T : Finset ℤ)
    (hs : ∀ c ∈ T, c ≠ 0 ∧ q ∣ c.natAbs ∧ (c.natAbs:ℝ) ≤ H) :
    (∑ c ∈ T, ratioWeight m c) ≤ m.divisors.card * (4 * Real.sqrt H / q) := by
  let g (c : ℤ) := c.natAbs.gcd m
  have hv (c : ℤ) (_ : c ∈ T) : g c ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm⟩
  rw [← sum_fiberwise_of_maps_to hv,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  let U := T.filter (fun c => g c = d)
  have hx (c) (h : c ∈ U) : ratioWeight m c = Real.sqrt d / Real.sqrt c.natAbs := by
    rw [ratioWeight, ← (mem_filter.mp h).2]
  apply (sum_congr rfl hx).le.trans
  apply sum_gap hq (Nat.pos_of_mem_divisors hd).ne' hH
  intro c h
  obtain ⟨hc',rfl⟩ := mem_filter.mp h
  obtain ⟨hz,hq',ht⟩ := hs c hc'
  exact ⟨hz,(hc.of_dvd_right (Nat.gcd_dvd_right _ _)).mul_dvd_of_dvd_of_dvd hq'
    (Nat.gcd_dvd_left _ _),ht⟩

lemma abs_cast_natAbs (c : ℤ) : (c.natAbs:ℝ) = |(c:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

lemma kl_ratio {L : ℝ} {c : ℤ} (hc : c ≠ 0) (m n : ℤ)
    (hl : (c.natAbs.divisors.card:ℝ) ≤ L) :
    ‖kl c.natAbs (c.sign*m) (c.sign*n)‖ / |(c:ℝ)| ≤ L * ratioWeight m.natAbs c := by
  have h : (c.sign*m).natAbs = m.natAbs := by
    rcases hc.lt_or_gt with h|h
    · simp [Int.sign_eq_neg_one_of_neg h]
    simp [Int.sign_eq_one_of_pos h]
  have hw := kl_weil_left c.natAbs (c.sign*m) (c.sign*n)
  rw [h] at hw
  have hc' : 0 < (c.natAbs:ℝ) := by exact_mod_cast (by omega : 0 < c.natAbs)
  rw [← abs_cast_natAbs,div_le_iff₀ hc',ratioWeight]
  apply hw.trans
  rw [mul_assoc L, div_mul_eq_mul_div, mul_div_assoc]
  have he : (c.natAbs:ℝ) / Real.sqrt c.natAbs = Real.sqrt c.natAbs := by
    rw [div_eq_iff (by positivity), ← sq,Real.sq_sqrt hc'.le]
  rw [he,← mul_assoc]
  gcongr

end
end AdjacentPair.Projective

end FileOrbitDivisor

section FileOrbitModuli

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {f g : Signal} {B M N r s H L : ℝ} {q : ℕ} {m n c : ℤ}

def moduli (q : ℕ) (H : ℝ) : Finset ℤ :=
  (Icc (-⌊H⌋) ⌊H⌋).filter fun c => (q:ℤ) ∣ c

lemma mem_moduli : c ∈ moduli q H ↔ (c.natAbs:ℝ) ≤ H ∧ q ∣ c.natAbs := by
  rw [moduli,mem_filter,mem_Icc, ← abs_le,Int.le_floor,Int.cast_abs,abs_cast_natAbs,
    Int.natCast_dvd]

lemma shell_equation (h : Shell f r B M) (k : Shell g s B N)
    (hf : Seed f) (hg : Seed g) (hm : Tone m f) (hn : Tone n g)
    (hH : 2*B^2*r*s ≤ H) (q : ℕ) :
    pairing q f g = ∑ c ∈ moduli q H, groupSum c f g := by
  rw [pairing_equation hf hg, tsum_eq_sum (s := moduli q H)]
  · exact sum_congr rfl fun c hc => ite_eq_left (mem_filter.mp hc).2
  intro c hc
  by_cases hv : (q:ℤ) ∣ c
  · rw [ite_eq_left hv]
    apply h.zero_high k hf hg hm hn
    by_contra! ht
    exact hc (mem_moduli.mpr ⟨by rw [abs_cast_natAbs];exact ht.trans hH,
      Int.natCast_dvd.mp hv⟩)
  exact ite_eq_right hv

lemma shell_off {t : ℕ} (htq : t ∣ q) (h : Shell f r B M) (k : Shell g s B N)
    (hf : Seed f) (hg : Seed g) (hm : Tone m f) (hn : Tone n g)
    (hH : 2*B^2*r*s ≤ H) (hq : t ≠ 0) (hm0 : m ≠ 0) (hqm : t.Coprime m.natAbs)
    (hL : 0 ≤ L) (hτ : ∀ d : ℕ, (d:ℝ) ≤ H → (d.divisors.card:ℝ) ≤ L) :
    ‖pairing q f g - groupSum 0 f g‖ ≤
      16 * B^5 * M * N * r * s * L * (m.natAbs.divisors.card * (4 * Real.sqrt H / t)) := by
  have hr := h.scale
  have hs := k.scale
  have hb := h.width
  have ha := h.amp
  have he := k.amp
  have hh : 0 ≤ H := le_trans (by positivity) hH
  have hz : 0 ∈ moduli q H := mem_moduli.mpr (by simp [hh])
  rw [shell_equation h k hf hg hm hn hH q,← sum_erase_eq_sub hz]
  let T := (moduli q H).erase 0
  have ht (c : ℤ) (hc : c ∈ T) : c ≠ 0 ∧ t ∣ c.natAbs ∧ (c.natAbs:ℝ) ≤ H :=
    ⟨(mem_erase.mp hc).1,dvd_trans htq (mem_moduli.mp (mem_erase.mp hc).2).2,
      (mem_moduli.mp (mem_erase.mp hc).2).1⟩
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_ratio hq (Int.natAbs_ne_zero.mpr hm0) hqm hh T ht) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro c hc
  obtain ⟨hc',-,hcH⟩ := ht c hc
  rw [group_tone hc' hf hg hm hn,norm_mul]
  apply (mul_le_mul_of_nonneg_left
    (h.arch_bound k hc' (arch_seed hc' hf hg hm hn)) (norm_nonneg _)).trans
  rw [← mul_div_assoc, mul_comm (‖_‖),mul_div_assoc,mul_assoc _ L]
  exact mul_le_mul_of_nonneg_left (kl_ratio hc' m n (hτ _ hcH)) (by positivity)


end
end AdjacentPair.Projective

end FileOrbitModuli

section FileOrbitPacket

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {f g : Signal} {B M N r s H L : ℝ} {q : ℕ} {m n c : ℤ}

def note (m : ℤ) (f : Signal) := trim (tune m f)

lemma SupportAt.note (h : SupportAt f r B M) (m : ℤ) : Seed (Projective.note m f) :=
  (h.tuned m).trimmed.seed (trim_narrow _)

lemma Vertical.note_period (h : Vertical f) (hf : SupportAt f r B M) (m : ℤ) :
    period (note m f) = tune m f := (hf.tuned _).period (h.periodic hf _)

lemma Vertical.shell (h : Vertical f) (hf : SupportAt f r B M) (m : ℤ) :
    Shell (note m f) r B M := (hf.tuned _).shell (h.periodic hf _)

lemma zero_form_note (h : SupportAt f r B M) (m : ℤ) :
    form (tag 0) (note m f) (note m f) ≤ 16 * B^5 * r^2 * M^2 := by
  rw [raw_eq (h.note _) (trim_narrow _)]
  exact (h.tuned m).trimmed.raw_le (trim_narrow _)

lemma form_note (h : SupportAt f r B M) (k : SupportAt g s B N)
    (hf : Vertical f) (hg : Vertical g)
    (hH : 2*B^2*r*s ≤ H) (hq : q ≠ 0) (hm0 : m ≠ 0) (hqm : q.Coprime m.natAbs)
    (hL : 0 ≤ L) (hτ : ∀ d : ℕ, (d:ℝ) ≤ H → (d.divisors.card:ℝ) ≤ L) (n : ℤ) :
    |form (tag q) (note m f) (note n g) - form (tag 0) (note m f) (note n g)| ≤
      16 * B^5 * M * N * r * s * L * (m.natAbs.divisors.card * (4 * Real.sqrt H / q)) := by
  rw [form_eq_re _ (h.note _) (k.note _),form_eq_re _ (h.note _) (k.note _),
    pairing_zero (h.note _) (k.note _), ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (shell_off (dvd_refl q) (hf.shell h _) (hg.shell k _) (h.note _) (k.note _)
      (hf.tone h _) (hg.tone k _) hH hq hm0 hqm hL hτ)

def packet (U : Finset ℤ) (F : ℤ → Signal) : Signal := ∑ n ∈ U, note n (F n)

structure Packet (U : Finset ℤ) (F : ℤ → Signal) (r B : ℝ) (w : ℤ → ℝ) : Prop where
  radius : 0 < r
  width : 1 ≤ B
  support : ∀ i ∈ U, SupportAt (F i) r B (w i)
  vertical : ∀ i ∈ U, Vertical (F i)

variable {U : Finset ℤ} {F : ℤ → Signal} {w : ℤ → ℝ}

lemma Packet.seed (h : Packet U F r B w) : Seed (packet U F) :=
  seed_sum _ fun _ hi => (h.support _ hi).note _

lemma packet_narrow (U : Finset ℤ) (F : ℤ → Signal) : Narrow (packet U F) :=
  narrow_sum fun _ _ => trim_narrow _

lemma Packet.raw_le (h : Packet U F r B w) :
    raw (packet U F) ≤ 16 * B^5 * r^2 * ∑ i ∈ U, (w i)^2 := by
  rw [packet,raw_sum (ω := id) (fun i hi => (h.support i hi).note i)
    (fun i _ => trim_narrow _) (fun i hi => (h.vertical i hi).tone (h.support i hi) i)
    (Set.injOn_id _),mul_sum]
  exact sum_le_sum fun i hi => ((h.support i hi).tuned i).trimmed.raw_le (trim_narrow _)


lemma Packet.expansion (h : Packet U F r B w) (W : ℕ → ℝ) :
    form W (packet U F) (packet U F) =
      ∑ i ∈ U, ∑ j ∈ U, form W (note i (F i)) (note j (F j)) := by
  have hv : ∀ i ∈ U, Seed (note i (F i)) := fun i hi => (h.support i hi).note _
  rw [packet,form_seed_sum _ _ _ hv (seed_sum _ hv)]
  exact sum_congr rfl fun i hi => form_right_sum W (hv _ hi) hv

def Admissible (q : ℕ) (U : Finset ℤ) :=
  ∀ m ∈ U, m ≠ 0 ∧ q.Coprime m.natAbs

lemma Admissible.dvd (h : Admissible q U) {d : ℕ} (hd : d ∣ q) : Admissible d U :=
  fun m hm => ⟨(h m hm).1,(h m hm).2.of_dvd_left hd⟩

lemma Packet.weight_nn (h : Packet U F r B w) (i : ℤ) (hi : i ∈ U) :
    0 ≤ w i := (h.support i hi).amp

lemma Packet.full (h : Packet U F r B w) (hq : q ≠ 0) (ha : Admissible q U)
    (hH : 2*B^2*r*r ≤ H)
    (hL : 0 ≤ L) (hτ : ∀ d : ℕ, (d:ℝ) ≤ H → (d.divisors.card:ℝ) ≤ L)
    (hτ' : ∀ i ∈ U, (i.natAbs.divisors.card:ℝ) ≤ L) :
    form (tag q) (packet U F) (packet U F) ≤
      16 * B^5 * r^2 * (∑ i ∈ U, (w i)^2) +
      (16 * B^5 * r^2 * L^2 * (4*Real.sqrt H / q)) * (∑ i ∈ U, w i)^2 := by
  have hr := h.radius
  have hb := h.width
  apply le_trans _ (add_le_add_left h.raw_le _)
  rw [← raw_eq h.seed (packet_narrow _ _), ← sub_le_iff_le_add',
    h.expansion (tag q),h.expansion (tag 0), ← sum_sub_distrib,sq (∑ i ∈ U, w i),
    ← mul_assoc _ (∑ i ∈ U, w i),mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_sub_distrib, mul_sum, sum_mul]
  apply sum_le_sum
  intro j hj
  have hi' := h.weight_nn i hi
  have hj' := h.weight_nn j hj
  apply (le_abs_self _).trans
  apply (form_note (h.support i hi) (h.support j hj) (h.vertical i hi) (h.vertical j hj)
    hH hq (ha i hi).1 (ha i hi).2 hL hτ j).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hτ' i hi) (by positivity : 0 ≤ 4*Real.sqrt H/q))
    (by positivity)).trans
  exact le_of_eq (by ring)

end
end AdjacentPair.Projective

end FileOrbitPacket

section FileOrbitWindow

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

def aperture (r : ℝ) (x : Space) :=
  x.1 1 ∈ Set.Icc r (2*r) ∧ x.2 1 ∈ Set.Icc 0 (r/100) ∧
    area x ∈ Set.Icc 1 (1 + x.1 1/r)

lemma integral_gate (l u : ℝ) (h : l ≤ u) (C : ℂ) :
    (∫ x : ℝ, if x ∈ Set.Icc l u then C else 0) = ↑(u-l) * C := by
  rw [← show (Set.Icc l u).indicator (fun _ => C) =
    (fun x => if x ∈ Set.Icc l u then C else 0) by funext x; simp only [Set.indicator_apply],
    integral_indicator measurableSet_Icc, setIntegral_const,Measure.real,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h), Complex.real_smul]


variable {r s k : ℝ} {Z : Signal}

lemma aperture_inner (hr : 0 < r) (C : ℂ) (a b d : ℝ) :
    (∫ e : ℝ, if aperture r (points a b,points e d) then C else 0) =
      if b ∈ Set.Icc r (2*r) ∧ d ∈ Set.Icc 0 (r/100) then (↑r)⁻¹ * C else 0 := by
  by_cases h : b ∈ Set.Icc r (2*r) ∧ d ∈ Set.Icc 0 (r/100)
  · rw [ite_eq_left h]
    have hb : 0 < b := hr.trans_le h.1.1
    let l := (a*d-1-b/r)/b
    let u := (a*d-1)/b
    have hlu : u-l = r⁻¹ := by dsimp [l,u]; field_simp; ring
    have hle : l ≤ u := sub_nonneg.mp (hlu.symm ▸ inv_nonneg.mpr hr.le)
    have he (e : ℝ) : aperture r (points a b,points e d) ↔ e ∈ Set.Icc l u := by
      change (b ∈ Set.Icc r (2*r) ∧ d ∈ Set.Icc 0 (r/100) ∧
          a*d - b*e ∈ Set.Icc 1 (1+b/r)) ↔ l ≤ e ∧ e ≤ u
      rw [and_iff_right h.1,and_iff_right h.2,Set.mem_Icc]
      dsimp [l,u]
      rw [div_le_iff₀ hb, le_div_iff₀ hb]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp_rw [he]
    rw [integral_gate l u hle,hlu,Complex.ofReal_inv]
  · have he (e : ℝ) : ¬aperture r (points a b,points e d) :=
      fun ht => h ⟨ht.1,ht.2.1⟩
    rw [ite_eq_right h]
    simp [he]


lemma aperture_middle (hr : 0 < r) (C : ℂ) (a : ℝ) :
    (∫ b : ℝ, ∫ d : ℝ, ∫ e : ℝ,
      if aperture r (points a b,points e d) then C else 0) = (r:ℂ)/100 * C := by
  simp_rw [aperture_inner hr C a]
  have he (b : ℝ) :
      (∫ d : ℝ, if b ∈ Set.Icc r (2*r) ∧ d ∈ Set.Icc 0 (r/100) then (↑r)⁻¹ * C else 0) =
        if b ∈ Set.Icc r (2*r) then C/100 else 0 := by
    by_cases h : b ∈ Set.Icc r (2*r)
    · simp only [h,true_and,ite_true]
      rw [integral_gate _ _ (by positivity)]
      push_cast
      have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      field_simp
      ring
    simp only [h,false_and,ite_false,integral_zero]
  simp_rw [he]
  rw [integral_gate _ _ (by linarith)]
  push_cast
  ring

theorem aperture_mass (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
    (hZ : Seed Z) (C : ℂ) (η : ℝ → ℂ)
    (hz : ∀ x, Z x = if aperture r x then C * η (-k*x.1 0/s) else 0) :
    (∫ x, Z x) = r*s/(100*(k:ℂ)) * C * ∫ v, η v := by
  rw [hZ.coordinates]
  simp_rw [hz, show ∀ a b : ℝ, points a b 0 = a from fun _ _ => rfl,
    aperture_middle hr, show ∀ a : ℝ, -k*a/s = (-k/s)*a from fun _ => by ring,
    integral_const_mul]
  rw [Measure.integral_comp_mul_left,abs_inv,abs_div,abs_neg,abs_of_pos hk,
    abs_of_pos hs,inv_div,Complex.real_smul]
  push_cast
  ring


lemma aperture_meas (r : ℝ) : MeasurableSet {x | aperture r x} := by
  unfold aperture
  simp only [Set.mem_Icc,area,Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le <;> fun_prop

lemma aperture.bounds (hr : 0 < r) {x : Space} (h : aperture r x) :
    1 ≤ area x ∧ area x ≤ 3 ∧ 1 ≤ x.1 1/r ∧ x.1 1/r ≤ 2 ∧
    0 ≤ x.2 1/r ∧ x.2 1/r ≤ 1/100 := by
  have h₁ := (div_le_iff₀ hr).mpr h.1.2
  exact ⟨h.2.2.1,by linarith [h.2.2.2],(one_le_div hr).mpr h.1.1,h₁,
    div_nonneg h.2.1.1 hr.le,(div_le_iff₀ hr).mpr (by linarith [h.2.1.2])⟩

def window (r s k : ℝ) (η : ℝ → ℂ) : Signal :=
  fun x => if aperture r x then η (-k*x.1 0/s) else 0

lemma window_seed (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
    {η : ℝ → ℂ} (hη : Measurable η) {M : ℝ}
    (hb : ∀ y, η y ≠ 0 → y ∈ Set.Icc 1 2 ∧ ‖η y‖ ≤ M) :
    Seed (window r s k η) := by
  refine ⟨Measurable.ite (aperture_meas r) (hη.comp (by fun_prop)) measurable_const,
    max (max 1 M) (max (2*r) (max (2*s/k) ((2*s*r/k+3)/r))),
    le_max_of_le_left (le_max_left _ _),?_⟩
  intro x hx
  have h : aperture r x := by by_contra hn; simp [window,hn] at hx
  rw [window,ite_eq_left h] at hx ⊢
  obtain ⟨⟨ha,hb'⟩,hc⟩ := hb _ hx
  obtain ⟨hd,he,_⟩ := h.bounds hr
  rw [le_div_iff₀ hs] at ha
  rw [div_le_iff₀ hs] at hb'
  have h₀ : |x.1 0| ≤ 2*s/k := by
    rw [le_div_iff₀ hk,← abs_of_pos hk,← abs_mul]
    exact abs_le.mpr ⟨by linarith [abs_of_pos hk], by linarith [abs_of_pos hk]⟩
  have h₁ : |x.2 1| ≤ r := by
    rw [abs_of_nonneg h.2.1.1]; linarith [h.2.1.2]
  have h₂ : |x.2 0| ≤ (2*s*r/k+3)/r := by
    rw [le_div_iff₀ hr]
    apply le_trans (mul_le_mul_of_nonneg_left h.1.1 (abs_nonneg _))
    have h₃ : |x.2 0| * x.1 1 = |x.1 0*x.2 1-area x| := by
      rw [show x.1 0*x.2 1-area x = x.1 1*x.2 0 by unfold area;ring,
        abs_mul,abs_of_pos (hr.trans_le h.1.1),mul_comm]
    rw [h₃]
    apply le_trans (abs_sub _ _)
    rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hd)]
    rw [mul_div_right_comm (2*s) r k]
    exact add_le_add (mul_le_mul h₀ h₁ (abs_nonneg _) (by positivity)) he
  refine ⟨hd,?_,le_max_of_le_left (le_max_of_le_right hc)⟩
  intro i
  fin_cases i
  · exact ⟨le_max_of_le_right (le_max_of_le_right (le_max_of_le_left h₀)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right h₂))⟩
  exact ⟨le_max_of_le_right (le_max_of_le_left
    (by change |x.1 1| ≤ _; rw [abs_of_pos (hr.trans_le h.1.1)];exact h.1.2)),
    le_max_of_le_right (le_max_of_le_left (h₁.trans (by linarith)))⟩


structure BumpPair (η ζ : ℝ → ℂ) (M : ℝ) : Prop where
  pos : 1 ≤ M
  meas : Measurable η
  mask : Measurable ζ
  size : ∀ v, η v ≠ 0 → v ∈ Set.Icc 1 2 ∧ ‖η v‖ ≤ M
  cover : ∀ w, w ∈ Set.Icc (1/8) 194 → ζ w = 1
  edge : ∀ w, ζ w ≠ 0 → w ∈ Set.Icc (1/16) 200 ∧ ‖ζ w‖ ≤ 1
  mass : (∫ v, η v) = 1

variable {η ζ : ℝ → ℂ} {M : ℝ}

theorem BumpPair.integral (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
    (C : ℂ) : (∫ x, C * window r s k η x) = r*s/(100*(k:ℂ)) * C := by
  have hZ := window_seed hr hs hk h.meas h.size
  rw [integral_const_mul,aperture_mass hr hs hk hZ 1 η (by simp [window]), h.mass]
  ring


end
end AdjacentPair.Projective

end FileOrbitWindow

section FileOrbitRate

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


structure Gauge where
  size : ℕ → ℝ
  grow : Tendsto size atTop atTop

instance : CoeFun Gauge (fun _ => ℕ → ℝ) := ⟨Gauge.size⟩

structure Slow (X : Gauge) (b : ℕ → ℝ) : Prop where
  large : ∀ᶠ i in atTop, 1 ≤ b i
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, b i ≤ (X i)^ε

variable {X : Gauge} {a b d : ℕ → ℝ}

lemma Gauge.large (X : Gauge) : ∀ᶠ i in atTop, 1 ≤ X i := X.grow.eventually (eventually_ge_atTop _)

lemma Gauge.power (X : Gauge) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ i in atTop, C ≤ (X i)^ε :=
  ((tendsto_rpow_atTop hε).comp X.grow).eventually (eventually_ge_atTop _)

lemma slow_const (X : Gauge) {C : ℝ} (h : 1 ≤ C) : Slow X (fun _ => C) :=
  ⟨Eventually.of_forall fun _ => h,fun _ he => X.power he C⟩

lemma Slow.between (ha : Slow X a) (hb : ∀ᶠ i in atTop, 1 ≤ b i ∧ b i ≤ a i) :
    Slow X b := by
  refine ⟨hb.mono fun _ h => h.1,fun ε hε => ?_⟩
  filter_upwards [hb,ha.small ε hε] with i hi ht using hi.2.trans ht

lemma Slow.pos (ha : Slow X a) : ∀ᶠ i in atTop, 0 < a i :=
  ha.large.mono fun _ h => zero_lt_one.trans_le h

lemma Slow.mul (ha : Slow X a) (hb : Slow X b) : Slow X (fun i => a i * b i) := by
  constructor
  · filter_upwards [ha.large,hb.large] with i hi hj using one_le_mul_of_one_le_of_one_le hi hj
  intro ε hε
  filter_upwards [X.large,ha.pos,hb.pos,ha.small _ (half_pos hε),hb.small _ (half_pos hε)]
      with i hx hi hj hp hq
  apply (mul_le_mul hp hq hj.le (hi.le.trans hp)).trans_eq
  rw [← Real.rpow_add (zero_lt_one.trans_le hx),add_halves]


lemma Slow.add (ha : Slow X a) (hb : Slow X b) : Slow X (fun i => a i + b i) := by
  apply ((slow_const X (show (1:ℝ) ≤ 2 by norm_num)).mul (ha.mul hb)).between
  filter_upwards [ha.large,hb.large] with i hi hj
  constructor
  · linarith
  nlinarith

lemma Slow.pow (ha : Slow X a) (k : ℕ) : Slow X (fun i => a i ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using slow_const X (le_refl 1)
  | succ k ih => simpa only [pow_succ] using ih.mul ha

lemma Slow.ceiling (ha : Slow X a) : Slow X (fun i => (⌈a i⌉₊:ℝ)) := by
  apply (ha.add (slow_const X le_rfl)).between
  filter_upwards [ha.large] with i hi
  exact ⟨hi.trans (Nat.le_ceil _),(Nat.ceil_lt_add_one (by linarith)).le⟩

lemma higher_order {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ i in atTop, P i k) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ᶠ i in atTop, P i (n i) := by
  let n (i : ℕ) := Nat.findGreatest (P i) i
  refine ⟨n,tendsto_atTop.2 (fun k => ?_),?_⟩
  · filter_upwards [eventually_ge_atTop k,h k] with i hi hp using Nat.le_findGreatest hi hp
  filter_upwards [h 0] with i hi using Nat.findGreatest_spec (Nat.zero_le i) hi

def vanishing (n : ℕ) : ℝ := 1/(n+1:ℝ)

lemma vanishing_pos (n : ℕ) : 0 < vanishing n := by unfold vanishing; positivity

lemma vanishing_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, vanishing n ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop k] with n hn
  unfold vanishing
  rw [div_le_iff₀ (by positivity)]
  have ht : (k:ℝ) ≤ n := by exact_mod_cast hn
  exact (by rw [mul_comm];exact (div_le_iff₀ hε).mp (by linarith))

lemma slow_diagonal (X : Gauge) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Slow X (fun i => (X i)^(vanishing (n i))) := by
  constructor
  · filter_upwards [X.large] with i hi using Real.one_le_rpow hi (vanishing_pos _).le
  intro ε hε
  filter_upwards [X.large, hn.eventually (vanishing_small hε)] with i hi ht
  exact Real.rpow_le_rpow_of_exponent_le hi ht

lemma slow_choice (X : Gauge) {P : ℕ → ℝ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, P i ((X i)^ε)) :
    ∃ b : ℕ → ℝ, Slow X b ∧ ∀ᶠ i in atTop, P i (b i) := by
  obtain ⟨n,hn,h'⟩ := higher_order
    (P := fun i k => P i ((X i)^(vanishing k))) (fun k => h _ (vanishing_pos k))
  exact ⟨_,slow_diagonal X hn,h'⟩

lemma slow_envelope (X : Gauge) {w : ℕ → ℕ → ℝ}
    (h : ∀ k, Slow X (w k)) :
    ∃ b : ℕ → ℝ, Slow X b ∧ ∀ k, ∀ᶠ i in atTop, w k i ≤ b i := by
  have ht (k : ℕ) : ∀ᶠ i in atTop, ∀ j ≤ k, w j i ≤ (X i)^(vanishing k) := by
    change ∀ᶠ i in atTop, ∀ j ∈ Set.Iic k, w j i ≤ (X i)^(vanishing k)
    rw [Filter.eventually_all_finite (Set.finite_Iic k)]
    exact fun j _ => (h j).small _ (vanishing_pos k)
  obtain ⟨n,hn,h'⟩ := higher_order ht
  refine ⟨_,slow_diagonal X hn,fun k => ?_⟩
  filter_upwards [h',hn.eventually (eventually_ge_atTop k)] with i hi hk using hi k hk


end
end AdjacentPair.Projective

end FileOrbitRate

section FileOrbitJet

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Jet (k : ℕ) (f : ℝ → E) (x B : ℝ) : Prop where
  smooth : ContDiff ℝ k f
  bound : ∀ j : ℕ, j ≤ k → ‖iteratedDeriv j f x‖ ≤ B

variable {x A B C : ℝ} {k j : ℕ} {f g : ℝ → E}

lemma Jet.cost (h : Jet k f x B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound 0 (Nat.zero_le k))

lemma Jet.value (h : Jet k f x B) : ‖f x‖ ≤ B := by simpa using h.bound 0 (Nat.zero_le _)

lemma Jet.raise (h : Jet k f x A) (ha : A ≤ B) : Jet k f x B :=
  ⟨h.smooth,fun _ hj => (h.bound _ hj).trans ha⟩

lemma Jet.lower (h : Jet k f x B) (hj : j ≤ k) : Jet j f x B :=
  ⟨h.smooth.of_le (by exact_mod_cast hj),fun _ hi => h.bound _ (hi.trans hj)⟩

lemma Jet.atPoint (h : Jet k f x B) (hj : j ≤ k) : ContDiffAt ℝ j f x :=
  (h.lower hj).smooth.contDiffAt

lemma jet_const {a : E} (k : ℕ) (x : ℝ) (h : ‖a‖ ≤ B) :
    Jet k (fun _ => a) x B := by
  refine ⟨contDiff_const,fun j _ => ?_⟩
  rw [iteratedDeriv_const]
  split
  · exact h
  · simpa using (norm_nonneg _).trans h

lemma jet_id (k : ℕ) (h : |x| ≤ B) (hb : 1 ≤ B) : Jet k (fun t => t) x B := by
  refine ⟨contDiff_id,fun j _ => ?_⟩
  rw [iteratedDeriv_fun_id]
  split_ifs <;> simp [Real.norm_eq_abs,h,hb,zero_le_one.trans hb]

lemma Jet.add (h : Jet k f x A) (u : Jet k g x B) :
    Jet k (fun z => f z + g z) x (A + B) := by
  refine ⟨h.smooth.add u.smooth,fun j hj => ?_⟩
  rw [iteratedDeriv_fun_add (h.atPoint hj) (u.atPoint hj)]
  exact (norm_add_le _ _).trans (add_le_add (h.bound _ hj) (u.bound _ hj))

lemma Jet.sub (h : Jet k f x A) (u : Jet k g x B) :
    Jet k (fun z => f z - g z) x (A + B) := by
  refine ⟨h.smooth.sub u.smooth,fun j hj => ?_⟩
  rw [iteratedDeriv_fun_sub (h.atPoint hj) (u.atPoint hj)]
  exact (norm_sub_le _ _).trans (add_le_add (h.bound _ hj) (u.bound _ hj))


lemma Jet.comp {u : ℝ → ℝ} (h : Jet k f (u x) B) (hu : Jet k u x A)
    (ha : 1 ≤ A) : Jet k (fun z => f (u z)) x (k.factorial * B * A^k) := by
  have hb := h.cost
  refine ⟨h.smooth.comp hu.smooth,fun j hj => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply (norm_iteratedFDeriv_comp_le h.smooth hu.smooth (n := j)
    (C := B) (D := A) (by exact_mod_cast hj) x ?_ ?_).trans
  · gcongr
  · intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact h.bound i (hi.trans hj)
  intro i hi h'
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hu.bound i (h'.trans hj)).trans (le_self_pow₀ ha (by omega))

lemma jet_sum {α : Type*} (s : Finset α) {F : α → ℝ → E} {w : α → ℝ}
    (h : ∀ i ∈ s, Jet k (F i) x (w i)) :
    Jet k (fun z => ∑ i ∈ s, F i z) x (∑ i ∈ s, w i) := by
  refine ⟨ContDiff.sum (fun i hi => (h i hi).smooth),fun j hj => ?_⟩
  rw [iteratedDeriv_fun_sum (fun i hi => (h i hi).atPoint hj)]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun i hi => (h i hi).bound j hj))

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {v w : ℝ → R}

lemma Jet.mul (h : Jet k v x A) (u : Jet k w x B) :
    Jet k (fun z => v z * w z) x (2^k*A*B) := by
  have ha := h.cost
  have hb := u.cost
  refine ⟨h.smooth.mul u.smooth,fun j hj => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply (norm_iteratedFDeriv_mul_le h.smooth u.smooth x (by exact_mod_cast hj)).trans
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i:ℝ)*A*B := by
      apply sum_le_sum
      intro i hi
      have h₁ := h.bound i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj)
      have h₂ := u.bound (j-i) ((Nat.sub_le j i).trans hj)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      gcongr
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      gcongr
      norm_num


lemma Jet.const_mul (h : Jet k v x A) {c : R} (hc : ‖c‖ ≤ B) :
    Jet k (fun z => c * v z) x (B*A) := by
  refine ⟨contDiff_const.mul h.smooth,fun j hj => ?_⟩
  rw [iteratedDeriv_const_mul c (h.atPoint hj)]
  exact (norm_mul_le _ _).trans (mul_le_mul hc (h.bound j hj) (norm_nonneg _)
    ((norm_nonneg _).trans hc))

lemma Jet.mul_const {S : Type*} [NormedDivisionRing S] [NormedAlgebra ℝ S]
    {v : ℝ → S} (h : Jet k v x A) {c : S} (hc : ‖c‖ ≤ B) :
    Jet k (fun z => v z * c) x (A*B) := by
  refine ⟨h.smooth.mul contDiff_const,fun j hj => ?_⟩
  rw [iteratedDeriv_mul_const_field v c]
  exact (norm_mul_le _ _).trans (mul_le_mul (h.bound j hj) hc (norm_nonneg _) h.cost)

lemma Jet.congr (h : Jet k f x A) (hg : ContDiff ℝ k g)
    (he : f =ᶠ[nhds x] g) : Jet k g x A := by
  refine ⟨hg,fun j hj => ?_⟩
  rw [← he.iteratedDeriv_eq j]
  exact h.bound j hj


end
end AdjacentPair.Projective

end FileOrbitJet

section FileOrbitSafeInv

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


def invGuard : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩

def safeInv (x : ℝ) := x/(x^2 + invGuard x)

lemma safeInv_eq {z : ℝ} (hz : 1/4 ≤ |z|) : safeInv z = z⁻¹ := by
  have hn : z ≠ 0 := abs_pos.mp (by linarith)
  rw [safeInv,invGuard.zero_of_le_dist (by simpa [Real.dist_eq,invGuard] using hz)]
  field_simp
  ring

lemma safeInv_smooth (k : ℕ) : ContDiff ℝ k safeInv := by
  have h (x : ℝ) : x^2 + invGuard x ≠ 0 := by
    rcases eq_or_ne x 0 with rfl|hx
    · rw [invGuard.one_of_mem_closedBall (Metric.mem_closedBall_self invGuard.rIn_pos.le)]
      simp
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) invGuard.nonneg).ne'
  exact contDiff_id.div ((contDiff_id.pow 2).add invGuard.contDiff) h


lemma jet_of_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (k : ℕ) (h : ContDiff ℝ k f) (hb : ∀ i ≤ k, ∃ C : ℝ, ∀ x, ‖iteratedDeriv i f x‖ ≤ C) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, Jet k f x C := by
  induction k with
  | zero =>
    obtain ⟨C,hC⟩ := hb 0 le_rfl
    exact ⟨max 1 C,le_max_left _ _,fun x => ⟨h,fun j hj => by
      rw [Nat.eq_zero_of_le_zero hj]; exact le_max_of_le_right (hC x)⟩⟩
  | succ k ih =>
    obtain ⟨A,ha,ha'⟩ := ih (h.of_le (by exact_mod_cast Nat.le_succ k))
      (fun i hi => hb i (hi.trans (Nat.le_succ k)))
    obtain ⟨B,hB⟩ := hb _ le_rfl
    refine ⟨max A B,le_max_of_le_left ha,fun x => ⟨h,fun j hj => ?_⟩⟩
    rcases eq_or_ne j (k+1) with rfl|hn
    · exact le_max_of_le_right (hB x)
    exact le_max_of_le_left ((ha' x).bound j (by omega))

lemma jet_safeInv (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ z, Jet k safeInv z C := by
  refine jet_of_bounds k (safeInv_smooth k) (fun j hj => ?_)
  have hc := (safeInv_smooth k).continuous_iteratedDeriv j (by exact_mod_cast hj)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C (j.factorial:ℝ),fun x => ?_⟩
  rcases le_or_gt |x| 1 with hx|hx
  · exact le_max_of_le_left (hC x (abs_le.mp hx))
  have he : safeInv =ᶠ[nhds x] (Inv.inv : ℝ → ℝ) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    apply safeInv_eq
    have h : (1:ℝ) < |y| := hy
    linarith
  apply le_max_of_le_right
  rw [he.iteratedDeriv_eq,iteratedDeriv_eq_iterate,iter_deriv_inv,norm_mul,norm_mul,
    norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_natCast,norm_zpow]
  apply mul_le_of_le_one_right (by positivity)
  exact zpow_le_one_of_nonpos₀ (by rw [Real.norm_eq_abs];exact hx.le) (by omega)

lemma jet_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (k : ℕ) (h : ContDiff ℝ k f) {A : ℝ}
    (ho : ∀ x, A < |x| → f x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z, Jet k f z C := by
  refine jet_of_bounds k h (fun j hj => ?_)
  have hc := h.continuous_iteratedDeriv j (by exact_mod_cast hj)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0,fun x => ?_⟩
  rcases le_or_gt |x| A with hx|hx
  · exact le_max_of_le_left (hC x (abs_le.mp hx))
  have he : f =ᶠ[nhds x] (0 : ℝ → E) :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => ho y hy
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_zero,norm_zero]
  exact le_max_right _ _


end
end AdjacentPair.Projective

end FileOrbitSafeInv

section FileOrbitBumps

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

lemma wave_smooth (k : ℕ) : ContDiff ℝ k wave := by
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff (n := (k : WithTop ℕ∞)))).cexp

lemma jet_wave (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ z, Jet k wave z C := by
  refine jet_of_bounds k (wave_smooth k) (fun j _ => ?_)
  refine ⟨‖iteratedDeriv j wave 0‖,fun x => ?_⟩
  have he := congrFun (iteratedDeriv_comp_const_add j wave x) 0
  simp only [wave_add,add_zero,iteratedDeriv_const_mul_field] at he
  rw [← he,norm_mul,wave_norm,one_mul]

def apodizeBump : ContDiffBump (3/2:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def marginBump : ContDiffBump (100:ℝ) :=
  ⟨100-1/8,100-1/16,by norm_num,by norm_num⟩

def apodize (v : ℝ) : ℂ := apodizeBump.normed volume v

def margin (w : ℝ) : ℂ := marginBump w

lemma apodize_smooth (k : ℕ) : ContDiff ℝ k apodize := by
  exact Complex.ofRealCLM.contDiff.comp (apodizeBump.contDiff_normed (μ := volume))

lemma margin_smooth (k : ℕ) : ContDiff ℝ k margin := by
  exact Complex.ofRealCLM.contDiff.comp marginBump.contDiff


lemma apodize_support {v : ℝ} (h : apodize v ≠ 0) : v ∈ Set.Icc 1 2 := by
  have hh : v ∈ Function.support (apodizeBump.normed volume) :=
    fun hv => h (by simp [apodize,hv])
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball,Real.dist_eq] at hh
  have he : apodizeBump.rOut = 1/2 := rfl
  rw [he,abs_lt] at hh
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

lemma margin_support {w : ℝ} (h : margin w ≠ 0) : w ∈ Set.Icc (1/16) 200 := by
  have he : |w-100| < 100-1/16 := by
    by_contra! hn
    exact h (by rw [margin,marginBump.zero_of_le_dist (by rw [Real.dist_eq]; exact hn),
      Complex.ofReal_zero])
  rw [abs_lt] at he
  exact ⟨by linarith [he.1],by linarith [he.2]⟩

lemma jet_apodize (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ z, Jet k apodize z C := by
  apply jet_compact _ (apodize_smooth k) (A := 2)
  intro x hx
  by_contra hn
  obtain ⟨ha,hb⟩ := apodize_support hn
  exact hx.not_ge (abs_le.mpr ⟨by linarith,hb⟩)

lemma jet_margin (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ z, Jet k margin z C := by
  apply jet_compact _ (margin_smooth k) (A := 200)
  intro x hx
  by_contra hn
  obtain ⟨ha,hb⟩ := margin_support hn
  exact hx.not_ge (abs_le.mpr ⟨by linarith,hb⟩)

lemma bump_pair : ∃ M, BumpPair apodize margin M := by
  obtain ⟨M,hM,h⟩ := jet_apodize 0
  refine ⟨M,hM,(apodize_smooth 0).continuous.measurable,(margin_smooth 0).continuous.measurable,
    fun v hv => ⟨apodize_support hv,(h v).value⟩,?_,?_,?_⟩
  · intro w hw
    obtain ⟨ha,hb⟩ := hw
    have he : w ∈ Metric.closedBall (100:ℝ) marginBump.rIn := by
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      change -(100-1/8) ≤ w-100 ∧ w-100 ≤ 100-1/8
      constructor <;> linarith
    rw [margin,marginBump.one_of_mem_closedBall he,Complex.ofReal_one]
  · intro w hw
    exact ⟨margin_support hw,by
      rw [margin,Complex.norm_real,Real.norm_of_nonneg marginBump.nonneg]
      exact marginBump.le_one⟩
  unfold apodize
  rw [integral_complex_ofReal,apodizeBump.integral_normed,Complex.ofReal_one]


end
end AdjacentPair.Projective

end FileOrbitBumps

section FileOrbitSample

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Polynomial

def nodes (k : ℕ) (i : ℕ) : ℝ := i/(k+1:ℝ)

lemma nodes_inj (k : ℕ) : Function.Injective (nodes k) := by
  intro i j h
  exact_mod_cast (div_left_inj₀ (by positivity : (k+1:ℝ) ≠ 0)).mp h

def localBasis (k i : ℕ) (t : ℝ) : ℝ :=
  (Lagrange.basis (range (k+1)) (nodes k) i).eval t

lemma nodes_mem {k i : ℕ} (hi : i ∈ range (k+1)) : nodes k i ∈ Set.Icc 0 1 := by
  refine ⟨by unfold nodes; positivity,?_⟩
  rw [nodes,div_le_one (by positivity)]
  exact_mod_cast (mem_range.mp hi).le


lemma local_reproduce {k j : ℕ} (hj : j ≤ k) (t : ℝ) :
    ∑ i ∈ range (k+1), localBasis k i t * (nodes k i)^j = t^j := by
  have h : (X^j : ℝ[X]).degree < ↑(range (k+1)).card := by
    rw [degree_X_pow,card_range]
    exact_mod_cast Nat.lt_succ_of_le hj
  have he := congrArg (eval t) (Lagrange.eq_interpolate (nodes_inj k).injOn h)
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,
    eval_pow,eval_X,localBasis,mul_comm] using he.symm

lemma basis_cost (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∑ i ∈ range (k+1), |localBasis k i t| ≤ C := by
  have h : Continuous (fun t => ∑ i ∈ range (k+1), |localBasis k i t|) :=
    continuous_finsetSum _ fun i _ => (Polynomial.continuous _).abs
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn h.continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun x hx => le_max_of_le_right ?_⟩
  exact (le_abs_self _).trans (hC x hx)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma local_taylor (f : ℝ → E) (k : ℕ) (s : Set ℝ) (x h t : ℝ) :
    ∑ i ∈ range (k+1), localBasis k i t • taylorWithinEval f k s x (x+h*nodes k i) =
    taylorWithinEval f k s x (x+h*t) := by
  simp only [taylor_within_apply, add_sub_cancel_left, mul_pow, smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← sum_smul]
  congr 1
  calc
    _ = (j.factorial:ℝ)⁻¹ * h^j *
        ∑ i ∈ range (k+1), localBasis k i t * (nodes k i)^j := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [local_reproduce (Nat.le_of_lt_succ (mem_range.mp hj)) t];ring


lemma local_approx {k : ℕ} {x h t B C : ℝ} {f : ℝ → E} (hh : 0 < h)
    (ht : t ∈ Set.Icc 0 1) (hc : ∑ i ∈ range (k+1), |localBasis k i t| ≤ C)
    (hf : ∀ z ∈ Set.Icc x (x+h), Jet (k+1) f z B) :
    ‖(∑ i ∈ range (k+1), localBasis k i t • f (x+h*nodes k i)) - f (x+h*t)‖ ≤
      (C+1)*B*h^(k+1) := by
  let s := Set.Icc x (x+h)
  let P := taylorWithinEval f k s x
  have hb := (hf x ⟨le_rfl,by linarith⟩).cost
  have hjet (y) (hy : y ∈ s) : ‖iteratedDerivWithin (k+1) f s y‖ ≤ B := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : x < x+h))
        ((hf y hy).atPoint le_rfl) hy]
    exact (hf y hy).bound _ le_rfl
  have he (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
      ‖f (x+h*u) - P (x+h*u)‖ ≤ B*h^(k+1) := by
    have hu₀ := mul_nonneg hh.le hu.1
    have hu₁ := mul_le_of_le_one_right hh.le hu.2
    have hx : x+h*u ∈ s := ⟨le_add_of_nonneg_right hu₀,add_le_add_right hu₁ _⟩
    have hs : ContDiffOn ℝ ((k:WithTop ℕ∞)+1) f s := by
      simpa using (hf _ hx).smooth.contDiffOn (s := s)
    apply (taylor_mean_remainder_bound hs hx hjet).trans
    rw [add_sub_cancel_left]
    exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)).trans
      (by gcongr)
  have hu := local_taylor f k s x h t
  have heq : (∑ i ∈ range (k+1), localBasis k i t • f (x+h*nodes k i)) - f (x+h*t) =
      (∑ i ∈ range (k+1), localBasis k i t • (f (x+h*nodes k i) - P (x+h*nodes k i))) -
      (f (x+h*t)-P (x+h*t)) := by
    simp only [P,smul_sub,sum_sub_distrib,hu]
    abel
  rw [heq]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_sum_le _ _).trans
    (sum_le_sum (fun i hi => (norm_smul _ _).le.trans
      (mul_le_mul_of_nonneg_left (he _ (nodes_mem hi)) (norm_nonneg _))))) (he t ht)).trans
  simp only [Real.norm_eq_abs,← sum_mul]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hc (by positivity)) _)
  exact le_of_eq (by ring)


end
end AdjacentPair.Projective

end FileOrbitSample

section FileOrbitGrid

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


abbrev SampleKey := ℤ × ℕ

def cells (R T : ℝ) := Icc (-⌊R*T⌋-1) ⌊R*T⌋

def samples (R T : ℝ) (k : ℕ) := cells R T ×ˢ range (k+1)

def nodeAt (T : ℝ) (k : ℕ) (i : SampleKey) : ℝ :=
  i.1/T + T⁻¹ * nodes k i.2

def shapeAt (T : ℝ) (k : ℕ) (i : SampleKey) (x : ℝ) : ℂ :=
  if ⌊x*T⌋ = i.1 then ↑(localBasis k i.2 (Int.fract (x*T))) else 0

variable {R T B C x : ℝ} {k : ℕ}

lemma cells_mem (ht : 1 ≤ T) (hx : |x| ≤ R) : ⌊x*T⌋ ∈ cells R T := by
  have ht₀ := zero_le_one.trans ht
  have h₀ := Int.floor_mono (mul_le_mul_of_nonneg_right (abs_le.mp hx).2 ht₀)
  refine mem_Icc.mpr ⟨?_,h₀⟩
  have h₁ := Int.lt_floor_add_one (x*T)
  have h₂ := Int.lt_floor_add_one (R*T)
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp hx).1 ht₀
  have h : -(⌊R*T⌋:ℝ)-2 < (⌊x*T⌋:ℝ) := by linarith
  have h' : -⌊R*T⌋-2 < ⌊x*T⌋ := by exact_mod_cast h
  omega

lemma nodes_range (ht : 1 ≤ T) {j : ℤ} (hj : j ∈ cells R T)
    {z : ℝ} (hz : z ∈ Set.Icc (j/T) (j/T+T⁻¹)) : |z| ≤ R+1 := by
  have hp := zero_lt_one.trans_le ht
  obtain ⟨ha,hb⟩ := mem_Icc.mp hj
  have ha' : -(⌊R*T⌋:ℝ)-1 ≤ j := by exact_mod_cast ha
  have hb' : (j:ℝ) ≤ ⌊R*T⌋ := by exact_mod_cast hb
  obtain ⟨hu,hv⟩ := hz
  rw [div_le_iff₀ hp] at hu
  rw [← one_div,← add_div,le_div_iff₀ hp] at hv
  rw [abs_le]
  have hx := Int.floor_le (R*T)
  constructor
  · apply le_of_mul_le_mul_right _ hp; linarith
  apply le_of_mul_le_mul_right _ hp; linarith

lemma sample_range (ht : 1 ≤ T) {i : SampleKey} (hi : i ∈ samples R T k) :
    |nodeAt T k i| ≤ R+1 := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  obtain ⟨h₃,h₄⟩ := nodes_mem h₂
  have hv : 0 ≤ T⁻¹ := by positivity
  exact nodes_range ht h₁ ⟨le_add_of_nonneg_right (mul_nonneg hv h₃), add_le_add_right
    (mul_le_of_le_one_right hv h₄) _⟩


lemma shape_meas (T : ℝ) (k : ℕ) (i : SampleKey) : Measurable (shapeAt T k i) := by
  apply Measurable.ite
  · apply measurableSet_eq_fun
    · exact (measurable_id.mul_const T).floor
    exact measurable_const
  · have hc : Continuous (localBasis k i.2) := Polynomial.continuous _
    exact Complex.continuous_ofReal.measurable.comp
      (hc.measurable.comp (measurable_id.mul_const T).fract)
  exact measurable_const

lemma shape_bound (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, ∑ i ∈ range (k+1), |localBasis k i t| ≤ C)
    {i : SampleKey} (hi : i ∈ samples R T k) (x : ℝ) :
    ‖shapeAt T k i x‖ ≤ C := by
  have ht : Int.fract (x*T) ∈ Set.Icc 0 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  apply le_trans _ (hc _ ht)
  rw [shapeAt]
  split
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact single_le_sum (f := fun j => |localBasis k j (Int.fract (x*T))|)
      (fun _ _ => abs_nonneg _) (mem_product.mp hi).2
  rw [norm_zero]
  exact sum_nonneg (fun _ _ => abs_nonneg _)

lemma card_samples (hr : 1 ≤ R) (ht : 1 ≤ T) (k : ℕ) :
    ((samples R T k).card:ℝ) ≤ (2*R*T+2)*(k+1) := by
  have hz : 0 ≤ ⌊R*T⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [samples,card_product,card_range,cells,Int.card_Icc,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (R*T)]

lemma sample_eq (f : ℝ → ℂ) (ht : 1 ≤ T) (hx : |x| ≤ R) (k : ℕ) :
    (∑ i ∈ samples R T k, shapeAt T k i x * f (nodeAt T k i)) =
    ∑ i ∈ range (k+1), localBasis k i (Int.fract (x*T)) •
      f (⌊x*T⌋/T + T⁻¹ * nodes k i) := by
  rw [samples,sum_product,sum_eq_single_of_mem _ (cells_mem ht hx)]
  · simp only [shapeAt,ite_true,Complex.real_smul,nodeAt]
  intro j _ hj
  simp only [shapeAt,Ne.symm hj,ite_false,zero_mul,sum_const_zero]

lemma sample_error {f : ℝ → ℂ}
    (ht : 1 ≤ T) (hx : |x| ≤ R)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, ∑ i ∈ range (k+1), |localBasis k i t| ≤ C)
    (hf : ∀ z, |z| ≤ R+1 → Jet (k+1) f z B) :
    ‖(∑ i ∈ samples R T k, shapeAt T k i x * f (nodeAt T k i)) - f x‖ ≤
      (C+1)*B*(T⁻¹)^(k+1) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hf' : Int.fract (x*T) ∈ Set.Icc 0 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have he := local_approx (inv_pos.mpr ht₀) hf' (hc _ hf')
    (fun z hz => hf z (nodes_range ht (cells_mem ht hx) hz))
  rw [sample_eq f ht hx k]
  have heq : (⌊x*T⌋:ℝ)/T + T⁻¹ * Int.fract (x*T) = x := by
    rw [Int.fract]
    field_simp
    ring
  rwa [heq] at he


end
end AdjacentPair.Projective

end FileOrbitGrid
