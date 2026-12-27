import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part05
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

-- Dy03Ball
/-! 有限二次约束的闭凸集。区间外的坐标一律置零，便于在同一函数空间内作分离。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def ellipsoid (W : Finset ℕ) (T : ℝ) : Set Mass :=
  {z | energy W z ≤ T ∧ ∀ m, m ∉ W → z m = 0}

def offset (w z : Mass) (m : ℕ) := √(w m) * z m
def perturbed (w z : Mass) (m : ℕ) := w m + offset w z m

def QuadraticSolution (D : ℕ) (U W : Finset ℕ) (w : Mass) (T : ℝ) :=
  ∃ z ∈ ellipsoid W T, Matches D U W 2 (perturbed w z)

variable {D : ℕ} {U W : Finset ℕ} {w z f : Mass} {T a b : ℝ}

theorem energy_coord (hz : z ∈ ellipsoid W T) (n : ℕ) : z n ^ 2 ≤ T := by
  by_cases hn : n ∈ W
  · exact le_trans (single_le_sum (f := fun m => z m ^ 2) (fun _ _ => sq_nonneg _) hn) hz.1
  · rw [hz.2 _ hn,zero_pow (by decide : 2 ≠ 0)]
    exact (energy_nonneg _ _).trans hz.1

theorem energy_continuous (W : Finset ℕ) : Continuous (energy W) :=
  continuous_finsetSum W (fun n _ => (continuous_apply n).pow 2)

theorem ellipsoid_compact (W : Finset ℕ) (T : ℝ) : IsCompact (ellipsoid W T) := by
  let r : Mass := fun _ => √T
  have hc : IsClosed (ellipsoid W T) := by
    have hh : ellipsoid W T = {z : Mass | energy W z ≤ T} ∩
        (⋂ n : ℕ, ⋂ _ : n ∉ W, {z : Mass | z n = 0}) := by
      ext z
      simp only [ellipsoid,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    rw [hh]
    exact (isClosed_le (energy_continuous W) continuous_const).inter (isClosed_iInter fun n =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply n) continuous_const)
  have hs : ellipsoid W T ⊆ Set.Icc (-r) r := by
    intro z hz
    have hb (n : ℕ) : |z n| ≤ √T := by
      rw [← Real.sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (energy_coord hz n)
    exact ⟨fun n => (abs_le.mp (hb n)).1,fun n => (abs_le.mp (hb n)).2⟩
  exact isCompact_Icc.of_isClosed_subset hc hs

theorem real_square_convex (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) (x y : ℝ) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have h0 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
  have h1 := congrArg (fun t => t * (a*x^2+b*y^2)) he
  linarith only [h0,h1]

theorem ellipsoid_convex (W : Finset ℕ) (T : ℝ) : Convex ℝ (ellipsoid W T) := by
  intro x hx y hy a b ha hb he
  constructor
  · have hh : a*T+b*T = T := by rw [← add_mul,he,one_mul]
    apply le_trans _ ((add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
      (mul_le_mul_of_nonneg_left hy.1 hb)).trans hh.le)
    simp only [energy,mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_le_sum fun n _ => real_square_convex ha hb he _ _
  · intro n hn
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx.2 n hn,hy.2 n hn,mul_zero,add_zero]

theorem exists_direction (hw : ∀ n ∈ W, 0 ≤ w n) (ht : 0 ≤ T)
    (he : a^2 ≤ T * weighted W w (fun n => f n^2)) :
    ∃ z ∈ ellipsoid W T, weighted W (offset w z) f = a := by
  let b := weighted W w (fun n => f n^2)
  let c := a/b
  let z : Mass := fun n => if n ∈ W then c * (√(w n) * f n) else 0
  have h0 : 0 ≤ b := sum_nonneg fun n hn => mul_nonneg (hw n hn) (sq_nonneg _)
  have h1 : energy W z = c^2 * b := by
    simp only [energy,b,weighted,mul_sum]
    exact sum_congr rfl fun n hn => by
      rw [show z n = c * (√(w n)*f n) from ite_eq_left hn,mul_pow,mul_pow,sq_sqrt (hw n hn)]
  have h2 : weighted W (offset w z) f = c*b := by
    simp only [b,weighted,mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [offset,show z n = c * (√(w n)*f n) from ite_eq_left hn]
    calc
      _ = c*((√(w n))^2*(f n)^2) := by ring
      _ = _ := by rw [sq_sqrt (hw n hn)]
  refine ⟨z,⟨?_,fun n hn => ite_eq_right hn⟩,?_⟩
  · rw [h1]
    rcases h0.eq_or_lt with hb|hb
    · rwa [← hb,mul_zero]
    · change (a/b)^2*b ≤ T
      rw [div_pow,sq b,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right he h0).trans (by rw [mul_assoc])
  · rw [h2]
    rcases h0.eq_or_lt with hb|hb
    · change a^2 ≤ T*b at he
      rw [← hb,mul_zero] at he ⊢
      nlinarith
    · exact div_mul_cancel₀ _ hb.ne'

end
end GoldbachResearch.Dy03LowSieve

-- Dy03SignedMatch
/-! 对加权二次约束作凸分离，得到一组同时精确匹配所有余类的带符号权重。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def offsetMap (w : Mass) : Mass →ₗ[ℝ] Mass where
  toFun := offset w
  map_add' := by intro z v; funext n; simp only [offset,Pi.add_apply,mul_add]
  map_smul' := by
    intro a z
    funext n
    simp only [offset,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm]

variable {D : ℕ} {U W : Finset ℕ} {w z f : Mass} {δ T : ℝ}

theorem offset_continuous (w : Mass) : Continuous (offsetMap w) :=
  continuous_pi fun n => continuous_const.mul (continuous_apply n)

theorem map_matches (D : ℕ) (U W : Finset ℕ) (w : Mass)
    (h : measureMap D W w = (2:ℝ) • ∑ m ∈ U, row D m) : Matches D U W 2 w := by
  intro d hd a
  have e := congrFun h (fun e b => if e = d ∧ b = a then 1 else 0)
  simp only [measureMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply (M := fun _ : Weights => ℝ),
    Pi.smul_apply,smul_eq_mul,row_apply,score_single D d a _ hd,mul_ite,mul_one,mul_zero] at e
  simpa only [fiber,← sum_filter, sum_const,nsmul_eq_mul,mul_one] using e

theorem quadratic_dual (hw : ∀ n ∈ W, 0 ≤ w n) (ht : 0 ≤ T)
    (hb : ∀ f : Mass, Test D f → bias U W w f ^ 2 ≤ T * weighted W w (fun n => f n^2)) :
    QuadraticSolution D U W w T := by
  let B := ellipsoid W T
  let M := (measureMap D W).comp (offsetMap w)
  let goal := (2:ℝ) • (∑ m ∈ U, row D m) - measureMap D W w
  have hg : goal ∈ M '' B := by
    by_contra hn
    have hc := (ellipsoid_convex W T).linear_image M
    have hk := (ellipsoid_compact W T).image
      ((measureMap_continuous D W).comp (offset_continuous w))
    obtain ⟨l,b,hl,hb'⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hn
    let u : Weights := fun d a => l (fun v : Weights => v d a)
    have lr (m : ℕ) : l (row D m) = score D u m := by rw [row,map_sum]; rfl
    have hm (v : Mass) : l (measureMap D W v) = weighted W v (score D u) := by
      change l (∑ n ∈ W, v n • row D n) = _
      simp only [map_sum,map_smul,lr,smul_eq_mul,weighted]
    have he := hb _ (test_score D u)
    rw [← neg_sq] at he
    obtain ⟨z,hz,heq⟩ := exists_direction hw ht he
    have hh := hl _ ⟨z,hz,rfl⟩
    change l (measureMap D W (offset w z)) < b at hh
    rw [hm,heq,bias] at hh
    rw [show goal = _ from rfl,map_sub,map_smul,map_sum,hm,smul_eq_mul] at hb'
    simp only [lr] at hb'
    linarith only [hh,hb']
  obtain ⟨z,hz,he⟩ := hg
  refine ⟨z,hz,map_matches D U W (perturbed w z) ?_⟩
  change measureMap D W (w + offset w z) = _
  rw [map_add,add_comm]
  exact eq_sub_iff_add_eq.mp he

theorem Gram.signed_match (h : Gram D U W w δ) (hd : 0 ≤ δ)
    (he : δ ≤ 1/2) (hd1 : 1 ≤ D) (hw : ∀ n ∈ W, 0 ≤ w n) :
    QuadraticSolution D U W w (4*δ^2 * U.card) :=
  quadratic_dual hw (by positivity) (fun _ hf => h.weighted_first hd he hd1 hf)

theorem spill_bound {x y : ℝ} (hx : 0 ≤ x) (hs : 2*x ≤ 1) :
    max (-(x+√x*y)) 0 + max (x+√x*y-1) 0 ≤ y^2 / 4 := by
  have h1 := sq_nonneg (2*√x+y)
  have h2 := sq_nonneg (2*√x-y)
  have h3 := sq_sqrt hx
  rcases le_total (x+√x*y) 0 with hl|hl
  · rw [max_eq_left (by linarith : 0 ≤ -(x+√x*y)),max_eq_right (by linarith : x+√x*y-1 ≤ 0)]
    nlinarith
  · rw [max_eq_right (by linarith : -(x+√x*y) ≤ 0),zero_add]
    exact max_le (by nlinarith) (by positivity)

theorem QuadraticSolution.spill (h : QuadraticSolution D U W w T)
    (hw : ∀ n ∈ W, 0 ≤ w n ∧ 2 * w n ≤ 1) :
    ∃ v : Mass, Matches D U W 2 v ∧
      ∑ n ∈ W, (max (-v n) 0 + max (v n - 1) 0) ≤ T/4 := by
  obtain ⟨z,hz,hm⟩ := h
  refine ⟨perturbed w z,hm,?_⟩
  apply le_trans _ (div_le_div_of_nonneg_right hz.1 (by norm_num : (0:ℝ) ≤ 4))
  rw [energy,Dy03LowSieve.sum_div]
  exact sum_le_sum fun n hn => spill_bound (hw n hn).1 (hw n hn).2

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Concentration
/-! 若倍数二失败，总分在候选上的加权一阶绝对矩必须远小于其二阶矩所给出的尺度。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def restrictedMass (B : Finset ℕ) (w : Mass) (n : ℕ) := if n ∈ B then w n else 0

variable {D E X R j : ℕ} {U B W : Finset ℕ} {v w f : Mass} {δ A : ℝ} {good : ℕ → Prop}

theorem restrict_weighted (h : B ⊆ W) (w f : Mass) :
    weighted W (restrictedMass B w) f = weighted B w f := by
  have he : W.filter (· ∈ B) = B := by
    ext m
    exact mem_filter.trans ⟨fun hx => hx.2,fun hx => ⟨h hx,hx⟩⟩
  simp only [weighted,restrictedMass,ite_mul,zero_mul,← sum_filter,he]

theorem Dominates.enlarge (h : Dominates E U B w δ good) (hs : B ⊆ W) :
    Dominates E U W (restrictedMass B w) δ good := by
  intro f hf hf0
  rw [restrict_weighted hs]
  exact h f hf hf0

theorem weighted_nonneg (hw : ∀ m ∈ W, 0 ≤ w m) (hf : ∀ m ∈ W, 0 ≤ f m) :
    0 ≤ weighted W w f := sum_nonneg fun m hm => mul_nonneg (hw m hm) (hf m hm)

theorem weighted_abs (hw : ∀ m ∈ W, 0 ≤ w m ∧ 2*w m ≤ 1) (f : Mass) :
    weighted W w f + weighted W w (fun m => |f m|) ≤ ∑ m ∈ W, max (f m) 0 := by
  rw [weighted,weighted,← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  obtain ⟨hw0,hw1⟩ := hw m hm
  rcases le_total 0 (f m) with h|h
  · rw [abs_of_nonneg h,← two_mul,← mul_assoc]
    exact mul_le_posPart (mul_nonneg (by norm_num) hw0) hw1
  · rw [abs_of_nonpos h,mul_neg,add_neg_cancel]
    exact le_max_right _ _

theorem Gram.spike (h : Gram D U W w δ) (hd : 0 ≤ δ) (he : δ ≤ 1/2)
    (hd1 : 1 ≤ D) (hw : ∀ m ∈ W, 0 ≤ w m ∧ 2*w m ≤ 1)
    (hf : Test D f) (hbad : (∑ m ∈ W, max (f m) 0) < 2*(∑ m ∈ U, f m)) :
    0 < (∑ m ∈ U, f m) ∧
      (weighted W w (fun m => |f m|))^2 < 4*δ^2*U.card * weighted W w (fun m => f m^2) := by
  have ha := (weighted_abs hw f).trans_lt hbad
  have hz := weighted_nonneg (fun m hm => (hw m hm).1) (fun m _ => abs_nonneg (f m))
  have hpos : 0 ≤ ∑ m ∈ W, max (f m) 0 := sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨by linarith,lt_of_lt_of_le ?_ (h.weighted_first hd he hd1 hf)⟩
  rw [← neg_sq (bias U W w f)]
  exact pow_lt_pow_left₀ (show weighted W w (fun m => |f m|) < -bias U W w f by
    unfold bias; linarith) hz (by decide)

theorem Gram.no_spike (h : Gram D U W w δ) (hd : 0 ≤ δ) (he : δ ≤ 1/2)
    (hd1 : 1 ≤ D) (hw : ∀ m ∈ W, 0 ≤ w m ∧ 2*w m ≤ 1) (hf : Test D f)
    (hwide : 4*δ^2*U.card * weighted W w (fun m => f m^2) ≤
      (weighted W w (fun m => |f m|))^2) :
    2*(∑ m ∈ U, f m) ≤ ∑ m ∈ W, max (f m) 0 :=
  le_of_not_gt fun hbad => (h.spike hd he hd1 hw hf hbad).2.not_ge hwide

theorem Gram.mixed (h : Gram D U W w δ) (hd : 0 ≤ δ) (he : δ ≤ 1/2)
    (hd1 : 1 ≤ D) (hw : ∀ m ∈ W, 0 ≤ w m ∧ 2*w m ≤ 1) (hf : Test D f) :
    2*(∑ m ∈ U, f m) + weighted W w (fun m => |f m|) ≤
      (∑ m ∈ W, max (f m) 0) + 2*δ*√((U.card:ℝ) * weighted W w (fun m => f m^2)) := by
  have hv := weighted_nonneg (fun m hm => (hw m hm).1) (fun m _ => sq_nonneg (f m))
  have hh := Real.sqrt_le_sqrt (h.weighted_first hd he hd1 hf)
  rw [sqrt_sq_eq_abs,show 4*δ^2*U.card * weighted W w (fun n => f n^2) =
    (2*δ)^2 * (U.card * weighted W w (fun n => f n^2)) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)] at hh
  have hh' := (neg_le_abs _).trans hh
  unfold bias at hh'
  linarith only [hh',weighted_abs hw f]

theorem power_fit (X : ℕ) {θ : ℝ} (_ht : 0 < θ) (n : ℕ) (hn : 0 < n) :
    (level X (θ/n))^n ≤ level X θ := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (level X (θ/n):ℝ) ≤ (X:ℝ)^(θ/(n:ℝ)) := Nat.floor_le (by positivity)
  apply Nat.le_floor
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n).trans
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),div_mul_cancel₀ _ hn'.ne']

theorem Regime.gram_weight [SieveScale X] (h : Regime X E R (j+1) A)
    (hp : FamilyAP A) (hx : pure X) (hd : D^4 ≤ E) :
    ∃ w : Mass, (∀ m ∈ pool X D, 0 ≤ w m ∧ 2*w m ≤ 1) ∧
      Gram (D^2) (source X) (pool X D) w (positiveLoss X) := by
  have hle : D ≤ E := (Nat.le_self_pow (by decide) _).trans hd
  have he := (h.dominates hp hx).enlarge (pool_mono hle X)
  refine ⟨_,?_,he.gram (by rw [← pow_mul]; exact hd)⟩
  intro m _
  unfold restrictedMass
  split
  · exact h.bounded m
  · norm_num

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Chart
/-! 完整周期上的许可余类。任一许可格可平移到同模数的另一许可格，且相容的两个格总能相交。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
open scoped Classical
noncomputable section

def region (L X y D : ℕ) := (range L).filter (Safe X y D)

def FitsResidue (X y D d a : ℕ) := ∀ p ∈ primes D, p ∣ d → a % p ∉ plainBad X y D p

structure Chart (L : ℕ) (S : Finset ℕ) : Prop where
  pos : 0 < L
  inside : S ⊆ range L
  uniform : ∀ d : ℕ, d ∣ L → ∀ n ∈ S, ∀ m ∈ S, (cell S d n).card = (cell S d m).card
  joint : ∀ d e : ℕ, d ∣ L → e ∣ L → ∀ n ∈ S, ∀ m ∈ S,
    n ≡ m [MOD Nat.gcd d e] → ∃ a ∈ S, a ≡ n [MOD d] ∧ a ≡ m [MOD e]

variable {L X y D a b d e n m p h : ℕ} {S : Finset ℕ}

theorem mem_region : n ∈ region L X y D ↔ n < L ∧ Safe X y D n := by
  simp only [region,mem_filter,mem_range]

theorem cell_self (d : ℕ) (hn : n ∈ S) : n ∈ cell S d n := mem_cell.mpr ⟨hn,rfl⟩

theorem cell_pos (d : ℕ) (hn : n ∈ S) : 0 < ((cell S d n).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨n,cell_self d hn⟩)

theorem cell_eq_mod (S : Finset ℕ) (he : m ≡ n [MOD d]) : cell S d m = cell S d n := by
  rw [cell,cell,show m % d = n % d from he]

theorem Safe.fits (h : Safe X y D n) (d : ℕ) : FitsResidue X y D d n :=
  fun _ hp _ => h _ hp

theorem FitsResidue.combine (hd : FitsResidue X y D d m) (he : FitsResidue X y D e n)
    (h1 : a ≡ m [MOD d]) (h2 : a ≡ n [MOD e]) : FitsResidue X y D (Nat.lcm d e) a := by
  intro p hp hl
  rcases (mem_primes.mp hp).1.dvd_mul.mp (hl.trans (Nat.lcm_dvd_mul _ _)) with h|h
  · rw [show a % p = m % p from h1.of_dvd h]
    exact hd _ hp h
  · rw [show a % p = n % p from h2.of_dvd h]
    exact he _ hp h

theorem completion_shift (hd : 0 < d) (m a D : ℕ) :
    ∃ h : ℕ, m+h ≡ a [MOD d] ∧ ∀ p ∈ primes D, ¬p ∣ d → p ∣ h := by
  let b := ∏ p ∈ freePrimes D d, p
  have hc : d.Coprime b := by
    apply Nat.coprime_of_dvd'
    intro p hp hpd hpb
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp hpb
    obtain ⟨⟨hpr,_⟩,hne⟩ := free_spec.mp hq
    have he := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hpq
    exact (hne (he ▸ hpd)).elim
  let i := a+(d-m % d)
  obtain ⟨h,h1,h2⟩ := Nat.chineseRemainder hc i 0
  refine ⟨h,?_,?_⟩
  · apply (h1.add_left m).trans
    have hh := Nat.mod_lt m hd
    change m+(a+(d-m % d)) ≡ a [MOD d]
    rw [Nat.ModEq,← Nat.mod_add_mod,show m % d+(a+(d-m % d)) = a+d by omega,Nat.add_mod_right]
  · intro p hp hpd
    have hpb : p ∣ b := dvd_prod_of_mem (fun n : ℕ => n)
      (free_spec.mpr ⟨mem_primes.mp hp,hpd⟩)
    exact hpb.trans (Nat.dvd_of_mod_eq_zero ((show h % b = 0 % b from h2).trans (Nat.zero_mod _)))

theorem region_move (hl : 0 < L) (hp : ∀ p ∈ primes D, p ∣ L)
    (hd : d ∣ L) (ha : FitsResidue X y D d a)
    (hi : m+h ≡ a [MOD d]) (hf : ∀ p ∈ primes D, ¬p ∣ d → p ∣ h)
    (hn : n ∈ cell (region L X y D) d m) :
    (n+h) % L ∈ cell (region L X y D) d a := by
  obtain ⟨hn,hm⟩ := mem_cell.mp hn
  have he : (n+h) % L ≡ a [MOD d] :=
    ((Nat.mod_modEq _ L).of_dvd hd).trans (((show n ≡ m [MOD d] from hm).add_right h).trans hi)
  refine mem_cell.mpr ⟨mem_region.mpr ⟨Nat.mod_lt _ hl,?_⟩,he⟩
  intro p hpr
  by_cases hpd : p ∣ d
  · rw [show (n+h) % L % p = a % p from he.of_dvd hpd]
    exact ha _ hpr hpd
  · rw [Nat.mod_mod_of_dvd _ (hp p hpr),Nat.add_mod,Nat.mod_eq_zero_of_dvd (hf _ hpr hpd),add_zero,Nat.mod_mod]
    exact (mem_region.mp hn).2 _ hpr

theorem region_le (hl : 0 < L) (hp : ∀ p ∈ primes D, p ∣ L) (hd : d ∣ L)
    (ha : FitsResidue X y D d a) (m : ℕ) :
    (cell (region L X y D) d m).card ≤ (cell (region L X y D) d a).card := by
  obtain ⟨h,hi,hf⟩ := completion_shift (Nat.pos_of_dvd_of_pos hd hl) m a D
  apply card_le_card_of_injOn (fun n => (n+h) % L)
    (fun _ hn => region_move hl hp hd ha hi hf hn)
  intro i hi' j hj' h0
  have h1 := (mem_region.mp (mem_cell.mp hi').1).1
  have h2 := (mem_region.mp (mem_cell.mp hj').1).1
  have hh : i % L = j % L := Nat.ModEq.add_right_cancel' h h0
  rwa [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hh

theorem region_chart (hl : 0 < L) (hp : ∀ p ∈ primes D, p ∣ L) (X y : ℕ) :
    Chart L (region L X y D) := by
  refine ⟨hl,filter_subset _ _,?_,?_⟩
  · intro d hd n hn m hm
    exact le_antisymm (region_le hl hp hd ((mem_region.mp hm).2.fits d) n)
      (region_le hl hp hd ((mem_region.mp hn).2.fits d) m)
  · intro d e hd he n hn m hm h0
    obtain ⟨a,h1,h2⟩ := Nat.chineseRemainder' h0
    have ha := ((mem_region.mp hn).2.fits d).combine ((mem_region.mp hm).2.fits e) h1 h2
    have hl' := Nat.lcm_dvd hd he
    have ht := (card_pos.mpr ⟨n,cell_self (Nat.lcm d e) hn⟩).trans_le
      (region_le hl hp hl' ha n)
    obtain ⟨z,hz⟩ := card_pos.mp ht
    obtain ⟨hs,hm'⟩ := mem_cell.mp hz
    exact ⟨z,hs,(Nat.ModEq.of_dvd (Nat.dvd_lcm_left d e) hm').trans h1,
      (Nat.ModEq.of_dvd (Nat.dvd_lcm_right d e) hm').trans h2⟩

end
end GoldbachResearch.Dy03LowSieve

-- Dy03UnitLaw
/-! 以完整周期的单位剩余系作未筛基准。每个既约格质量恰好是欧拉函数的倒数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def cycleSize (X Q : ℕ) := (X+Q+1).factorial

def baseUnits (X : ℕ) [SieveScale X] (D R : ℕ) := region (cycleSize X (scope X R)) X 0 D
def modelSpace (X : ℕ) [SieveScale X] (D R : ℕ) := region (cycleSize X (scope X R)) X (cutoff X) D
def population (X : ℕ) [SieveScale X] (D R : ℕ) := ((baseUnits X D R).card:ℝ)

variable {L X Q y D R d a m : ℕ} {A : ℝ}

theorem cycle_pos (X Q : ℕ) : 0 < cycleSize X Q := Nat.factorial_pos _

theorem cycle_gt (X Q : ℕ) : X < cycleSize X Q := by
  have h : X + Q + 1 ≤ cycleSize X Q :=
    Nat.le_of_dvd (cycle_pos X Q) (Nat.dvd_factorial (by omega) le_rfl)
  omega

theorem cycle_dvd (hd : 0 < d) (h : d ≤ Q) (X : ℕ) : d ∣ cycleSize X Q :=
  Nat.dvd_factorial hd (by omega)

theorem cycle_prime (h : D ≤ Q) (X : ℕ) : ∀ p ∈ primes D, p ∣ cycleSize X Q :=
  fun _ hp => cycle_dvd (mem_primes.mp hp).1.pos ((mem_primes.mp hp).2.trans h) _

theorem base_fits (ha : a.Coprime d) (X D : ℕ) : FitsResidue X 0 D d a := by
  intro p hp hpd
  have hn : ¬p ∣ a := (mem_primes.mp hp).1.coprime_iff_not_dvd.mp (ha.of_dvd_right hpd).symm
  rw [plainBad,ite_eq_left (mem_primes.mp hp).2,primeBad,ite_eq_right (by omega :
    ¬(2 < p ∧ p ≤ 0))]
  intro hh
  exact hn (Nat.dvd_of_mod_eq_zero (by simpa only [insert_empty_eq,mem_singleton] using hh))

theorem base_unit [SieveScale X] (h : m ∈ baseUnits X D R) : UnitAt D m := safe_unit (mem_region.mp h).2

theorem unit_average (hl : 0 < L) (hp : ∀ p ∈ primes D, p ∣ L) (hd : d ∣ L)
    (hs : SmoothAt D d) (ha : a.Coprime d) (X : ℕ) :
    (region L X 0 D).card = d.totient * (cell (region L X 0 D) d a).card := by
  let U := region L X 0 D
  let I := (range d).filter (fun n => d.Coprime n)
  have hd' := Nat.pos_of_dvd_of_pos hd hl
  have hh (n : ℕ) (hn : n ∈ U) : n % d ∈ I := by
    have hc := (safe_unit (mem_region.mp hn).2).coprime hs
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd'),
      Nat.coprime_comm.mp (Nat.coprime_iff_gcd_eq_one.mpr ((Nat.mod_modEq _ _).gcd_eq.trans hc))⟩
  have he (i : ℕ) (hi : i ∈ I) : (U.filter fun n => n % d = i).card = (cell U d a).card := by
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    have hz : U.filter (fun n => n % d = i) = cell U d i := by
      rw [cell,fiber,Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [hz]
    exact le_antisymm (region_le hl hp hd (base_fits ha X D) i)
      (region_le hl hp hd (base_fits hc.symm X D) a)
  calc
    _ = ∑ _n ∈ U, (1:ℕ) := by simp [U]
    _ = ∑ i ∈ I, (cell U d a).card := by
      rw [← sum_fiberwise_of_maps_to hh]
      exact sum_congr rfl fun i hi => by simpa using he i hi
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

theorem population_pos (X : ℕ) [SieveScale X] (D R : ℕ) (hx : 1 ≤ X) : 0 < population X D R := by
  rw [population,Nat.cast_pos]
  apply card_pos.mpr
  refine ⟨1,mem_region.mpr ⟨hx.trans_lt (cycle_gt _ _),?_⟩⟩
  intro p hp
  exact base_fits (Nat.coprime_one_left p) X D p hp (dvd_refl p)

theorem Horizon.ideal_raw [SieveScale X] (h : Horizon X R A) (hd : D^2 ≤ R) :
    Raw D (scope X R) (baseUnits X D R) (population X D R)⁻¹ (rawError X R A) := by
  have hD := (Nat.le_self_pow (by decide) _).trans hd
  have hh := population_pos X D R (h.rpos.trans_le h.xlarge)
  refine ⟨(inv_pos.mpr hh).le,h.low_error,fun _ hn => base_unit hn,
    hd.trans h.scope_lower,h.four_error hD,?_⟩
  intro d hd0 hq hs a ha
  have he : population X D R = (d.totient:ℝ) * (cell (baseUnits X D R) d a).card := by
    unfold population baseUnits
    rw [← Nat.cast_mul,unit_average (cycle_pos _ _) (cycle_prime (hD.trans h.scope_lower) _)
      (cycle_dvd hd0 hq _) hs ha]
  have ht : (0:ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd0)
  have hz : (population X D R)⁻¹ * (cell (baseUnits X D R) d a).card = rawShape d := by
    rw [raw_formula,inv_mul_eq_div,div_eq_div_iff hh.ne' ht.ne',one_mul,mul_comm]
    exact he.symm
  rw [hz,sub_self,abs_zero]
  exact h.low_error

theorem model_cut [SieveScale X] (hy : cutoff X ≤ D) (R : ℕ) :
    shiftCut (baseUnits X D R) X (cutoff X) = modelSpace X D R := by
  ext n
  rw [shiftCut,fromPrimes,mem_keep,baseUnits,modelSpace,mem_region,mem_region,← clear_iff]
  constructor
  · exact fun hn => ⟨hn.1.1,unit_safe (safe_unit hn.1.2) hn.2⟩
  · rintro ⟨hl,hs⟩
    have hu := safe_unit hs
    refine ⟨⟨hl,unit_safe hu (by simp [clearOf,odds,primes])⟩,?_⟩
    intro p hp hbad
    obtain ⟨hpr,hpl,hp2⟩ := mem_odds.mp hp
    have hh := hs _ (mem_primes.mpr ⟨hpr,hpl.trans hy⟩)
    rw [plainBad,ite_eq_left (hpl.trans hy)] at hh
    exact hh (mem_insert_of_mem (primeBad_spec.mpr ⟨hp2,hpl,hbad⟩))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Ideal
/-! 把素数和标记合数移到同一个完整许可周期。两种质量的二次型都与计数内积比较。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def densityScale (X : ℕ) [SieveScale X] (D R : ℕ) := population X D R / logMass X
def primeDensity (X : ℕ) [SieveScale X] (D R : ℕ) := targetMass (marked X D) (densityScale X D R)
def supplyDensity (X : ℕ) [SieveScale X] (D R n : ℕ) := densityScale X D R / 2 * candidateWeight X D R n

def Isometry (D : ℕ) (S : Finset ℕ) (u : Mass) (ε : ℝ) :=
  ∀ f : Mass, Test D f → Near ε (weighted S u (fun n => (f n)^2)) (energy S f)

variable {X D R E j : ℕ} {S : Finset ℕ} {w f : Mass} {A x z y ε : ℝ}

theorem Near.chain (h : Near ε x y) (h' : Near ε y z)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hz : 0 ≤ z) :
    Near (3*ε) x z := by
  have hh : y ≤ 2*z := by linarith only [h'.hi,mul_le_mul_of_nonneg_right he' hz]
  have ht := abs_sub_le x y z
  unfold Near at *
  linarith only [ht,h,h',mul_le_mul_of_nonneg_left hh he]

theorem Regime.scale_pos [SieveScale X] (h : Regime X D R j A) : 0 < densityScale X D R :=
  div_pos (population_pos _ _ _ (h.rpos.trans_le h.xlarge)) h.source_pos

theorem Regime.model_chart [SieveScale X] (h : Regime X D R j A) :
    Chart (cycleSize X (scope X R)) (modelSpace X D R) :=
  region_chart (cycle_pos _ _) (cycle_prime (h.range.trans h.scope_lower) _) _ _

theorem Regime.model_arena [SieveScale X] (h : Regime X D R j A) : arena X D R ⊆ modelSpace X D R := by
  intro n hn
  have hi := (union_subset (marked_subset X D) (basket_interval X D R)) hn
  exact mem_region.mpr ⟨(interval_spec hi).1.trans_lt (cycle_gt _ _),h.safe hn⟩

theorem Regime.marked_model [SieveScale X] (h : Regime X D R j A) : marked X D ⊆ modelSpace X D R :=
  subset_union_left.trans h.model_arena

theorem Regime.basket_model [SieveScale X] (h : Regime X D R j A) : basket X D R ⊆ modelSpace X D R :=
  subset_union_right.trans h.model_arena

theorem Regime.prime_ideal [SieveScale X] (h : Regime X D R (j+1) A) (hp : FamilyAP A) (hx : pure X)
    (hf : Test D f) (hf0 : ∀ n, Safe X (cutoff X) D n → 0 ≤ f n) :
    Near (positiveLoss X) (weighted (modelSpace X D R) (primeDensity X D R) f)
      (∑ n ∈ modelSpace X D R, f n) := by
  have hd : D^2 ≤ R := (Nat.pow_le_pow_right (le_trans (by decide) (h.sieve.trans h.cut))
    (by omega : 2 ≤ j+1+1)).trans h.available
  have hh := (h.ideal_raw hd).positive (h.prime_raw hp hd) h.toHorizon hx h.cut h.range hf hf0
  have h1 : shiftCut (primePoints X) X (cutoff X) = marked X D := by
    simpa only [sifted,stretched_one] using sifted_one X D h.cut
  rw [model_cut h.cut,h1] at hh
  have ht := population_pos X D R (h.rpos.trans_le h.xlarge)
  rw [weighted,primeDensity,targetMass_test h.marked_model]
  simpa only [sample,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,densityScale,div_eq_mul_inv,
    positiveLoss] using hh.scale ht.le

theorem Regime.supply_integral [SieveScale X] (h : Regime X D R j A) (f : Mass) :
    weighted (modelSpace X D R) (supplyDensity X D R) f =
    densityScale X D R / 2 * weighted (basket X D R) (candidateWeight X D R) f := by
  simp only [weighted,supplyDensity,mul_assoc,← mul_sum]
  refine congrArg (densityScale X D R / 2 * ·) (sum_subset h.basket_model ?_).symm
  intro n _ hn
  simp only [candidateWeight,tickets_zero hn,mul_zero,zero_mul]

theorem Regime.supply_ideal [SieveScale X] (h : Regime X D R (j+1) A) (hp : FamilyAP A) (hx : pure X)
    (hf : Test D f) (hf0 : ∀ n, Safe X (cutoff X) D n → 0 ≤ f n) :
    Near (3*positiveLoss X) (weighted (modelSpace X D R) (supplyDensity X D R) f)
      (∑ n ∈ modelSpace X D R, f n) := by
  have ht := (h.basket_positive hp hx hf hf0).scale (div_nonneg h.scale_pos.le
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  have hh := h.prime_ideal hp hx hf hf0
  rw [weighted,primeDensity,targetMass_test h.marked_model] at hh
  rw [h.supply_integral f]
  exact ht.chain hh (loss_nonneg _) (h.loss_bound.trans (by norm_num))
    (sum_nonneg fun n hn => hf0 n (mem_region.mp hn).2)

theorem Regime.isometries [SieveScale X] (h : Regime X D R (j+1) A) (hp : FamilyAP A) (hx : pure X)
    (he : E^2 ≤ D) :
    Isometry E (modelSpace X D R) (primeDensity X D R) (3*positiveLoss X) ∧
    Isometry E (modelSpace X D R) (supplyDensity X D R) (3*positiveLoss X) := by
  constructor
  · intro f hf
    have he' := h.prime_ideal hp hx (hf.sq.mono he) (fun _ _ => sq_nonneg _)
    exact le_trans he' (mul_le_mul_of_nonneg_right (by linarith [loss_nonneg X])
      (energy_nonneg _ _))
  · exact fun _ hf => h.supply_ideal hp hx (hf.sq.mono he) (fun _ _ => sq_nonneg _)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Mean
/-! 同余格条件平均。相容两格的交集大小只依赖模数，故先后取平均等于按最大公因数取平均。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def mean (S : Finset ℕ) (d : ℕ) (f : Mass) (n : ℕ) : ℝ :=
  (∑ m ∈ cell S d n, f m) / (cell S d n).card

variable {S : Finset ℕ} {L d e n m t : ℕ} {f g : Mass} {c : ℝ}

theorem PeriodicAt.up (hf : PeriodicAt d f) (hd : d ∣ e) : PeriodicAt e f :=
  fun n => hf.modEq ((Nat.mod_modEq n e).symm.of_dvd hd)

theorem PeriodicAt.prod (hf : PeriodicAt d f) (hg : PeriodicAt d g) :
    PeriodicAt d (fun n => f n * g n) :=
  fun n => congrArg₂ (· * ·) (hf n) (hg n)

theorem PeriodicAt.sq (hf : PeriodicAt d f) : PeriodicAt d (fun n => (f n)^2) :=
  fun n => congrArg (· ^ 2) (hf n)

theorem mean_period (S : Finset ℕ) (d : ℕ) (f : Mass) : PeriodicAt d (mean S d f) := by
  intro n
  rw [mean,mean,cell_eq_mod S (Nat.mod_modEq n d)]

theorem mean_congr (h : ∀ m ∈ S, f m = g m) (d n : ℕ) :
    mean S d f n = mean S d g n := by
  rw [mean,mean,sum_congr rfl (fun m hm => h m (mem_cell.mp hm).1)]

theorem mean_mono (h : ∀ m ∈ S, f m ≤ g m) (d n : ℕ) :
    mean S d f n ≤ mean S d g n :=
  div_le_div_of_nonneg_right (sum_le_sum fun m hm => h m (mem_cell.mp hm).1) (by positivity)

theorem mean_nonneg (h : ∀ m ∈ S, 0 ≤ f m) (d n : ℕ) : 0 ≤ mean S d f n :=
  div_nonneg (sum_nonneg fun m hm => h m (mem_cell.mp hm).1) (by positivity)

theorem mean_sq_nn (S : Finset ℕ) (d : ℕ) (f : Mass) (n : ℕ) :
    0 ≤ mean S d (fun m => (f m)^2) n :=
  mean_nonneg (fun _ _ => sq_nonneg _) _ _

theorem mean_sum {ι : Type} (S : Finset ℕ) (d n : ℕ) (I : Finset ι) (F : ι → Mass) :
    mean S d (fun m => ∑ i ∈ I, F i m) n = ∑ i ∈ I, mean S d (F i) n := by
  rw [mean,sum_comm,sum_div]
  rfl

theorem mean_sub (S : Finset ℕ) (d n : ℕ) (f g : Mass) :
    mean S d (fun m => f m - g m) n = mean S d f n - mean S d g n := by
  rw [mean,mean,mean,sum_sub_distrib,sub_div]

theorem mean_scale (S : Finset ℕ) (d n : ℕ) (c : ℝ) (f : Mass) :
    mean S d (fun m => c*f m) n = c*mean S d f n := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_const (hn : n ∈ S) (d : ℕ) (c : ℝ) : mean S d (fun _ => c) n = c := by
  rw [mean,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (cell_pos d hn).ne']

theorem mean_fixed (hn : n ∈ S) (hf : PeriodicAt d f) : mean S d f n = f n := by
  rw [← mean_const hn d (f n),mean,mean]
  exact congrArg (· / ((cell S d n).card:ℝ))
    (sum_congr rfl fun _ hm => hf.modEq (mem_cell.mp hm).2)

theorem mean_pull (hf : PeriodicAt d f) (S : Finset ℕ) (g : Mass) (n : ℕ) :
    mean S d (fun m => f m * g m) n = f n * mean S d g n := by
  rw [mean,mean,← mul_div_assoc,mul_sum]
  exact congrArg (· / ((cell S d n).card:ℝ))
    (sum_congr rfl fun m hm => congrArg (· * g m) (hf.modEq (mem_cell.mp hm).2))

theorem mean_jensen (S : Finset ℕ) (d n : ℕ) (f : Mass) :
    (mean S d f n)^2 ≤ mean S d (fun m => (f m)^2) n := by
  have hh := sum_mul_sq_le_sq_mul_sq (cell S d n) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  by_cases hc : (cell S d n).card = 0
  · simp [mean,hc]
  · have ht : (0:ℝ) < (cell S d n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    unfold mean
    field_simp
    nlinarith only [hh]

theorem mean_cs (S : Finset ℕ) (d n : ℕ) (f g : Mass) :
    (mean S d (fun m => f m*g m) n)^2 ≤
      mean S d (fun m => (f m)^2) n * mean S d (fun m => (g m)^2) n := by
  rw [mean,mean,mean,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)

theorem Chart.whole (h : Chart L S) (hn : n ∈ S) (f : Mass) : mean S L f n = f n := by
  have he : cell S L n = {n} := by
    ext m
    rw [mem_singleton,mem_cell]
    constructor
    · rintro ⟨hm,hmn⟩
      rwa [Nat.mod_eq_of_lt (mem_range.mp (h.inside hm)),
        Nat.mod_eq_of_lt (mem_range.mp (h.inside hn))] at hmn
    · rintro rfl
      exact ⟨hn,rfl⟩
  simp [mean,he]

theorem Chart.cross (h : Chart L S) (hd : d ∣ L) (he : e ∣ L)
    (hn : n ∈ S) (f : Mass) :
    ((cell S e n).card:ℝ) * ∑ x ∈ cell S d n, mean S e f x =
      ((cell S (Nat.lcm d e) n).card:ℝ) * ∑ y ∈ cell S (Nat.gcd d e) n, f y := by
  calc
    _ = ∑ x ∈ cell S d n, ∑ y ∈ S, if x % e = y % e then f y else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      have hx' := (mem_cell.mp hx).1
      rw [h.uniform _ he n hn x hx',mean,mul_div_cancel₀ _ (cell_pos e hx').ne',cell,fiber,
        sum_filter]
      exact sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
    _ = _ := by
      rw [sum_comm]
      conv_rhs =>
        rhs
        rw [cell,fiber,sum_filter]
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      by_cases h0 : y % Nat.gcd d e = n % Nat.gcd d e
      · obtain ⟨a,ha,ha1,ha2⟩ := h.joint _ _ hd he n hn y hy (Nat.ModEq.symm h0)
        change ((Dy03LowSieve.joint S d n e y).card:ℝ) * f y = _
        rw [ite_eq_left h0,joint_lcm ha1 ha2,h.uniform _ (Nat.lcm_dvd hd he) a ha n hn]
      · rw [ite_eq_right h0]
        change ((Dy03LowSieve.joint S d n e y).card:ℝ) * f y = _
        rw [joint_empty h0,card_empty,Nat.cast_zero,zero_mul,mul_zero]

theorem Chart.iterate (h : Chart L S) (hd : d ∣ L) (he : e ∣ L)
    (hn : n ∈ S) (f : Mass) :
    mean S d (mean S e f) n = mean S (Nat.gcd d e) f n := by
  have ht := h.cross hd he hn (fun _ => 1)
  have h1 : (∑ x ∈ cell S d n, mean S e (fun _ => 1) x) = ((cell S d n).card:ℝ) := by
    rw [sum_congr rfl (fun _ hm => mean_const (mem_cell.mp hm).1 e (1:ℝ))]
    simp only [sum_const,nsmul_eq_mul,mul_one]
  rw [h1,sum_const,nsmul_eq_mul,mul_one] at ht
  rw [mean,mean,div_eq_div_iff (cell_pos d hn).ne' (cell_pos _ hn).ne']
  apply mul_left_cancel₀ (cell_pos e hn).ne'
  rw [← mul_assoc,h.cross hd he hn,mul_comm _ ((cell S d n).card:ℝ),← mul_assoc,ht]
  ring

theorem Chart.tower (h : Chart L S) (hd : d ∣ e) (he : e ∣ L) (hn : n ∈ S) (f : Mass) :
    mean S d (mean S e f) n = mean S d f n := by
  rw [h.iterate (hd.trans he) he hn,Nat.gcd_eq_left hd]

theorem Chart.reduce (h : Chart L S) (hd : d ∣ L) (he : e ∣ L) (hn : n ∈ S)
    (hf : PeriodicAt e f) : mean S d f n = mean S (Nat.gcd d e) f n := by
  rw [← h.iterate hd he hn]
  exact mean_congr (fun _ hm => (mean_fixed hm hf).symm) _ _

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Sector
/-! 在模 t 的每个格内，按 t 的倍数细分。第 d 层只保留不能由中间格的均值恢复的部分。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset ArithmeticFunction
noncomputable section

def sector (S : Finset ℕ) (t d : ℕ) (f : Mass) (n : ℕ) :=
  layer (fun i => mean S (t*i) f n) (d/t)

def levels (A : Finset ℕ) (t : ℕ) := A.filter (fun i => t ∣ i)

def project (S A : Finset ℕ) (t : ℕ) (f : Mass) (n : ℕ) :=
  ∑ d ∈ levels A t, sector S t d f n

variable {L t d e i j n : ℕ} {S A : Finset ℕ} {f g : Mass}

theorem mem_levels : d ∈ levels A t ↔ d ∈ A ∧ t ∣ d := mem_filter

theorem levels_one (A : Finset ℕ) : levels A 1 = A := by
  ext n
  simp only [mem_levels,one_dvd,and_true]

theorem sector_one (S : Finset ℕ) (d : ℕ) (f : Mass) (n : ℕ) :
    sector S 1 d f n = layer (fun i => mean S i f n) d := by
  simp only [sector,one_mul,Nat.div_one]

theorem scaled_dvd (ht : t ∣ d) (hi : i ∈ (d/t).divisors) : t*i ∣ d := by
  have hh := mul_dvd_mul_left t (Nat.mem_divisors.mp hi).1
  rwa [Nat.mul_div_cancel' ht] at hh

theorem sector_period (ht : t ∣ d) (S : Finset ℕ) (f : Mass) :
    PeriodicAt d (sector S t d f) := by
  intro n
  unfold sector layer
  apply sum_congr rfl
  intro i hi
  exact congrArg ((moebius (d/t/i):ℝ)*·) (((mean_period S (t*i) f).up (scaled_dvd ht hi)) n)

theorem sector_congr (h : ∀ m ∈ S, f m = g m) (t d n : ℕ) :
    sector S t d f n = sector S t d g n := by
  unfold sector layer
  exact sum_congr rfl fun i _ => congrArg _ (mean_congr h (t*i) n)

theorem sector_sum {ι : Type} (S : Finset ℕ) (t d n : ℕ) (I : Finset ι) (F : ι → Mass) :
    sector S t d (fun x => ∑ i ∈ I, F i x) n = ∑ i ∈ I, sector S t d (F i) n := by
  unfold sector layer
  simp_rw [mean_sum,mul_sum]
  exact sum_comm

theorem Chart.div_pos (h : Chart L S) (ht : t ∣ d) (hd : d ∣ L) : 0 < d/t := by
  have h0 := Nat.pos_of_dvd_of_pos hd h.pos
  apply Nat.div_pos (Nat.le_of_dvd h0 ht) (Nat.pos_of_dvd_of_pos ht h0)

theorem Chart.sector_mean (h : Chart L S) (htd : t ∣ d) (hte : t ∣ e)
    (hd : d ∣ L) (he : e ∣ L) (hn : n ∈ S) (f : Mass) :
    mean S e (sector S t d f) n = if d ∣ e then sector S t d f n else 0 := by
  have ht : 0 < t := Nat.pos_of_dvd_of_pos (htd.trans hd) h.pos
  have hi : d/t ∣ e/t ↔ d ∣ e := by
    rw [← Nat.mul_dvd_mul_iff_left ht,Nat.mul_div_cancel' htd,Nat.mul_div_cancel' hte]
  have hh := layer_gcd (fun i => mean S (t*i) f n) (h.div_pos hte he) (d/t) (h.div_pos htd hd)
  rw [if_congr hi rfl rfl] at hh
  refine Eq.trans ?_ hh
  unfold sector layer
  rw [mean_sum]
  apply sum_congr rfl
  intro i hdiv
  dsimp only
  rw [mean_scale,h.iterate he ((scaled_dvd htd hdiv).trans hd) hn,
    ← Nat.gcd_mul_left,Nat.mul_div_cancel' hte]

theorem Chart.mean_pair (h : Chart L S) (ht : t ∣ e) (he : e ∣ L)
    (hn : n ∈ S) (hf : PeriodicAt e f) (g : Mass) :
    mean S t (fun m => f m * g m) n = mean S t (fun m => f m * mean S e g m) n := by
  rw [← h.tower ht he hn (fun m => f m * g m)]
  exact mean_congr (fun _ _ => mean_pull hf _ _ _) _ _

theorem Chart.drop (h : Chart L S) (htd : t ∣ d) (hte : t ∣ e)
    (hd : d ∣ L) (he : e ∣ L) (hn : n ∈ S) (hne : ¬ d ∣ e)
    (hf : PeriodicAt e f) (g : Mass) :
    mean S t (fun m => f m * sector S t d g m) n = 0 := by
  rw [h.mean_pair hte he hn hf,← mean_const hn t 0]
  refine mean_congr (fun m hm => ?_) _ _
  rw [h.sector_mean htd hte hd he hm,ite_eq_right hne,mul_zero]

theorem Chart.orthogonal (h : Chart L S) (htd : t ∣ d) (hte : t ∣ e)
    (hd : d ∣ L) (he : e ∣ L) (hn : n ∈ S) (hne : d ≠ e) (f g : Mass) :
    mean S t (fun m => sector S t d f m * sector S t e g m) n = 0 := by
  by_cases h1 : e ∣ d
  · simp_rw [mul_comm (sector S t d f _)]
    exact h.drop htd hte hd he hn (fun h0 => hne (Nat.dvd_antisymm h0 h1)) (sector_period hte _ _) _
  · exact h.drop hte htd he hd hn h1 (sector_period htd _ _) _

theorem Chart.sector_period_zero (h : Chart L S) (htd : t ∣ d) (hte : t ∣ e)
    (hd : d ∣ L) (he : e ∣ L) (hn : n ∈ S) (hne : ¬ d ∣ e) (hf : PeriodicAt e f) :
    sector S t d f n = 0 := by
  have hh := h.sector_mean htd hte hd he hn f
  rw [ite_eq_right hne] at hh
  rw [← hh]
  unfold sector layer
  rw [mean_sum]
  refine sum_congr rfl (fun i hi => ?_)
  dsimp only
  rw [mean_scale,h.iterate he ((scaled_dvd htd hi).trans hd) hn,
    h.reduce ((scaled_dvd htd hi).trans hd) he hn hf,Nat.gcd_comm e]

theorem Chart.sector_finer (h : Chart L S) (ht : t ∣ d) (hd : d ∣ L)
    (hn : n ∈ S) (f : Mass) : sector S 1 d (sector S t d f) n = sector S 1 d f n := by
  have hd' := Nat.pos_of_dvd_of_pos hd h.pos
  change sector S 1 d (fun m => ∑ i ∈ (d/t).divisors,
    (moebius (d/t/i):ℝ)*mean S (t*i) f m) n = sector S 1 d f n
  rw [sector_sum,sum_eq_single_of_mem (d/t) (Nat.mem_divisors_self _ (h.div_pos ht hd).ne')]
  · simp only [Nat.div_self (h.div_pos ht hd),moebius_apply_one,Int.cast_one,one_mul,Nat.mul_div_cancel' ht]
    rw [sector_one,sector_one]
    unfold layer
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [h.tower (Nat.mem_divisors.mp hi).1 hd hn]
  · intro i hi hne
    have hid := scaled_dvd ht hi
    have ht0 := Nat.pos_of_dvd_of_pos ht hd'
    have hn' : ¬d ∣ t*i := by
      intro h1
      apply hne
      apply Nat.eq_of_mul_eq_mul_left ht0
      rw [Nat.mul_div_cancel' ht]
      exact Nat.dvd_antisymm hid h1
    exact h.sector_period_zero (one_dvd _) (one_dvd _) hd (hid.trans hd) hn hn'
      (fun m => congrArg ((moebius (d/t/i):ℝ)*·) (mean_period _ _ _ m))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Project
/-! 因子封闭的模数族在每个格上都有显式正交投影。投影保留族内所有更细的平均。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

structure DivisorFamily (L : ℕ) (A : Finset ℕ) : Prop where
  one : 1 ∈ A
  dvd : ∀ d ∈ A, d ∣ L
  closed : ∀ d ∈ A, ∀ e : ℕ, e ∣ d → e ∈ A

def LocalBound (S A : Finset ℕ) (f : Mass) (M : ℝ) :=
  ∀ t ∈ A, ∀ n ∈ S, mean S t (fun m => (project S A t f m)^2) n ≤ M^2

variable {L t d e n D : ℕ} {S A : Finset ℕ} {f g : Mass}

theorem divisor_family (hl : 0 < L) : DivisorFamily L L.divisors :=
  ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hl.ne'⟩,fun _ hd => (Nat.mem_divisors.mp hd).1,
    fun _ hd _ h => Nat.mem_divisors.mpr ⟨h.trans (Nat.mem_divisors.mp hd).1,hl.ne'⟩⟩

theorem Chart.sector_restore (h : Chart L S) (ha : DivisorFamily L A)
    (he : e ∈ A) (ht : t ∣ e) (f : Mass) (n : ℕ) :
    (∑ d ∈ (levels A t).filter (fun d => d ∣ e), sector S t d f n) = mean S e f n := by
  have ht' := Nat.pos_of_dvd_of_pos (ht.trans (ha.dvd _ he)) h.pos
  have hk := h.div_pos ht (ha.dvd _ he)
  have hh := restore (fun i => mean S (t*i) f n) hk
  rw [Nat.mul_div_cancel' ht] at hh
  refine Eq.trans ?_ hh
  refine sum_bij' (fun d _ => d/t) (fun i _ => t*i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    obtain ⟨hd,hde⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_div_iff_right (mem_levels.mp hd).2 ht).mpr hde,hk.ne'⟩
  · intro i hi
    have hi' := scaled_dvd ht hi
    exact mem_filter.mpr ⟨mem_levels.mpr ⟨ha.closed _ he _ hi',dvd_mul_right _ _⟩,hi'⟩
  · exact fun _ hd => Nat.mul_div_cancel' (mem_levels.mp (mem_filter.mp hd).1).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ ht'

theorem Chart.project_mean (h : Chart L S) (ha : DivisorFamily L A)
    (he : e ∈ A) (ht : t ∣ e) (hn : n ∈ S) (f : Mass) :
    mean S e (project S A t f) n = mean S e f n := by
  unfold project
  rw [← h.sector_restore ha he ht f n,mean_sum,sum_filter]
  exact sum_congr rfl fun d hd => h.sector_mean (mem_levels.mp hd).2 ht
    (ha.dvd _ (mem_levels.mp hd).1) (ha.dvd _ he) hn _

theorem Chart.complete (h : Chart L S) (ht : t ∣ L) (hn : n ∈ S) (f : Mass) :
    project S L.divisors t f n = f n := by
  rw [← h.whole hn (project _ _ _ _),h.project_mean (divisor_family h.pos)
    (Nat.mem_divisors_self _ h.pos.ne') ht hn,h.whole hn]

theorem Chart.project_pair (h : Chart L S) (ha : DivisorFamily L A)
    (he : e ∈ A) (ht : t ∣ e) (hd : d ∣ e) (hn : n ∈ S)
    (hf : PeriodicAt e f) (g : Mass) :
    mean S t (fun m => f m * project S A d g m) n = mean S t (fun m => f m * g m) n := by
  rw [h.mean_pair ht (ha.dvd _ he) hn hf,h.mean_pair ht (ha.dvd _ he) hn hf g]
  exact mean_congr (fun m hm => congrArg (f m * ·) (h.project_mean ha he hd hm _)) _ _

theorem Chart.reproduce (h : Chart L S) (ha : DivisorFamily L A)
    (hd : d ∣ t) (hn : n ∈ S) (f g : Mass) :
    mean S t (fun m => project S A t f m * project S A d g m) n =
      mean S t (fun m => project S A t f m * g m) n := by
  have hf : project S A t f = fun m => ∑ i ∈ levels A t, sector S t i f m := rfl
  simp only [hf,sum_mul,mean_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hi,ht⟩ := mem_levels.mp hi
  exact h.project_pair ha hi ht (hd.trans ht) hn (sector_period ht _ _) _

theorem Chart.energy_id (h : Chart L S) (ha : DivisorFamily L A)
    (hn : n ∈ S) (t : ℕ) (f : Mass) :
    mean S t (fun m => (project S A t f m)^2) n =
      mean S t (fun m => project S A t f m * f m) n := by
  simp only [sq]
  exact h.reproduce ha (dvd_refl _) hn _ _

theorem Chart.parseval (h : Chart L S) (ha : DivisorFamily L A)
    (hn : n ∈ S) (t : ℕ) (f : Mass) :
    (∑ d ∈ levels A t, mean S t (fun m => (sector S t d f m)^2) n) =
      mean S t (fun m => (project S A t f m)^2) n := by
  simp only [project,sq,sum_mul,mul_sum,mean_sum]
  symm
  refine sum_congr rfl fun d hd => ?_
  apply sum_eq_single_of_mem d hd
  intro e he hne
  obtain ⟨hd,htd⟩ := mem_levels.mp hd
  obtain ⟨he,hte⟩ := mem_levels.mp he
  exact h.orthogonal hte htd (ha.dvd _ he) (ha.dvd _ hd) hn hne f f

theorem Chart.full_energy (h : Chart L S) (ht : t ∣ L) (hn : n ∈ S) (f : Mass) :
    (∑ d ∈ levels L.divisors t, mean S t (fun m => (sector S t d f m)^2) n) =
      mean S t (fun m => (f m)^2) n := by
  rw [h.parseval (divisor_family h.pos) hn]
  exact mean_congr (fun _ hm => congrArg (· ^ 2) (h.complete ht hm _)) _ _

theorem project_test (ha : A ⊆ Icc 1 D) (S : Finset ℕ) (t : ℕ) (f : Mass) :
    Test D (project S A t f) := by
  refine test_sum (levels A t) (fun d => sector S t d f) (fun d hd => ?_)
  exact Test.period (ha (mem_levels.mp hd).1) (sector_period (mem_levels.mp hd).2 _ _)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03DivisorBound
/-! 正因子个数与分层的平方和。所有计数都保留为实数，以便代回条件平均。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset ArithmeticFunction
noncomputable section

def tau (d : ℕ) : ℝ := d.divisors.card

def Limited (A : Finset ℕ) (B : ℝ) := ∀ d ∈ A, tau d ≤ B

def squareSum (S A : Finset ℕ) (f : Mass) (n : ℕ) :=
  ∑ d ∈ A, (sector S 1 d f n)^2

variable {L t d e n : ℕ} {A S : Finset ℕ} {B M : ℝ} {f : Mass}

theorem tau_nn (d : ℕ) : 0 ≤ tau d := Nat.cast_nonneg _

theorem tau_dvd (he : 0 < e) (hd : d ∣ e) : tau d ≤ tau e :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd he.ne' hd))

theorem tau_mul (d e : ℕ) : tau (d*e) ≤ tau d * tau e := by
  have hh : (d*e).divisors ⊆
      (d.divisors ×ˢ e.divisors).image (fun p => p.1*p.2) := by
    intro i hi
    obtain ⟨hi,h0⟩ := Nat.mem_divisors.mp hi
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hi
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨ha,left_ne_zero_of_mul h0⟩,Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul h0⟩⟩,rfl⟩
  have hu := (card_le_card hh).trans card_image_le
  rw [card_product] at hu
  unfold tau
  exact_mod_cast hu

theorem tau_lcm (hd : 0 < d) (he : 0 < e) :
    tau (Nat.lcm d e) ≤ tau d * tau e :=
  (tau_dvd (Nat.mul_pos hd he) (Nat.lcm_dvd_mul d e)).trans (tau_mul _ _)

theorem squareSum_nn (S A : Finset ℕ) (f : Mass) (n : ℕ) :
    0 ≤ squareSum S A f n := sum_nonneg fun _ _ => sq_nonneg _

theorem cauchy_size {ι : Type} (I : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ I, g i)^2 ≤ (I.card:ℝ) * ∑ i ∈ I, (g i)^2 := by
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) g

theorem sector_majorant (S : Finset ℕ) (d : ℕ) (f : Mass) (n : ℕ) :
    (sector S 1 d f n)^2 ≤ tau d * ∑ i ∈ d.divisors, mean S i (fun m => (f m)^2) n := by
  rw [sector_one,layer]
  apply (cauchy_size _ _).trans
  apply mul_le_mul_of_nonneg_left _ (tau_nn _)
  apply sum_le_sum
  intro i _
  have h0 : |(moebius (d/i):ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast (abs_moebius_le_one (n := d/i))
  have h1 := sq_le_sq.mpr (h0.trans (le_abs_self _))
  rw [mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (h1.trans_eq (one_pow 2))).trans (mean_jensen _ _ _ _)

theorem Chart.sector_energy (h : Chart L S) (hd : d ∣ L) (ht : t ∣ d) (hn : n ∈ S)
    (hb : tau d ≤ B) (f : Mass) :
    mean S t (fun m => (sector S 1 d f m)^2) n ≤
      B^2 * ∑ i ∈ t.divisors, mean S i (fun m => (sector S t d f m)^2) n := by
  let F := sector S t d f
  let g : Mass := fun m => (F m)^2
  have ht' := ht.trans hd
  have ht0 := Nat.pos_of_dvd_of_pos ht' h.pos
  have h1 (m : ℕ) (hm : m ∈ S) :
      (sector S 1 d f m)^2 ≤ tau d * ∑ i ∈ d.divisors, mean S i g m := by
    rw [← h.sector_finer ht hd hm]
    exact sector_majorant _ _ _ _
  apply (mean_mono h1 t n).trans
  rw [mean_scale,mean_sum]
  let T := ∑ i ∈ t.divisors, mean S i g n
  have hg : ∀ m ∈ S, 0 ≤ g m := fun _ _ => sq_nonneg _
  have ht1 : 0 ≤ T := sum_nonneg fun _ _ => mean_nonneg hg _ _
  have h2 : (∑ i ∈ d.divisors, mean S t (mean S i g) n) ≤ ∑ _i ∈ d.divisors, T := by
    refine sum_le_sum fun i hi => ?_
    rw [h.iterate ht' ((Nat.mem_divisors.mp hi).1.trans hd) hn]
    exact single_le_sum (f := fun j => mean S j g n) (fun _ _ => mean_nonneg hg _ _)
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left t i,ht0.ne'⟩)
  rw [sum_const,nsmul_eq_mul] at h2
  refine (mul_le_mul_of_nonneg_left h2 (tau_nn d)).trans ?_
  change tau d * (tau d*T) ≤ B^2*T
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_nn _) hb 2) ht1

end
end GoldbachResearch.Dy03LowSieve

-- Dy03EnergyLayers
/-! 先固定一个格，再把各频率按与该格模数的最大公因数分组。只损失因子个数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

variable {L t d e n s : ℕ} {A S : Finset ℕ} {B M : ℝ} {f : Mass}

theorem Limited.one (h : Limited A B) (h1 : 1 ∈ A) : 1 ≤ B := by
  simpa [tau] using h _ h1

theorem LocalBound.submean (hm : LocalBound S A f M) (h : Chart L S)
    (ha : DivisorFamily L A) (ht : t ∈ A) (hd : d ∣ t) (hn : n ∈ S) :
    (∑ e ∈ levels A t, mean S d (fun m => (sector S t e f m)^2) n) ≤ M^2 := by
  have h1 := ha.dvd _ ht
  have h2 (e : ℕ) : mean S d (fun m => (sector S t e f m)^2) n =
      mean S d (mean S t (fun m => (sector S t e f m)^2)) n := (h.tower hd h1 hn _).symm
  simp_rw [h2]
  rw [← mean_sum]
  refine le_trans ?_ (mean_const hn d (M^2)).le
  apply mean_mono
  intro m hmn
  rw [h.parseval ha hmn]
  exact hm t ht m hmn

theorem LocalBound.multiples (hm : LocalBound S A f M) (h : Chart L S)
    (ha : DivisorFamily L A) (hb : Limited A B) (hn : n ∈ S) (t : ℕ) :
    (∑ d ∈ levels A t, mean S t (fun m => (sector S 1 d f m)^2) n) ≤ B^3 * M^2 := by
  have hb0 : 0 ≤ B := zero_le_one.trans (hb.one ha.one)
  by_cases ht : t ∈ A
  · calc
      _ ≤ ∑ d ∈ levels A t, B^2 *
          ∑ i ∈ t.divisors, mean S i (fun m => (sector S t d f m)^2) n := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hd,htd⟩ := mem_levels.mp hd
        exact h.sector_energy (ha.dvd _ hd) htd hn (hb _ hd) _
      _ ≤ B^2 * ∑ _i ∈ t.divisors, M^2 := by
        rw [← mul_sum,sum_comm]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ hi =>
          hm.submean h ha ht (Nat.mem_divisors.mp hi).1 hn) (sq_nonneg _)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_assoc,pow_succ B 2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ ht) (sq_nonneg _))
          (sq_nonneg _)
  · have he : levels A t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact ht (ha.closed _ (mem_levels.mp hd).1 _ (mem_levels.mp hd).2)
    rw [he,sum_empty]
    positivity

theorem LocalBound.squares (hm : LocalBound S A f M) (h : Chart L S)
    (ha : DivisorFamily L A) (hb : Limited A B) (hs : s ∣ L) (hn : n ∈ S) :
    mean S s (squareSum S A f) n ≤ tau s * (B^3*M^2) := by
  have h0 : ∀ d ∈ A, Nat.gcd s d ∈ s.divisors :=
    fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,(Nat.pos_of_dvd_of_pos hs h.pos).ne'⟩
  unfold squareSum
  rw [mean_sum,← sum_fiberwise_of_maps_to h0]
  refine le_trans ?_ (show (∑ _i ∈ s.divisors, B^3*M^2) = tau s * (B^3*M^2) by
    rw [sum_const,nsmul_eq_mul]; rfl).le
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (hm.multiples h ha hb hn i)
  let T := A.filter (fun d => Nat.gcd s d = i)
  have ht : T ⊆ levels A i := by
    intro d hd
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    exact mem_levels.mpr ⟨hd,hd' ▸ Nat.gcd_dvd_right s d⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => mean_sq_nn _ _ _ _))
  apply sum_le_sum
  intro d hd
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  rw [h.reduce hs (ha.dvd _ hd) hn (sector_period (one_dvd d) _ _).sq,he]

theorem LocalBound.sq_product (hm : LocalBound S A f M) (h : Chart L S)
    (ha : DivisorFamily L A) (hb : Limited A B) (ht : t ∈ A) (hd : d ∈ A) (hn : n ∈ S) :
    mean S t (fun m => (sector S 1 d f m)^2 * squareSum S A f m) n ≤
      (B^5*M^2) * mean S t (fun m => (sector S 1 d f m)^2) n := by
  have ht' := ha.dvd _ ht
  have hd' := ha.dvd _ hd
  have hs := Nat.lcm_dvd ht' hd'
  have hb0 : 0 ≤ B := zero_le_one.trans (hb.one ha.one)
  have h1 : tau (Nat.lcm t d) ≤ B^2 := by
    rw [sq]
    exact (tau_lcm (Nat.pos_of_dvd_of_pos ht' h.pos) (Nat.pos_of_dvd_of_pos hd' h.pos)).trans
      (mul_le_mul (hb _ ht) (hb _ hd) (tau_nn _) hb0)
  have hp := ((sector_period (one_dvd d) S f).up (Nat.dvd_lcm_right t d)).sq
  rw [h.mean_pair (Nat.dvd_lcm_left _ _) hs hn hp,← mean_scale]
  refine mean_mono (fun m hm' => ?_) _ _
  rw [mul_comm (B^5*M^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (hm.squares h ha hb hs hm').trans
  exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ B^3*M^2)).trans_eq (by ring)

theorem LocalBound.squareSum_sq (hm : LocalBound S A f M) (h : Chart L S)
    (ha : DivisorFamily L A) (hb : Limited A B) (ht : t ∈ A) (hn : n ∈ S) :
    mean S t (fun m => (squareSum S A f m)^2) n ≤ B^9*M^4 := by
  have hb0 : 0 ≤ B := zero_le_one.trans (hb.one ha.one)
  have he (m : ℕ) : (squareSum S A f m)^2 =
      ∑ d ∈ A, (sector S 1 d f m)^2 * squareSum S A f m := by
    rw [← sum_mul,sq]
    rfl
  simp_rw [he]
  rw [mean_sum]
  apply (sum_le_sum fun d hd => hm.sq_product h ha hb ht hd hn).trans
  rw [← mul_sum,← mean_sum]
  have hh := (hm.squares h ha hb (ha.dvd _ ht) hn).trans
    (mul_le_mul_of_nonneg_right (hb _ ht) (by positivity : 0 ≤ B^3*M^2))
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ B^5*M^2)).trans_eq (by ring)

end
end GoldbachResearch.Dy03LowSieve
