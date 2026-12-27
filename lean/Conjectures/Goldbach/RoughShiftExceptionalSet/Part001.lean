import Conjectures.Goldbach.RoughShiftCertificate

/-! 研究台的粗合数平移题。这里保留重复素因子，并固定所有有序非对角项的方向。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def scale (N : ℕ) : ℝ :=
  2 * (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1)^2 else 1) *
    (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
    (N : ℝ) / (Real.log (N : ℝ))^2

def rough (N : ℕ) : Finset ℕ := by
  classical
  exact (Ico 2 N).filter (fun n : ℕ =>
    ∀ p : ℕ, p ∈ n.primeFactors → (N : ℝ) ^ (50 / 309 : ℝ) ≤ (p : ℝ))

def bad (N : ℕ) : Finset ℕ :=
  (rough N).filter (fun n => ¬ n.Prime ∧ (N - n).Prime)

def gold (N : ℕ) : ℝ :=
  (((range N).filter (fun p => p.Prime ∧ (N - p).Prime)).card : ℝ)

def overlap (B : Finset ℕ) (a b : ℕ) : ℝ :=
  (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)

def cost (B A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A.erase a, overlap B a b

def pool (N : ℕ) := range (N / 100 + 1)

def Fits (N : ℕ) (Y : ℝ) (B A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 100 * a ≤ N) ∧
  10 * (N : ℝ) ≤ (A.card : ℝ) * Y ∧
  (N : ℝ) * cost B A ≤ 10 * ((A.card : ℝ) * Y)^2

def Search (N : ℕ) (Y : ℝ) (B : Finset ℕ) : Prop := ∃ A : Finset ℕ, Fits N Y B A

def Target : Prop :=
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → Search N (scale N) (bad N)

theorem mem_pool {N a : ℕ} : a ∈ pool N ↔ 100 * a ≤ N := by
  rw [pool, mem_range]
  omega

theorem bad_lt {N u : ℕ} (hu : u ∈ bad N) : u < N := by
  classical
  exact (mem_Ico.mp (mem_filter.mp (show u ∈ rough N from (mem_filter.mp hu).1)).1).2

theorem cost_nonneg (B A : Finset ℕ) : 0 ≤ cost B A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem Fits.pos {N : ℕ} {Y : ℝ} {B A : Finset ℕ} (h : Fits N Y B A)
    (hN : 0 < N) : 0 < (A.card : ℝ) ∧ 0 < Y := by
  have hxy : 0 < (A.card : ℝ) * Y := lt_of_lt_of_le (by positivity) h.2.1
  have ha := Nat.cast_nonneg (α := ℝ) A.card
  exact ⟨pos_of_mul_pos_left hxy (pos_of_mul_pos_right hxy ha).le,
    pos_of_mul_pos_right hxy ha⟩

/-- 覆盖范围的柯西界保留了对角质量。此处只用研究台的有限能量引理。 -/
theorem mass_quadratic {N : ℕ} {Y : ℝ} {B A : Finset ℕ} (hN : 0 < N)
    (hb : ∀ u ∈ B, u < N) (h : Fits N Y B A) :
    (B.card : ℝ)^2 ≤ 101 / 10 * Y^2 + 101 / 1000 * Y * B.card := by
  have en : ((A.card : ℝ) * B.card)^2 ≤ 101 / 100 * (N : ℝ) *
      (cost B A + (A.card : ℝ) * B.card) := RoughCertificate.energy N B A hb h.1
  have ha := (h.pos hN).1
  have hd := mul_le_mul_of_nonneg_right h.2.1 (show 0 ≤ (A.card : ℝ) * B.card by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  linarith only [en, hd, h.2.2]

theorem mass_lt {N : ℕ} {Y : ℝ} {B : Finset ℕ} (hN : 0 < N)
    (hb : ∀ u ∈ B, u < N) (hs : Search N Y B) :
    (B.card : ℝ) < 3228951 / 1000000 * Y := by
  obtain ⟨A,h⟩ := hs
  have hy := (h.pos hN).2
  have hq := mass_quadratic hN hb h
  by_contra! hu
  have hp := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ (B.card : ℝ) + (3228951 / 1000000 - 101 / 1000) * Y by
      exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hy.le))
  linarith only [hq,hp,sq_pos_of_pos hy]

end
end ExceptionalSetResearch.RoughShift

/-! 对非负有向重叠权作两点质量转移，保留总质量，直到每个权都为零或一。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def kernel (B : Finset ℕ) (a b : ℕ) : ℝ :=
  if b = a then 0 else overlap B a b

def form (P : Finset ℕ) (f : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ P, x i * ∑ j ∈ P, y j * f i j

def price (P : Finset ℕ) (f : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (a : ℕ) : ℝ :=
  (∑ b ∈ P, x b * f a b) + ∑ b ∈ P, x b * f b a

def move (x : ℕ → ℝ) (i j : ℕ) (t : ℝ) (a : ℕ) : ℝ :=
  x a + (if a = i then t else 0) - (if a = j then t else 0)

def Box (P : Finset ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ a ∈ P, 0 ≤ x a ∧ x a ≤ 1

def interior (P : Finset ℕ) (x : ℕ → ℝ) : Finset ℕ :=
  P.filter (fun a => 0 < x a ∧ x a < 1)

variable {P : Finset ℕ} {i j k : ℕ} {x y : ℕ → ℝ} {f : ℕ → ℕ → ℝ}

theorem kernel_nonneg (B : Finset ℕ) (a b : ℕ) : 0 ≤ kernel B a b :=
  ite_nonneg le_rfl (Nat.cast_nonneg _)

theorem kernel_diag (B : Finset ℕ) (a : ℕ) : kernel B a a = 0 := ite_eq_left rfl

theorem move_sum (x : ℕ → ℝ) (hi : i ∈ P) (hj : j ∈ P) (t : ℝ) :
    ∑ a ∈ P, move x i j t a = ∑ a ∈ P, x a := by
  simp only [move, sum_sub_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left hi, ite_eq_left hj]
  ring

theorem move_dot (x g : ℕ → ℝ) (hi : i ∈ P) (hj : j ∈ P) (t : ℝ) :
    ∑ a ∈ P, move x i j t a * g a =
      (∑ a ∈ P, x a * g a) + t * g i - t * g j := by
  simp only [move, sub_mul, add_mul, ite_mul, zero_mul, sum_sub_distrib,
    sum_add_distrib, sum_ite_eq', ite_eq_left hi, ite_eq_left hj]

theorem form_move (f : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (hi : i ∈ P) (hj : j ∈ P)
    (hd : ∀ a, f a a = 0) (t : ℝ) :
    form P f (move x i j t) (move x i j t) =
      form P f x x + t * (price P f x i - price P f x j) - t^2 * (f i j + f j i) := by
  have col (a : ℕ) : (∑ b ∈ P, x b * (t * f b a)) =
      t * ∑ b ∈ P, x b * f b a := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  unfold form price
  rw [move_dot x (fun a => ∑ b ∈ P, move x i j t b * f a b) hi hj t]
  simp_rw [fun a => move_dot x (f a) hi hj t]
  simp only [hd, mul_zero, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, col]
  ring

/-- 从入射总价较高的点向较低的点转移。遇到零或一便停下。 -/
theorem move_down (hf : ∀ a ∈ P, ∀ b ∈ P, 0 ≤ f a b) (hd : ∀ a, f a a = 0)
    (hx : Box P x) (hi : i ∈ interior P x) (hj : j ∈ interior P x) (hne : i ≠ j)
    (hp : price P f x i ≤ price P f x j) :
    ∃ y, Box P y ∧ (∑ a ∈ P, y a) = (∑ a ∈ P, x a) ∧
      form P f y y ≤ form P f x x ∧ (interior P y).card < (interior P x).card := by
  obtain ⟨ip,il,iu⟩ := mem_filter.mp hi
  obtain ⟨jp,jl,ju⟩ := mem_filter.mp hj
  let t := min (1 - x i) (x j)
  have ht : 0 ≤ t := le_min (by linarith) jl.le
  have ti : t ≤ 1 - x i := min_le_left ..
  have tj : t ≤ x j := min_le_right ..
  let z := move x i j t
  have zi : z i = x i + t := by simp [z, move, hne]
  have zj : z j = x j - t := by simp [z, move, hne.symm]
  have other (a : ℕ) (ai : a ≠ i) (aj : a ≠ j) : z a = x a := by simp [z, move, ai, aj]
  refine ⟨z, ?_, move_sum x ip jp t, ?_, ?_⟩
  · intro a ha
    by_cases ai : a = i
    · rw [ai, zi]
      constructor <;> linarith
    by_cases aj : a = j
    · rw [aj, zj]
      constructor <;> linarith
    rw [other a ai aj]
    exact hx a ha
  · unfold z
    rw [form_move f x ip jp hd]
    exact (sub_le_self _ (mul_nonneg (sq_nonneg _) (add_nonneg (hf i ip j jp)
      (hf j jp i ip)))).trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht
        (sub_nonpos.mpr hp)))
  · apply card_lt_card
    constructor
    · intro a ha
      by_cases ai : a = i
      · exact ai.symm ▸ hi
      by_cases aj : a = j
      · exact aj.symm ▸ hj
      rw [interior, mem_filter, other a ai aj] at ha
      exact mem_filter.mpr ha
    · intro hall
      have hzi := (mem_filter.mp (hall hi)).2.2
      have hzj := (mem_filter.mp (hall hj)).2.1
      rw [zi] at hzi
      rw [zj] at hzj
      rcases le_total (1 - x i) (x j) with h|h
      · have : t = 1 - x i := min_eq_left h
        linarith
      · have : t = x j := min_eq_right h
        linarith

/-- 整数总质量下，不能恰有一个未饱和的正权。 -/
theorem pair_or_empty (hx : Box P x) (hs : ∑ a ∈ P, x a = (k : ℝ)) :
    interior P x = ∅ ∨ ∃ i ∈ interior P x, ∃ j ∈ interior P x, i ≠ j := by
  classical
  rcases (interior P x).eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact Or.inl h
  right
  by_contra! h
  have he : interior P x = {i} := by
    ext a
    rw [mem_singleton]
    exact ⟨fun ha => h a ha i hi, fun e => e.symm ▸ hi⟩
  let A := P.filter (fun a => x a = 1)
  have decomp : ∑ a ∈ P, x a = (A.card : ℝ) + ∑ a ∈ interior P x, x a := by
    have hc : (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) := by simp
    rw [hc, interior]
    unfold A
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    obtain ⟨hlo,hhi⟩ := hx a ha
    rcases hlo.eq_or_lt with h0|h0
    · simp [← h0]
    rcases hhi.eq_or_lt with h1|h1
    · simp [h1]
    simp [h0,h1,h1.ne]
  rw [hs, he, sum_singleton] at decomp
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
  have lt : (A.card : ℝ) < k := by linarith
  have gt : (k : ℝ) < ((A.card + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt (Nat.cast_lt.mp lt))) (Nat.cast_lt.mp gt)

def mark (A : Finset ℕ) (a : ℕ) : ℝ := if a ∈ A then 1 else 0

theorem sum_mark {A : Finset ℕ} (ha : A ⊆ P) (g : ℕ → ℝ) :
    ∑ a ∈ P, mark A a * g a = ∑ a ∈ A, g a := by
  have eq : P.filter (fun a => a ∈ A) = A := by
    ext a
    exact mem_filter.trans ⟨And.right, fun h => ⟨ha h,h⟩⟩
  simp only [mark, ite_mul, one_mul, zero_mul, ← sum_filter, eq]

theorem form_mark {A B : Finset ℕ} (ha : A ⊆ P) :
    form P (kernel B) (mark A) (mark A) = cost B A := by
  unfold form cost
  rw [sum_mark ha]
  apply sum_congr rfl
  intro a ha'
  rw [sum_mark ha, ← sum_erase_add _ _ ha',kernel_diag,add_zero]
  exact sum_congr rfl fun b hb => ite_eq_right (mem_erase.mp hb).1

theorem round (hf : ∀ a ∈ P, ∀ b ∈ P, 0 ≤ f a b) (hd : ∀ a, f a a = 0)
    (hx : Box P x) (hs : ∑ a ∈ P, x a = (k : ℝ)) :
    ∃ A ⊆ P, A.card = k ∧ form P f (mark A) (mark A) ≤ form P f x x := by
  classical
  suffices h : ∀ n : ℕ, ∀ w : ℕ → ℝ, Box P w → (∑ a ∈ P, w a) = (k : ℝ) →
      (interior P w).card ≤ n →
      ∃ A ⊆ P, A.card = k ∧ form P f (mark A) (mark A) ≤ form P f w w from
    h _ x hx hs le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw hsum hn
    rcases pair_or_empty hw hsum with hem|⟨a,ha,b,hb,hab⟩
    · let A := P.filter (fun a => w a = 1)
      have sub : A ⊆ P := filter_subset ..
      have eq (a : ℕ) (hap : a ∈ P) : w a = mark A a := by
        obtain ⟨l,u⟩ := hw a hap
        by_cases hc : w a = 1
        · exact hc.trans (show mark A a = 1 from ite_eq_left (mem_filter.mpr ⟨hap,hc⟩)).symm
        have hz : w a = 0 := by
          by_contra hne
          have : a ∈ interior P w := mem_filter.mpr ⟨hap,
            lt_of_le_of_ne l (Ne.symm hne), lt_of_le_of_ne u hc⟩
          simp [hem] at this
        simp [mark,A,hap,hz]
      refine ⟨A,sub,?_,?_⟩
      · have hh := sum_mark sub (fun _ => 1)
        simp only [mul_one, sum_const, nsmul_eq_mul] at hh
        apply Nat.cast_injective (R := ℝ)
        rw [← hsum, sum_congr rfl eq]
        simpa using hh.symm
      · apply le_of_eq
        unfold form
        apply sum_congr rfl
        intro a hap
        rw [eq a hap]
        exact congrArg (fun z => mark A a * z) (sum_congr rfl fun b hbp => by rw [eq b hbp])
    · have step : ∃ y, Box P y ∧ (∑ a ∈ P, y a) = (∑ a ∈ P, w a) ∧
          form P f y y ≤ form P f w w ∧ (interior P y).card < (interior P w).card := by
        rcases le_total (price P f w a) (price P f w b) with h|h
        · exact move_down hf hd hw ha hb hab h
        · exact move_down hf hd hw hb ha hab.symm h
      obtain ⟨y,hy,sy,fy,lt⟩ := step
      obtain ⟨A,ha',hc,hq⟩ := ih _ (lt.trans_le hn) y hy (sy.trans hsum) le_rfl
      exact ⟨A,ha',hc,hq.trans fy⟩

end
end ExceptionalSetResearch.RoughShift

/-! 题目允许任选基数。先消去超额平移，再把最小基数问题化为有上限的实权问题。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def quota (N : ℕ) (Y : ℝ) : ℕ := ⌈10 * (N : ℝ) / Y⌉₊

def Fractional (N : ℕ) (Y : ℝ) (B : Finset ℕ) : Prop :=
  ∃ w : ℕ → ℝ, (∀ a ∈ pool N, 0 ≤ w a ∧ (quota N Y : ℝ) * w a ≤ 1) ∧
    (∑ a ∈ pool N, w a) = 1 ∧ (N : ℝ) * form (pool N) (kernel B) w w ≤ 10 * Y^2

variable {N k : ℕ} {Y : ℝ} {B A : Finset ℕ}

theorem quota_pos (hn : 0 < N) (hy : 0 < Y) : 0 < quota N Y :=
  Nat.ceil_pos.mpr (by positivity)

theorem quota_le (hy : 0 < Y) : quota N Y ≤ k ↔ 10 * (N : ℝ) ≤ k * Y := by
  rw [quota, Nat.ceil_le, div_le_iff₀ hy]

theorem form_scale (P : Finset ℕ) (f : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (c : ℝ) :
    form P f (fun a => c * x a) (fun a => c * x a) = c^2 * form P f x x := by
  unfold form
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem fractional_of_fits (hn : 0 < N) (h : Fits N Y B A) : Fractional N Y B := by
  obtain ⟨ha,hy⟩ := h.pos hn
  have hsub : A ⊆ pool N := fun a hmem => mem_pool.mpr (h.1 a hmem)
  have hk : (quota N Y : ℝ) ≤ A.card := by exact_mod_cast (quota_le hy).mpr h.2.1
  refine ⟨fun a => (A.card : ℝ)⁻¹ * mark A a, ?_, ?_, ?_⟩
  · intro a _
    by_cases hmem : a ∈ A
    · simp only [mark, ite_eq_left hmem, mul_one]
      exact ⟨by positivity, (mul_inv_le_iff₀ ha).mpr (by simpa using hk)⟩
    simp [mark,hmem]
  · rw [← mul_sum]
    have hh := sum_mark hsub (fun _ => 1)
    simp only [mul_one, sum_const, nsmul_eq_mul] at hh
    rw [hh,inv_mul_cancel₀ ha.ne']
  · rw [form_scale,form_mark hsub]
    have hcost := h.2.2
    field_simp
    linarith only [hcost]

theorem exact_of_fractional (hn : 0 < N) (hy : 0 < Y) (h : Fractional N Y B) :
    ∃ A : Finset ℕ, A.card = quota N Y ∧ Fits N Y B A := by
  obtain ⟨w,hw,hs,he⟩ := h
  let k := quota N Y
  have hk : 0 < k := quota_pos hn hy
  let x := fun a => (k : ℝ) * w a
  have hx : Box (pool N) x :=
    fun a ha => ⟨mul_nonneg (Nat.cast_nonneg _) (hw a ha).1, (hw a ha).2⟩
  have sx : ∑ a ∈ pool N, x a = (k : ℝ) := by
    unfold x
    rw [← mul_sum,hs,mul_one]
  obtain ⟨A,ha,hc,hcost⟩ := round
    (fun a _ b _ => kernel_nonneg B a b) (kernel_diag B) hx sx
  refine ⟨A,hc,(fun _ hmem => mem_pool.mp (ha hmem)),(quota_le hy).mp hc.ge,?_⟩
  rw [hc]
  unfold x at hcost
  rw [form_mark ha, form_scale] at hcost
  apply (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) N)).trans
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (k : ℝ))]

theorem search_iff_fractional (hn : 0 < N) (hy : 0 < Y) :
    Search N Y B ↔ Fractional N Y B := by
  constructor
  · rintro ⟨A,ha⟩
    exact fractional_of_fits hn ha
  · intro h
    obtain ⟨A,_,ha⟩ := exact_of_fractional hn hy h
    exact ⟨A,ha⟩

theorem search_iff_quota (hn : 0 < N) :
    Search N Y B ↔ ∃ A : Finset ℕ, A.card = quota N Y ∧ Fits N Y B A := by
  constructor
  · rintro ⟨A,ha⟩
    exact exact_of_fractional hn (ha.pos hn).2 (fractional_of_fits hn ha)
  · rintro ⟨A,_,ha⟩
    exact ⟨A,ha⟩

end
end ExceptionalSetResearch.RoughShift
