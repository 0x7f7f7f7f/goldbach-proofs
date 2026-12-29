import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B016
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open OAI.NumberTheory.RankCircuits.NSA

-- OAI.NumberTheory.EllipticRank.Bisq.Reads
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {V : (C.views g).Obj}

set_option synthInstance.maxSize 2048 in
theorem reads_ravg {I : NSA.Obj} [Testable I] [HFinite I] [Nonempty I]
    {f : I → G.R} {p : I → g.R} (h : ∀ i, V.Reads (f i) (p i))
    (l : Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    V.Reads (ravg f) (ravg p) := by
  let b i := V.rel (f i)
  have lb : Legal b := legal_fun fun _ _ x =>
    (Chart.legal_rel.app (legal_all (show C.Chart g from V))).map (l.map x)
  have e : V.rel (ravg f) = ravg b := by
    simp only [b,Chart.rel,div_eq_inv_mul]
    exact (ravg_mul _ l).symm
  rw [reads_iff,e]
  obtain ⟨a,k⟩ := lb.approxRes
  have j (i : I) : Growth.AlmostEq g.v (a i) (p i).val := by
    have e : g.Tiny ((b i).val - (p i).val) := V.reads_iff.mp (h i)
    exact Growth.AlmostEq.trans (Scale.Tiny.mono (G := G) (k i) V.le) e
  have l₁ := reval_approx (HDist.measure (HDist.unif I)) (legal_ieval_const a) k
  have l₂ := reval_approx (HDist.measure (HDist.unif I)) (legal_ieval_const a) j
  exact Growth.AlmostEq.trans (Growth.AlmostEq.symm (Scale.Tiny.mono (G := G) l₁ V.le)) l₂

namespace Projects
open HX.Obj

variable {X Y : V.carrier.Flag} {p q : V.Pt}

set_option synthInstance.maxSize 2048 in
theorem dist2 (h : V.Projects X p) (k : V.Projects Y q) :
    V.Reads (X.d Y ^ 2) (p.d q ^ 2) := by
  rw [Flag.d_sq_pair,Pt.d_sq_pair,two_mul,two_mul]
  exact ((h.pair h).add (k.pair k)).sub ((h.pair k).add (h.pair k))

set_option synthInstance.maxSize 2048 in
theorem tail2 (h : V.Projects X p) (k : V.Projects Y q) {u : G.R} {t : g.R}
    (e : g.Tiny (u.val - t.val)) :
    V.Reads (X.tail Y u ^ 2) (p.tail q t ^ 2) := by
  rw [Flag.tail_eq_val]
  exact ((h.shift e u.mod).sup k).dist2 k
end Projects
end OAI.NumberTheory.RankCircuits.Arena.Obj
end
end

-- OAI.NumberTheory.RankCircuits.Crystal.Radius
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

structure Fog where
  v : AbsoluteValue ℂ ℝ
  nonarch : IsNonarchimedean v
  s : ℂ
  pos : 0 < v s
  lt : v s < 1

namespace Fog
variable (p : Fog)

def r (i : ℤ) : ℝ := p.v p.s ^ i

def B (i : ℤ) (a : ℂ) : Prop := p.v a ≤ p.r i

def Same (i : ℤ) (a b : ℂ) : Prop := p.B i (a - b)

def Tight (i : ℤ) (a : ℂ) : Prop := p.v a = p.r i

theorem rpos (i) : 0 < p.r i := zpow_pos p.pos i

theorem anti : StrictAnti p.r := zpow_right_strictAnti₀ p.pos p.lt

theorem r_zero : p.r 0 = 1 := zpow_zero _
theorem r_add (i j) : p.r (i + j) = p.r i * p.r j := zpow_add₀ p.pos.ne' i j
theorem r_neg (i) : p.r (-i) = (p.r i)⁻¹ := zpow_neg _ _
theorem r_mul (i : ℤ) (n : ℕ) : p.r (i * n) = p.r i ^ n := by rw [r,zpow_mul,zpow_natCast]; rfl
theorem ts : p.Tight 1 p.s := (zpow_one _).symm
theorem t1 : p.Tight 0 1 := by unfold Tight; rw [map_one,r_zero]
theorem b0 (i) : p.B i 0 := by unfold B; rw [map_zero]; exact (p.rpos i).le
theorem b1 : p.B 0 1 := le_of_eq p.t1
theorem bnat (n : ℕ) : p.B 0 n := by
  unfold B; rw [r_zero]
  exact p.nonarch.apply_natCast_le_one (by simp) (map_one _)
theorem ble {a} : p.B 0 a ↔ p.v a ≤ 1 := by rw [B,r_zero]
theorem teq {a} : p.Tight 0 a ↔ p.v a = 1 := by rw [Tight,r_zero]

variable {p} {i j : ℤ} {a b c : ℂ}

theorem Tight.down (ha : p.Tight i a) : p.B i a := le_of_eq ha
theorem Tight.ne (ha : p.Tight i a) : a ≠ 0 := by
  intro e
  unfold Tight at ha; rw [e,map_zero] at ha
  exact (p.rpos i).ne ha
theorem Tight.neg (ha : p.Tight i a) : p.Tight i (-a) := by rw [Tight,p.v.map_neg]; exact ha

theorem Tight.mul (ha : p.Tight i a) (hb : p.Tight j b) : p.Tight (i+j) (a*b) := by
  rw [Tight,map_mul,ha,hb,p.r_add]
theorem Tight.mul₀ (ha : p.Tight 0 a) (hb : p.Tight i b) : p.Tight i (a*b) :=
  zero_add i ▸ ha.mul hb
theorem Tight.inv (ha : p.Tight i a) : p.Tight (-i) a⁻¹ := by rw [Tight,map_inv₀,ha,p.r_neg]
theorem Tight.div (ha : p.Tight i a) (hb : p.Tight j b) : p.Tight (i-j) (a/b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]; exact ha.mul hb.inv
theorem Tight.pow (ha : p.Tight i a) (n : ℕ) : p.Tight (i*n) (a^n) := by
  rw [Tight,map_pow,ha,p.r_mul]
theorem Tight.pow₀ (ha : p.Tight 0 a) (n : ℕ) : p.Tight 0 (a^n) := zero_mul (n : ℤ) ▸ ha.pow n
theorem Tight.zpow (ha : p.Tight i a) (n : ℤ) : p.Tight (i*n) (a^n) := by
  rw [Tight,map_zpow₀,ha]; exact (zpow_mul _ i n).symm

theorem B.mono (ha : p.B i a) (h : j ≤ i) : p.B j a := le_trans ha (p.anti.antitone h)
theorem B.add (ha : p.B i a) (hb : p.B i b) : p.B i (a+b) :=
  (p.nonarch a b).trans <| max_le ha hb
theorem B.neg (ha : p.B i a) : p.B i (-a) := by rw [B,p.v.map_neg]; exact ha

theorem B.sub (ha : p.B i a) (hb : p.B i b) : p.B i (a-b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem B.mul (ha : p.B i a) (hb : p.B j b) : p.B (i+j) (a*b) := by
  rw [B,map_mul,p.r_add]
  exact mul_le_mul ha hb (p.v.nonneg _) (p.rpos _).le

theorem B.lmul (ha : p.B 0 a) (hb : p.B i b) : p.B i (a*b) := zero_add i ▸ ha.mul hb
theorem B.rmul (ha : p.B i a) (hb : p.B 0 b) : p.B i (a*b) := add_zero i ▸ ha.mul hb
theorem B.pow (ha : p.B i a) (n : ℕ) : p.B (i*n) (a^n) := by
  rw [B,map_pow,p.r_mul]
  exact pow_le_pow_left₀ (p.v.nonneg _) ha n
theorem B.pow₀ (ha : p.B 0 a) (n : ℕ) : p.B 0 (a^n) := zero_mul (n : ℤ) ▸ ha.pow n

theorem B.div (ha : p.B i a) (hb : p.Tight j b) : p.B (i-j) (a/b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact ha.mul hb.inv.down

theorem B.div₀ (ha : p.B i a) (hb : p.Tight 0 b) : p.B i (a/b) := sub_zero i ▸ ha.div hb
theorem bsum {ι : Type*} {s : Finset ι} {f : ι → ℂ} (h : ∀ x ∈ s, p.B i (f x)) :
    p.B i (∑ x ∈ s, f x) := by
  exact Finset.sum_induction _ _ (fun _ _ => B.add) (p.b0 i) h

theorem Tight.add (ha : p.Tight i a) (hb : p.B j b) (h : i < j) : p.Tight i (a+b) := by
  have hl : p.v b < p.v a := ha ▸ lt_of_le_of_lt hb (p.anti h)
  exact (p.nonarch.add_eq_left_of_lt p.v.map_neg hl).trans ha

theorem Same.refl (a : ℂ) : p.Same i a a := by rw [Same,sub_self]; exact p.b0 i
theorem Same.symm (h : p.Same i a b) : p.Same i b a := by
  rw [Same, ← neg_sub]; exact B.neg h
theorem Same.mono (h : p.Same i a b) (h' : j ≤ i) : p.Same j a b := B.mono h h'
theorem Same.trans (h : p.Same i a b) (k : p.Same i b c) : p.Same i a c := by
  rw [Same, ← sub_add_sub_cancel a b c]
  exact B.add h k

instance : Trans (p.Same i) (p.Same i) (p.Same i) := ⟨Same.trans⟩

theorem Same.tight (h : p.Same j a b) (hb : p.Tight i b) (hij : i < j) : p.Tight i a := by
  simpa using hb.add h hij
theorem Same.bound (h : p.Same j a b) (hb : p.B i b) (hij : i ≤ j) : p.B i a := by
  simpa using B.add hb (B.mono h hij)
theorem Same.from (ha : p.B i a) (hb : p.B i b) : p.Same i a b := ha.sub hb
theorem Same.neg (h : p.Same i a b) : p.Same i (-a) (-b) := by
  rw [Same,neg_sub_neg]
  exact h.symm

variable {d : ℂ}
theorem Same.add (h : p.Same i a b) (k : p.Same i c d) :
    p.Same i (a+c) (b+d) := by
  rw [Same,add_sub_add_comm]; exact B.add h k

theorem Same.sub (h : p.Same i a b) (k : p.Same i c d) :
    p.Same i (a-c) (b-d) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg

theorem Same.mulB (h : p.Same i a b) (hc : p.B j c) :
    p.Same (i+j) (a*c) (b*c) := by rw [Same, ← sub_mul]; exact B.mul h hc
theorem Same.mul (h : p.Same i a b) (hc : p.B 0 c) :
    p.Same i (a*c) (b*c) := add_zero i ▸ h.mulB hc
theorem B.same (ha : p.B 0 a) (k : p.Same i c d) :
    p.Same i (a*c) (a*d) := by rw [mul_comm a _,mul_comm a _]; exact k.mul ha
theorem Same.prod (h : p.Same i a b) (k : p.Same i c d)
    (hb : p.B 0 b) (hc : p.B 0 c) :
    p.Same i (a*c) (b*d) :=
  (h.mul hc).trans (hb.same k)

theorem sameSum {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ x ∈ s, p.Same i (f x) (g x)) :
    p.Same i (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rw [Same, ← Finset.sum_sub_distrib]; exact bsum h

theorem Same.pow (h : p.Same i a b) (ha : p.B 0 a) (hb : p.B 0 b) (n : ℕ) :
    p.Same i (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.prod h (hb.pow₀ _) ha

end Fog
end OAI.NumberTheory.RankCircuits.Crystal
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Eigenvector
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Filter Topology

structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}

namespace Extract

variable {X : Type*} (E : Extract X)

def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}

lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const)) ?_
  intro p hp x _
  exact ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩

def half (x : X) (a b : ℝ) : Set (X → ℝ) :=
  {p | ∀ z, a * p z ≤ b * p (E.act x z)}

def split (x : X) (a : ℝ) := E.half x a 1 ∪ E.half x (-a) (-1)

lemma closed_half (x : X) (a b : ℝ) : IsClosed (E.half x a b) := by
  unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)

lemma closed_split (x : X) (a : ℝ) : IsClosed (E.split x a) :=
  (E.closed_half ..).union (E.closed_half ..)

def keeps (p q : X → ℝ) : Prop := ∀ x a b, p ∈ E.half x a b → q ∈ E.half x a b

lemma keeps_smul {p q : X → ℝ} (h : E.keeps p q) (c : ℝ) (hc : 0 ≤ c) : E.keeps p (c • q) := by
  intro x a b hp z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x a b hp z) hc

lemma keeps_add {p q r : X → ℝ} (h : E.keeps p q) (g : E.keeps p r) : E.keeps p (q + r) := by
  intro x a b hp z
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  exact add_le_add (h x a b hp z) (g x a b hp z)

lemma keeps_shift {p q : X → ℝ} (hq : E.ok q) (h : E.keeps p q) (y : X) :
    E.keeps p (q ∘ E.act y) := by
  intro x a b hp z
  rw [Function.comp_apply, Function.comp_apply, E.commute hq y x]
  exact h x a b hp _

def growth (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∃ᶠ n in atTop, b ^ n ≤ p ((E.act x)^[n] E.e)

lemma step {p} (hp : p ∈ E.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ E.slice, E.keeps p q ∧ q ∈ E.split x b ∧
      (E.growth p x b → q ∈ E.half x b 1) := by
  let f (n : ℕ) (y : X) := p ((E.act x)^[n] y) / b ^ n
  have f0 : f 0 = p := by ext; simp [f]
  have fs (n) : f (n+1) = b⁻¹ • (f n ∘ E.act x) := by
    ext; simp only [f, Function.iterate_succ_apply, pow_succ, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, div_mul_eq_div_div, ← div_eq_inv_mul]
  have fo (n) : E.ok (f n) ∧ E.keeps p (f n) := by
    induction n with
    | zero => rw [f0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [fs]
      exact ⟨E.smul (E.shift ih.1 x) _ (by positivity),
        E.keeps_smul (E.keeps_shift ih.1 ih.2 x) _ (by positivity)⟩
  have fn n := E.nonneg (fo n).1

  let t (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i
  have t0 : t 0 = p := by simp [t, f0]
  have ts (n) : t (n+1) = t n + f (n+1) := Finset.sum_range_succ _ _
  have t1 (n) : 1 ≤ t n E.e := by
    induction n with
    | zero => rw [t0, hp.2]
    | succ n ih => rw [ts, Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (fn _ _))
  have toK (n) : E.ok (t n) ∧ E.keeps p (t n) := by
    induction n with
    | zero => rw [t0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [ts]
      exact ⟨E.add ih.1 (fo _).1, E.keeps_add ih.2 (fo _).2⟩
  have tel (n) (y) : t n (E.act x y) = b * (t n y + f (n+1) y - p y) := by
    have fact (m) : f m (E.act x y) = b * f (m+1) y := by
      simp [fs, mul_inv_cancel_left₀ hb.ne']
    induction n with
    | zero => simpa [t0, f0] using fact 0
    | succ n ih =>
      rw [ts, Pi.add_apply, Pi.add_apply, ih, fact]
      ring

  let g (n) := (t n E.e)⁻¹ • t n
  have tp (n) := zero_lt_one.trans_le (t1 n)
  have gm n : g n ∈ E.slice :=
    ⟨E.smul (toK n).1 _ (inv_pos.mpr (tp n)).le, inv_mul_cancel₀ (tp n).ne'⟩
  have gk n := E.keeps_smul (toK n).2 _ (inv_pos.mpr (tp n)).le

  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q,hq,hq'⟩ := E.compact.ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ n : ℕ in u, g n ∈ E.slice from .of_forall gm))
  have tend : Tendsto g u (𝓝 q) := hq'
  have tq := tendsto_pi_nhds.mp tend
  refine ⟨q, hq, fun x a c h => (E.closed_half ..).mem_of_tendsto tend
    (.of_forall fun n => gk n x a c h), ?_⟩

  by_cases hs : Summable (fun n => f n E.e)
  · have hng : ¬E.growth p x b := by
      intro hg
      obtain ⟨n,hl,hr⟩ := (hg.and_eventually
        (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
      exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hb n)).mpr (by simpa using hl))) hr
    refine ⟨Or.inr ?_, fun h => (hng h).elim⟩
    intro y
    rw [neg_mul, neg_mul, one_mul, neg_le_neg_iff, ← add_zero (q y)]
    obtain ⟨C,hC⟩ := E.bound y
    have fz : Tendsto (fun n => f (n+1) y) u (𝓝 0) := by
      refine squeeze_zero (fun n => fn _ _) (fun n => hC _ (fo _).1) ?_
      simpa using (hs.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat 1).mono_left ul)).const_mul C
    refine le_of_tendsto_of_tendsto (tq _) (((tq y).add fz).const_mul b) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul]
    rw [tel, mul_left_comm]
    gcongr
    rw [mul_sub, mul_add]
    exact (sub_le_self _ (mul_nonneg (inv_pos.mpr (tp n)).le (E.nonneg hp.1 y))).trans
      (add_le_add le_rfl (mul_le_of_le_one_left (fn _ _) (inv_le_one_of_one_le₀ (t1 n))))
  · suffices h : q ∈ E.half x b 1 from ⟨Or.inl h, fun _ => h⟩
    have ts' : Tendsto (fun n => t n E.e) u atTop := by
      simp only [t, Finset.sum_apply]
      exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => fn n E.e)).mp hs).comp
        ((tendsto_add_atTop_nat 1).mono_left ul)
    intro y
    rw [one_mul, ← sub_zero (q y), ← zero_mul (p y)]
    refine le_of_tendsto_of_tendsto (((tq y).sub
      (ts'.inv_tendsto_atTop.mul_const (p y))).const_mul b) (tq _) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    rw [tel, ← mul_sub, mul_left_comm b]
    gcongr
    · exact (inv_pos.mpr (tp n)).le
    · exact le_add_of_nonneg_right (fn _ _)

lemma split_to_mul {q} (hq : q ∈ E.slice)
    (h : ∀ x b, 0 < b → q ∈ E.split x b) (x y : X) : q (E.act x y) = q x * q y := by
  have qn := E.nonneg hq.1
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (q x)))).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : q x < b)
    rcases h x b ((qn _).trans_lt hb) with inc|dec
    · have := inc E.e
      rw [E.unit hq.1, hq.2, one_mul, mul_one] at this
      exact (hb.not_ge this).elim
    · simpa using dec y
  · rcases (qn x).eq_or_lt with hx | hx
    · simpa [← hx] using qn (E.act x y)
    refine le_of_tendsto_of_tendsto
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Iio (q x)))).mul_const _) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with b hb
    rcases h x b hb.1 with inc|dec
    · simpa using inc y
    · have := dec E.e
      rw [E.unit hq.1, hq.2, neg_one_mul, mul_one, neg_le_neg_iff] at this
      exact (hb.2.not_ge this).elim

theorem find {p} (hp : p ∈ E.slice) (x : X) :
    ∃ q ∈ E.slice, (∀ y z, q (E.act y z) = q y * q z) ∧
      ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  classical
  let B := {r : ℝ // 0 < r ∧ E.growth p x r}
  let target := ⋂ b : B, E.half x b.1 1
  have nt : (E.slice ∩ target).Nonempty := by
    refine E.compact.inter_iInter_nonempty _ (fun _ => E.closed_half ..) (fun s => ?_)
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨p,hp,by simp⟩
    let b := s.max' hne
    obtain ⟨q,hq,_,_,h⟩ := E.step hp x b.property.1
    refine ⟨q,hq,Set.mem_iInter₂.mpr fun a ha z => ?_⟩
    exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha)
      (E.nonneg hq.1 _)).trans (h b.property.2 z)
  have ct : IsCompact (E.slice ∩ target) :=
    E.compact.inter_right (isClosed_iInter fun _ => E.closed_half ..)
  refine Exists.elim (ct.inter_iInter_nonempty
    (fun a : X × {r : ℝ // 0 < r} => E.split a.1 a.2.1) (fun _ => E.closed_split ..) ?_) ?_
  swap
  · rintro q ⟨⟨hq,ht⟩,hs⟩
    refine ⟨q,hq,E.split_to_mul hq (fun y a ha => Set.mem_iInter.mp hs ⟨y,a,ha⟩), ?_⟩
    intro b hb
    by_contra! hg
    have := Set.mem_iInter.mp ht ⟨b,(E.nonneg hq.1 x).trans_lt hb,hg⟩ E.e
    change b * _ ≤ _ at this
    rw [hq.2, E.unit hq.1, mul_one, one_mul] at this
    exact hb.not_ge this
  · intro s
    induction s using Finset.induction with
    | empty => simpa using nt
    | @insert a s _ ih =>
      obtain ⟨q', ⟨hq',ht'⟩, hs'⟩ := ih
      obtain ⟨q,hq,hk,hs,_⟩ := E.step hq' a.1 a.2.2
      refine ⟨q, ⟨hq, Set.mem_iInter.mpr fun b => hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
        Set.mem_iInter₂.mpr fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hs
      · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)

end Extract

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Extract
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

variable {M : Type*} [CommMonoid M] {p q : M → ℝ}

def OrbitCone (p q : M → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) →
      a * q x ≤ ∑ i, b i * q (y i)

namespace OrbitCone

lemma coeff_le (h : OrbitCone p q) {a b : ℝ} {x y : M}
    (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by
  simpa using h a (fun _ : Unit => b) x (fun _ => y) (by simpa using hh)

lemma le_mul (h : OrbitCone p q) {b : ℝ} {x y : M}
    (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y := by
  rw [← one_mul (q x)]
  apply h.coeff_le
  simpa using hh

lemma le (h : OrbitCone p q) {x y : M}
    (hh : ∀ t, p (x * t) ≤ p (y * t)) : q x ≤ q y := by
  rw [← one_mul (q y)]
  apply h.le_mul
  simpa using hh

lemma bound (h : OrbitCone p q) (hq : q 1 = 1) {x : M} {b : ℝ}
    (hh : ∀ t, p (x * t) ≤ b * p t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa using hh

lemma le_sum (h : OrbitCone p q) {I : Type} [Fintype I] {x : M} {y : I → M}
    (hh : ∀ t, p (x * t) ≤ ∑ i, p (y i * t)) :
    q x ≤ ∑ i, q (y i) := by
  simpa using h 1 (fun _ => 1) x y (by simpa using hh)

lemma nonneg (h : OrbitCone p q) (hp : ∀ x, 0 ≤ p x) (x : M) : 0 ≤ q x := by
  rw [← one_mul (q x), ← zero_mul (q x)]
  exact h.coeff_le fun _ => by rw [zero_mul, one_mul]; apply hp

lemma refl (p : M → ℝ) : OrbitCone p p := by
  intro I _ a b x y h
  simpa using h 1

theorem extract (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q : M →* ℝ, OrbitCone p q ∧
      ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  let E : Extract M := {
    ok := OrbitCone p
    e := 1
    act := (· * ·)
    nonneg h := h.nonneg hn
    smul h c hc I _ a b x y hh := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h a b x y hh) hc
    add h h' I _ a b x y hh := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact add_le_add (h a b x y hh) (h' a b x y hh)
    shift h z I _ a b x y hh :=
      h a b (z * x) (fun i => z * y i) fun t => by
        simpa only [mul_assoc, mul_left_comm z] using hh (z * t)
    unit _ _ := congrArg _ (mul_one _)
    commute _ _ _ _ := congrArg _ (mul_left_comm ..)
    bound z := by
      obtain ⟨C, h⟩ := hb z
      exact ⟨C, fun q hq => hq.le_mul (by simpa using h)⟩
    closed := by
      simp only [OrbitCone, Set.ofPred_forall]
      repeat' refine isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
  }
  obtain ⟨q, ⟨hq, h1⟩, hm, hg⟩ := E.find (p := p) ⟨refl p, hu⟩ x
  refine ⟨⟨⟨q, h1⟩, hm⟩, hq, fun b h => ?_⟩
  simpa [E] using hg b h

end OrbitCone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end

-- OAI.NumberTheory.RankCircuits.Crystal.Descent
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
namespace Fog

variable {p : Fog}

private theorem tight_pick {a b c : ℂ} (ha : p.B 0 a) (hb : p.B 0 b) (hc : p.B 0 c)
    (h : p.Tight 0 (a + b*c)) : p.Tight 0 a ∨ p.Tight 0 b := by
  have ht := p.nonarch a (b*c)
  rw [h] at ht
  rcases le_max_iff.mp ht with h|h
  · exact .inl (le_antisymm ha h)
  · refine .inr (le_antisymm hb (h.trans ?_))
    rw [map_mul]
    exact mul_le_of_le_one_right (p.v.nonneg _) (p.ble.mp hc)

private theorem choose_shift {J R : Type*} [Fintype J] [Fintype R]
    (hcard : Fintype.card J < Fintype.card R)
    (s : R → ℂ) (sb : ∀ t, p.B 0 (s t)) (sep : ∀ t t', t ≠ t' → p.Tight 0 (s t - s t'))
    (a b : J → ℂ) (ha : ∀ j, p.B 0 (a j)) (hb : ∀ j, p.B 0 (b j)) :
    ∃ t, ∀ j, p.Tight 0 (a j) ∨ p.Tight 0 (b j) →
      p.Tight 0 (a j + b j * s t) := by
  by_contra! H
  choose j h₁ h₂ using H
  obtain ⟨t,t',hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt j hcard
  have E := h₂ t'
  rw [← he] at E
  let u := j t
  let F := fun t => a u + b u * s t
  have fb (x) : p.B 0 (F x) := (ha _).add ((hb _).lmul (sb _))
  have nb : ¬ p.Tight 0 (b u) := by
    intro h
    have ht : p.Tight 0 (F t - F t') := by
      dsimp [F]
      rw [add_sub_add_left_eq_sub, ← mul_sub]
      exact h.mul₀ (sep _ _ hne)
    have hi := p.nonarch (F t) (-(F t'))
    rw [← sub_eq_add_neg, ht, p.v.map_neg] at hi
    rcases le_max_iff.mp hi with hi|hi
    · exact h₂ t (le_antisymm (fb _) hi)
    · exact E (le_antisymm (fb _) hi)
  have ht : p.Tight 0 (F t + b u * -s t) := by
    dsimp [F]
    rw [mul_neg,add_neg_cancel_right]
    exact (h₁ t).resolve_right nb
  exact h₂ t ((tight_pick (fb _) (hb _) (sb t).neg ht).resolve_right nb)

theorem descend {J R I : Type*} [Fintype J] [Fintype R]
    (K : Subfield ℂ) (hcard : Fintype.card J < Fintype.card R)
    (s : R → ℂ) (sb : ∀ t, p.B 0 (s t)) (sk : ∀ t, s t ∈ K)
    (sep : ∀ t t', t ≠ t' → p.Tight 0 (s t - s t'))
    (S : Finset I) (A : J → I → ℂ) (hA : ∀ j i, A j i ∈ K)
    (x : I → ℂ) (hx : ∀ j, p.B 0 (∑ i ∈ S, A j i * x i)) :
    ∃ y : I → ℂ, (∀ i, y i ∈ K) ∧
      (∀ j, p.B 0 (∑ i ∈ S, A j i * y i)) ∧
      (∀ j, p.Tight 0 (∑ i ∈ S, A j i * x i) → p.Tight 0 (∑ i ∈ S, A j i * y i)) := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨0,fun _ => K.zero_mem, by simpa, by simp⟩
  | @insert k S hk ih =>
    by_cases h : ∀ j, A j k = 0
    · simp only [Finset.sum_insert hk,h,zero_mul,zero_add] at hx ⊢
      exact ih A hA hx
    push Not at h
    obtain ⟨j,hj⟩ := h
    obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ (fun t => p.v (A t k)) ⟨j,Finset.mem_univ _⟩
    have vr : 0 < p.v (A r k) :=
      lt_of_lt_of_le (p.v.pos hj) (hr _ (Finset.mem_univ _))
    have er : A r k ≠ 0 := fun h => vr.ne (by rw [h,map_zero])
    let b t := A t k / A r k
    have vb (t) : p.B 0 (b t) := by
      rw [p.ble]
      dsimp [b]
      rw [map_div₀]
      exact (div_le_one vr).2 (hr _ (Finset.mem_univ _))
    let C t i := A t i - b t * A r i
    let L t (z : I → ℂ) := ∑ i ∈ insert k S, A t i * z i
    let R' t (z : I → ℂ) := ∑ i ∈ S, C t i * z i
    have eqn t z : L t z = R' t z + b t * L r z := by
      have van : C t k = 0 := by
        dsimp [C,b]
        rw [div_mul_cancel₀ _ er,sub_self]
      have : R' t z = ∑ i ∈ insert k S, C t i * z i := by
        simp [Finset.sum_insert hk,van,R']
      rw [this]
      simp only [C,L,sub_mul,mul_assoc,Finset.sum_sub_distrib, ← Finset.mul_sum,
        sub_add_cancel]
    have vx (t) : p.B 0 (R' t x) := by
      rw [eq_sub_of_add_eq (eqn t x).symm]
      exact (hx t).sub ((vb t).lmul (hx r))
    obtain ⟨z,kz,vz,ez⟩ := ih C
      (fun t i => K.sub_mem (hA ..) (K.mul_mem (K.div_mem (hA ..) (hA ..)) (hA ..))) vx
    obtain ⟨u,ok⟩ := choose_shift hcard s sb sep (fun t => R' t z) b vz vb
    let r0 := ∑ i ∈ S, A r i * z i
    have hr0 : r0 ∈ K := K.sum_mem fun i _ => K.mul_mem (hA ..) (kz i)
    let y i := if i = k then (s u - r0)/A r k else z i
    have py t : L t y = R' t z + b t * s u := by
      rw [eqn]
      have shift {f : I → ℂ} : ∑ i ∈ S, f i * y i = ∑ i ∈ S, f i * z i := by
        refine Finset.sum_congr rfl fun i h => ?_
        simp [y,show i ≠ k from fun e => hk (e ▸ h)]
      have : L r y = s u := by
        unfold L
        rw [Finset.sum_insert hk,shift]
        rw [show y k = (s u - r0)/A r k by simp [y], mul_div_cancel₀ _ er]
        exact sub_add_cancel ..
      rw [this]; unfold R'; rw [shift]
    refine ⟨y,?_,?_,?_⟩
    · intro i
      unfold y; split
      · exact K.div_mem (K.sub_mem (sk _) hr0) (hA ..)
      · exact kz i
    · intro t
      change p.B 0 (L t y)
      rw [py]
      exact (vz t).add ((vb t).lmul (sb _))
    · intro t
      change p.Tight 0 (L t x) → p.Tight 0 (L t y)
      rw [py,eqn t x]
      intro h
      exact ok t ((tight_pick (vx t) (vb t) (hx r) h).imp_left (ez t))

end Fog
end OAI.NumberTheory.RankCircuits.Crystal
end
end

-- OAI.NumberTheory.RankCircuits.Crystal.Series
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

variable {p : Fog} {X : Type*}
variable {D : Type*} [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
variable {d e : D} {n : ℕ} {f g : X → ℂ}

structure Series (p : Fog) (X D : Type*) [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D] where
  At : D → (X → ℂ) → Prop
  valid : ∀ {d f}, At d f → ∀ x, p.B 0 (f x)
  inflate : ∀ {d e f}, At d f → d ≤ e → At e f
  addAt : ∀ {d f g}, At d f → At d g → At d (f+g)
  mulAt : ∀ {d e f g}, At d f → At e g → At (d+e) (f*g)
  constAt : ∀ {a}, p.B 0 a → At 0 (fun _ => a)

namespace Series
variable {S : Series p X D} {a : ℂ}

theorem At.valid (hf : S.At d f) : ∀ x, p.B 0 (f x) := S.valid hf
theorem At.inflate (hf : S.At d f) (h : d ≤ e) : S.At e f := S.inflate hf h
theorem At.add (hf : S.At d f) (hg : S.At d g) : S.At d (f+g) := S.addAt hf hg
theorem At.mul (hf : S.At d f) (hg : S.At e g) : S.At (d+e) (f*g) := S.mulAt hf hg
theorem at_c (ha : p.B 0 a) : S.At d (fun _ => a) := (S.constAt ha).inflate zero_le
theorem at_one : S.At d 1 := at_c p.b1
theorem at_zero : S.At d 0 := at_c (p.b0 _)

theorem At.smul (hf : S.At d f) (ha : p.B 0 a) : S.At d (a • f) := by
  rw [show a • f = (fun _ => a) * f from funext fun x => smul_eq_mul _ _]
  simpa only [zero_add] using (S.constAt ha).mul hf

theorem At.neg (hf : S.At d f) : S.At d (-f) := by
  rw [← neg_one_smul ℂ f]
  exact hf.smul p.b1.neg

theorem At.sub (hf : S.At d f) (hg : S.At d g) : S.At d (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem At.pow (hf : S.At d f) (n : ℕ) : S.At (n • d) (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact at_one
  | succ n ih => rw [pow_succ,succ_nsmul]; exact ih.mul hf

theorem at_sum {ι : Type*} {s : Finset ι} {f : ι → X → ℂ}
    (h : ∀ i ∈ s, S.At d (f i)) : S.At d (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => At.add) at_zero h

def soft (S : Series p X D) (n : ℕ) : Series p X D where
  At d f := ∃ g, S.At d g ∧ ∀ x, p.Same n (f x) (g x)
  valid := by
    rintro d f ⟨g,hg,hf⟩ x
    exact (hf x).bound (hg.valid x) (by omega)
  inflate := by
    rintro d e f ⟨g,hg,hf⟩ h
    exact ⟨_,hg.inflate h,hf⟩
  addAt := by
    rintro d f g ⟨u,hu,hf⟩ ⟨v,hv,hg⟩
    exact ⟨_,hu.add hv, fun x => (hf x).add (hg x)⟩
  mulAt := by
    rintro d e f g ⟨u,hu,hf⟩ ⟨v,hv,hg⟩
    exact ⟨_,hu.mul hv, fun x => (hf x).prod (hg x)
      (hu.valid x) ((hg x).bound (hv.valid x) (by omega))⟩
  constAt := by
    intro a ha
    exact ⟨_,S.constAt ha,fun _ => .refl _⟩

theorem At.soft (hf : S.At d f) : (S.soft n).At d f := ⟨_, hf, fun _ => .refl _⟩

theorem at_tiny (hf : ∀ x, p.B n (f x)) : (S.soft (n : ℕ)).At d f :=
  ⟨0, at_zero, fun x => .from (hf x) (p.b0 _)⟩

theorem At.near (hf : (S.soft n).At d f) (hg : ∀ x, p.Same n (g x) (f x)) :
    (S.soft n).At d g := by
  obtain ⟨_,ha,h⟩ := hf
  exact ⟨_, ha, fun x => (hg x).trans (h x)⟩

theorem At.haze {m} (hf : (S.soft n).At d f) (hm : m ≤ n) : (S.soft m).At d f := by
  obtain ⟨_,ha,h⟩ := hf
  exact ⟨_, ha, fun x => (h x).mono (by omega)⟩

def Fr (S : Series p X D) (d : D) (f : X → ℂ) :=
  ∃ b, (∀ x, p.Tight 0 (b x)) ∧ S.At d b ∧ S.At d (b*f)

theorem At.fr (hf : S.At d f) : S.Fr d f := ⟨1, fun _ => p.t1, at_one, by simpa⟩

theorem Fr.valid (hf : S.Fr d f) (x) : p.B 0 (f x) := by
  obtain ⟨b,hb,_,hv⟩ := hf
  have h := (hv.valid x).div₀ (hb x)
  simpa [(hb x).ne] using h

theorem Fr.inflate (hf : S.Fr d f) (h : d ≤ e) : S.Fr e f :=
  let ⟨_,hv,hb,hf⟩ := hf
  ⟨_, hv, hb.inflate h, hf.inflate h⟩

theorem Fr.add (hf : S.Fr d f) (hg : S.Fr e g) : S.Fr (d+e) (f+g) := by
  obtain ⟨a,ha,ha',hf⟩ := hf
  obtain ⟨b,hb,hb',hg⟩ := hg
  refine ⟨a*b,fun x => (ha x).mul₀ (hb x), ha'.mul hb', ?_⟩
  rw [mul_add,mul_right_comm a b f,mul_assoc a b g]
  exact (hf.mul hb').add (ha'.mul hg)

theorem Fr.neg (hf : S.Fr d f) : S.Fr d (-f) :=
  let ⟨_,hv,hb,hf⟩ := hf
  ⟨_, hv,hb, by rw [mul_neg]; exact hf.neg⟩

theorem Fr.sub (hf : S.Fr d f) (hg : S.Fr e g) : S.Fr (d+e) (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem Fr.mul (hf : S.Fr d f) (hg : S.Fr e g) : S.Fr (d+e) (f*g) := by
  obtain ⟨a,ha,ha',hf⟩ := hf
  obtain ⟨b,hb,hb',hg⟩ := hg
  refine ⟨a*b,fun x => (ha x).mul₀ (hb x), ha'.mul hb', ?_⟩
  rw [mul_mul_mul_comm]
  exact hf.mul hg

theorem Fr.pow (hf : S.Fr d f) (n : ℕ) : S.Fr (n • d) (f^n) := by
  obtain ⟨a,ha,ha',hf⟩ := hf
  exact ⟨a^n,fun x => (ha x).pow₀ _, ha'.pow n, by rw [← mul_pow]; exact hf.pow n⟩

theorem Fr.smul (hf : S.Fr d f) (ha : p.B 0 a) : S.Fr d (a • f) := by
  obtain ⟨b,hb,hb',hf⟩ := hf
  exact ⟨_,hb,hb', by
    rw [show b * a • f = a • (b*f) from funext fun x => mul_left_comm (b x) a (f x)]
    exact hf.smul ha⟩

theorem Fr.inv (hf : S.Fr d f) (hu : ∀ x, p.Tight 0 (f x)) : S.Fr d f⁻¹ := by
  obtain ⟨b,hb,hb',hf⟩ := hf
  refine ⟨b*f,fun x => (hb x).mul₀ (hu x),hf,?_⟩
  rw [mul_assoc, show f * f⁻¹ = 1 from funext fun x => mul_inv_cancel₀ (hu x).ne, mul_one]
  exact hb'

theorem Fr.near (hf : (S.soft n).Fr d f) (hg : ∀ x, p.Same n (g x) (f x)) :
    (S.soft n).Fr d g :=
  let ⟨_,hv,hb,hf⟩ := hf
  ⟨_, hv,hb,hf.near fun x => (hb.valid x).same (hg x)⟩

theorem Fr.soft (hf : S.Fr d f) : (S.soft n).Fr d f :=
  let ⟨_,hv,hb,hf⟩ := hf
  ⟨_, hv,hb.soft,hf.soft⟩

theorem Fr.haze {m} (hf : (S.soft n).Fr d f) (hm : m ≤ n) : (S.soft m).Fr d f :=
  let ⟨_,hv,hb,hf⟩ := hf
  ⟨_, hv,hb.haze hm,hf.haze hm⟩

def Pack (S : Series p X D) (d : D) (b f : X → ℂ) :=
  (∀ x, p.Tight 0 (b x)) ∧ S.At d b ∧ S.At d (b*f)

variable {b c : X → ℂ}

theorem Pack.solo (h : S.Pack d b f) : S.Fr d f := ⟨_,h⟩
theorem Pack.one (h : S.Pack d b f) : S.Pack d b 1 := ⟨h.1,h.2.1,by simpa using h.2.1⟩
theorem Pack.add (hf : S.Pack d b f) (hg : S.Pack d b g) : S.Pack d b (f+g) :=
  ⟨hf.1,hf.2.1,by rw [mul_add]; exact hf.2.2.add hg.2.2⟩
theorem Pack.inflate (hf : S.Pack d b f) (h : d ≤ e) : S.Pack e b f :=
  ⟨hf.1,hf.2.1.inflate h,hf.2.2.inflate h⟩

theorem Pack.smul (hf : S.Pack d b f) (ha : p.B 0 a) : S.Pack d b (a • f) :=
  ⟨hf.1,hf.2.1, by
    rw [show b * a • f = a • (b*f) from funext fun x => mul_left_comm (b x) a (f x)]
    exact hf.2.2.smul ha⟩

theorem Pack.mul (hf : S.Pack d b f) (hg : S.Pack e c g) :
    S.Pack (d+e) (b*c) (f*g) :=
  ⟨fun x => (hf.1 x).mul₀ (hg.1 x),hf.2.1.mul hg.2.1, by
    rw [mul_mul_mul_comm]
    exact hf.2.2.mul hg.2.2⟩

theorem Pack.pow (hf : S.Pack d b f) (n : ℕ) : S.Pack (n • d) (b^n) (f^n) :=
  ⟨fun x => (hf.1 x).pow₀ _, hf.2.1.pow _, by rw [← mul_pow]; exact hf.2.2.pow _⟩

theorem Pack.pow_of_le (hf : S.Pack d b f) {i j : ℕ} (h : i ≤ j) :
    S.Pack (j • d) (b^j) (f^i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [add_nsmul,pow_add] using (hf.pow i).mul (hf.one.pow k)

theorem harden {n} (hn : 0 < n) (h : (S.soft n).Fr d f) :
    ∃ a b, S.At d a ∧ S.At d b ∧ (∀ x, p.Tight 0 (b x)) ∧
      ∀ x, p.Same n ((b*f) x) (a x) := by
  have hv := h.valid
  obtain ⟨c,hc,⟨b,hb,hbc⟩,a,ha,hac⟩ := h
  exact ⟨_,_,ha,hb,
    fun x => (hbc x).symm.tight (hc x) (by omega),
    fun x => ((hbc x).symm.mul (hv x)).trans (hac x)⟩

theorem column (hf : (S.soft n).Fr d f) (he : (S.soft 1).Fr e f) (L : ℕ) :
    ∃ b, ∀ i ≤ L, (S.soft n).Pack (L • e+n • (d+e)) b (f^i) := by
  obtain ⟨a,b,ha,hb,ub,he⟩ := harden Nat.one_pos he
  let u := b * f - a
  have vu (x) : p.B 1 (u x) := he x
  obtain ⟨c,uc,hc,hf⟩ := hf
  let T := S.soft n
  have hu : T.At (d+e) (c*u) := by
    rw [show c*u = c*f*b - c*a from by dsimp [u]; rw [mul_sub,mul_comm b,mul_assoc]]
    exact (hf.mul hb.soft).sub (hc.mul ha.soft)
  suffices key : ∀ i j : ℕ,
      T.At (i • e+n • (d+e)) ((b*f)^i * (c^n * u^j)) by
    refine ⟨b^L*c^n, fun i hi => ⟨
      fun x => ((ub x).pow₀ L).mul₀ ((uc x).pow₀ n),
      ((hb.soft.pow L).mul (hc.pow n)).inflate
        (add_le_add le_rfl (nsmul_le_nsmul_right le_self_add _)), ?_⟩⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_nsmul,pow_add,add_right_comm,
      show b^i*b^k*c^n*f^i = (b*f)^i * (c^n * u^0) * b^k by
        rw [mul_pow,pow_zero,mul_one]
        ac_rfl]
    exact (key i 0).mul (hb.soft.pow _)
  intro i
  induction i with
  | zero =>
    intro j
    rw [zero_smul,zero_add,pow_zero,one_mul]
    rcases le_total n j with h|h
    · exact at_tiny fun x =>
        ((uc x).pow₀ n).down.lmul (((vu x).pow j).mono (by omega))
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk,pow_add,mul_right_comm, ← mul_pow,add_nsmul]
      exact (hu.pow _).mul ((hc.inflate le_self_add).pow _)
  | succ i ih =>
    intro j
    rw [succ_nsmul,add_right_comm,pow_succ]
    rw [show (b*f)^i * (b*f) * (c^n*u^j) =
        (b*f)^i * (c^n*u^j) * a + (b*f)^i * (c^n * u^(j+1)) by
      rw [pow_succ, ← mul_assoc (c^n), ← mul_assoc _ _ u,
        ← mul_add,show a+u = b*f by simp [u]]
      ac_rfl]
    exact ((ih _).mul ha.soft).add ((ih _).inflate le_self_add)

theorem soft_inv (hf : (S.soft n).At d f) (uf : ∀ x, p.Tight 0 (f x))
    (he : (S.soft 1).At e f⁻¹) : (S.soft n).At (n • (d+e)) f⁻¹ := by
  obtain ⟨b,hb,he⟩ := he
  let u := 1 - f*b
  have hu : (S.soft n).At (d+e) u := at_one.sub (hf.mul hb.soft)
  have vu (x) : p.B 1 (u x) := by
    change p.B 1 (1 - f x * b x)
    rw [← mul_inv_cancel₀ (uf x).ne, ← mul_sub]
    exact (uf x).down.lmul (he x)
  have key (i : ℕ) : (S.soft n).At (i • (d+e)) ((1-u^i)*f⁻¹) := by
    induction i with
    | zero => simp; exact at_zero
    | succ i ih =>
      have hu' : (1-u)*f⁻¹ = b := by
        rw [show 1-u = f*b by simp [u], mul_comm f, mul_assoc,
          show f * f⁻¹ = 1 from funext fun x => mul_inv_cancel₀ (uf x).ne, mul_one]
      rw [succ_nsmul, pow_succ,show 1-u^i*u = (1-u^i)*u + (1-u) by
        rw [sub_mul,one_mul,add_comm,sub_add_sub_cancel], add_mul _ _ f⁻¹,hu',mul_right_comm]
      exact (ih.mul hu).add (hb.soft.inflate
        (le_trans le_add_self le_add_self))
  refine (key n).near fun x => ?_
  change p.B n ((f x)⁻¹ - (1-(u x)^n)*(f x)⁻¹)
  rw [sub_mul,one_mul,sub_sub_cancel]
  exact (((vu x).pow n).mono (by omega)).rmul (uf x).inv.down

end Series
end OAI.NumberTheory.RankCircuits.Crystal
end
end

-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

structure View (S X : Type) where

  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

namespace View

variable {S S' X Y : Type} {A : Type*}

theorem ext {V W : View S X} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : V = W := by
  have e : V.rel = W.rel := by funext s x y; exact propext (h ..)
  cases V; cases W; cases e; rfl

def supp (V : View S X) : Set S := {s | ∃ x y, ¬ V.rel s x y}

theorem finite_supp (V : View S X) : V.supp.Finite := V.fin

theorem rel_of_notMem (V : View S X) {s : S} (h : s ∉ V.supp) (x y : X) :
    V.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x, y, hn⟩

@[simp]
theorem refl (V : View S X) (s : S) (x : X) : V.rel s x x :=
  (V.equivalence s).refl x

theorem symm (V : View S X) {s : S} {x y : X} (h : V.rel s x y) : V.rel s y x :=
  (V.equivalence s).symm h

theorem trans (V : View S X) {s : S} {x y z : X}
    (h : V.rel s x y) (k : V.rel s y z) : V.rel s x z :=
  (V.equivalence s).trans h k

def Has (V : View S X) (s : S) (f : X → A) : Prop :=
  ∀ ⦃x y⦄, V.rel s x y → f x = f y

def Separates (V : View S X) : Prop :=
  ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y

instance : PartialOrder (View S X) where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ l := h (k l)
  le_antisymm _ _ h k := ext fun _ _ _ => ⟨fun l => k l, fun l => h l⟩

theorem le_def {V W : View S X} :
    V ≤ W ↔ ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y := Iff.rfl

instance : OrderBot (View S X) where
  bot :=
    { rel := fun _ _ _ => True
      equivalence := fun _ => ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ _ => ⟨⟩⟩
      fin := by simp }
  bot_le _ _ _ _ _ := trivial

@[simp]
theorem rel_bot (s : S) (x y : X) : (⊥ : View S X).rel s x y := trivial

instance : Inhabited (View S X) := ⟨⊥⟩

instance : SemilatticeSup (View S X) where
  sup V W :=
    { rel := fun s x y => V.rel s x y ∧ W.rel s x y
      equivalence := fun _ =>
        ⟨fun x => ⟨V.refl _ x, W.refl _ x⟩,
         fun h => ⟨V.symm h.1, W.symm h.2⟩,
         fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩⟩
      fin := (V.fin.union W.fin).subset (by
        rintro s ⟨x, y, h⟩
        rcases not_and_or.mp h with h | h
        · exact Or.inl ⟨x, y, h⟩
        · exact Or.inr ⟨x, y, h⟩) }
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ l := ⟨h l, k l⟩

@[simp]
theorem rel_sup (V W : View S X) (s : S) (x y : X) :
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl

def join {I : Sort*} [Finite I] (V : I → View S X) : View S X where
  rel s x y := ∀ i, (V i).rel s x y
  equivalence _ :=
    ⟨fun _ i => (V i).refl ..,
     fun h i => (V i).symm (h i),
     fun h k i => (V i).trans (h i) (k i)⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset (by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩)

@[simp]
theorem rel_join {I : Sort*} [Finite I] (V : I → View S X) (s : S) (x y : X) :
    (join V).rel s x y ↔ ∀ i, (V i).rel s x y := Iff.rfl

def copy (s : S) (f : X → A) : View S X where
  rel t x y := t = s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := (Set.finite_singleton s).subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

@[simp]
theorem rel_copy (s : S) (f : X → A) (t : S) (x y : X) :
    (copy s f).rel t x y ↔ (t = s → f x = f y) := Iff.rfl

def copies (s : Finset S) (f : X → A) : View S X where
  rel t x y := t ∈ s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := s.finite_toSet.subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

@[simp]
theorem rel_copies (s : Finset S) (f : X → A) (t : S) (x y : X) :
    (copies s f).rel t x y ↔ (t ∈ s → f x = f y) := Iff.rfl

def atom (s : S) (X : Type) : View S X := copy s id

@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl

def center [Zero S] (V : View S X) : View S X := V ⊔ atom 0 X

@[simp]
theorem rel_center [Zero S] (V : View S X) (s : S) (x y : X) :
    V.center.rel s x y ↔ V.rel s x y ∧ (s = 0 → x = y) := Iff.rfl

def comap (V : View S X) (f : Y → X) : View S Y where
  rel s x y := V.rel s (f x) (f y)
  equivalence _ :=
    ⟨fun _ => V.refl .., fun h => V.symm h, fun h k => V.trans h k⟩
  fin := V.fin.subset (by
    rintro s ⟨x, y, h⟩
    exact ⟨_, _, h⟩)

@[simp]
theorem rel_comap (V : View S X) (f : Y → X) (s : S) (x y : Y) :
    (V.comap f).rel s x y ↔ V.rel s (f x) (f y) := Iff.rfl

def map (V : View S X) (f : S → S') : View S' X where
  rel t x y := ∀ s, f s = t → V.rel s x y
  equivalence _ :=
    ⟨fun _ _ _ => V.refl .., fun h s e => V.symm (h s e),
     fun h k s e => V.trans (h s e) (k s e)⟩
  fin := (V.fin.image f).subset (by
    rintro t ⟨x, y, h⟩
    obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨e, n⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x, y, n⟩, e⟩)

@[simp]
theorem rel_map (V : View S X) (f : S → S') (t : S') (x y : X) :
    (V.map f).rel t x y ↔ ∀ s, f s = t → V.rel s x y := Iff.rfl

def prod (V : View S X) (W : View S Y) : View S (X × Y) :=
  V.comap Prod.fst ⊔ W.comap Prod.snd

@[simp]
theorem rel_prod (V : View S X) (W : View S Y) (s : S) (x y : X × Y) :
    (V.prod W).rel s x y ↔ V.rel s x.1 y.1 ∧ W.rel s x.2 y.2 := Iff.rfl

def pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) :
    View S (∀ i, B i) :=
  join fun i => (V i).comap (· i)

@[simp]
theorem rel_pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) (s : S)
    (x y : ∀ i, B i) :
    (pi V).rel s x y ↔ ∀ i, (V i).rel s (x i) (y i) := Iff.rfl

def pow (V : View S X) (n : ℕ) : View S (Fin n → X) :=
  pi fun _ => V

@[simp]
theorem rel_pow (V : View S X) (n : ℕ) (s : S) (x y : Fin n → X) :
    (V.pow n).rel s x y ↔ ∀ i, V.rel s (x i) (y i) := Iff.rfl

def Pure (V : View S X) {K : Type} [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, V.Has i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X : Type}

def view [Finite X] (L : Layout S X) : OAI.NumberTheory.ExtendedRiemannHypothesis.View S X where
  rel := L.rel
  equivalence := L.equivalence
  fin := L.finite_supp

@[simp]
theorem rel_view [Finite X] (L : Layout S X) (s : S) (x y : X) :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- OAI.NumberTheory.RankCircuits.Crystal.Algebra
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

namespace Series
variable {p : Fog} {X D : Type*}
variable [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
variable {S : Series p X D} {d e : D} {f g : X → ℂ}

theorem At.plus (hf : S.At d f) (hg : S.At e g) :
    S.At (d+e) (fun x => f x + g x) :=
  (hf.inflate le_self_add).add (hg.inflate le_add_self)

theorem At.minus (hf : S.At d f) (hg : S.At e g) :
    S.At (d+e) (fun x => f x - g x) :=
  (hf.inflate le_self_add).sub (hg.inflate le_add_self)

theorem At.congr (hf : S.At d f) (h : ∀ x, g x = f x) :
    S.At d g := funext h ▸ hf

theorem Fr.congr (hf : S.Fr d f) (h : ∀ x, g x = f x) :
    S.Fr d g := funext h ▸ hf

theorem fr_c {c} (h : p.B 0 c) : S.Fr 0 (fun _ => c) :=
  (at_c h).fr

theorem Fr.div (hf : S.Fr d f) (hg : S.Fr e g) (u : ∀ x, p.Tight 0 (g x)) :
    S.Fr (d+e) (fun x => f x / g x) :=
  (hf.mul (hg.inv u)).congr fun _ => div_eq_mul_inv _ _

variable {n : ℕ}

theorem inv_one (hg : (S.soft n).At d g) (u : ∀ x, p.Same 1 (g x) 1) :
    (S.soft n).At (n • d) g⁻¹ := by
  have u' (x) := (u x).tight p.t1 (by decide)
  rw [←add_zero d]
  refine soft_inv hg u' (at_one.near fun x => ?_)
  simpa [(u' x).ne] using (u' x).inv.down.same (u x).symm

end Series
end OAI.NumberTheory.RankCircuits.Crystal
end
end

-- OAI.NumberTheory.RankCircuits.Crystal.Hull
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

variable {X Y Z : Type*} {p : Fog}
variable {D E : (X → ℂ) → Prop} {f g : X → ℂ}

inductive Hull (p : Fog) (D : (X → ℂ) → Prop) : (X → ℂ) → Prop
  | zero : Hull p D 0
  | basic {f : _} (hf : D f) : Hull p D f
  | add {f g : _} (hf : Hull p D f) (hg : Hull p D g) : Hull p D (f+g)
  | smul {f : _} {a : _} (hf : Hull p D f) (ha : p.B 0 a) : Hull p D (a • f)

namespace Hull

theorem trans (hf : Hull p D f) (step : ∀ {a}, D a → Hull p E a) : Hull p E f := by
  induction hf with
  | zero => exact .zero
  | basic h => exact step h
  | add _ _ i j => exact .add i j
  | smul _ h i => exact .smul i h

theorem mono (hf : Hull p D f) (step : ∀ {a}, D a → E a) : Hull p E f :=
  hf.trans fun h => .basic (step h)

theorem neg (hf : Hull p D f) : Hull p D (-f) := by simpa using hf.smul p.b1.neg
theorem sub (hf : Hull p D f) (hg : Hull p D g) : Hull p D (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {u : ι → X → ℂ} (h : ∀ i ∈ s, Hull p D (u i)) :
    Hull p D (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => Hull.add) .zero h

theorem mul_left (hf : Hull p D f) (step : ∀ {a}, D a → Hull p E (a*g)) :
    Hull p E (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | basic h => exact step h
  | add _ _ i j => rw [add_mul]; exact i.add j
  | smul _ h i => rw [smul_mul_assoc]; exact i.smul h

theorem mul_right (hg : Hull p D g) (step : ∀ {a}, D a → Hull p E (f*a)) :
    Hull p E (f*g) := by
  rw [mul_comm]
  refine hg.mul_left fun {_} ha => ?_
  rw [mul_comm]
  exact step ha

theorem mul {U} (hf : Hull p D f) (hg : Hull p E g)
    (step : ∀ {a b}, D a → E b → Hull p U (a*b)) : Hull p U (f*g) :=
  hf.mul_left fun ha => hg.mul_right (step ha)

theorem bound {i} (hf : Hull p D f) {x} (step : ∀ {a}, D a → p.B i (a x)) : p.B i (f x) := by
  induction hf with
  | zero => exact p.b0 _
  | basic h => exact step h
  | add _ _ j k => exact j.add k
  | smul _ h j => exact h.lmul j

variable {R : Type*} [AddCommMonoid R] [Preorder R] [CanonicallyOrderedAdd R] [IsOrderedAddMonoid R]

theorem series (hf : Hull p D f) {S : Series p X R} {d}
    (step : ∀ {a}, D a → S.At d a) : S.At d f := by
  induction hf with
  | zero => exact Series.at_zero
  | basic h => exact step h
  | add _ _ j k => exact j.add k
  | smul _ h j => exact j.smul h

theorem pack (hf : Hull p D f) {S : Series p X R} {d b}
    (h₀ : S.Pack d b 1) (step : ∀ {a}, D a → S.Pack d b a) : S.Pack d b f := by
  induction hf with
  | zero => simpa using h₀.smul (p.b0 _)
  | basic h => exact step h
  | add _ _ j k => exact j.add k
  | smul _ h j => exact j.smul h

theorem pull (hf : Hull p D f) (k : Y → X) {U}
    (step : ∀ {a}, D a → Hull p U (a ∘ k)) : Hull p U (f ∘ k) := by
  induction hf with
  | zero => exact Hull.zero
  | basic h => exact step h
  | add _ _ i j => exact i.add j
  | smul _ h i => exact i.smul h

theorem decode (hf : Hull p D f) [Fintype Y] (k : Y → X → ℂ)
    (step : ∀ {a}, D a → ∃ c : Y → ℂ, (∀ y, p.B 0 (c y)) ∧ a = ∑ y, c y • k y) :
    ∃ c : Y → ℂ, (∀ y, p.B 0 (c y)) ∧ f = ∑ y, c y • k y := by
  induction hf with
  | zero => exact ⟨0,fun _ => p.b0 _, by simp⟩
  | basic h => exact step h
  | add _ _ i j =>
    obtain ⟨a,ha,rfl⟩ := i
    obtain ⟨b,hb,rfl⟩ := j
    exact ⟨a+b,fun y => (ha y).add (hb y), by simp [add_smul,Finset.sum_add_distrib]⟩
  | @smul _ b _ hb i =>
    obtain ⟨a, ha,rfl⟩ := i
    exact ⟨fun y => b*a y,fun y => hb.lmul (ha y), by simp [Finset.smul_sum,mul_smul]⟩

theorem decode' (hf : Hull p D f) [Fintype Y] (k : Y → X → ℂ)
    (step : ∀ {a}, D a → ∃ y, k y = a) :
    ∃ c : Y → ℂ, (∀ y, p.B 0 (c y)) ∧ f = ∑ y, c y • k y := by
  classical
  refine hf.decode k fun {a} ha => ?_
  obtain ⟨z,rfl⟩ := step ha
  refine ⟨fun y => if y=z then 1 else 0, fun y => ?_, ?_⟩
  · dsimp
    split
    · exact p.b1
    · exact p.b0 _
  · simp [ite_smul]

end Hull

def Through (p : Fog) (i : ℤ) (D : (X → ℂ) → Prop) (f : X → ℂ) : Prop :=
  ∃ g, Hull p D g ∧ ∀ x, p.Same i (f x) (g x)

variable {i j : ℤ}

theorem Hull.through (hf : Hull p D f) : Through p i D f := ⟨_, hf, fun _ => .refl _⟩

namespace Through

theorem mono (hf : Through p i D f) (step : ∀ {a}, D a → E a) : Through p i E f :=
  let ⟨_,h,hf⟩ := hf
  ⟨_, h.mono step,hf⟩

theorem haze (hf : Through p i D f) (h : j ≤ i) : Through p j D f :=
  let ⟨_,k,hf⟩ := hf
  ⟨_, k,fun x => (hf x).mono h⟩

theorem zero : Through p i D 0 := Hull.zero.through

theorem tiny (h : ∀ x, p.B i (f x)) : Through p i D f :=
  ⟨_, Hull.zero, fun x => .from (h x) (p.b0 _)⟩

theorem near (hf : Through p i D f) (h : ∀ x, p.Same i (g x) (f x)) : Through p i D g :=
  let ⟨_,k,hf⟩ := hf
  ⟨_, k,fun x => (h x).trans (hf x)⟩

theorem add (hf : Through p i D f) (hg : Through p i D g) : Through p i D (f+g) :=
  let ⟨_,h,hf⟩ := hf
  let ⟨_,k,hg⟩ := hg
  ⟨_, h.add k,fun x => (hf x).add (hg x)⟩

theorem smul {a} (hf : Through p i D f) (ha : p.B 0 a) : Through p i D (a • f) :=
  let ⟨_,h,hf⟩ := hf
  ⟨_, h.smul ha,fun x => ha.same (hf x)⟩

theorem trans (hf : Through p i D f) (step : ∀ {a}, D a → Through p i E a) :
    Through p i E f := by
  obtain ⟨g,h,k⟩ := hf
  refine near ?_ k
  clear k
  induction h with
  | zero => exact zero
  | basic h => exact step h
  | add _ _ u v => exact u.add v
  | smul _ h u => exact u.smul h

theorem pull_mul (hf : Through p i D f) (k : Y → X) {U} {g : Y → ℂ}
    (hg : ∀ y, p.B 0 (g y))
    (step : ∀ {a}, D a → Through p i U ((a ∘ k) * g)) : Through p i U ((f ∘ k) * g) := by
  obtain ⟨u,h,v⟩ := hf
  refine near (f:= (u ∘ k)*g) ?_ (fun y => (v _).mul (hg y))
  clear v
  induction h with
  | zero =>
    change Through p i U (0*g)
    rw [zero_mul]; exact zero
  | basic h => exact step h
  | @add u v _ _ j l =>
    change Through p i U (((u ∘ k)+(v ∘ k))*g)
    rw [add_mul]; exact j.add l
  | @smul u a _ h j =>
    change Through p i U ((a • (u ∘ k))*g)
    rw [smul_mul_assoc]; exact j.smul h

end Through
end OAI.NumberTheory.RankCircuits.Crystal
end
end

-- OAI.NumberTheory.RankCircuits.Modular.Binary
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {k l b : ℕ} {x y : ℚ} {ι : Type*}

def Whole (x : ℚ) : Prop := ∃ z : ℤ, x = z

namespace Whole

lemma zero : Whole 0 := ⟨0, by simp⟩
lemma one : Whole 1 := ⟨1, by simp⟩
lemma natCast (n : ℕ) : Whole n := ⟨n, by simp⟩
lemma two_pow (k : ℕ) : Whole (2 ^ k) := ⟨2 ^ k, by simp⟩

lemma add (hx : Whole x) (hy : Whole y) : Whole (x + y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, by simp⟩

lemma sub (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b, by simp⟩

lemma mul (hx : Whole x) (hy : Whole y) : Whole (x * y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, by simp⟩

lemma sum {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Whole (f i)) :
    Whole (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i h => hf i (by simp [h]))

lemma prod {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Whole (f i)) :
    Whole (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i h => hf i (by simp [h]))

lemma clear [Finite ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, Whole (f i * d) := by
  let := Fintype.ofFinite ι
  refine ⟨∏ i, (f i).den, Finset.prod_pos (fun _ _ => Rat.den_pos _), fun i => ?_⟩
  obtain ⟨d,e⟩ := Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  rw [e, Nat.cast_mul, ← mul_assoc, (f i).mul_den_eq_num]
  exact ⟨(f i).num * d, by simp⟩

lemma relax (hx : Whole (x * 2 ^ k)) (h : k ≤ l) : Whole (x * 2 ^ l) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← mul_assoc]
  exact hx.mul (two_pow l)

lemma small (hx : Whole x) (h : |x| ≤ 2 ^ k) : Small k x :=
  ⟨h, hx.mul (two_pow k)⟩

end Whole

lemma abs_sum_bound {s : Finset ι} {f : ι → ℚ} {a : ℚ}
    (hf : ∀ i ∈ s, |f i| ≤ a) (ha : 0 ≤ a)
    (hs : s.card ≤ 2 ^ k) :
    |∑ i ∈ s, f i| ≤ 2 ^ k * a := by
  apply (Finset.abs_sum_le_sum_abs f s).trans
  apply (Finset.sum_le_card_nsmul _ _ _ hf).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ha

lemma abs_prod_bound {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, |f i| ≤ 2 ^ k) :
    |∏ i ∈ s, f i| ≤ 2 ^ (k * s.card) := by
  rw [Finset.abs_prod, pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hf

lemma abs_tpow_bound {X : Type} {f : X → ℚ} (hf : ∀ x, |f x| ≤ 2 ^ k)
    {n : ℕ} (x : Fin n → X) :
    |tpow f n x| ≤ 2 ^ (k * n) :=
  (abs_prod_bound (f := fun i => f (x i)) (s := Finset.univ)
    fun _ _ => hf _).trans (by simp)

lemma bound_exists [Finite ι] (f : ι → ℚ) : ∃ k : ℕ, ∀ i, |f i| ≤ 2 ^ k := by
  let := Fintype.ofFinite ι
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt (∑ i, |f i|) one_lt_two
  exact ⟨k, fun i => (Finset.single_le_sum (f := fun j => |f j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans h.le⟩

namespace Small

lemma whole (hx : Small k x) : Whole (x * 2 ^ k) := hx.2

lemma zero : Small k 0 := Whole.zero.small (by rw [abs_zero]; positivity)

lemma one : Small k 1 := Whole.one.small (by rw [abs_one]; exact one_le_pow₀ one_le_two)

lemma mono (hx : Small k x) (h : k ≤ l) : Small l x :=
  ⟨hx.1.trans (pow_le_pow_right₀ one_le_two h), hx.whole.relax h⟩

lemma mul (hx : Small k x) (hy : Small l y) : Small (k+l) (x*y) := by
  constructor
  · rw [abs_mul, pow_add]
    exact mul_le_mul hx.1 hy.1 (abs_nonneg _) (by positivity)
  · rw [pow_add, mul_mul_mul_comm]
    exact hx.whole.mul hy.whole

lemma sum {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Small k (f i))
    (hs : s.card ≤ 2 ^ b) : Small (k+b) (∑ i ∈ s, f i) := by
  constructor
  · rw [pow_add, mul_comm]
    exact abs_sum_bound (fun i h => (hf i h).1) (by positivity) hs
  · rw [Finset.sum_mul]
    exact Whole.sum fun i h => (hf i h).whole.relax (by omega)

lemma prod {s : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ s, Small k (f i)) :
    Small (k * s.card) (∏ i ∈ s, f i) := by
  refine ⟨abs_prod_bound (fun i h => (hf i h).1), ?_⟩
  rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Whole.prod fun i h => (hf i h).whole

lemma round_unit (b : ℕ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    ∃ y : ℚ, Small b y ∧ |x - y| ≤ (2 ^ b)⁻¹ := by
  have p : 0 < (2:ℚ) ^ b := by positivity
  let y : ℚ := ⌊x * 2 ^ b⌋ / (2 ^ b : ℚ)
  have e : y * 2 ^ b = ⌊x * 2 ^ b⌋ := div_mul_cancel₀ _ p.ne'
  have yle : y ≤ x := (div_le_iff₀ p).mpr (Int.floor_le _)
  have yp : 0 ≤ y := div_nonneg
      (Int.cast_nonneg (Int.floor_nonneg.mpr (mul_nonneg h₀ p.le))) p.le
  refine ⟨y, ⟨?_, _, e⟩, ?_⟩
  · rw [abs_of_nonneg yp]
    exact yle.trans (h₁.trans (one_le_pow₀ one_le_two))
  rw [abs_of_nonneg (sub_nonneg.mpr yle), ← one_div, le_div_iff₀ p,
    sub_mul, e, sub_le_iff_le_add']
  exact (Int.lt_floor_add_one _).le

lemma exists_forall [Finite ι] {f : ι → ℚ} (hf : ∀ i, Whole (f i)) :
    ∃ k, ∀ i, Small k (f i) := by
  obtain ⟨k,h⟩ := bound_exists f
  exact ⟨k, fun i => (hf i).small (h i)⟩

lemma pow_entries {X : Type} {f : X → ℚ} (hf : ∀ x, Small k (f x))
    {n : ℕ} (x : Fin n → X) :
    Small (k * n) (tpow f n x) := by
  simpa using prod (f := fun i => f (x i)) (s := Finset.univ) (fun i _ => hf _)

end Small

lemma cancel_weight (k b : ℕ) :
    (2:ℚ) ^ k * (2 ^ (b+k))⁻¹ = (2 ^ b)⁻¹ := by
  rw [pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma abs_mul_tiny (hx : |x| ≤ 2 ^ k) (hy : |y| ≤ (2 ^ (b+k))⁻¹) :
    |x * y| ≤ (2 ^ b)⁻¹ := by
  rw [abs_mul, ← cancel_weight k]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

namespace Error

lemma of_abs (hx : |x| ≤ (2 ^ b)⁻¹) : Error b x :=
  ⟨0, by simpa⟩

lemma zero : Error b 0 := of_abs (by rw [abs_zero]; positivity)

lemma mul_left (hx : Small k x) (hy : Error (b+k) y) : Error b (x*y) := by
  obtain ⟨a,ha⟩ := hx.2
  obtain ⟨z,hz⟩ := hy
  refine ⟨a*z, ?_⟩
  rw [Int.cast_mul, ← ha, mul_assoc, mul_left_comm, ← mul_sub, ← mul_assoc, ← pow_add]
  exact abs_mul_tiny hx.1 hz

lemma mono (hx : Error k x) (h : b ≤ k) : Error b x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using mul_left Small.one hx

lemma add (hx : Error (b+1) x) (hy : Error (b+1) y) : Error b (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨z,hz⟩ := hy
  refine ⟨2 * (a+z), ?_⟩
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_add, ← mul_assoc, ← pow_succ, mul_add,
    (add_sub_add_comm), ← cancel_weight 1 b, pow_one, two_mul]
  exact (abs_add_le ..).trans (add_le_add ha hz)

lemma sum [Fintype ι] {f : ι → ℚ} (hf : ∀ i, Error (b+k) (f i))
    (hc : Fintype.card ι ≤ 2 ^ k) : Error b (∑ i, f i) := by
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice hf
  refine ⟨2^k * ∑ i, z i, ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum, ← mul_assoc,
    ← pow_add, Finset.mul_sum, ← Finset.sum_sub_distrib, ← cancel_weight k b]
  exact abs_sum_bound (fun i _ => hz i) (by positivity) (by simpa)

end Error
end OAI.NumberTheory.RankCircuits.Modular
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h

theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩

theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl

theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩

theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))

theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)

theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by
      classical
      simp only [e, map_mul]
      congr 1
      clear e
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, ih]⟩

theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]

theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]

theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)

end Monoid

theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]

variable [CommSemiring K]

theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)

theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']

theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩

theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp

theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)

theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))

theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id

theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))

theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h

theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩

theorem Res.hom [Finite X] [CommSemiring K'] {F : Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h : L.Res T M U) (f : F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩

theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]

theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)

theorem Pure.res [Finite X] (h : L.Pure T) (k : L.Res T M U) : M.Pure U := by
  let := Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩ := k
  rw [funext e]
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract

theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact ite_eq_right (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]

theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  ·
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

-- OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker

abbrev lg := Real.logb 2

structure Levels where
  b : ℝ
  h : ℝ
  C : ℝ
  η : ℝ
  k : ℝ
  G : ℝ
  A : ℝ
  J : ℕ

namespace Levels
variable (p : Levels)

def P : ℝ := 10^4 * (p.C + p.b + p.h)^2
def γ : ℝ := p.G / lg p.k
def s : ℝ := (2:ℝ)^(-12 * (p.P+10) * p.G)
def R : ℝ := 10^6 * p.P * p.A / p.η

structure Valid : Prop where
  bread : 1 ≤ p.b
  hexchange : 0 ≤ p.h
  dim : 2 ≤ p.C
  gap : 0 < p.η
  gap_le : p.η ≤ 1
  scale : 2 ≤ p.k
  gain : 10^6 * p.P / p.η ≤ p.G
  allowance : 2 ≤ p.A
  cat : 0 < p.J
  slope : p.γ ≤ 1/100

end Levels

def ht (γ : ℝ) := Real.sqrt (γ + γ^2)

inductive Site : Type where
  | chord (i : Bool)
  | rail (i : Bool)
  | hub
  deriving DecidableEq, Fintype

open Site

def point (γ : ℝ) : Site → Plane
  | chord i => !₂[if i then 1 else 0, 0]
  | rail i => !₂[if i then 1 else 0, ht γ]
  | hub => !₂[1/2, ht γ]

abbrev Label := { I : Finset Site // 2 ≤ I.card }
abbrev Leg (I : Label) := { s // s ∈ I.val }

scoped instance (I : Label) : Nonempty (Leg I) :=
  I.val.nonempty_coe_sort.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) I.property))

def perimeter (γ : ℝ) (I : Label) : ℝ :=
  if I.val.card ≤ 3 then
    Finset.univ.sup' Finset.univ_nonempty fun t : Leg I × Leg I × Leg I =>
      perim3 (point γ t.1) (point γ t.2.1) (point γ t.2.2)
  else if ∃ i, chord i ∉ I.val then
    (1 + ht γ + Real.sqrt (1 + (ht γ)^2)) / 2
  else if ∃ i, rail i ∉ I.val then
    (2 + ht γ + γ) / 2
  else
    1 + ht γ

structure Shape (p : Levels) where
  N : ℝ
  M : ℝ
  alphabet : Label → ℕ
  alphabet_pos : ∀ I, 0 < alphabet I
  state : Bool → ℕ
  middle : ℕ
  memOut : Bool → ℕ
  memIn : Bool → ℕ

namespace Shape
variable {p : Levels} (s : Shape p)

abbrev Symbol (I : Label) := Fin (s.alphabet I)
abbrev Entry := ∀ I, Leg I → s.Symbol I
abbrev Local (x : Site) := ∀ I : { I : Label // x ∈ I.val }, s.Symbol I.val

def atSite (e : s.Entry) (x : Site) : s.Local x := fun I => e I.val ⟨x, I.property⟩

def Y (e : s.Entry) : ℂ := ∏ I, if ∀ i j, e I i = e I j then 1 else 0

def price : ℝ := ∑ I, perimeter p.γ I * lg (s.alphabet I)
def baseline : ℝ := lg s.N + lg s.M + lg p.J

structure Valid (m : ℕ) : Prop where
  N_one : 1 ≤ s.N
  M_one : 1 ≤ s.M
  N_le : s.N ≤ (2:ℝ)^(p.A*m)
  M_le : s.M ≤ p.C * p.k^(p.b+p.h)
  size_le : (Fintype.card s.Entry : ℝ) ≤ (2:ℝ)^(p.A*m)
  state_le (i) : s.state i ≤ s.N
  middle_le : s.middle ≤ s.N
  out_le (i) : s.memOut i ≤ s.M
  in_le (i) : s.memIn i ≤ s.M
  target : s.baseline + (p.b+2*p.h)*p.G - 10*lg p.C ≤ s.price

abbrev State (i) := Fin (s.state i)
abbrev Mid := Fin s.middle
abbrev Out (i) := Fin (s.memOut i)
abbrev In (i) := Fin (s.memIn i)

abbrev Row (i) := s.State i × s.Out i
abbrev Col (i) := s.Mid × s.In i
abbrev StatePair := ∀ i, s.State i
abbrev Memory := ∀ i, s.Out i × s.In i
abbrev Seam := s.StatePair × s.Memory
abbrev Route := s.Seam × (Bool → Fin p.J)

def Plug : Site → Type
  | chord i => s.State i
  | rail i => s.Out i × Fin p.J
  | hub => ∀ i, s.In i × Fin p.J

def plug (r : s.Route) : ∀ x, s.Plug x
  | chord i => r.1.1 i
  | rail i => ((r.1.2 i).1, r.2 i)
  | hub => fun i => ((r.1.2 i).2, r.2 i)

abbrev Stops (R : Type) := ∀ x, s.Local x → s.Plug x → R

abbrev Gates (R : Type) := ∀ i, Matrix (s.Row i) (s.Col i) R

section
variable {R : Type} [CommSemiring R]

def seam (g : s.Gates R) (z : s.Seam) : R :=
  ∑ k : s.Mid, ∏ i, g i (z.1 i, (z.2 i).1) (k, (z.2 i).2)

def close (v : s.Seam → R) (t : s.Stops R) (e : s.Entry) : R :=
  ∑ r : s.Route, v r.1 * ∏ x : Site, t x (s.atSite e x) (s.plug r x)

def output (g : s.Gates R) (t : s.Stops R) : s.Entry → R :=
  s.close (s.seam g) t

end

structure Cell where
  n : ℕ
  r : ℕ
  D : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  D_pos : 0 < D

abbrev Cell.N (c : Cell) := Bool → Fin c.n
abbrev Cell.U (c : Cell) := Bool → Fin c.r
abbrev Cell.Plan (c : Cell) := (c.N × c.U) × Fin c.D

structure Fill (c : Cell) (R : Type) where
  atEnd (i) : s.State i → Fin c.n → Fin c.r → R
  atMid : c.N → Fin c.D → R
  atHub : s.Memory → c.U → Fin c.D → R

def cell {c : Cell} {R : Type} [CommSemiring R] (f : s.Fill c R) (z : s.Seam) : R :=
  ∑ h : c.Plan, f.atMid h.1.1 h.2 * f.atHub z.2 h.1.2 h.2 *
    ∏ i, f.atEnd i (z.1 i) (h.1.1 i) (h.1.2 i)

structure Cells where
  ν : ℝ
  τ : ℝ
  num : ℕ
  c : Fin num → Cell
  ν_nonneg : 0 ≤ ν
  τ_nonneg : 0 ≤ τ
  gap : ν + 2*τ ≤ p.b + 2*p.h - p.η
  count : num ≤ p.C * p.k^ν
  slant (i) : (c i).r ≤ p.C * p.k^τ
  rise (i) : ht p.γ * lg (c i).D ≤ 1
  volume : ∑ i, ((c i).n : ℝ) * (c i).r ≤ p.C * s.N

def cells (l : s.Cells) {R : Type} [CommSemiring R] (f : ∀ i, s.Fill (l.c i) R)
    (z : s.Seam) : R :=
  ∑ i, s.cell (f i) z

def Terminal {K : Type} [Field K] (g : s.Gates K) : Prop :=
  ∃ l f, s.seam g = s.cells l f

structure Family (E : Type) [Field E] where
  Param : Type
  [finite : Finite Param]
  gates : s.Gates (MvPolynomial Param E)

instance cabLaunchInst0657x1 : (fun {t : Sort _} (_ : t) => t) (@Family.finite) := @Family.finite

namespace Family
variable {s} {E : Type} [Field E] (F : s.Family E)

def specialize {K : Type} [Field K] (σ : E →+* K) (x : F.Param → K) : s.Gates K :=
  fun i => (F.gates i).map (MvPolynomial.eval₂Hom σ x)

def Degree (d : ℕ) : Prop :=
  ∀ i a b, (F.gates i a b).totalDegree ≤ d

def Height (m : ℕ) (H : ℝ) : Prop :=
  ∃ h : Option Nat.Primes → ℝ,
    (∀ v, 0 ≤ h v) ∧ Summable h ∧ (∑' v, h v) ≤ H*m ∧
    ∀ (v : Emb E) i a b,
      if v.base = none then
        ∑ t ∈ (F.gates i a b).support, v.abv ((F.gates i a b).coeff t)
          ≤ (2:ℝ)^(h v.base)
      else ∀ t, v.abv ((F.gates i a b).coeff t) ≤ (2:ℝ)^(h v.base)
end Family

structure Gauge (K : Type) [Field K] where
  outer (i) : (Matrix (s.State i) (s.State i) K)ˣ
  inner : (Matrix s.Mid s.Mid K)ˣ

def right {K : Type} [Field K] (h : s.Gauge K) : Bool → Matrix s.Mid s.Mid K
  | false => h.inner.val
  | true => h.inner.inv.transpose

def gauge {K : Type} [Field K] (h : s.Gauge K) (g : s.Gates K) : s.Gates K :=
  fun i =>
    ((h.outer i).val ⊗ₖ (1 : Matrix (s.Out i) (s.Out i) K)) * g i *
    (s.right h i ⊗ₖ (1 : Matrix (s.In i) (s.In i) K))

def Cost {K : Type} [Field K] (r : ℝ) (g : s.Gates K) : Prop :=
  ∀ i, (g i).rank ≤ r * (s.N * s.M)

def Close {K : Type} [NormedField K] (r prec : ℝ) (g g' : s.Gates K) : Prop :=
  ∃ c, s.Cost r c ∧ ∀ i a b, ‖g i a b - (g' i a b + c i a b)‖ ≤ (2:ℝ)^(-prec)

variable {E : Type} [Field E]

def Good (r : ℝ) (F : s.Family E) : Prop :=
  ∃ (σ : E →+* ℂ)
    (x : Bool → F.Param → ℂ)
    (c : Bool → s.Gates ℂ)
    (t : Bool → s.Stops ℂ),
    (∀ i, s.Cost r (c i)) ∧
    4 * ∑ e, ‖s.Y e - (∑ i, s.output (F.specialize σ (x i) + c i) (t i) e)‖ ^ 2
      ≤ ∑ e, ‖s.Y e‖ ^ 2

def Move {K : Type} [NormedField K] (more : ℝ → s.Family E → Prop)
    (j : ℕ) (pre prec : ℝ) (g : Bool → s.Gates K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ pre + r ≤ p.s ∧ (
    (∀ i, ∃ g', s.Terminal g' ∧ s.Close r prec (g i) g')
    ∨ ∃ (F' : s.Family E) (σ : E →+* K),
        more (pre + r) F' ∧
        ∀ i, ∃ x h,
          s.Close r (prec * j^2) (g i) (s.gauge h (F'.specialize σ x)))

def threshold (m : ℕ) : ℝ := (2:ℝ)^((m:ℝ)^((3:ℝ)/4))

variable [NumberField E]

def Stage (m degree j : ℕ) (more : ℝ → s.Family E → Prop)
    (pre : ℝ) (F : s.Family E) : Prop :=
  F.Degree degree ∧
  ∀ x : Bool → F.Param → ℤ, (∀ i a, |(x i a : ℝ)| ≤ threshold m) →
    ∃ (H d : ℝ) (free : Finset (Place E)),
      1 ≤ H ∧ F.Height m H ∧
      0 < d ∧
      d ≤ ∑ w ∈ free, w.weight ∧
      ∀ w ∈ free, s.Move more j pre (p.R^20 * (1+H) / d * m)
        (fun i => F.specialize (algebraMap E w.Completion) (fun a => (x i a : ℤ)))

def Tree (m degree : ℕ) : ℕ → ℕ → ℝ → s.Family E → Prop
  | 0 => fun _ _ _ => False
  | depth + 1 => fun j => s.Stage m degree j (Tree m degree depth (j+1))

end Shape

def SensorPrinciple : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (degree depth : ℕ),
    ∀ᶠ m in Filter.atTop, ∀ (s : Shape p), s.Valid m →
      ∀ (E : Type) [Field E] [NumberField E] (r : ℝ) (F : s.Family E),
        s.Good r F → ¬ s.Tree m degree depth 1 r F

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end
end

-- OAI.NumberTheory.RankCircuits.Crystal.Pole
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
open Multiset

structure Sheet where
  M : ℕ
  T : Theta
  p : Fog
  L : AddSubgroup Pt
  inc : grid M ≤ L

namespace Sheet
variable (s : Sheet)

structure Pole where
  val : Pt
  mem : val ∈ s.L
  outer : val ∉ grid s.M

theorem Pole.ext {s : Sheet} {x y : Pole s}
    (h0 : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h0
  rfl

abbrev G := Grid s.M
abbrev Basket := Multiset s.Pole

def X (a : s.Pole) (t : s.G) := s.T.x (t.val + a.val)
def Y (a : s.Pole) (t : s.G) := s.T.y (t.val + a.val)
def η (a : s.Pole) (t : s.G) := s.T.zeta (t.val + a.val)

variable {s}

def Pole.u (a : s.Pole) : Z := a.val.up

@[simp] theorem Pole.pr_u (a : s.Pole) : pr a.u = a.val := pr_up _

def label (A : s.Basket) : Z := (A.map Pole.u).sum
def den (A : s.Basket) (x : Z) : ℂ := (A.map fun a => s.T.psi a.u x).prod

@[simp] theorem den_zero (x) : den (s:=s) 0 x = 1 := by simp [den]
@[simp] theorem den_add (A B : s.Basket) (x) : den (A+B) x = den A x * den B x := by simp [den]
@[simp] theorem den_cons (a : s.Pole) (A) (x) :
    den (a ::ₘ A) x = s.T.psi a.u x * den A x := by simp [den]
@[simp] theorem den_single (a : s.Pole) (x) : den ({a} : s.Basket) x = s.T.psi a.u x := by simp [den]
@[simp] theorem den_repl (a : s.Pole) (n) (x) :
    den (replicate n a) x = s.T.psi a.u x ^ n := by simp [den]

@[simp] theorem label_zero : label (s:=s) 0 = 0 := by simp [label]
@[simp] theorem label_add (A B : s.Basket) : label (A+B) = label A + label B := by simp [label]
@[simp] theorem label_cons (a : s.Pole) (A) : label (a ::ₘ A) = a.u + label A := by simp [label]
@[simp] theorem label_single (a : s.Pole) : label {a} = a.u := by simp [label]
@[simp] theorem label_repl (a : s.Pole) (n) :
    label (replicate n a) = n • a.u := by simp [label]

theorem label_mem (A : s.Basket) : pr (label A) ∈ s.L := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ih => simpa using s.L.add_mem a.mem ih

theorem sec_den (A : s.Basket) : s.T.Sec (card A) (label A) (den A) := by
  induction A using Multiset.induction_on with
  | empty => simpa using (s.T.sec_const 1).congr (fun x => (den_zero (s:=s) x).symm)
  | @cons a A ih =>
    exact (((s.T.sec_psi a.u).mul ih).adjust (by simp [add_comm]) (by simp)).congr
      fun x => (den_cons a A x).symm

theorem Pole.avoids (a : s.Pole) (t : s.G) : t.val + a.val ≠ 0 := by
  intro h; apply a.outer; rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem t.property

theorem den_ne (A : s.Basket) (t : s.G) : den A t.val.up ≠ 0 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ih => exact den_cons a A _ ▸ mul_ne_zero (by simp [a.avoids]) ih

variable {A B : s.Basket} {a b : s.Pole} {f g : s.G → ℂ} {F H : Z → ℂ}

structure Covers (A : s.Basket) (f : s.G → ℂ) (F : Z → ℂ) : Prop where
  sec : s.T.Sec (card A) (label A) F
  eq : ∀ t, F t.val.up = f t * den A t.val.up

def Mer (A : s.Basket) (f : s.G → ℂ) := ∃ F, Covers A f F

theorem covers_den (A : s.Basket) : Covers A 1 (den A) :=
  ⟨sec_den _, fun _ => (one_mul _).symm⟩

namespace Covers

theorem add (hf : Covers A f F) (hg : Covers A g H) :
    Covers A (f+g) (F+H) :=
  ⟨hf.sec.add hg.sec, fun t => by simp only [Pi.add_apply,hf.eq,hg.eq,add_mul]⟩

theorem sub (hf : Covers A f F) (hg : Covers A g H) :
    Covers A (f-g) (F-H) :=
  ⟨hf.sec.sub hg.sec, fun t => by simp only [Pi.sub_apply,hf.eq,hg.eq,sub_mul]⟩

theorem smul (hf : Covers A f F) (c : ℂ) : Covers A (c • f) (c • F) :=
  ⟨hf.sec.const_mul c, fun t => by simp [hf.eq,mul_assoc]⟩

theorem mul (hf : Covers A f F) (hg : Covers B g H) :
    Covers (A+B) (f*g) (F*H) :=
  ⟨(hf.sec.mul hg.sec).adjust (by simp) (by simp), fun t => by
    simp only [Pi.mul_apply,hf.eq,hg.eq,den_add]
    exact mul_mul_mul_comm ..⟩

theorem inflate (hf : Covers A f F) (B) :
    Covers (A+B) f (F * den B) := by simpa using hf.mul (covers_den B)

theorem shave (hf : Covers (a ::ₘ A) f F) (h : F (-a.u) = 0) : Mer A f := by
  obtain ⟨g,hg,eq⟩ := hf.sec.divide_psi h
  refine ⟨_, hg.adjust (by simp) (by simp), fun t => ?_⟩
  have e := hf.eq t
  rw [eq, den_cons, mul_left_comm (f _)] at e
  exact mul_left_cancel₀ (by simp [a.avoids]) e

theorem at_single (hf : Covers {a} f F) : Mer 0 f := by
  have : s.T.Sec 1 a.u F := by simpa using hf.sec
  exact hf.shave this.zero_of_one

end Covers

theorem mer_one : Mer A 1 := ⟨_,covers_den _⟩

namespace Mer

theorem inflate (hf : Mer A f) (h : A ≤ B) : Mer B f := by
  obtain ⟨F,hf⟩ := hf
  obtain ⟨C,rfl⟩ := exists_add_of_le h
  exact ⟨_,hf.inflate C⟩

theorem add (hf : Mer A f) (hg : Mer A g) : Mer A (f+g) :=
  let ⟨_,hf⟩ := hf; let ⟨_,hg⟩ := hg; ⟨_,hf.add hg⟩
theorem sub (hf : Mer A f) (hg : Mer A g) : Mer A (f-g) :=
  let ⟨_,hf⟩ := hf; let ⟨_,hg⟩ := hg; ⟨_,hf.sub hg⟩
theorem smul (hf : Mer A f) (c : ℂ) : Mer A (c • f) :=
  let ⟨_,hf⟩ := hf; ⟨_,hf.smul c⟩
theorem neg (hf : Mer A f) : Mer A (-f) := by simpa using hf.smul (-1)
theorem mul (hf : Mer A f) (hg : Mer B g) : Mer (A+B) (f*g) :=
  let ⟨_,hf⟩ := hf; let ⟨_,hg⟩ := hg; ⟨_,hf.mul hg⟩
theorem pow (hf : Mer A f) (n : ℕ) : Mer (n • A) (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact mer_one
  | succ n ih => rw [pow_succ,succ_nsmul]; exact ih.mul hf
theorem single (hf : Mer {a} f) : Mer 0 f := let ⟨_,hf⟩ := hf; hf.at_single
theorem const (hf : Mer 0 f) (x y) : f x = f y := by
  obtain ⟨F,hf⟩ := hf
  have h : s.T.Sec 0 0 F := by simpa using hf.sec
  simpa [hf.eq] using h.constant x.val.up y.val.up
end Mer

theorem mer_zero : Mer A 0 := by simpa using (mer_one (A:=A)).smul 0

structure Mild (A : s.Basket) (f : s.G → ℂ) : Prop where
  mer : Mer A f
  bd : ∀ t, s.p.B 0 (f t)

theorem Mild.inflate (hf : Mild A f) (h : A ≤ B) : Mild B f := ⟨hf.mer.inflate h, hf.bd⟩
theorem mild_one : Mild A 1 := ⟨mer_one, fun _ => s.p.b1⟩
theorem mild_zero : Mild A 0 := ⟨mer_zero, fun _ => s.p.b0 _⟩
theorem Mild.add (hf : Mild A f) (hg : Mild A g) : Mild A (f+g) :=
  ⟨hf.mer.add hg.mer,fun t => (hf.bd t).add (hg.bd t)⟩
theorem Mild.smul (hf : Mild A f) {c} (hc : s.p.B 0 c) : Mild A (c • f) :=
  ⟨hf.mer.smul _, fun t => hc.lmul (hf.bd t)⟩
theorem Mild.neg (hf : Mild A f) : Mild A (-f) := ⟨hf.mer.neg, fun t => (hf.bd t).neg⟩
theorem Mild.sub (hf : Mild A f) (hg : Mild A g) : Mild A (f-g) :=
  ⟨hf.mer.sub hg.mer,fun t => (hf.bd t).sub (hg.bd t)⟩
theorem Mild.mul (hf : Mild A f) (hg : Mild B g) : Mild (A+B) (f*g) :=
  ⟨hf.mer.mul hg.mer,fun t => (hf.bd t).lmul (hg.bd t)⟩
theorem Mild.pow (hf : Mild A f) (n : ℕ) : Mild (n • A) (f^n) :=
  ⟨hf.mer.pow _,fun t => (hf.bd t).pow₀ _⟩

theorem mild_const {c} (hc : s.p.B 0 c) : Mild A (fun _ => c) := by
  rw [show (fun _ : s.G => c) = c • (1 : s.G → ℂ) from funext fun _ => (mul_one c).symm]
  exact mild_one.smul hc

def linear (A : s.Basket) : Series s.p s.G ℕ where
  At d := Mild (d • A)
  valid h := Mild.bd h
  inflate h de := h.inflate (nsmul_le_nsmul_left (zero_le _) de)
  addAt := Mild.add
  mulAt := by intros; rw [add_nsmul]; apply Mild.mul <;> assumption
  constAt := mild_const

def Approx (n : ℕ) (A : s.Basket) (f : s.G → ℂ) : Prop :=
  ∃ g, Mild A g ∧ ∀ t, s.p.Same n (f t) (g t)
variable {n : ℕ}
theorem Mild.approx (hf : Mild A f) : Approx n A f := ⟨_, hf, fun _ => .refl _⟩

theorem linear_at {d} : ((linear A).soft n).At d f ↔ Approx n (d • A) f := .rfl

namespace Approx

theorem bd (hf : Approx n A f) (t) : s.p.B 0 (f t) :=
  let ⟨_, h,v⟩ := hf; (v t).bound (h.bd t) (by omega)
theorem inflate (hf : Approx n A f) (h : A ≤ B) : Approx n B f :=
  let ⟨_, hf,v⟩ := hf; ⟨_,hf.inflate h,v⟩
theorem haze {m} (hf : Approx n A f) (h : m ≤ n) : Approx m A f :=
  let ⟨_, hf,v⟩ := hf; ⟨_,hf,fun t => (v t).mono (by omega)⟩
theorem near (hf : Approx n A f) (h : ∀ t, s.p.Same n (g t) (f t)) : Approx n A g :=
  let ⟨_, hf,v⟩ := hf; ⟨_,hf,fun t => (h t).trans (v t)⟩

theorem add (hf : Approx n A f) (hg : Approx n A g) : Approx n A (f+g) :=
  let ⟨_,hf,v⟩ := hf; let ⟨_,hg,w⟩ := hg; ⟨_,hf.add hg,fun t => (v t).add (w t)⟩
theorem sub (hf : Approx n A f) (hg : Approx n A g) : Approx n A (f-g) :=
  let ⟨_,hf,v⟩ := hf; let ⟨_,hg,w⟩ := hg; ⟨_,hf.sub hg,fun t => (v t).sub (w t)⟩
theorem neg (hf : Approx n A f) : Approx n A (-f) :=
  let ⟨_,hf,v⟩ := hf; ⟨_,hf.neg,fun t => (v t).neg⟩

theorem smul {c} (hf : Approx n A f) (hc : s.p.B 0 c) : Approx n A (c • f) :=
  let ⟨_,hf,v⟩ := hf; ⟨_,hf.smul hc,fun t => hc.same (v t)⟩

theorem scale {c i} {m : ℕ} (hf : Approx n A f) (hc : s.p.B i c) (cost : (m : ℤ) ≤ i+n)
    (bd : ∀ t, s.p.B 0 (c*f t)) : Approx (m : ℕ) A (c • f) := by
  obtain ⟨g,h,v⟩ := hf
  have near (t) : s.p.Same m (c*f t) (c*g t) := by
    rw [Fog.Same, ←mul_sub]
    exact (hc.mul (v t)).mono cost
  exact ⟨_, ⟨h.mer.smul c, fun t => (near t).symm.bound (bd t) (by omega)⟩,near⟩
theorem mul (hf : Approx n A f) (hg : Approx n B g) : Approx n (A+B) (f*g) :=
  have b := hg.bd
  let ⟨_,hf,v⟩ := hf; let ⟨_,hg,w⟩ := hg
  ⟨_,hf.mul hg,fun t => (v t).prod (w t) (hf.bd t) (b t)⟩
theorem const (hf : Approx n 0 f) (x y) : s.p.Same n (f x) (f y) := by
  obtain ⟨g,h,v⟩ := hf
  refine (v x).trans ?_
  rw [h.mer.const x y]
  exact (v y).symm

end Approx

structure Peak (A : s.Basket) (a : s.Pole) (f : s.G → ℂ) : Prop where
  exists_covers : ∃ F, Covers A f F ∧ s.p.Tight 0 (F (-a.u))
  bd : ∀ t, s.p.B 0 (f t)

theorem Peak.mild (hf : Peak A a f) : Mild A f :=
  let ⟨_, h,_⟩ := hf.exists_covers; ⟨⟨_,h⟩,hf.bd⟩
theorem Peak.mul (hf : Peak A a f) (hg : Peak B a g) : Peak (A+B) a (f*g) :=
  let ⟨_,h,v⟩ := hf.exists_covers; let ⟨_,k,w⟩ := hg.exists_covers
  ⟨⟨_, h.mul k,v.mul₀ w⟩, fun t => (hf.bd t).lmul (hg.bd t)⟩
theorem peak_one : Peak 0 a 1 :=
  ⟨⟨_, covers_den _,by rw [den_zero]; exact s.p.t1⟩, fun _ => s.p.b1⟩
theorem Peak.pow (hf : Peak A a f) (n : ℕ) : Peak (n • A) a (f^n) := by
  induction n with
  | zero => rw [zero_smul,pow_zero]; exact peak_one
  | succ n ih => rw [succ_nsmul,pow_succ]; exact ih.mul hf

class Clean (s : Sheet) : Prop where
  psi : ∀ x z, pr x ∈ s.L → pr z ∈ s.L → pr x + pr z ≠ 0 →
    s.p.Tight 0 (s.T.psi z x)
  max : ∀ {d z F}, s.T.Sec d z F → d < (s.M^2 : ℕ) →
    ∀ {i}, (∀ t : s.G, s.p.B i (F t.val.up)) → ∀ x, pr x ∈ s.L → s.p.B i (F x)
  eta : ∀ a t, s.p.B 0 (s.η a t)
  zeta : ∀ a b, a ≠ b → Peak {a,b} a (s.η a - s.η b)
  x : ∀ a, Peak (replicate 2 a) a (s.X a)
  y : ∀ a, Peak (replicate 3 a) a (s.Y a)

variable [Clean s]

theorem den_grid (A : s.Basket) (t : s.G) : s.p.Tight 0 (den A t.val.up) := by
  induction A using Multiset.induction_on with
  | empty => rw [den_zero]; exact s.p.t1
  | @cons a A ih =>
    rw [den_cons]
    exact (Clean.psi _ _ (by simpa using s.inc t.property)
      (by simpa using a.mem) (by simpa using a.avoids t)).mul₀ ih

theorem den_at (ha : a ∉ A) : s.p.Tight 0 (den A (-a.u)) := by
  induction A using Multiset.induction_on with
  | empty => rw [den_zero]; exact s.p.t1
  | @cons b A ih =>
    simp only [mem_cons, not_or] at ha
    rw [den_cons]
    refine (Clean.psi _ _ (by simpa using a.mem) (by simpa using b.mem) ?_).mul₀ (ih ha.2)
    simpa [neg_add_eq_zero] using (fun h => ha.1 (Pole.ext h) : a.val ≠ b.val)

theorem Covers.bound (hf : Covers A f F) (d : card A < s.M^2)
    {i} (bd : ∀ t, s.p.B i (f t)) (x) (hx : pr x ∈ s.L) : s.p.B i (F x) :=
  Clean.max hf.sec (by exact_mod_cast d)
    (fun t => by rw [hf.eq]; exact (bd t).rmul (den_grid _ _).down) x hx

theorem Peak.inflate (hf : Peak A a f) (ha : a ∉ B) : Peak (A+B) a f :=
  let ⟨_,h,v⟩ := hf.exists_covers
  ⟨⟨_,h.inflate _,v.mul₀ (den_at ha)⟩,hf.bd⟩

theorem Mild.peel (hf : Mild (a ::ₘ A) f) (hg : Peak (a ::ₘ A) a g)
    (d : card (a ::ₘ A) < s.M^2) :
    ∃ c, s.p.B 0 c ∧ Mild A (f - c • g) := by
  obtain ⟨F,hF⟩ := hf.mer
  obtain ⟨H,hH,v⟩ := hg.exists_covers
  have b := (hF.bound d hf.bd (-a.u) (by simpa using a.mem)).div₀ v
  exact ⟨_,b, (hF.sub (hH.smul _)).shave (by simp [v.ne]),
    (hf.sub (hg.mild.smul b)).bd⟩

theorem Approx.peel (hf : Approx n (a ::ₘ A) f) (hg : Peak (a ::ₘ A) a g)
    (hh : Approx n B f) (ha : a ∉ B) (d : card (a ::ₘ A) + card B < s.M^2) :
    Approx n A f := by
  obtain ⟨u,⟨⟨F,hF⟩,ub⟩,hu⟩ := hf
  obtain ⟨k,⟨⟨K,hK⟩,_⟩,hk⟩ := hh
  obtain ⟨H,hH,v⟩ := hg.exists_covers
  have kh := hK.inflate (a ::ₘ A)
  rw [add_comm] at kh
  have ker := ((hF.inflate B).sub kh).bound (by rwa [card_add])
    (fun t => (hu t).symm.trans (hk t)) (-a.u) (by simpa using a.mem)
  have van : s.T.psi a.u (-a.u) = 0 := by simp
  have small : s.p.B n (F (-a.u)) := by
    simpa [van,(den_at ha).ne] using ker.div₀ (den_at ha)
  let c := F (-a.u) / H (-a.u)
  have low (t) : s.p.B n ((c • g) t) := (small.div₀ v).rmul (hg.bd t)
  refine ⟨u - c • g, ⟨(hF.sub (hH.smul _)).shave (by simp [c,v.ne]),
    fun t => (ub t).sub ((low t).mono (by omega))⟩, fun t => (hu t).trans ?_⟩
  rw [Pi.sub_apply,Fog.Same,sub_sub_cancel]; exact low t

theorem mild_zeta (a b : s.Pole) : Mild {a,b} (s.η a - s.η b) := by
  rcases ne_or_eq a b with h|rfl
  · exact (Clean.zeta _ _ h).mild
  rw [sub_self]; exact mild_zero

theorem mild_zeta_mem (ha : a ∈ A) (hb : b ∈ A) : Mild A (s.η a - s.η b) := by
  rcases eq_or_ne a b with rfl|h
  · rw [sub_self]; exact mild_zero
  obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem ha
  exact (mild_zeta _ _).inflate
    (cons_le_cons _ (singleton_le.mpr ((mem_cons.mp hb).resolve_left (Ne.symm h))))

end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
end
end

-- OAI.NumberTheory.RankCircuits.Crystal.Pull
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

variable {p : Fog} {X Y Z D E F : Type*}
variable [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
variable [AddCommMonoid E] [Preorder E] [CanonicallyOrderedAdd E] [IsOrderedAddMonoid E]
variable [AddCommMonoid F] [Preorder F] [CanonicallyOrderedAdd F] [IsOrderedAddMonoid F]

theorem Hull.pack_pull {M} {f : X → ℂ} (hf : Hull p M f) (k : Y → X)
    {S : Series p Y D} {d b} (h₀ : S.Pack d b 1)
    (step : ∀ {a}, M a → S.Pack d b (a ∘ k)) : S.Pack d b (f ∘ k) := by
  induction hf with
  | zero => change S.Pack _ _ 0; simpa using h₀.smul (p.b0 _)
  | basic h => exact step h
  | add _ _ j k => exact j.add k
  | smul _ h j => exact j.smul h

namespace Series

def Pull (S : Series p X D) (d : D) (k : Y → X) (T : Series p Y E) (e : E) :=
  ∃ b, ∀ {f}, S.At d f → T.Pack e b (f ∘ k)

variable {S : Series p X D} {T : Series p Y E} {U : Series p Z F}
  {d d' : D} {e e' : E} {k : Y → X} {f : X → ℂ}

theorem pull (h : ∀ {f}, S.At d f → T.At e (f ∘ k)) : S.Pull d k T e :=
  ⟨1,fun hf => ⟨fun _ => p.t1,at_one,by simpa using h hf⟩⟩

theorem Pull.inflate (h : S.Pull d k T e) (he : e ≤ e') : S.Pull d k T e' :=
  let ⟨_,h⟩ := h; ⟨_,fun hf => (h hf).inflate he⟩
theorem Pull.restrict (h : S.Pull d k T e) (hd : d' ≤ d) : S.Pull d' k T e :=
  let ⟨_,h⟩ := h; ⟨_,fun hf => h (hf.inflate hd)⟩

theorem Pack.pull {a b} (h : S.Pack d a f)
    (g : ∀ {f}, S.At d f → T.Pack e b (f ∘ k)) :
    T.Pack e (b*(a ∘ k)) (f ∘ k) :=
  have r := g h.2.1
  ⟨fun y => (r.1 y).mul₀ (h.1 (k y)), r.2.2, by rw [mul_assoc]; exact (g h.2.2).2.2⟩

theorem Pull.trans {l i} (h : S.Pull d k T e) (h' : T.Pull e l U i) :
    S.Pull d (k ∘ l) U i :=
  let ⟨_,h⟩ := h; let ⟨_,h'⟩ := h'
  ⟨_,fun hf => (h hf).pull h'⟩

theorem Fr.pull (hf : S.Fr d f) (h : S.Pull d k T e) : T.Fr e (f ∘ k) :=
  let ⟨_,hf⟩ := hf; let ⟨_,h⟩ := h
  (Pack.pull hf h).solo

variable {n : ℕ}

theorem Pack.near {b g} (hf : (S.soft n).Pack d b f) (h : ∀ x, p.Same n (g x) (f x)) :
    (S.soft n).Pack d b g :=
  ⟨hf.1,hf.2.1,hf.2.2.near (fun x => (hf.2.1.valid x).same (h x))⟩

theorem Pack.soft {b} (hf : S.Pack d b f) : (S.soft n).Pack d b f :=
  ⟨hf.1,hf.2.1.soft,hf.2.2.soft⟩

theorem Pull.soft_in (h : S.Pull d k (T.soft n) e) :
    (S.soft n).Pull d k (T.soft n) e := by
  obtain ⟨b,h⟩ := h
  refine ⟨b,fun hf => ?_⟩
  obtain ⟨_,hf,v⟩ := hf
  exact (h hf).near (fun _ => v _)

theorem Pull.soft_out (h : S.Pull d k T e) : S.Pull d k (T.soft n) e :=
  let ⟨_,h⟩ := h; ⟨_,fun hf => (h hf).soft⟩

theorem Pull.soft (h : S.Pull d k T e) : (S.soft n).Pull d k (T.soft n) e :=
  h.soft_out.soft_in

def tensor (S : Series p X D) (T : Series p Y E) : Series p (X × Y) (D × E) where
  At d := Hull p (fun u => ∃ f g, S.At d.1 f ∧ T.At d.2 g ∧
    u = fun t => f t.1 * g t.2)
  valid := by
    intro d u h t
    refine h.bound ?_
    rintro _ ⟨_,_,f,g,rfl⟩
    exact (f.valid _).lmul (g.valid _)
  inflate := by
    intro d e u h he
    exact h.mono fun ⟨_,_,f,g,q⟩ => ⟨_,_,f.inflate he.1,g.inflate he.2,q⟩
  addAt := Hull.add
  mulAt := by
    intro d e u v hu hv
    refine hu.mul hv ?_
    rintro _ _ ⟨_,_,f,g,rfl⟩ ⟨_,_,a,b,rfl⟩
    exact .basic ⟨_,_,f.mul a,g.mul b,funext fun _ => mul_mul_mul_comm ..⟩
  constAt := fun ha => .basic ⟨_,_,at_c ha,at_one,funext fun _ => (mul_one _).symm⟩

theorem At.tensor {g} (hf : S.At d f) (hg : T.At e g) :
    (S.tensor T).At (d,e) (fun t => f t.1 * g t.2) :=
  Hull.basic ⟨_,_,hf,hg,rfl⟩

theorem At.fst (hf : S.At d f) : (S.tensor T).At (d,e) (f ∘ Prod.fst) :=
  Hull.basic ⟨_,_,hf,at_one,funext fun _ => (mul_one _).symm⟩
theorem At.snd {g} (hg : T.At e g) : (S.tensor T).At (d,e) (g ∘ Prod.snd) :=
  Hull.basic ⟨_,_,at_one,hg,funext fun _ => (one_mul _).symm⟩

theorem pull_fst : S.Pull d Prod.fst (S.tensor T) (d,e) := pull At.fst
theorem pull_snd : T.Pull e Prod.snd (S.tensor T) (d,e) := pull At.snd

theorem Pull.tensor {x y i j} (h : S.Pull d x U i) (h' : T.Pull e y U j) :
    (S.tensor T).Pull (d,e) (fun t => (x t,y t)) U (i+j) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := h'
  refine ⟨a*b,fun hf => Hull.pack_pull hf _ ((h at_one).mul (g at_one)).one ?_⟩
  rintro _ ⟨_,_,f,t,rfl⟩
  exact (h f).mul (g t)

theorem tensor_of_row_column [Finite X] [Finite Y] {m : X × Y → ℂ}
    (sat : ∀ {f} {a : ℂ}, S.At d f → (∀ x, p.B 0 (a*f x)) → S.At d (a • f))
    (row : ∀ x, T.At e (fun y => m (x,y)))
    (col : ∀ y, S.At d (fun x => m (x,y))) :
    (S.tensor T).At (d,e) m := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  suffices ∀ z : Finset X, (∀ x ∉ z, ∀ y, m (x,y)=0) → (S.tensor T).At (d,e) m from
    this Finset.univ (by simp)
  intro z
  induction z using Finset.strongInductionOn generalizing m with
  | _ z ih =>
    intro van
    by_cases h : m = 0
    · rw [h]; exact at_zero
    obtain ⟨j,hj⟩ : ∃ t, m t ≠ 0 := by
      by_contra! k; exact h (funext k)
    obtain ⟨⟨a,b⟩,_,mx⟩ := Finset.exists_max_image Finset.univ
      (fun i => p.v (m i)) ⟨j,Finset.mem_univ _⟩
    have pos := lt_of_lt_of_le (p.v.pos hj) (mx _ (Finset.mem_univ _))
    have nz : m (a,b) ≠ 0 := fun e => pos.ne (by rw [e,map_zero])
    have az : a ∈ z := by by_contra h; exact nz (van a h _)
    let f : X → ℂ := (m (a,b))⁻¹ • fun x => m (x,b)
    let g := fun y => m (a,y)
    have hg : T.At e g := row a
    have hf : S.At d f := sat (col b) fun x => by
      rw [p.ble,map_mul,map_inv₀]
      exact (inv_mul_le_one₀ pos).mpr (mx _ (Finset.mem_univ _))
    let c := fun t : X × Y => f t.1 * g t.2
    rw [← sub_add_cancel m c]
    refine At.add (ih (z.erase a) (Finset.erase_ssubset az) ?_ ?_ ?_) (hf.tensor hg)
    · intro x; exact (row x).sub (hg.smul (hf.valid x))
    · intro y
      rw [show (fun x => (m-c) (x,y)) = (fun x => m (x,y)) - g y • f
        from funext fun x => congrArg (m (x,y)-·) (mul_comm (f x) _)]
      exact (col y).sub (hf.smul (hg.valid y))
    · intro x hx y
      simp only [Finset.mem_erase, not_and_or, not_not] at hx
      rcases hx with h|h
      · simp [c,f,g,h,nz]
      · simp [c,f,van x h]

def adjoin (S : Series p X D) (u : X → ℂ) (bound : ∀ x, p.B 0 (u x)) :
    Series p X D where
  At d := Hull p (fun g => ∃ f, ∃ i : ℕ, S.At d f ∧ g = f*u^i)
  valid := by
    intro d g h x
    refine h.bound ?_
    rintro _ ⟨_,i,f,rfl⟩
    exact (f.valid x).lmul ((bound _).pow₀ _)
  inflate := fun h le => h.mono fun ⟨_,_,f,q⟩ => ⟨_,_,f.inflate le,q⟩
  addAt := Hull.add
  mulAt := by
    intro d e _ _ hu hv
    refine hu.mul hv ?_
    rintro _ _ ⟨_,i,f,rfl⟩ ⟨_,j,g,rfl⟩
    exact .basic ⟨_,i+j,f.mul g,by rw [pow_add]; exact mul_mul_mul_comm ..⟩
  constAt := fun ha => .basic ⟨_,0,at_c ha,by simp⟩

variable {u : X → ℂ} {bound : ∀ x, p.B 0 (u x)}

theorem At.adjoin (hf : S.At d f) : (S.adjoin u bound).At d f :=
  Hull.basic ⟨_,0,hf,by simp⟩
theorem pull_adjoin : S.Pull d id (S.adjoin u bound) d :=
  pull fun h => h.adjoin
theorem adjoin_self : (S.adjoin u bound).At d u :=
  Hull.basic ⟨_,1,at_one,by simp⟩

theorem Pull.adjoin (h : S.Pull d k (T.soft n) e)
    (low : ∀ x, p.B 1 (u x))
    (hu : (T.soft n).Fr e' (u ∘ k)) :
    (S.adjoin u bound).Pull d k (T.soft n) (e + n • e') := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,v⟩ := hu
  have all (i : ℕ) : (T.soft n).Pack (n • e') (b^n) ((u ∘ k)^i) := by
    rcases le_total i n with hi|hi
    · exact Pack.pow_of_le v hi
    have z := Pack.pow v n
    exact ⟨z.1,z.2.1,at_tiny fun x => (z.2.1.valid x).lmul
      (((low (k x)).pow i).mono (by omega))⟩
  refine ⟨_,fun hf => Hull.pack_pull hf _ ((h at_one).mul (all 0)).one ?_⟩
  rintro _ ⟨_,i,f,rfl⟩
  exact (h f).mul (all i)

end Series
end OAI.NumberTheory.RankCircuits.Crystal
end
end
