import Conjectures.Goldbach.Ogp01AnglesTypical.GraphSample
import Conjectures.Goldbach.Ogp01AnglesTypical.GraphStart
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7 CurveBSD.BSD.P7.Graph
open CurveBSD.BSD.P7.Transport CurveBSD.BSD.P7.Energy CurveBSD.BSD.P7.Rank

namespace Ogp01AnglesTypicalProof

-- Swell.Separation
section
-- SPDX-License-Identifier: Apache-2.0
-- Pointwise transport lemmas adapted from OpenAI math 0364b3e06d, BSD.P7.P7.Transport.
open Filter
noncomputable section

namespace CurveBSD.BSD.P7.Transport
open Cube Topology

universe u

def err (p : Plan) (n : ℕ) := 2 * noise (p.score n) (p.cap n)

variable (p : Plan)

lemma err_nonneg (n : ℕ) : 0 ≤ err p n :=
  mul_nonneg (by norm_num) (noise_nonneg ..)


variable {d : Type} [Fintype d] (e : Arch p.E ≃L[ℝ] (d → ℝ))

def grid (n : ℕ) : Grid (Arch p.E) d := ⟨e, ⌈p.score n⌉₊, Nat.ceil_pos.mpr (p.score_pos n)⟩

def movement (h : ℝ) (n : ℕ) :=
  (40*h * p.farErr n) * ((grid p e n).lip * p.vel n)

def bound (h : ℝ) (n : ℕ) :=
  p.u * (2 * (2*h * (grid p e n).deficit + err p n) + movement p e h n)

lemma far [Nonempty d] (n : ℕ) (h ε : ℝ)
    (good : p.Good n) (he : ‖e.symm.toContinuousLinearMap‖ ≤ p.B n)
    (hf : p.farErr n ≤ 1) (hb : bound p e h n ≤ ε) :
    TransportBound.{u} p n h ε := by
  intro Y Z _ _ X _ _ _ S g G D A t ht
  let q : Cut := ⟨h,t,ht⟩
  have compat : Shift.Compatible p n g (act q A D.S)
      (fun z => act q A (D.incident (0,z))) (40*h * p.farErr n) (err p n) :=
    ⟨fun z => D.pay_incident_inv q A (0,z),
     fun o k => D.distribution_first q A o k ⟨(p.farErr_pos n).le,hf⟩,
     fun o o' => D.cost_close q A hf o o' (p.cap n)⟩
  have hd : 0 ≤ 40*h * p.farErr n :=
    mul_nonneg (mul_nonneg (by norm_num) q.nonneg) (p.farErr_pos n).le
  change |cost q.h q.t (A.bySide q.h _ _) - cost q.h q.t (A.bySide q.h _ _)| ≤ ε
  rw [← pay_univ, ← pay_univ]
  apply (Shift.transport (grid p e n) G compat good he hd (err_nonneg p n)).trans
  refine le_trans ?_ hb
  unfold bound movement
  have : 0 ≤ (grid p e n).deficit := by unfold Grid.deficit; positivity
  gcongr
  exact D.budget_source q A hf

lemma near (n : ℕ) (h ε : ℝ) (good : p.Good n)
    (hf : p.nearErr n ≤ 1) (hb : 2*h * p.nearErr n + 2 * err p n ≤ ε) :
    ShearBound.{u} p n h ε := by
  intro Y Z _ _ X _ _ _ S g G D A t ht
  let q : Cut := ⟨h,t,ht⟩
  have hδ := (p.nearErr_pos n).le
  constructor
  · change |cost q.h q.t (A.bySide q.h _ _) - cost q.h q.t (A.bySide q.h _ _)| ≤ ε
    rw [← pay_univ, ← pay_univ]
    apply (D.cost_close q A hf _ _ _ (fun y => (close_reference good S y).fst)).trans
    change err p n ≤ ε
    have : 0 ≤ h := q.nonneg
    linarith only [hb, mul_nonneg this hδ, err_nonneg p n]
  let o (f : Fin p.N × Y → Obs (p.Active n)) (y) : Obs (p.Strings n) := (f y).fst
  have h₁ : |D.localSum q A 0 (o S.reference) - D.localSum q A 0 (o G.spare)| ≤ err p n :=
    D.cost_close_local q A hf 0 _ _ _
      (fun z => ⟨(Shear.perm G z).prodCongr (Equiv.refl _),
        fun y hy => (Shear.close G z y good hy).fst⟩)
  have h₂ : |D.localSum q A 0 (o G.spare) - D.localSum q A 0 (o G.ideal)| ≤ err p n :=
    D.cost_close_local q A hf 0 _ _ _ (fun _ => ⟨Equiv.refl _, fun y _ => (close_ideal G y).fst⟩)
  have hr := D.edge_local q A hδ 0 (o S.reference)
  have hi := D.edge_local q A hδ 0 (o G.ideal)
  change |A.edgeCost q.h q.t D 0 (o S.reference) - A.edgeCost q.h q.t D 0 (o G.ideal)| ≤ ε
  change 2*q.h * p.nearErr n + 2 * err p n ≤ ε at hb
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,hr,hi,hb]

end CurveBSD.BSD.P7.Transport
end

-- Pointwise adaptation of OpenAI math 0364b3e, BSD/P7/Energy/Gap.lean.

/-! A sufficient criterion at one scale. Its constants can vary with the rank. -/
noncomputable section
open CurveBSD.BSD
open SharedCat P7 P7.Energy

namespace GLPrime.Swell
universe u

structure Separation (p : Plan) (n : ℕ) (V h ε : ℝ) : Prop where
  good : p.Good n
  positive : 0 < h
  digits : 0 < p.b n
  close : p.nearErr n < 1 / 2
  near : 2*h * p.nearErr n + 2 * P7.Transport.err p n ≤ ε / (8*h)
  matrix : ‖(Arch.coords p.E).symm.toContinuousLinearMap‖ ≤ p.B n
  far : p.farErr n ≤ 1
  move : P7.Transport.bound p (Arch.coords p.E) h n ≤ ε / (8*h)
  gap : initErr p n V h + preErr p n V h + 16 * h ^ 2 * p.nearErr n + 3 * ε <
    Test.bound p n - idealBound p n

private lemma compare_prices
    {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {J : Type*} [Fintype J] [Nonempty J]
    {h ε : ℝ} (hh : 0 < h) (E F : Ensemble L J h)
    (hp : ∀ t, |t| ≤ h → |E.price t - F.price t| ≤ ε / (8 * h)) :
    |E.energy - F.energy| ≤ ε := by
  have h₁ := E.compare F hp
  have h₂ := F.compare E (fun t ht => (abs_sub_comm _ _).trans_le (hp t ht))
  rw [mul_div_cancel₀ _ (by positivity)] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨h₁, h₂⟩

theorem Separation.impossible {p : Plan} {n : ℕ} {V h ε : ℝ}
    (k : Separation p n V h ε)
    {Y Z Z' : Type} [Fintype Y] [Fintype Z] [Fintype Z']
    {s : Source p n Y}
    {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
    {g' : Bip (Fin p.N) (Fin 2) Y Z' (p.farErr n)}
    (G : Near s g) (G' : Far s g')
    {X : Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    (D : Diagram g X) (D' : Diagram g' X) (R : Stage X p n V) :
    ¬ D.S ≤ D'.S := by
  intro le
  have hh := k.positive
  have : NeZero (P7.deg p.E) := ⟨Module.finrank_pos.ne'⟩
  have shear : ShearBound.{u} p n h (ε/(8*h)) :=
    P7.Transport.near p n h _ k.good (by linarith [k.close]) k.near
  have tr : TransportBound.{u} p n h (ε/(8*h)) :=
    P7.Transport.far p (Arch.coords p.E) n h _ k.good k.matrix k.far k.move
  have h₁ := compare_prices hh (R.source D hh s.finish) (R.source D hh s.reference)
    (ε := ε) fun t ht => by
      rw [R.source_price, R.source_price]
      exact (shear G D R.arena t ht).1
  have h₂ := R.refine_energy D 0 hh s.reference
  have h₃ := compare_prices hh (R.refined D hh 0 s.reference) (R.refined D hh 0 G.ideal)
    (ε := ε) fun t ht => by
      rw [R.refined_price, R.refined_price]
      exact (shear G D R.arena t ht).2
  have lo := R.initial D (G.initial_cert k.good) hh k.close k.digits
  have hi := R.ideal D G.ideal_cert hh
  have far := compare_prices hh (R.source D' hh s.initial) (R.source D' hh s.finish)
    (ε := ε) fun t ht => by
      rw [R.source_price, R.source_price]
      exact tr G' D' R.arena t ht
  have h₄ := R.compatible D hh D' le s.initial
  have h₅ := R.compatible D hh D' le s.finish
  linarith only [k.gap, lo, hi, (abs_le.mp h₁).2, (abs_le.mp h₂).2, (abs_le.mp h₃).2,
    (abs_le.mp far).2, (abs_le.mp h₄).2, (abs_le.mp h₅).1]

end GLPrime.Swell
end
end

-- Swell.FiniteGraph
section
-- Pointwise adaptation of OpenAI math 0364b3e, BSD/P7/{Incompatibility,Rank/Realize}.lean.

noncomputable section
open CategoryTheory
namespace CurveBSD

namespace BSD.P7.Energy
open P2 H SharedCat Obs CategoryTheory MonoidalCategory

variable {A : Arith} (D : BitDeck A)
variable {X : A.G} {n V : ℝ} {q : ℕ}
variable {α β : Type} [FinAlphabet α] [FinAlphabet β]

include D in
open Real in
private theorem finiteSession (hx : size (⊤ : Subobject X) = 1)
    (hn : 0 < n) (hq : 2 ≤ q) (hr : Obs.Radix (α × β))
    (hv : log (Nat.card (α × β)) / (log q * n) ≤ V) :
    Nonempty (Session (Subobject X) α β q n V) := by
  have : NeZero q := ⟨by omega⟩
  have hlog : 0 < log q := log_pos (by exact_mod_cast hq)
  let c := √((log q * n)⁻¹)
  have hc : 0 ≤ c := sqrt_nonneg _
  have P (z) : c ^ 2 * z = z / (log q * n) := by
    rw [sq_sqrt (by positivity : 0 ≤ (log q * n)⁻¹)]
    ring
  have Q (k) : c ^ 2 * (k * log q) = k / n := by rw [P]; field_simp
  have Q1 : c ^ 2 * log q = 1 / n := by simpa using Q 1
  have rt (z) : √(c ^ 2 * z) = c * √z := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hc]
  have var_le (o : Obs (α × β)) : c ^ 2 * o.entropy ≤ V := by
    rw [P]; exact (div_le_div_of_nonneg_right o.entropy_le (by positivity)).trans hv
  have hy := D.len_obj (α × β)
  let perm (e : Equiv.Perm (α × β)) := A.η.mapIso (D.move e.symm)
  refine ⟨{
    toPlane := tensorPlane hx hy
    mosaic := tensorMosaic hx hy
    q_min := hq
    n_pos := hn
    digit := fun o => (D.read o).scale c
    variance := fun o => c ^ 2 * o.entropy
    var_pos := fun o => mul_nonneg (sq_nonneg _) o.entropy_nonneg
    var_le := var_le
    var_digits := fun h => by rw [h.entropy, Q]
    law := fun o => by
      rw [Score.law_scale _ hc, D.read_law]
      exact Gaussian.scale _
    flat := fun e => (flat D hc Q1 e).choose
    flat_part := fun e => (flat D hc Q1 e).choose_spec
    permY := fun e => Subobject.pushOrderIso (perm e).hom
    permZ := fun e => Subobject.pushOrderIso (X ◁ (perm e).hom)
    perm_level := ?_
    perm_size := fun e z => size_push_of_mono (X ◁ (perm e).hom) z
    perm_block := fun e => perm_block hx hy (perm e)
    mutual_list := ?_
    list_pair := ?_
  }⟩
  · intro o p d h
    rw [Score.inner_scale _ _ hc, Score.inner_comm, Score.inner_scale _ _ hc, Score.inner_comm,
      ← mul_assoc, ← sq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (D.pairing_list hr h) (sq_nonneg c)).trans
    have hp : c ^ 2 * p.entropy ≤ V + charge q n d :=
      (var_le p).trans (le_add_of_nonneg_right (charge_nonneg hn))
    calc
      _ = charge q n d + √(charge q n d) * √(c ^ 2 * p.entropy) := by
        rw [Energy.charge, ← P, rt, rt]; ring
      _ ≤ _ := by unfold loss; gcongr
  · intro o p d h k
    rw [Score.d₂_scale (D.read_l2 _) (D.read_l2 _) hc, Energy.charge, ← P, rt, mul_left_comm 2 c]
    exact mul_le_mul_of_nonneg_left (D.mutual_list hr h k) hc
  · intro e o a
    change (Score.slideIso (D.move e.symm) ((D.read o).scale c)).level a = _
    rw [Score.slideIso_scale, D.move_read, Equiv.symm_symm]

noncomputable def scaleWidth (p : Plan) :=
  ((p.r : ℝ) + 2 * p.u + 1) * (p.σ + deg p.E * p.K)

theorem scaleWidth_nonneg (p : Plan) : 0 ≤ scaleWidth p := by
  have hk : 0 ≤ p.K := by linarith [p.K_ge]
  have hs := p.σ_pos
  unfold scaleWidth
  positivity

include D in
theorem finiteStage (hx : size (⊤ : Subobject X) = 1) (p : Plan) (m : ℕ) :
    Nonempty (Stage (Subobject X) p m (scaleWidth p)) := by
  have := FinAlphabet.of (p.Active m)
  have := FinAlphabet.of (p.W (p.s m))
  refine finiteSession D hx (p.score_pos m) p.one_lt_q
    (Obs.Radix.of_prime_pow p.q_primePow (p.card_strings m)) ?_
  rw [p.card_strings, Nat.cast_pow, Real.log_pow, Nat.cast_add,
    div_le_iff₀ (mul_pos p.log_pos (p.score_pos m)), mul_comm (Real.log _), ← mul_assoc,
    mul_le_mul_iff_left₀ p.log_pos]
  unfold Plan.T scaleWidth
  push_cast
  rw [mul_assoc (_ + 1)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.M_bound m) (by positivity))
  rw [add_mul, add_mul, one_mul]
  gcongr
  · exact p.b_le_M m
  · exact p.s_le_M m

end BSD.P7.Energy

namespace BSD.P7.Rank
open SharedCat P2 H Filter Plan

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]

private lemma cheap_finite : ∃ C, Cheap T C := by
  obtain ⟨p, hp, nu, -, one, -⟩ := Seam.exists_null_plateau (1/2)
  refine ⟨max 1 (max p.mu p.nu), le_max_left .., p.toProfile, hp, one,
    le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..), ?_⟩
  intro r w hr hw
  have nn : 0 ≤ r • p := smul_nonneg hr hp
  have e := Seam.energy_eq_zero.mpr (Seam.smul_mem_nulls r nu)
  exact ⟨T.rational_kernel_seam nn w, T.null_H1 nn e hw le_rfl⟩

def Exclude (C : ℝ) (p : Plan) (n : ℕ) : Prop :=
  ∀ {Y Z Z' : Type} [Fintype Y] [Fintype Z] [Fintype Z'] {s : Source p n Y}
    {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
    {g' : Bip (Fin p.N) (Fin 2) Y Z' (p.farErr n)},
    Near s g → Far s g' → ∀ (d : ProfileData C g) (d' : ProfileData C g') (copies : ℕ),
      d'.H = copies * d.H → d.P = d'.P → False

theorem finite_exclusion : ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Plan) (n : ℕ) (h ε : ℝ),
    GLPrime.Swell.Separation p n (Energy.scaleWidth p) h ε → Exclude C p n := by
  obtain ⟨A, _, _, _, T, _, _, _⟩ := tape_reference default (fun _ : Unit ↦ Pencil.line)
    (fun _ ↦ Pencil.line_isGeom.fit) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  obtain ⟨C, cheap⟩ := cheap_finite T
  refine ⟨C, cheap.1, fun p n h ε test ↦ ?_⟩
  intro Y Z Z' _ _ _ s g g' near far d d' copies width src
  obtain ⟨_, D, D', hle⟩ := both T cheap d d' copies width src
  obtain ⟨deck⟩ := H.Good.deck A
  obtain ⟨st⟩ := Energy.finiteStage deck D.size_top p n
  exact test.impossible near far D D' st hle

end BSD.P7.Rank
end CurveBSD
end
end

-- Swell.Allocation
section
-- Pointwise version of OpenAI math 0364b3e06d, BSD.P7.Graph.Setup and Allocation.

/-! A numerical sufficient condition for excluding affordable responses at one scale. -/
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real NumberField Arch Filter
open scoped Classical
variable {p : Plan} {c C : ℝ} {n : ℕ}

namespace Numerical

private lemma modulus (p : Plan) (n : ℕ)
    (hlt : (p.slack * p.X n ^ (-p.K)) * (C*p.X n)^2 < 1) :
    ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (C*p.X n)^2 → (m : p.W (p.M n)) ≠ 0 := by
  intro m hm hm' hzero
  have hd := p.wd_eq_zero.mp (show p.wd (p.M n) m = 0 by rw [map_natCast,hzero])
  obtain ⟨x,hx⟩ := (p.speed n).assoc.dvd.trans ((pow_dvd_pow _ (p.s_le_M n)).trans hd)
  have hx0 : x ≠ 0 := right_ne_zero_of_mul (by rw [← hx]; exact_mod_cast hm.ne')
  have he : embed x = (p.speed n).arch⁻¹ * embed (m : 𝓞 p.E) := by
    rw [hx,map_mul]
    ext j
    exact (inv_mul_cancel_left₀ ((p.speed n).arch_ne j) _).symm
  refine hlt.not_ge ((one_le_norm_embed hx0).trans ?_)
  rw [he,map_natCast]
  have hu : ‖(m : Arch p.E)‖ ≤ (m : ℝ) := by simp
  exact (norm_mul_le _ _).trans (mul_le_mul (p.speed_inv n)
    (hu.trans hm') (norm_nonneg _) ((norm_nonneg _).trans (p.speed_inv n)))

private def NoArch (p : Plan) (n : ℕ) (c C : ℝ) :=
  ∀ pal : Palette p n c, ∀ q, q ∉ pal.bad → size q ≤ C*p.X n → ∀ g : pal.F.G,
    IsConj (pal.F.res (ratPlace q).arithFrob) g → g^2 ≠ 1

private lemma noArch {p : Plan} {n : ℕ}
    (hlt : (p.slack * p.X n ^ (-p.K)) * (C*p.X n)^2 < 1) : NoArch p n c C := by
  have hm := modulus p n hlt
  intro pal q hq hq' g he hg
  have hp : 1 < q.val^2 := one_lt_pow₀ q.prop.one_lt (by decide)
  refine hm (q.val^2-1) (Nat.sub_pos_of_lt hp) ?_ ?_
  · rw [Nat.cast_sub hp.le,Nat.cast_pow,Nat.cast_one]
    exact (sub_le_self _ zero_le_one).trans (pow_le_pow_left₀ (size_pos q).le hq' _)
  rw [Nat.cast_sub hp.le,Nat.cast_pow,Nat.cast_one, ← chi_eq pal hq he,
    ← Units.val_pow_eq_pow_val, ← map_pow, hg, map_one, Units.val_one, sub_self]

/-- Logarithmic budget to control the cell energy and log of the
largest prime in the graphs. -/
structure Allowance (p : Plan) (n : ℕ) (c C W : ℝ) : Prop where
  log_le : Real.log (C*p.X n) ≤ W
  energy : ∀ pal : Palette p n c, ∀ y : TimeCell,
    y.F = pal.F → y.dur ∈ Set.Icc (1/(p.X n)^C) (1/(p.X n)^6) →
    y.openProfile.energy ≤ W * exp y.b * y.mass

lemma energy_rate :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Plan) (n : ℕ) (c C k : ℝ), 8 ≤ C →
      log C + log p.q ≤ k → K * (c + log 3 + C * log p.q) ≤ k →
      Allowance p n c C (k*p.B n) := by
  obtain ⟨K,hK,h⟩ := TimeCell.energy_cutProfile_le
  refine ⟨K,hK,?_⟩
  intro p n c C k hc hk₁ hk₂
  have hc0 : 0 < C := by linarith only [hc]
  constructor
  · rw [log_mul hc0.ne' (p.X_pos n).ne']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk₁ (p.B_pos n).le)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (log_nonneg (by linarith only [hc]))
      (p.one_le_B n)) (Plan.log_le p n)
  · intro pal y hy hd
    have hx := p.X_pos n
    have hy1 : y.dur ≤ 1 :=
      hd.2.trans (div_le_self zero_le_one (one_le_pow₀ (p.one_le_X n)))
    have hy2 : 1 / y.dur ≤ p.X n ^ C := by
      rw [div_le_iff₀' y.dur_pos]
      exact (div_le_iff₀ (by positivity)).mp hd.1
    refine (h y hy1 .open).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) y.mass_pos.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk₂ (p.B_pos n).le)
    rw [mul_assoc K]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    change y.F.logRootDisc + _ ≤ _
    rw [hy,add_assoc c,add_mul]
    refine add_le_add pal.disc ?_
    calc
      _ ≤ log (3 * p.X n ^ C) :=
        log_le_log (by have := y.dur_pos; positivity)
          (by linarith only [hy2,one_le_rpow (p.one_le_X n) hc0.le])
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity),log_rpow hx,add_mul,mul_assoc C]
        exact add_le_add (le_mul_of_one_le_right (log_nonneg (by norm_num)) (p.one_le_B n))
          (mul_le_mul_of_nonneg_left (Plan.log_le p n) hc0.le)

private lemma setup {I J Y Z : Type} [Fintype Y] [Fintype Z] {L W H δ : ℝ}
    (h : Allowance p n c C W) (ha : NoArch p n c C)
    (b : Budget (p.R n) L (p.X n) C W H δ) (hbad : c*p.B n ≤ √L)
    (pal : Palette p n c) {S : Sides pal.F I Y} {T : Sides pal.F J Z}
    (g : Geom S T (p.R n) L (p.X n) C) :
    Scene S T pal.bad (p.R n) L (p.X n) C W H δ where
  g := g
  b := b
  energy := h.energy pal
  card := pal.bad_card.trans hbad
  unram := pal.unram
  noArch q hq hq' := ha pal q hq
    (hq'.trans (mul_le_mul_of_nonneg_left b.upper b.c0.le))

end Numerical

namespace Layout
variable {pal : Palette p n c} (P : Layout pal C)

private lemma sum_per_bound (y) :
    (∑ a, ‖embed ((Layout.per P) a y) / p.unit n‖) ≤
      (∑ i, ‖embed (intBasis p.E i)‖) * ∑ t, ‖embed ((Layout.signal P) t y) / p.unit n‖ := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum (fun t _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [per, map_mul, mul_div_assoc]
  exact norm_mul_le ..

lemma period_finite (p : Plan) (n : ℕ) (hc : c ≤ C) (hC : 0 < C)
    (h : ∀ j, C * (C*p.X n) ^ p.α j *
      (p.slack * p.X n ^ (1-p.K)) ≤ 1/p.X n ^ 2)
    (h' : ((∑ i, ‖embed (intBasis p.E i)‖)+1) * (C*p.X n * (1/p.X n ^ 2)) ≤ 1) :
    ∀ pal : Palette p n c, ∀ P : Layout pal C, ∀ y,
      ∑ a, ‖embed ((Layout.per P) a y) / p.unit n‖ ≤ 1 := by
  let G := ∑ i, ‖embed (intBasis p.E i)‖
  have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  change (G+1) * _ ≤ 1 at h'
  intro pal P y
  have hx := p.X_pos n
  have he : 0 ≤ 1/p.X n ^ 2 := by positivity
  refine ((Layout.sum_per_bound P) y).trans (le_trans ?_ h')
  refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
  have hf := (Nat.cast_le (α:=ℝ)).mpr ((Layout.few P) y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf.trans (card_primes (by positivity))) he)
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum (fun t _ => ?_)
  split
  · rw [pi_norm_le_iff_of_nonneg he]
    intro j
    rw [div_eq_mul_inv, Pi.mul_apply, norm_mul]
    exact (mul_le_mul ((Layout.signal_le P) hc t y j)
      ((norm_le_pi_norm _ _).trans (p.unit_inv n)) (norm_nonneg _) (by positivity)).trans (h j)
  · rename_i hn
    rw [signal, dite_eq_right hn, map_zero, div_eq_mul_inv, zero_mul, norm_zero]

end Layout

structure Numerical (p : Plan) (n : ℕ) (c C A K k : ℝ) : Prop where
  allowed : c ≤ C
  width : 8 ≤ C
  logcap : log C + log p.q ≤ k
  energy : K * (c + log 3 + C * log p.q) ≤ k
  cost : A ≤ k*p.B n
  digits : (p.slack * p.X n ^ (-p.K)) * (C*p.X n)^2 < 1
  count : c*p.B n ≤ √(nearL p n)
  bn : Budget (p.R n) (nearL p n) (p.X n) C (k*p.B n) (nearH p n) (p.nearErr n)
  bf : Budget (p.R n) (p.X n) (p.X n) C (k*p.B n) (farH p n) (p.farErr n)
  gain : Gains p n C
  period : ∀ j, C * (C*p.X n) ^ p.α j * (p.slack * p.X n ^ (1-p.K)) ≤ 1/p.X n ^ 2
  basis : ((∑ i, ‖embed (intBasis p.E i)‖)+1) * (C*p.X n * (1/p.X n ^ 2)) ≤ 1
  slack : p.u * C * p.slack ≤ p.B n

theorem blocked : ∃ A K : ℝ, 1 ≤ A ∧ 0 < K ∧
    ∀ (p : Plan) (n : ℕ) (c C k h ε : ℝ), Numerical p n c C A K k →
    GLPrime.Swell.Separation p n (Energy.scaleWidth p) h ε →
    ∀ pal : Palette p n c, ∀ P : Layout pal C, ∀ d : Responses P, ¬ d.Affordable := by
  obtain ⟨A,a,hn⟩ := Rank.finite_exclusion
  obtain ⟨K,b,he⟩ := Numerical.energy_rate
  refine ⟨A,K,a,b,?_⟩
  intro p n c C k h ε t sep pal P d hd
  have hno : Rank.Exclude A p n := hn p n h ε sep
  have allow := he p n c C k t.width t.logcap t.energy
  have ha := Numerical.noArch (c:=c) t.digits
  let sn := Numerical.setup allow ha t.bn t.count pal P.gn
  let sf := Numerical.setup allow ha t.bf (t.count.trans (sqrt_le_sqrt t.bn.upper)) pal P.gf
  have hpos := t.bn.c0
  have hb := t.slack
  have hc := t.allowed
  have hp := Layout.period_finite p n hc hpos t.period t.basis
  have hb' := (le_mul_of_one_le_right (by positivity) p.slack_ge).trans hb
  obtain ⟨gn⟩ := (Layout.gains P) d.m t.gain hc hb' (Scene.bip sn) rfl
  refine hno gn ?_ (Scene.data sn t.cost) (Scene.data sf t.cost) (copies p n) rfl rfl
  refine {
    Phase := (Layout.Phase P)
    per := (Layout.per P)
    per_le := hp pal P
    ω := d.ω
    span := ?_
    ω_le := d.ω_le hc hd
    kick := ?_
  }
  · intro i z
    exact (Layout.direction_mem P) z _
  · intro i hi y
    rw [mul_div_assoc]
    exact (d.kick hi y).trans hb

end CurveBSD.BSD.P7.Graph
end
end

-- Swell.Room
section
-- Adapted from OpenAI math, BSD.P7.Graph.Comb and Build, commit 0364b3e06d.

/-! Separate the color density denominator from the size of the real tests. -/
noncomputable section
namespace CurveBSD.BSD.P7.Graph

open P2 Real Set

namespace Comb
variable {I J : Type} {F : Level} {c C e D : ℝ}

lemma plain_density {Q : Comb J} (t : Colors F J e) (he : e ≤ C) (hC : 0 ≤ C)
    (hw : ∀ j, 1 ≤ Q.width j) (hd : ∀ x, Q.d x = 1) (z) :
    (Q.sides t).ρ z ≤ C := by
  change Q.d _ / Q.norming t z.1 ≤ _
  rw [hd, div_le_iff₀ (Q.norming_pos _ _)]
  have hb : share t ≤ Q.norming t z.1 :=
    (le_mul_of_one_le_right (share_pos t).le (hw _)).trans (Q.norming_ge t _)
  exact (enough t).trans ((mul_le_mul_of_nonneg_right he (share_pos t).le).trans
    (mul_le_mul_of_nonneg_left hb hC))

lemma plain_moment {Z : Type} [Fintype Z] (T : Sides F J Z) (h : ∀ z, T.ρ z ≤ C) (j) :
    ∑ z, T.ρ (j,z) ^ 2 * (T.cell (j,z)).vol ≤ C := by
  calc
    _ ≤ ∑ z, C * (T.ρ (j,z) * (T.cell (j,z)).vol) := by
      refine Finset.sum_le_sum (fun z _ => ?_)
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_right (h _) (mul_nonneg (T.pos _).le (Cell.vol_pos _).le)
    _ = C := by rw [← Finset.mul_sum, T.total, mul_one]

lemma sparse_geom [Fintype J] {R L X : ℝ} {P : Comb I} {Q : Comb J}
    (s : Colors F I D) (t : Colors F J e)
    (b : Band R L X C) (hc : D ≤ C) (he : e ≤ C) (h1 : 1 ≤ c)
    (ht : e ≤ c ∨ ∀ x, Q.d x = 1)
    (hp : P.SourceOk R X C) (hq : Q.SinkOk c R L X C)
    (avoid : ∀ x, ∀ a ∈ cuts Q.slot (C*X), a ∉ (P.slot x).box) :
    Geom (P.sides s) (Q.sides t) R L X C where
  band := b
  src _ := hp.range _
  snk _ := hq.range _
  fine_src _ := hp.fine _
  fine_snk _ := hq.fine _
  sep := by
    rintro ⟨j,y⟩ ⟨j',y'⟩ hn
    by_cases h : j = j'
    · subst j'
      exact (Q.sides t).apart _ _ _ (fun he => hn (by rw [he]))
    · exact fun _ => hq.sep _ _ h
  rho_src y := by
    change P.d _ / P.norming s y.1 ≤ _
    rw [hp.trivial, div_le_iff₀ (P.norming_pos _ _)]
    have he := (mul_le_mul_of_nonneg_left (hp.wide y.1)
      (share_pos s).le).trans (P.norming_ge s _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (mul_nonneg b.c0.le b.r0.le))
    rw [mul_comm (share s), ← mul_assoc, mul_assoc C, mul_one_div_cancel b.r0.ne', mul_one]
    exact (enough s).trans (mul_le_mul_of_nonneg_right hc (share_pos s).le)
  rho_snk z := by
    rcases ht with h|h
    · exact (Q.rho t z (h.trans (hq.wide _))).trans (hq.sup _)
    · exact (plain_density t he b.c0.le (fun j => h1.trans (hq.wide j)) h z).trans
        (le_mul_of_one_le_right b.c0.le (one_le_sqrt.mpr b.r1))
  rho_sq j := by
    rcases ht with h|h
    · exact (Q.rho_sq t (h.trans (hq.wide j))).trans (hq.moment j)
    · exact plain_moment _ (plain_density t he b.c0.le (fun j => h1.trans (hq.wide j)) h) j
  vol j := (Q.vol t j).trans (hq.width j)
  align y z q ht := by
    refine avoids_cuts (s:=Q.slot) (z:=Q.strip t z) (avoid (P.strip s y)) ?_ ht
    obtain ⟨_,ht,hz⟩ := ht
    have hi := (b.radius (hp.range _ _ ht) (hq.range _ _ hz)).2
    rw [exp_log (size_pos q)] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left b.upper b.c0.le)

end Comb
variable {p : Plan} {n : ℕ} {w c C D : ℝ}

namespace Recipe
variable (h : Recipe p n w c C) {ψ : Fin p.u → ℝ → ℂ}
    (test : TestBounds c (p.R n) ψ) (hD : D ≤ C)
include test hD

def sparseLayout (pal : Palette p n D) : Layout pal C where
  Y := h.sourceRow.Vert pal.src
  Zn := (h.nearRow ψ).Vert pal.snk
  Zf := (h.farRow ψ).Vert (h.allColors pal.F)
  s := h.sourceRow.sides pal.src
  nside := (h.nearRow ψ).sides pal.snk
  fside := (h.farRow ψ).sides (h.allColors pal.F)
  gn := Comb.sparse_geom _ _ h.bn hD hD h.hc (.inr (fun _ => rfl)) h.source_ok (h.near_ok test)
    (fun x t ht => h.avoid x t (Finset.mem_union_left _ ht))
  gf := Comb.sparse_geom _ _ h.bf hD h.allowed h.hc (.inl le_rfl) h.source_ok (h.far_ok test)
    (fun x t ht => h.avoid x t (Finset.mem_union_right _ ht))
  src := h.sourceRow.colored _
  snk := (h.nearRow ψ).colored _
  tiled := (h.farRow ψ).tiled _ _

end Recipe

/-- Layout suitable to implement responses from tests. -/
structure SparseFits (c : ℝ) (ψ : Fin p.u → ℝ → ℂ) {pal : Palette p n D} (P : Layout pal C) : Prop where
  covers : P.fside.Covers 0 (p.X n) c
  mesh (z : P.Zf) : (P.fside.cell (0,z)).dur ≤ 1/(p.X n)^p.K
  thick (i) (z : P.Zf) :
    ‖ψ i ((P.fside.cell (0,z)).mid - log (p.X n))‖ ≤ P.fside.ρ (0,z) * C

lemma Recipe.sparseFits (h : Recipe p n w c C) {ψ : Fin p.u → ℝ → ℂ}
    (test : TestBounds c (p.R n) ψ) (hD : D ≤ C) (pal : Palette p n D) :
    SparseFits c ψ (h.sparseLayout test hD pal) where
  covers g t ht := by
    obtain ⟨i,hi⟩ := h.grid.stop_cover (p.X n) (m:=2) h.half ht
    exact ⟨(i,g),rfl,hi⟩
  mesh z := le_trans (h.grid.dur (h.grid.base (p.X n) (0:Fin 2)) z.1).le h.grid.d_upper
  thick i z :=
    (le_thick ψ i _).trans ((h.farRow ψ).recover (h.allColors pal.F) (0,z)
      ((h.far_ok test).moment 0))

end CurveBSD.BSD.P7.Graph
end
end

-- Swell.Masked
section
-- Adapted from OpenAI math, BSD.P7.Graph.Sample, commit 0364b3e06d.

/-! Test a residue class by restricting the coefficients on the far sink. -/
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real NumberField Arch Filter

variable {p : Plan} {c C d : ℝ} {n : ℕ}
variable {pal : Palette p n d}

structure ResidueGate (pal : Palette p n d) where
  accept : Nat.Primes → Bool
  keep : pal.F.G → Bool
  compatible : ∀ q, q ∉ pal.bad → ∀ i x z,
    IsConj (pal.F.res (ratPlace q).arithFrob) ((pal.src.color i x)⁻¹*z) →
      keep z = accept q

variable (P : Layout pal C) (g : ResidueGate pal)

def ResidueGate.value (ι : p.E →+* ℂ) (q : Nat.Primes) :=
  if g.accept q then ι (pal.val q) else 0

namespace Layout
variable (ψ : Fin p.u → ℝ → ℂ) (ι : p.E →+* ℂ)

def chosen (i z) := if g.keep (P.fside.cell (0,z)).g then (Layout.coeff P) ψ i z else 0

lemma chosen_bound (i z) : ‖(Layout.chosen P) g ψ i z‖ ≤ ‖(Layout.coeff P) ψ i z‖ := by
  unfold chosen
  split
  · exact le_rfl
  · simp

lemma gate_eq {q : Nat.Primes} {z : P.Zf} {y} (hq : q ∉ pal.bad)
    (hk : 0 < P.gf.k q y (0,z)) :
    g.keep (P.fside.cell (0,z)).g = g.accept q := by
  obtain ⟨x,hx⟩ := P.src y
  refine g.compatible q hq y.1 x _ ?_
  rw [hx]
  exact P.gf.conj_of_pos (pal.unram q hq) hk

def mask_output (i y) :=
  ∑ z, P.gf.flow pal.bad y (0,z) • (ι ((Layout.signal P) ((Layout.time P) z) y) * (Layout.chosen P) g ψ i z)

def mask_attempt (i y) :=
  primeTest (fun q => g.value ι q) (p.X n)
    (fun r => ψ i (r - log (1 + P.coord y / p.R n)))

lemma marked_output_eq (i y) :
    (Layout.mask_output P) g ψ ι i y =
      ∑ q ∈ primes (C*p.X n), weight q • (g.value ι q * (Layout.project P) ψ i y q) := by
  unfold mask_output Geom.flow Geom.step
  simp only [Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset Finset.sdiff_subset ?_)
  · intro q hq
    rw [project, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rcases (P.gf.k_nonneg q y (0,z)).eq_or_lt with hk|hk
    · simp [← hk]
    have hn := (Finset.mem_sdiff.mp hq).2
    rw [(Layout.signal_eq P) ⟨hn,hk⟩, chosen, (Layout.gate_eq P) g hn hk, ResidueGate.value]
    split
    · rw [coeff, mul_comm (P.fside.ρ _),
      mul_smul, mul_smul, mul_smul_comm, smul_inv_smul₀ (P.fside.pos _).ne', mul_smul_comm]
    · simp
  · intro q hq hn
    have hb : q ∈ pal.bad := by simpa [hq] using hn
    simp [ResidueGate.value,pal.zero q hb]

variable {ψ} (f : SparseFits c ψ P)
include f

lemma marked_coeff_le (i z) : ‖(Layout.coeff P) ψ i z‖ ≤ C := by
  rw [coeff, norm_smul, norm_inv, Real.norm_of_nonneg (P.fside.pos _).le,
    inv_mul_le_iff₀ (P.fside.pos _)]
  exact f.thick _ _

variable (h : TestBounds c (p.R n) ψ)
include h

lemma marked_reaches {i y q} (hn : (Layout.target P) ψ i y q ≠ 0) (g : pal.F.G) :
    ∃ z, (P.fside.cell (0,z)).g = g ∧
      (P.s.cell y).Hit (P.fside.cell (0,z)) (log (size q)) := by
  obtain ⟨z,he,hz⟩ := f.covers g ((P.s.cell y).mid + log (size q))
    (abs_le.mpr (h.support i hn))
  exact ⟨z,he,P.gf.align _ _ _ ⟨_, (P.s.cell y).mid_box, hz⟩⟩

lemma marked_attempt_eq (i y) :
    (Layout.mask_attempt P) g ψ ι i y =
      ∑ q ∈ primes (C*p.X n), weight q • (g.value ι q * (Layout.target P) ψ i y q) := by
  calc
    _ = ∑ᶠ q : Nat.Primes, weight q • (g.value ι q * (Layout.target P) ψ i y q) := by
      refine finsum_congr (fun q => ?_)
      dsimp only
      rw [P.coord_eq, log_exp, log_div (size_pos q).ne' (p.X_pos n).ne', target,
        sub_neg_eq_add, add_comm, add_sub_assoc, mul_assoc, Complex.real_smul]
      rfl
    _ = _ := finsum_eq_sum_of_support_subset _ (by
      intro q hn
      have ht : (Layout.target P) ψ i y q ≠ 0 := fun e => hn (by simp only [e,mul_zero,smul_zero])
      obtain ⟨_,_,hz⟩ := (Layout.marked_reaches P) f h ht 1
      exact mem_primes.mpr (P.gf.hit_bounds hz).2)

lemma marked_difference (i y q) :
    (Layout.project P) ψ i y q - (Layout.target P) ψ i y q =
      ∑ z, P.gf.k q y (0,z) • ((Layout.sample P) ψ i z - (Layout.target P) ψ i y q) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  by_cases hn : (Layout.target P) ψ i y q = 0
  · rw [hn, smul_zero]; rfl
  · rw [(P.gf.k_sum q y 0).2 ((Layout.marked_reaches P) f h hn), one_smul]; rfl

variable (hc : 0 ≤ c)
include hc

lemma marked_lip {y q z} (hk : 0 < P.gf.k q y (0,z)) (i) :
    ‖(Layout.sample P) ψ i z - (Layout.target P) ψ i y q‖ ≤
      c * (√(p.R n) * p.R n) * (1/(p.X n)^p.K) := by
  rw [sample, target, ← dist_eq_norm]
  have := p.R_pos n
  refine (h.lip i _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [dist_sub_right, Real.dist_eq]
  let t := P.fside.cell (0,z)
  exact (t.abs_sub_le t.mid_box (t.sub (P.gf.hit_of_pos hk _ (P.s.cell y).mid_box))).trans
    (f.mesh z)

lemma marked_weighted_error (i y q) :
    weight q * ‖(Layout.project P) ψ i y q - (Layout.target P) ψ i y q‖ ≤
      (log (size q) * (C/p.X n)) *
        (c * (√(p.R n) * p.R n) * (1/(p.X n)^p.K)) := by
  rw [(Layout.marked_difference P) f h]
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
    (mul_le_mul hw ((Layout.marked_lip P) f h hc hk i) (norm_nonneg _) (by positivity)) hk.le

lemma marked_output_error (hcd : c ≤ d) (hι : InfinitePlace.mk ι = p.star) (i y) :
    ‖(Layout.mask_output P) g ψ ι i y - (Layout.mask_attempt P) g ψ ι i y‖ ≤ err p n d C := by
  have := p.X_pos n
  have := p.R_pos n
  have := P.gf.band.c0
  have hd := hc.trans hcd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (logs (by positivity)) (by positivity))
  rw [(Layout.marked_output_eq P) g, (Layout.marked_attempt_eq P) g ι f h, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun q hq => ?_)
  have hv : ‖g.value ι q‖ ≤ d * (C*p.X n)^p.α p.star := by
    unfold ResidueGate.value
    split
    case isFalse => rw [norm_zero]; positivity
    change InfinitePlace.mk ι (pal.val q) ≤ _
    rw [hι]
    exact (pal.bound q p.star).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (size_pos q).le (mem_primes.mp hq) (p.α_nonneg _)) hd)
  rw [← smul_sub, ← mul_sub, norm_smul, norm_mul, Real.norm_of_nonneg (weight_pos q).le,
    mul_left_comm]
  refine (mul_le_mul hv ((Layout.marked_weighted_error P) f h hc i y q)
    (mul_nonneg (weight_pos q).le (norm_nonneg _)) (by positivity)).trans ?_
  rw [mul_left_comm]
  simp only [mul_assoc]
  have := log_pos (one_lt_size q)
  have := r_le_x P.gn.band
  gcongr

end Layout

/-! ## Lifting the polynomial matrix -/

section

variable (φ : PlaceField p.star →ₐ[ℝ] ℂ)
variable (hφ : ∀ x, ‖φ x‖ = ‖x‖)
variable (A D : Matrix (Fin p.u) (Fin p.u) ℂ)
include hφ

private lemma marked_lift_matrix (hC : 1 ≤ C)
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

private lemma marked_lift_jet (hC : 1 ≤ C) (hinv : D * A = 1)
    (ha : ∀ i j, ‖A i j‖ ≤ C) (hd : ∀ i j, ‖D i j‖ ≤ C)
    (h : ∀ i j, A i j ∈ Set.range φ) (h' : ∀ i j, D i j ∈ Set.range φ) :
    ∃ m : Jet p C, ∀ (t : ℝ) i, φ (m.eval t i p.star) = ∑ j, A i j * (t : ℂ)^j.val := by
  obtain ⟨M,hM,hM',hm⟩ := marked_lift_matrix φ hφ A hC ha h
  obtain ⟨N,hN,hN',hn⟩ := marked_lift_matrix φ hφ D hC hd h'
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

/-! ## Applying the allocation bound -/

variable {w s : Fin p.u → ℝ}

variable {ψ : Fin p.u → ℝ → ℂ} {ι : p.E →+* ℂ}
variable {A D : Matrix (Fin p.u) (Fin p.u) ℂ}
variable (t : TestData p.star.IsReal w s (p.X n) (p.R n) c
  (primeTest (fun q => g.value ι q) (p.X n)) A D ψ)

include t in
private lemma marked_bounds : TestBounds c (p.R n) ψ :=
  ⟨t.support,t.sup,t.integral,t.lip⟩

include t in
lemma Layout.payment_mask (f : SparseFits c ψ P) (hcd : c ≤ d)
    (hι : InfinitePlace.mk ι = p.star)
    (hc : 1 ≤ c) (hC : c ≤ C) (h : Strong p n d C w s) :
    ∃ d : Responses P, d.Affordable := by
  obtain ⟨φ,hφ,hφ',hr⟩ := arch_lift _ _ hι
  obtain ⟨m,hm⟩ := marked_lift_jet φ hφ' A D (hc.trans hC) t.inv
    (fun i j => (t.norm_P i j).trans hC)
    (fun i j => (t.norm_Q i j).trans hC)
    (fun i j => (hr _).mpr (fun h => t.real_P h i j))
    (fun i j => (hr _).mpr (fun h => t.real_Q h i j))
  let r i := p.X n ^ (-s i)
  have rp i : 0 < r i := rpow_pos_of_pos (p.X_pos n) _
  have hent i z : r i • (Layout.chosen P) g ψ i z ∈ Set.range φ := by
    refine (hr _).mpr (fun h => ?_)
    simp [Layout.chosen, Layout.coeff, Layout.sample, t.real_ψ h, apply_ite Complex.im]
  choose a ha using hent
  refine ⟨⟨m,a,?_⟩,?_⟩
  · intro i hi y
    rw [← hφ', map_sub, hm, map_sum]
    have hout :
        (∑ z, φ (P.gf.flow pal.bad y (0,z) •
          (embed ((Layout.signal P) ((Layout.time P) z) y) p.star * a i z))) =
        r i • (Layout.mask_output P) g ψ ι i y := by
      rw [Layout.mask_output, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [show ∀ (r : ℝ) x, φ (r • x) = r • φ x from map_smul φ.toLinearMap,
        map_mul, hφ, ha, mul_smul_comm, smul_comm]
    rw [hout]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (r i • (Layout.mask_attempt P) g ψ ι i y) _).trans
      (le_trans (add_le_add ?_ ((t.response i (h.active i hi) _ (P.coord_le y)).trans
        (mul_le_mul_of_nonneg_right hcd (by have := p.X_pos n; positivity)))) (h.error i hi))
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (rp i).le]
    exact mul_le_mul_of_nonneg_left
      ((Layout.marked_output_error P) g ι f (marked_bounds g t) (zero_le_one.trans hc) hcd hι _ _) (rp i).le
  · intro i hi z
    have hx := p.X_pos n
    have ho := overhead_pos p P.gf.band.c0
    have := p.fee_ge n i
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (h.speed i hi)
    change ‖a i z‖ ≤ _
    rw [← hφ', ha, norm_smul, Real.norm_of_nonneg (rp i).le]
    exact mul_le_mul_of_nonneg_left (((Layout.chosen_bound P) g ψ i z).trans ((Layout.marked_coeff_le P) f i z)) (rp i).le

end CurveBSD.BSD.P7.Graph
end
end

-- Swell.Single
section
/-! A single scale contradiction with independent bounds for label density and test width. -/
noncomputable section
open CurveBSD.BSD
open P7 Graph NumberField

namespace GLPrime.Swell

structure Clearance (p : Plan) (n : ℕ) (c d C A K k w h ε : ℝ)
    (u s : Fin p.u → ℝ) : Prop where
  small : c ≤ d
  room : Graph.Recipe p n w c C
  limits : Graph.Numerical p n d C A K k
  separated : Separation p n (Energy.scaleWidth p) h ε
  strong : Graph.Strong p n d C u s

theorem obstruction :
    ∃ A K : ℝ, 1 ≤ A ∧ 0 < K ∧
      ∀ (p : Plan) (n : ℕ) (c d C k w h ε : ℝ) (u s : Fin p.u → ℝ),
      Clearance p n c d C A K k w h ε u s →
      ∀ (pal : Palette p n d) (g : ResidueGate pal) (ι : p.E →+* ℂ),
      InfinitePlace.mk ι = p.star →
      ¬ Kicks p.star.IsReal u s (p.X n) (p.R n) c (primeTest (g.value ι) (p.X n)) := by
  obtain ⟨A,K,ha,hk,ban⟩ := Graph.blocked
  refine ⟨A,K,ha,hk,?_⟩
  rintro p n c d C k w h ε u s a pal g ι hι ⟨H,J,ψ,t⟩
  have tb : TestBounds c (p.R n) ψ := ⟨t.support,t.sup,t.integral,t.lip⟩
  let P := a.room.sparseLayout tb a.limits.allowed pal
  have f : SparseFits c ψ P := a.room.sparseFits tb a.limits.allowed pal
  obtain ⟨y,hy⟩ := (Layout.payment_mask P) g t f a.small hι a.room.hc a.room.allowed a.strong
  exact ban p n d C k h ε a.limits a.separated pal P y hy

end GLPrime.Swell
end
end

end Ogp01AnglesTypicalProof
