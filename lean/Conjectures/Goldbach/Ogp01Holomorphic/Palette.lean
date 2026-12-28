import Mathlib
import Conjectures.Goldbach.Ogp01Holomorphic.Basis
import Conjectures.Goldbach.Ogp01Holomorphic.Tests
import Conjectures.Goldbach.Ogp01Holomorphic.Sample
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-- Revised for v4.36 and integrated with the community CurveBSD development.
-- BSDSpec.Trace.Template.Colors
section
open Filter
noncomputable section
namespace CurveBSD
open Filter Topology NumberField
open Function Set
namespace BSDSpec.Trace.Template
open BSD BSD.P7
open scoped Abelian
variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]
open P2
private lemma totally (L : FiniteGaloisIntermediateField ℚ Qbar)
    (h : qbarConj ∉ L.toIntermediateField.fixingSubgroup) :
    IsTotallyComplex L := by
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
  refine (congrArg (starRingEnd ℂ) e.symm).trans (Eq.trans ?_ e)
  exact Complex.conj_ofReal _
private lemma label_level {X : Type} (f : GQ → X) (hf : IsLocallyConstant f)
    (hm : ∀ {g g' h h'}, f g = f g' → f h = f h' → f (g*h) = f (g'*h'))
    (he : f qbarConj ≠ f 1) :
    ∃ F : Level, ∀ g h, F.res g = F.res h ↔ f g = f h := by
  let c : Con GQ := ⟨Setoid.ker f, @hm⟩
  obtain ⟨L,hker⟩ := GalAbs.exists_quotient_ker_eq c.subgroup (hf {f 1})
  rw [GalAbs.quotient_ker_val] at hker
  let F : Level := ⟨L, totally L (by rw [hker]; exact he)⟩
  have k : F.res.ker = c.subgroup := F.ker_res.trans hker
  refine ⟨F,fun g h => ?_⟩
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, k]
  change f (g * h⁻¹) = f 1 ↔ _
  constructor
  · intro eq
    simpa using hm eq (rfl : f h = _)
  · intro eq
    simpa using hm eq (rfl : f h⁻¹ = _)
namespace Native
variable {T : Template ℓ Γ E} {v : FPlace E} (d : Native T v)
variable (m : ℕ)
def label (g : Γ) :=
  (v.locWord m ∘ d.row g, v.locWord m (d.χ g))
variable {m} {g g' h h' : Γ}
lemma row_congr (e : d.label m g = d.label m g') (i) :
    v.locWord m (d.row g i) = v.locWord m (d.row g' i) :=
  congrFun (congrArg Prod.fst e) i
lemma χ_congr (e : d.label m g = d.label m g') :
    v.locWord m (d.χ g) = v.locWord m (d.χ g') :=
  congrArg Prod.snd e
lemma label_mul (a : d.label m g = d.label m g') (b : d.label m h = d.label m h') :
    d.label m (g*h) = d.label m (g'*h') := by
  unfold label
  rw [map_mul, map_mul, map_mul, map_mul, d.χ_congr a, d.χ_congr b]
  congr 1
  funext i
  simp only [comp_apply]
  trans v.locWord m (d.row (g'*h) i)
  · rw [d.row_mul', d.row_mul' g']
    simp only [Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul, d.row_congr a]
  · rw [d.row_mul, d.row_mul g' h']
    simp only [Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul, d.row_congr b]
lemma label_inv (a : d.label m g = d.label m g') :
    d.label m g⁻¹ = d.label m g'⁻¹ := by
  simpa using d.label_mul (d.label_mul (g:=g⁻¹) rfl a.symm) (h:=g'⁻¹) rfl
lemma label_low {k} (l : k ≤ m) (e : d.label m g = d.label m g') :
    d.label k g = d.label k g' := by
  unfold label
  refine Prod.ext (funext fun i => ?_) ?_
  · simpa only [FPlace.red_locWord] using! congrArg (v.rad.red l) (d.row_congr e i)
  · simpa only [FPlace.red_locWord] using! congrArg (v.rad.red l) (d.χ_congr e)
lemma c_congr (e : d.label m g = d.label m g') :
    v.locWord m (d.c g) = v.locWord m (d.c g') := by
  have c (y) : d.c y = d.row y ⬝ᵥ d.col 1 := by rw [pairing, inv_one, one_mul]
  rw [c, c, RingHom.map_dotProduct, RingHom.map_dotProduct,
    show v.locWord m ∘ d.row g = _ from (congrArg Prod.fst e)]
  rfl
lemma col_congr (e : d.label m g = d.label m g') (i) :
    v.locWord m (d.col g i) = v.locWord m (d.col g' i) :=
  d.c_congr (d.label_mul (d.label_inv e) rfl)
lemma coord_congr (u) (e : d.label (d.loss u+1) g = d.label (d.loss u+1) g') (j) :
    v.base ∣ (d.source u).coord g j - (d.source u).coord g' j := by
  apply d.coord_low u
  funext i
  cases i using Fin.addCases
  · simp only [full, comp_apply, Fin.append_left, d.col_congr e]
  · simp only [full, comp_apply, Fin.append_right, aug, map_pow, d.χ_congr (d.label_inv e)]
variable (r : Run (standard ℚ) T) (m)
structure FieldData where
  F : Level
  read (x y) : F.res x = F.res y ↔ d.label m (r.π x) = d.label m (r.π y)
lemma exists_fieldData [IsTopologicalGroup Γ] (hm : (-1 : v.rad.W m) ≠ 1) :
    Nonempty (d.FieldData m r) := by
  let : TopologicalSpace (v.rad.W m) := ⊥
  have : DiscreteTopology (v.rad.W m) := ⟨rfl⟩
  have l := (v.locally_locWord m).continuous
  have c : Continuous (d.label m) :=
    Continuous.prodMk (continuous_pi fun i =>
      l.comp ((continuous_apply i).comp d.continuous_row)) (l.comp d.continuous)
  have h := label_level (d.label m ∘ r.π) (fun s => (isOpen_discrete s).preimage (c.comp r.cont))
    (fun {x y _ _} h h' => by
      simp only [comp_apply, map_mul]
      exact d.label_mul h h') (by
        intro he
        have e := d.χ_congr he
        rw [d.conj, map_one, map_one, map_one, map_neg, map_one] at e
        exact hm e)
  exact ⟨⟨h.choose, h.choose_spec⟩⟩
namespace FieldData
variable {d r m} (L : d.FieldData m r)
lemma exists_hue :
    ∃ H : Γ →* L.F.G, L.F.res = H.comp r.π := by
  refine exists_factor_of_surjective r.π r.onto L.F.res (fun x hx => ?_)
  rw [MonoidHom.mem_ker, ← map_one L.F.res, L.read, map_one, MonoidHom.mem_ker.mp hx]
def hue := L.exists_hue.choose
lemma hue_apply (x) : L.hue (r.π x) = L.F.res x :=
  DFunLike.congr_fun L.exists_hue.choose_spec.symm _
lemma onto : Surjective L.hue := by
  intro i
  obtain ⟨x,rfl⟩ := L.F.surjective_res i
  exact ⟨_,L.hue_apply x⟩
def atHue : L.F.G → Γ := surjInv L.onto
lemma at_hue (i) : L.hue (L.atHue i) = i := rightInverse_surjInv L.onto _
lemma hue_eq (x y) : L.hue x = L.hue y ↔ d.label m x = d.label m y := by
  obtain ⟨x,rfl⟩ := r.onto x
  obtain ⟨y,rfl⟩ := r.onto y
  rw [hue_apply, hue_apply, L.read]
lemma degree : Module.finrank ℚ L.F ≤ (v.rad.q ^ m) ^ (T.rank+1) := by
  have hi : Injective (d.label m ∘ L.atHue) := fun _ _ h => by
    simpa only [at_hue] using (L.hue_eq _ _).mpr h
  have := Nat.card_le_card_of_injective _ hi
  rwa [IsGalois.card_aut_eq_finrank, Nat.card_prod, Nat.card_fun,
    Nat.card_fin, v.rad.card, ← pow_succ] at this
lemma unram (p : Nat.Primes) (hp : p ∉ r.bad) : L.F.Unram p := by
  intro g hg
  have er : d.row (r.π g) = d.row 1 := by
    apply d.row_unique
    intro x
    rw [pairing, pairing, d.central, d.inertia_c r p hp g hg, mul_one]
  rw [MonoidHom.mem_ker, ← map_one L.F.res, L.read, map_one, label,
    label, er, d.inertia_chi r p hp g hg, map_one d.χ]
lemma dot_conj (p : Nat.Primes) (hp : p ∉ r.bad)
    {x y : L.F.G} (h : IsConj (L.F.res (ratPlace p).arithFrob) (x⁻¹*y)) :
    (v.locWord m ∘ d.row (L.atHue y)) ⬝ᵥ (v.locWord m ∘ d.col (L.atHue x)) =
      v.rad.wd _ (d.val r p) := by
  obtain ⟨s,es⟩ := isConj_iff.mp h
  let z := L.atHue s
  have e : d.label m ((L.atHue x)⁻¹ * L.atHue y) =
      d.label m (z * r.π (ratPlace p).arithFrob * z⁻¹) := by
    rw [← L.hue_eq, map_mul, map_inv, at_hue, at_hue, map_mul, map_mul, map_inv,
      at_hue, hue_apply, es]
  rw [← RingHom.map_dotProduct, pairing, d.c_congr e, d.central, inv_mul_cancel_left,
    d.val_frob r p hp, v.locWord_int]
lemma exists_character :
    ∃ c : L.F.G →* (v.rad.W m)ˣ, ∀ g, (c (L.hue g)).val = v.locWord m (d.χ g) := by
  let f := MonoidHom.toHomUnits ((v.locWord m).toMonoidHom.comp d.χ)
  have k : L.hue.ker ≤ f.ker := by
    intro x hx
    rw [MonoidHom.mem_ker, ← map_one L.hue, L.hue_eq] at hx
    rw [MonoidHom.mem_ker, ← map_one f]
    exact Units.ext (d.χ_congr hx)
  obtain ⟨c,e⟩ := exists_factor_of_surjective _ L.onto f k
  exact ⟨c, fun x => congrArg Units.val (DFunLike.congr_fun e.symm x)⟩
private lemma fiber {X Y : Type} [Finite X] [Nonempty X] [Finite Y]
    (f : X → Y) :
    ∃ a, Nat.card X ≤ Nat.card Y * Nat.card {x // f x = f a} := by
  let := Fintype.ofFinite Y
  obtain ⟨a,ha⟩ := Finite.exists_max (fun a => Nat.card {x // f x = f a})
  refine ⟨a,?_⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Y, Nat.card {x // f x = f a} := Finset.sum_le_sum (fun y _ => by
      cases isEmpty_or_nonempty {x // f x = y} with
      | inl _ => simp
      | inr h => obtain ⟨x,rfl⟩ := h.some; exact ha x)
    _ = _ := by simp [Nat.card_eq_fintype_card]
lemma sets {k} (hk : k ≤ m) {C : ℝ} (hc : ((v.rad.q : ℝ) ^ k) ^ (T.rank+1) ≤ C)
    {I : Type} (f : I → Γ) :
    ∃ s : Colors L.F I C,
      ∀ i a, d.label k (L.atHue (s.color i a)) = d.label k (f i) := by
  obtain ⟨b,hb⟩ := fiber (d.label k ∘ L.atHue)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, v.rad.card, ← pow_succ] at hb
  refine ⟨{
    idx := {a // d.label k (L.atHue a) = d.label k (L.atHue b)}
    fintype := Fintype.ofFinite _
    color := fun i a => L.hue (f i) * b⁻¹ * a.1
    inj := fun _ _ _ e => Subtype.ext (mul_left_cancel e)
    dense := ?_
  }, ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
    exact_mod_cast hb
  · rintro i ⟨a,ea⟩
    trans d.label k (f i * (L.atHue b)⁻¹ * L.atHue a)
    · refine d.label_low hk ((L.hue_eq _ _).mp ?_)
      rw [map_mul, map_mul, map_inv, at_hue, at_hue, at_hue]
    · simpa using d.label_mul (g:=f i * (L.atHue b)⁻¹) rfl ea
end FieldData
end Native
end BSDSpec.Trace.Template
end CurveBSD
end
end
-- BSDSpec.Trace.Template.Failure
section
open Filter
noncomputable section
namespace CurveBSD
open Filter Topology NumberField
open Function Set
namespace BSDSpec.Trace.Template
open BSD BSD.P7
open scoped Abelian
variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]
structure Failure (T : Template ℓ Γ E) where
  hc : T.c ≠ 0
  u : ℕ
  hu : 0 < u
  a : ℝ
  ha : 0 < a
  ha' : a < 1
  za : T.Z * a < 1
  w : Fin u → ℝ
  s : Fin u → ℝ
  nonneg : ∀ i, 0 ≤ w i
  lt : ∀ i, T.d * w i < 1
  budget : T.Z * a < ∑ i, T.d * w i
  strong : ∀ i, 0 < w i → T.weight - 1/2 + a/2 + w i < s i
  C : ℝ
  hC : 1 ≤ C
  fail : ∀ δ : ℝ, 0 < δ → ∃ᶠ X : ℝ in atTop, ∃ r : Run (standard ℚ) T,
    r.cost ≤ X ^ δ ∧ Kicks T.real w s X (X ^ a) C (primeTest r.atPlace X)
namespace Failure
variable {T : Template ℓ Γ E} (f : Failure T)
section
omit [Places E]
instance : NeZero f.u := ⟨f.hu.ne'⟩
include f in
lemma runs : Nonempty (Run (standard ℚ) T) := by
  obtain ⟨_,r,_⟩ := (f.fail 1 one_pos).exists
  exact ⟨r⟩
def spend (x : ℝ) : ℝ := T.rank * (∑ j, j.mult * (f.a * T.α j + x))
structure Costs where
  σ : ℝ
  σ_pos : 0 < σ
  σ_lt : σ < 1
  σ_bound : ∀ i, T.d * f.w i ≤ σ
  σ_attained : ∃ i, T.d * f.w i = σ
  θ : ℝ
  θ_pos : 0 < θ
  θ_le : θ ≤ 1
  lt_one : f.spend θ < 1
  affordable : f.spend θ < ∑ i, T.d * f.w i
lemma costs_nonempty : Nonempty f.Costs := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => T.d * f.w i)
  have h : f.spend 0 = T.Z * f.a := by
    simp only [spend, Z, Template.A, add_zero]
    rw [mul_assoc (T.rank : ℝ), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have k : Tendsto f.spend (𝓝[>] 0) (𝓝 (T.Z * f.a)) :=
    h ▸ (show Continuous f.spend by unfold spend; fun_prop).continuousWithinAt
  obtain ⟨θ,⟨a,b⟩,u,v⟩ := (((k.eventually (gt_mem_nhds f.za)).and
    (k.eventually (gt_mem_nhds f.budget))).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  have pos : 0 < T.d * f.w i := by
    by_contra! hn
    apply b.not_ge
    have zz : 0 ≤ f.spend θ :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg f.ha.le (T.nonneg j)) u.le))
    exact le_trans (Finset.sum_nonpos fun j _ => (hi j).trans hn) zz
  exact ⟨⟨_,pos,f.lt i,hi,⟨i,rfl⟩,θ,u,v,a,b⟩⟩
lemma cost_nonneg (r : Run (standard ℚ) T) : 0 ≤ r.cost := by
  refine Finset.sum_nonneg (fun (p : Nat.Primes) _ => Real.log_nonneg ?_)
  change 1 ≤ (p : ℝ)
  exact_mod_cast p.property.one_lt.le
private lemma event {δ q : ℝ} (hδ : 0 < δ) (hq : 1 < q) :
    ∀ᶠ X : ℝ in atTop, q ≤ X ∧
      2 ≤ Real.log X / Real.log q ∧
      Real.log X / Real.log q + X ^ δ ≤ X ^ (2*δ) := by
  have hp := Real.log_pos hq
  filter_upwards [eventually_ge_atTop q,
    (Real.tendsto_log_atTop.atTop_div_const hp).eventually (eventually_ge_atTop 2),
    (isLittleO_log_rpow_atTop hδ).def hp,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 2)] with X hx hs h hδ
  refine ⟨hx,hs,?_⟩
  rw [Real.norm_of_nonneg (Real.log_pos (hq.trans_le hx)).le,
     Real.norm_of_nonneg (by linarith : 0 ≤ X ^ δ)] at h
  rw [two_mul, Real.rpow_add (by linarith : 0 < X)]
  nlinarith [(div_le_iff₀' hp).mpr h]
end
structure Batch (v : FPlace E) extends f.Costs where
  X : ℕ → ℝ
  r : ℕ → Run (standard ℚ) T
  tests (n) : Kicks T.real f.w f.s (X n) ((X n)^f.a) f.C (primeTest (r n).atPlace (X n))
  X_ge (n) : v.rad.q ≤ X n
  X_tendsto : Tendsto X atTop atTop
  score_ge (n) : 2 ≤ Real.log (X n) / Real.log v.rad.q
  B_bound (n) : Real.log (X n) / Real.log v.rad.q + (r n).cost ≤
    X n ^ (2 * (1 / ((n:ℝ) + 1)))
lemma batch_nonempty (v : FPlace E) : Nonempty (f.Batch v) := by
  have h (n : ℕ) : 0 < 1 / ((n:ℝ) + 1) := by positivity
  choose X hX using fun n => ((f.fail _ (h n)).and_eventually
    ((event (h n) v.rad.one_lt_real).and (eventually_ge_atTop (n:ℝ)))).exists
  choose r hr using fun n => (hX n).1
  obtain ⟨c⟩ := f.costs_nonempty
  exact ⟨⟨c,X,r,fun n => (hr n).2,fun n => (hX n).2.1.1,
    tendsto_atTop_mono (fun n => (hX n).2.2) tendsto_natCast_atTop_atTop,
    fun n => (hX n).2.1.2.1, fun n =>
      (add_le_add le_rfl (hr n).1).trans (hX n).2.1.2.2⟩⟩
namespace Batch
variable {f} {v : FPlace E} (b : f.Batch v)
lemma one_lt (n) : 1 < b.X n := v.rad.one_lt_real.trans_le (b.X_ge n)
def score (n) := Real.log (b.X n) / Real.log v.rad.q
def B (n) := b.score n + (b.r n).cost
def e (n) (i) := ⌊T.d * f.w i * b.score n⌋₊
def margin := ∑ i, T.d * f.w i - f.spend b.θ
lemma score_pos (n) : 0 < b.score n := lt_of_lt_of_le (by norm_num) (b.score_ge n)
lemma score_le (n) : b.score n ≤ b.B n :=
  le_add_of_nonneg_right (cost_nonneg _)
lemma B_ge (n) : 2 ≤ b.B n := (b.score_ge n).trans (b.score_le n)
lemma slow : Tendsto (fun n => Real.log (b.B n) / Real.log (b.X n)) atTop (𝓝 0) := by
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ) |>.const_mul (2 : ℝ)
  rw [mul_zero] at t
  have hp (n) : 1 < b.B n := by linarith [b.B_ge n]
  refine squeeze_zero (fun n => div_nonneg (Real.log_pos (hp n)).le
    (Real.log_pos (b.one_lt n)).le) (fun n => ?_) t
  rw [div_le_iff₀ (Real.log_pos (b.one_lt n)), ← Real.log_rpow (zero_lt_one.trans (b.one_lt n))]
  exact Real.log_le_log (zero_lt_one.trans (hp n)) (b.B_bound n)
lemma budget (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, (f.spend b.θ + b.margin - ε) * b.score n ≤ ∑ i, (b.e n i : ℝ) := by
  have t : Tendsto b.score atTop atTop :=
    (Real.tendsto_log_atTop.comp b.X_tendsto).atTop_div_const v.rad.log_pos
  have h : Tendsto (fun n => ∑ i, (b.e n i : ℝ) / b.score n) atTop (𝓝 (∑ i, T.d * f.w i)) :=
    tendsto_finsetSum _ fun i _ =>
      (tendsto_nat_floor_mul_div_atTop (mul_nonneg T.d_pos.le (f.nonneg i))).comp t
  rw [margin, add_sub_cancel]
  filter_upwards [h.eventually (le_mem_nhds (sub_lt_self _ he))] with n hn
  rw [← le_div_iff₀ (b.score_pos n), Finset.sum_div]
  exact hn
variable (d : T.Native v)
abbrev plan : Plan where
  toRadix := v.rad
  r := T.rank
  u := f.u
  r_pos := T.rank_pos f.hc
  u_pos := f.hu
  loss := d.loss f.u
  star := T.star
  α := T.α
  α_nonneg := T.nonneg
  a := f.a
  θ := b.θ
  σ := b.σ
  a_pos := f.ha
  a_lt := f.ha'
  θ_pos := b.θ_pos
  θ_le := b.θ_le
  σ_pos := b.σ_pos
  σ_lt := b.σ_lt
  X := b.X
  B := b.B
  R := fun n => b.X n ^ f.a
  X_ge := b.X_ge
  X_tendsto := b.X_tendsto
  B_ge := b.B_ge
  slow := b.slow
  score_le' := b.score_le
  R_ge := fun n => Real.one_le_rpow (b.one_lt n).le f.ha.le
  R_tendsto := (tendsto_rpow_atTop f.ha).comp b.X_tendsto
  R_bound := ⟨1, le_rfl, fun _ => (one_mul _).symm.le⟩
  e := b.e
  e_le' := fun n i => Nat.floor_mono
    (mul_le_mul_of_nonneg_right (b.σ_bound i) (b.score_pos n).le)
  margin := b.margin
  margin_pos := sub_pos.mpr b.affordable
  budget' := b.budget
lemma alloc (n i) (h : 0 < b.e n i) :
    0 < f.w i ∧ (b.plan d).fee n i ≤ b.X n ^ f.w i := by
  have e : b.e n i ≤ T.d * f.w i * b.score n :=
    Nat.floor_le (mul_nonneg (mul_nonneg T.d_pos.le (f.nonneg _)) (b.score_pos n).le)
  have pos : (0:ℝ) < b.e n i := Nat.cast_pos.mpr h
  constructor
  · by_contra! hw
    rw [hw.antisymm (f.nonneg i), mul_zero, zero_mul] at e
    exact pos.not_ge e
  · have q := zero_lt_one.trans v.rad.one_lt_real
    have X := zero_lt_one.trans (b.one_lt n)
    change (v.rad.q : ℝ) ^ ((b.e n i : ℝ) / T.d) ≤ _
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos q _) (Real.rpow_pos_of_pos X _),
      Real.log_rpow q, Real.log_rpow X, div_mul_eq_mul_div, div_le_iff₀' T.d_pos,
      ← le_div_iff₀ v.rad.log_pos, ← mul_assoc, mul_div_assoc]
    exact e
end Batch
end Failure
end BSDSpec.Trace.Template
end CurveBSD
end
end
-- BSDSpec.Trace.Template.Application
section
open Filter
noncomputable section
namespace CurveBSD
open Filter Topology NumberField
open Function Set
namespace BSDSpec.Trace.Template
open BSD BSD.P7
open scoped Abelian
variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]
private lemma scale_kicks {u : ℕ} {real : Prop} {w s : Fin u → ℝ} {X R C D : ℝ}
    (hX : 0 < X) (hR : 0 ≤ R)
    {v : Nat.Primes → ℂ} (h : Kicks real w s X R C (primeTest v X))
    {t : ℂ} (ht : t ≠ 0) (hi : real → t.im = 0)
    (c : C ≤ D) (c₁ : ‖t‖ * C ≤ D) (c₂ : ‖t⁻¹‖ * C ≤ D)
    {v' : Nat.Primes → ℂ} (hv : ∀ q, v' q = t * v q) :
    Kicks real w s X R D (primeTest v' X) := by
  rcases h with ⟨P,Q,ψ,h⟩
  refine ⟨t • P, t⁻¹ • Q, ψ, ?_⟩
  have L (φ) : primeTest v' X φ = t * primeTest v X φ := by
    unfold primeTest
    rw [mul_finsum]
    refine finsum_congr fun q => ?_
    rw [hv]; ring
  exact {
    mul := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ ht, one_smul, h.mul]
    inv := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ ht, one_smul, h.inv]
    norm_P i j := by
      rw [Matrix.smul_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_left (h.norm_P i j) (norm_nonneg _)).trans c₁
    norm_Q i j := by
      rw [Matrix.smul_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_left (h.norm_Q i j) (norm_nonneg _)).trans c₂
    real_P a i j := by simp [hi a, h.real_P a]
    real_Q a i j := by simp [hi a, h.real_Q a]
    real_ψ := h.real_ψ
    support i := (h.support i).trans (Icc_subset_Icc (neg_le_neg c) c)
    sup i x := (h.sup i x).trans (by gcongr)
    integral i := (h.integral i).trans c
    lip i x y := (h.lip i x y).trans (by gcongr)
    response i hw x hx := by
      rw [L, ← mul_smul_comm]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [← mul_sub, norm_mul]
      apply (mul_le_mul_of_nonneg_left (h.response i hw x hx) (norm_nonneg _)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right c₁ (Real.rpow_pos_of_pos hX _).le
  }
namespace Failure.Batch
variable {T : Template ℓ Γ E} {f : Failure T} {v : FPlace E} (b : f.Batch v) (d : T.Native v)
private lemma cost_B (n) : (b.r n).cost ≤ b.B n := le_add_of_nonneg_left (b.score_pos n).le
private lemma bad_card {C : ℝ} (hc : (Real.log 2)⁻¹ ≤ C) (n) :
    (b.r n).bad.card ≤ C * b.B n := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by linarith [b.B_ge n]))
  rw [le_inv_mul_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), mul_comm]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (b.cost_B n)
  refine Finset.sum_le_sum fun (p : Nat.Primes) _ => Real.log_le_log (by norm_num) ?_
  change 2 ≤ (p:ℝ)
  exact_mod_cast p.property.two_le
private lemma disc_small :
    ∀ᶠ C : ℝ in atTop, ∀ n, ∀ L : d.FieldData ((b.plan d).M n) (b.r n),
      L.F.logRootDisc ≤ C * b.B n := by
  let t := ((b.plan d).σ + deg E * (b.plan d).K)
  have tn : 0 ≤ t := add_nonneg (b.plan d).σ_pos.le
    (mul_nonneg (Nat.cast_nonneg _) (by linarith [(b.plan d).K_ge]))
  filter_upwards [eventually_ge_atTop (1 + ((T.rank+1 : ℕ):ℝ) * (t * Real.log v.rad.q))]
    with C hc n L
  apply le_trans (L.F.logRootDisc_le (b.r n).bad L.unram)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by linarith [b.B_ge n]))
  rw [add_mul, one_mul]
  apply add_le_add (b.cost_B n)
  apply (Real.log_le_log (Nat.cast_pos.mpr Module.finrank_pos)
    (Nat.cast_le.mpr L.degree)).trans
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, mul_assoc _ (t*_),
    mul_right_comm t _ (b.B n)]
  have hm : ((b.plan d).M n : ℝ) ≤ t * b.B n :=
    ((b.plan d).M_bound n).trans (mul_le_mul_of_nonneg_left (b.score_le n) tn)
  have := v.rad.log_pos
  gcongr
private lemma word_parity {I : Type} [DecidableEq I] (a : I → LocalInt v.Completion) (i j : I)
    (h : v.base ∣ a j - (Pi.single i 1 : I → LocalInt v.Completion) j) (m : ℕ) :
    v.rad.t m ∣ v.locWord m (a j) - (if j=i then 1 else 0) := by
  have t := map_dvd (v.locWord m) h
  rw [v.locWord_base, map_sub] at t
  by_cases e : j=i <;> simpa [e] using t
variable [IsTopologicalGroup Γ]
private lemma palettes :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∃ pal : Palette (b.plan d) n C,
      pal.val = d.val (b.r n) := by
  let k := d.loss f.u + 1
  let p := b.plan d
  have mt : Tendsto p.M atTop atTop :=
    tendsto_atTop_mono p.b_le_M p.b_tendsto
  filter_upwards [eventually_ge_atTop ((Real.log 2)⁻¹), eventually_ge_atTop d.bound,
    eventually_ge_atTop (((v.rad.q : ℝ) ^ k) ^ (T.rank+1)),
    b.disc_small d] with C hc cb ck disc
  filter_upwards [p.b_tendsto.eventually (eventually_ge_atTop k),
    mt.eventually v.eventually_locWord_two] with n hk hm
  have trim : p.trim n = d.loss f.u := min_eq_left ((Nat.le_succ _).trans hk)
  obtain ⟨L⟩ := d.exists_fieldData (r:=b.r n) (hm:=hm)
  obtain ⟨c,ec⟩ := L.exists_character
  obtain ⟨src,hsrc⟩ := L.sets (hk.trans (p.b_le_M n)) ck (d.source f.u).pivot
  obtain ⟨snk,hsnk⟩ := L.sets (hk.trans (p.b_le_M n)) ck d.sink.pivot
  let lift (y : Fin p.N × src.idx) := L.atHue (src.color y.1 y.2)
  choose pick epick using d.col_pick
  refine ⟨{
    bad := (b.r n).bad
    bad_card := b.bad_card hc n
    val := d.val (b.r n)
    zero := d.val_zero _
    bound := fun q j => d.val_bound _ q j cb
    F := L.F
    disc := disc n L
    unram := L.unram
    chi := c
    cyclo := ?_
    col := fun g => v.locWord _ ∘ d.col (L.atHue g)
    pick := fun g => v.locWord _ ∘ pick (L.atHue g)
    pick_dot := fun g =>
      let w := v.locWord (p.M n)
      (w.map_dotProduct _ _).symm.trans ((congrArg w (epick (L.atHue g))).trans w.map_one)
    row := fun g => v.locWord _ ∘ d.row (L.atHue g)
    dot := fun q hq _ _ => L.dot_conj q hq
    src := src
    snk := snk
    parity := ?_
    spread := {
      aug := fun y => v.locWord _ ∘ d.aug f.u (lift y)
      D := d.D _ _
      D_surj := ?_
      k := fun y => v.locWord _ ∘ (d.source f.u).coord (lift y)
      D_aug := ?_
      parity := ?_
    }
    aug := ?_
  }, rfl⟩
  · intro q hq
    erw [← L.hue_apply, ec, d.cyclo _ q hq, map_natCast]
  · intro i z j
    apply word_parity (d.row _)
    have g := v.locWord_eq.mp (d.row_congr (hsnk i z) j)
    rw [d.row_pivot] at g
    exact (dvd_pow_self _ (Nat.succ_ne_zero _)).trans g
  · rw [trim]
    exact d.D_surj _ _
  · intro y
    have e :
        p.red (p.b_le_M n) ∘ (v.locWord _ ∘ d.col (lift y)) =
        v.locWord _ ∘ d.col (lift y) :=
      funext fun i => v.red_locWord _ _
    rw [e, trim]
    exact d.D_aug _ _ _
  · intro y j
    apply word_parity ((d.source f.u).coord _)
    have g := d.coord_congr _ (hsrc y.1 y.2) j
    erw [Grid.coord_pivot] at g
    exact g
  · intro y i
    have g : ((c (src.color y.1 y.2))⁻¹).val = v.locWord _ (d.χ (lift y)⁻¹) := by
      rw [← ec, map_inv, L.at_hue, map_inv]
    change v.locWord _ ((d.χ (lift y)⁻¹)^_) = _
    erw [g, map_pow]
    exact congrArg (· ^ i.val) (v.red_locWord (p.b_le_M n) _).symm
end Failure.Batch
omit [Places E]
lemma Failure.impossible [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    {T : Template ℓ Γ E} (f : Failure T) : False := by
  let := choices E
  obtain ⟨v,⟨d⟩⟩ := T.exists_innate f.runs.some f.hc
  obtain ⟨b⟩ := f.batch_nonempty v
  let t := T.ι d.t
  obtain ⟨C,hC,c₁,c₂,palettes⟩ := ((eventually_ge_atTop f.C).and
    ((eventually_ge_atTop (‖t‖ * f.C)).and
      ((eventually_ge_atTop (‖t⁻¹‖ * f.C)).and (b.palettes d)))).exists
  obtain ⟨n,hn,p,hp⟩ := ((no_test (b.plan d) T.ι rfl f.w f.s f.strong (b.alloc d)
    (f.hC.trans hC)).and palettes).exists
  apply hn p
  apply scale_kicks ((b.plan d).X_pos n) ((b.plan d).R_pos n).le (b.tests n)
    ((map_ne_zero T.ι).mpr d.ne) (fun h => T.im h _) hC c₁ c₂
  intro q
  rw [hp, d.val_eq, map_mul]
  rfl
end BSDSpec.Trace.Template
end CurveBSD
end
end
-- BSDSpec.Trace.Template.NoKick
section
open Filter
section
namespace CurveBSD.BSDSpec.Trace.Template
open scoped Abelian
open BSD BSD.P7 Filter
variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [T2Space Γ] [Field E] [NumberField E]
theorem noKick (T : Template ℓ Γ E) (hc : T.c ≠ 0)
    {u : ℕ} (hu : 0 < u) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (za : T.Z * a < 1) (w s : Fin u → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, T.d * w i < 1)
    (budget : T.Z * a < ∑ i, T.d * w i)
    (strong : ∀ i, 0 < w i → T.weight - 1/2 + a/2 + w i < s i)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ r : Run (standard ℚ) T,
        r.cost ≤ X ^ δ →
        ¬ Kicks T.real w s X (X ^ a) C
          (primeTest r.atPlace X) := by
  by_contra! hf
  exact Failure.impossible ⟨hc,u,hu,a,ha,ha',za,w,s,hw,hw',budget,strong,C,hC,hf⟩
end CurveBSD.BSDSpec.Trace.Template
end
end
