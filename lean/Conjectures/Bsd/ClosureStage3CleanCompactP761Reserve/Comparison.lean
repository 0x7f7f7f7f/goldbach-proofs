import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Transfer
import Conjectures.Bsd.ClosureC07LocalTheory
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt
import Conjectures.Bsd.ClosureC13MatchService.Variation
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.Tasks
import Conjectures.Bsd.Stage3AxisCenterL1

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Stage 3 compact reserve. -/

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C13/BuildMix and Mix/TransferAPI, using S3V_61, S3V_62, S3_62, S3V_63
   and S3V_66_HorizScoped. All spectrum uses below share the same product,
   unit pencil and renaming as the seed construction. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Seeding
open scoped Quaternion
open SeedC03 SeedC03.Sheet
open SeedC04 (GoodSet)
open SeedEcTower (Tower)
open TowerUnified (Pen Tests)
open MegaC14C15 (Mix GaugeSpec HorizontalData BaseMultSpec)
open PatchC09C13Faithful (qb qUnitI qUnitJ qUnitK)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L

namespace MixAux

variable {a : ℕ} {b c : Mix.Frame a}

theorem posDefOn_empty (A : SeedEcTower.HMat ℕ) : A.PosDefOn ∅ := by
  intro x hx hne
  apply absurd _ hne
  apply SeedEcTower.QMat.ext
  intro i j
  by_contra h
  exact absurd (hx h) (Finset.notMem_empty i)

theorem width_add {u v : SeedEcTower.HMat ℕ} {s t : Finset ℕ} (hu : u.Width s) (hv : v.Width t) :
    (u + v).Width (s ∪ t) := by
  refine ⟨hu.allowed.add hv.allowed, ⟨?_, ?_⟩⟩
  · intro i j h
    by_cases h0 : u.mat i j = 0
    · have h1 : v.mat i j ≠ 0 := by
        intro h1
        exact h (by simp [h0, h1])
      exact Finset.mem_union_right _ (hv.on.1 h1)
    · exact Finset.mem_union_left _ (hu.on.1 h0)
  · intro i j h
    by_cases h0 : u.mat i j = 0
    · have h1 : v.mat i j ≠ 0 := by
        intro h1
        exact h (by simp [h0, h1])
      exact Finset.mem_union_right _ (hv.on.2 h1)
    · exact Finset.mem_union_left _ (hu.on.2 h0)

theorem valid_aux (hm : b.mark = ∅) : b.Valid :=
  ⟨by simp [hm], by simp [hm]⟩

theorem axes_aux (hm : b.mark = ∅) : b.axes = b.aux := by
  simp [Mix.Frame.axes, hm]

theorem frame_dom_aux (hm : b.mark = ∅) : b.dom = Pen.all b.aux := by
  ext u
  simp only [Mix.Frame.dom, Conjectures.Bsd.MegaC14C15.mixedDom, Pen.all, hm,
    Finset.empty_union, Set.mem_ofPred_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, posDefOn_empty _⟩⟩

theorem mark_sup (hb : b.mark = ∅) (hc : c.mark = ∅) : (b ⊔ c).mark = ∅ := by
  change b.mark ∪ c.mark = ∅
  rw [hb, hc, Finset.empty_union]

theorem aux_sup : (b ⊔ c).aux = b.aux ∪ c.aux := by
  change Mix.muSupp (b.slots ∪ c.slots) = Mix.muSupp b.slots ∪ Mix.muSupp c.slots
  simp only [Mix.muSupp, Finset.union_biUnion]

variable {T : Tower} {W : Coh} (M : Mix T W a) [W.Strict] [Mix.Laws M]

theorem ok_of_mem (v : b.Valid) {u : SeedEcTower.HMat ℕ} (hu : u ∈ (M.pen b).dom) : b.OK u := by
  rw [Mix.Laws.dom (M := M) v] at hu
  exact ⟨v, hu.1, by simpa using hu.2⟩

theorem mem_of_ok {u : SeedEcTower.HMat ℕ} (h : b.OK u) : u ∈ (M.pen b).dom := by
  rw [Mix.Laws.dom (M := M) h.valid]
  exact ⟨h.width, by simpa using h.pd⟩

theorem supp_aux (hm : b.mark = ∅) : (M.pen b).supp = b.aux :=
  (Mix.Laws.supp (M := M) (valid_aux hm)).trans (axes_aux hm)

theorem dom_aux (hm : b.mark = ∅) : (M.pen b).dom = Pen.all b.aux :=
  (Mix.Laws.dom (M := M) (valid_aux hm)).trans (frame_dom_aux hm)

variable [W.C.Linear KB] [Mix.Linear M]

/-- Pure auxiliary frames are elliptic families (`Mix.family`). -/
theorem family (hm : b.mark = ∅) : PenFamilyV (M.pen b) where
  toEx := Mix.Laws.ex (M := M) (valid_aux hm)
  toLinear := Mix.Linear.linear (M := M) (valid_aux hm)
  bun hu := Mix.Laws.bundle (M := M) (ok_of_mem M (valid_aux hm) hu)
  dom := by rw [dom_aux M hm, supp_aux M hm]

/-- The empty frame is the unit pencil (`Mix.isOne`). -/
theorem isOne : PenIsOneV (M.pen ⊥) where
  toEx := Mix.Laws.ex (M := M) (valid_aux rfl)
  toLinear := Mix.Linear.linear (M := M) (valid_aux rfl)
  supp := by rw [supp_aux M rfl]; rfl
  dom := by
    rw [dom_aux M rfl]
    ext u
    change u.Width (Mix.muSupp ∅) ↔ u = 0
    simp only [Mix.muSupp, Finset.biUnion_empty]
    constructor
    · intro hu
      apply SeedEcTower.HMat.ext
      apply SeedEcTower.QMat.ext
      intro i j
      by_contra h
      exact absurd (hu.on.1 h) (Finset.notMem_empty i)
    · rintro rfl
      exact ⟨SeedEcTower.HMat.Graded.zero, fun _ _ h => by simp at h,
        fun _ _ h => by simp at h⟩
  obj := Mix.Laws.unit (M := M)

omit [W.C.Linear KB] [Mix.Linear M] in
/-- Apart pure auxiliary frames form an exterior product (`Mix.joint`). -/
theorem joint (hb : b.mark = ∅) (hc : c.mark = ∅) (hd : b.Apart c) :
    PenJointV (M.pen (b ⊔ c)) (M.pen b) (M.pen c) where
  supp := by rw [supp_aux M (mark_sup hb hc), supp_aux M hb, supp_aux M hc, aux_sup]
  disjoint := by
    rw [supp_aux M hb, supp_aux M hc, ← axes_aux hb, ← axes_aux hc]
    exact hd.disj
  mem hu hv := by
    have hu' := (ok_of_mem M (valid_aux hb) hu).width
    have hv' := (ok_of_mem M (valid_aux hc) hv).width
    rw [axes_aux hb] at hu'
    rw [axes_aux hc] at hv'
    apply mem_of_ok M
    refine ⟨valid_aux (mark_sup hb hc), ?_, ?_⟩
    · rw [axes_aux (mark_sup hb hc), aux_sup]
      exact width_add hu' hv'
    · rw [mark_sup hb hc]
      exact posDefOn_empty _
  obj hu hv := Mix.Laws.obj_add (M := M) hd (ok_of_mem M (valid_aux hb) hu)
    (ok_of_mem M (valid_aux hc) hv)
  map hu hu' hv hv' hs ht := Mix.Laws.map_mul (M := M) hd
    (ok_of_mem M (valid_aux hb) hu) (ok_of_mem M (valid_aux hb) hu')
    (ok_of_mem M (valid_aux hc) hv) (ok_of_mem M (valid_aux hc) hv') hs ht

end MixAux

namespace MixRef

variable {a : ℕ}

/-- Packing matrix from the real quartets `Fin a × Fin 4` to `Fin a`. -/
def pack (a : ℕ) : SeedEcTower.QMat (Fin a × Fin 4) (Fin a) :=
  SeedEcTower.QMat.of (fun p t => if p.1 = t then qb p.2 else 0)
    ⟨Finset.univ, Finset.univ, fun p t _ => ⟨Finset.mem_univ p, Finset.mem_univ t⟩⟩

/-- Quaternionic incidence of a frame (`Mix/QInc.lean`). -/
def qinc (b : Mix.Frame a) : SeedEcTower.QMat ℕ (Fin a) := b.incidence * pack a

end MixRef

namespace Inc

theorem sum_apply {ι κ γ : Type} (s : Finset γ) (f : γ → SeedEcTower.QMat ι κ) (i : ι) (j : κ) :
    (∑ x ∈ s, f x) i j = ∑ x ∈ s, f x i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, SeedEcTower.QMat.add_apply, ih]

theorem re_sum {γ : Type} (s : Finset γ) (f : γ → ℍ) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Quaternion.re_add, ih]

variable {a : ℕ} (b : Mix.Frame a)

theorem mem_muSupp {s : Finset (Mix.Lane a)} {i : ℕ} :
    i ∈ Mix.muSupp s ↔ ∃ l ∈ s, ∃ j, Mix.mu l j = i := by
  simp [Mix.muSupp]

theorem color_mu (l : Mix.Lane a) (j : Fin 4) : SeedEcTower.color (Mix.mu l j) = .E := by
  have : Mix.mu l j % 2 = 0 := by unfold Mix.mu; omega
  simp [SeedEcTower.color, this]

theorem color_aux {i : ℕ} (hi : i ∈ b.aux) : SeedEcTower.color i = .E := by
  obtain ⟨l, -, j, rfl⟩ := mem_muSupp.1 hi
  exact color_mu l j

theorem inc_mu {l : Mix.Lane a} (hl : l ∈ b.slots) (j : Fin 4) (p : Fin a × Fin 4) :
    b.incidence (Mix.mu l j) p = if p = (l.1, j) then 1 else 0 := by
  classical
  rw [Mix.Frame.incidence, sum_apply, Finset.sum_eq_single l]
  · rw [sum_apply, Finset.sum_eq_single j]
    · rw [SeedEcTower.QMat.single_apply]
      simp
    · intro j' _ hj'
      rw [SeedEcTower.QMat.single_apply, ite_eq_right]
      exact fun h => hj' (mu_inj h.1).2.symm
    · simp
  · intro l' _ hl'
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro j' _
    rw [SeedEcTower.QMat.single_apply, ite_eq_right]
    exact fun h => hl' (mu_inj h.1).1.symm
  · intro h
    exact absurd hl h

theorem inc_not {i : ℕ} (hi : i ∉ b.aux) (p : Fin a × Fin 4) : b.incidence i p = 0 := by
  classical
  rw [Mix.Frame.incidence, sum_apply]
  apply Finset.sum_eq_zero
  intro l hl
  rw [sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [SeedEcTower.QMat.single_apply, ite_eq_right]
  rintro ⟨rfl, -⟩
  exact hi (mem_muSupp.2 ⟨l, hl, j, rfl⟩)

theorem qinc_mu {l : Mix.Lane a} (hl : l ∈ b.slots) (j : Fin 4) (t : Fin a) :
    MixRef.qinc b (Mix.mu l j) t = if l.1 = t then qb j else 0 := by
  classical
  rw [MixRef.qinc, SeedEcTower.QMat.mul_apply_fintype]
  simp only [inc_mu b hl, MixRef.pack, SeedEcTower.QMat.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem qinc_not {i : ℕ} (hi : i ∉ b.aux) (t : Fin a) : MixRef.qinc b i t = 0 := by
  rw [MixRef.qinc, SeedEcTower.QMat.mul_apply_fintype]
  simp [inc_not b hi]

/-- `Frame.matrix_row`: the vector matrix of `row a` is the quaternionic incidence. -/
theorem matrix_row : Spectrum.matrix b.aux (row a) = MixRef.qinc b := by
  classical
  apply SeedEcTower.QMat.ext
  intro i t
  rw [Spectrum.matrix, SeedEcTower.QMat.of_apply]
  split_ifs with hi
  · obtain ⟨l, hl, j, rfl⟩ := mem_muSupp.1 hi
    rw [row_mu, qinc_mu b hl, Pi.single_apply]
    simp only [eq_comm]
  · rw [qinc_not b hi]

theorem cov_qinc_mu {l l' : Mix.Lane a} (hl : l ∈ b.slots) (hl' : l' ∈ b.slots) (j j' : Fin 4) :
    (MixRef.qinc b).cov.mat (Mix.mu l j) (Mix.mu l' j') =
      if l.1 = l'.1 then qb j * star (qb j') else 0 := by
  classical
  change (MixRef.qinc b * (MixRef.qinc b).adj) _ _ = _
  rw [SeedEcTower.QMat.mul_apply_fintype]
  simp only [SeedEcTower.QMat.adj_apply, qinc_mu b hl, qinc_mu b hl', apply_ite star, star_zero,
    ite_mul, mul_ite, zero_mul, mul_zero]
  split_ifs with h
  · rw [h]; simp
  · rw [Finset.sum_eq_zero]
    intro t _
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h2.trans h1.symm) h

theorem gram_mu {l l' : Mix.Lane a} (hl : l ∈ b.slots) (hl' : l' ∈ b.slots) (j j' : Fin 4) :
    b.gram.mat (Mix.mu l j) (Mix.mu l' j') = if l.1 = l'.1 ∧ j = j' then 1 else 0 := by
  classical
  change (b.incidence * b.incidence.adj) _ _ = _
  rw [SeedEcTower.QMat.mul_apply_fintype]
  simp only [SeedEcTower.QMat.adj_apply, inc_mu b hl, inc_mu b hl', apply_ite star, star_zero,
    star_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Prod.mk.injEq]

theorem re_qb (j j' : Fin 4) : (qb j * star (qb j')).re = if j = j' then 1 else 0 := by
  fin_cases j <;> fin_cases j' <;> simp [qb, qUnitI, qUnitJ, qUnitK]

theorem re_cov {i k : ℕ} (hi : i ∈ b.aux) (hk : k ∈ b.aux) :
    ((MixRef.qinc b).cov.mat i k).re = (b.gram.mat i k).re := by
  obtain ⟨l, hl, j, rfl⟩ := mem_muSupp.1 hi
  obtain ⟨l', hl', j', rfl⟩ := mem_muSupp.1 hk
  rw [cov_qinc_mu b hl hl', gram_mu b hl hl']
  by_cases he : l.1 = l'.1
  · rw [ite_eq_left he, re_qb]
    by_cases e : j = j' <;> simp [he, e]
  · simp [he]

/-- `Frame.OK.inner_gram_eq` with `re_cov_qinc`. -/
theorem inner_eq {Q : SeedEcTower.HMat ℕ} (hQ : Q.Width b.aux) :
    Conjectures.Bsd.PatchC09C13Faithful.Eul.hmatInner Q (MixRef.qinc b).cov =
      Conjectures.Bsd.MegaC14C15.hmatInner Q b.gram := by
  unfold Conjectures.Bsd.PatchC09C13Faithful.Eul.hmatInner Conjectures.Bsd.MegaC14C15.hmatInner
  rw [SeedEcTower.QMat.tr_of_rows (SeedEcTower.QMat.Rows.mul hQ.on.1 _),
    SeedEcTower.QMat.tr_of_rows (SeedEcTower.QMat.Rows.mul hQ.on.1 _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [SeedEcTower.QMat.mul_apply_of_cols hQ.on.2, SeedEcTower.QMat.mul_apply_of_cols hQ.on.2,
    re_sum, re_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hm := hQ.allowed.mem i k
  rw [color_aux b hi, SeedEcTower.Color.coeff_E] at hm
  obtain ⟨y, hy⟩ := SeedEcTower.mem_qRat.1 hm
  have h := re_cov b hk hi
  rw [← hy]
  simp at h ⊢
  exact Or.inl h

end Inc

variable {T : Tower} {W : Coh} {a : ℕ}

/-- All pure auxiliary frames show the row vectors. -/
def Realizes (M : Mix T W a) (S : Spectrum T W a) : Prop :=
  ∀ ⦃b : Mix.Frame a⦄, b.mark = ∅ → S.Shows (M.pen b) (row a)

section
variable {M : Mix T W a} {S : Spectrum T W a} [W.Strict] [Mix.Laws M]

variable [W.C.Linear KB]

theorem Realizes.auxEnergy (hS : SpectrumLaws S) (h : Realizes M S) : Mix.AuxEnergy M where
  rank hq hm := hS.rank (h hm) (MixAux.mem_of_ok M hq)
  semi {b Q} hq hm := by
    have hs := hS.semi (h hm) (MixAux.mem_of_ok M hq)
    rw [MixAux.supp_aux M hm, Inc.matrix_row] at hs
    have hw : Q.Width b.aux := by
      have := hq.width
      rwa [MixAux.axes_aux hm] at this
    rw [← Inc.inner_eq b hw]
    exact hs

theorem Realizes.slice (hS : SpectrumLaws S) (h : Realizes M S) {b : Mix.Frame a}
    (hm : b.mark = ∅) {l : Mix.Lane a} (hl : l ∈ b.slots) (k : Fin 4) :
    S.Shows ((M.pen b).slice {Mix.mu l k} 0) (row a) := by
  apply hS.slice (h hm)
  rw [MixAux.supp_aux M hm, Finset.singleton_subset_iff]
  exact Inc.mem_muSupp.2 ⟨l, hl, k, rfl⟩

variable [Mix.Linear M]

/-- `realizes_of_lanes`: by induction on the lanes, with the verbatim `joint`. -/
theorem realizes_of_lanes (hS : SpectrumLaws S)
    (h : ∀ l, S.Shows (M.pen ⟨∅, {l}⟩) (row a)) : Realizes M S := by
  classical
  rintro ⟨i, s⟩ hm
  change i = ∅ at hm
  subst hm
  induction s using Finset.induction with
  | empty => exact hS.of_one (MixAux.isOne M)
  | insert l s hl ih =>
    have hd : (Mix.Frame.mk ∅ {l} : Mix.Frame a).Apart ⟨∅, s⟩ := ⟨by
      rw [MixAux.axes_aux rfl, MixAux.axes_aux rfl, Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨l1, hl1, j, rfl⟩ := Inc.mem_muSupp.1 hx
      obtain ⟨m, hm, k, e⟩ := Inc.mem_muSupp.1 hx'
      rw [Finset.mem_singleton] at hl1
      subst hl1
      exact hl ((mu_inj e).1 ▸ hm)⟩
    have e : (Mix.Frame.mk ∅ {l} : Mix.Frame a) ⊔ ⟨∅, s⟩ = ⟨∅, insert l s⟩ := by
      change (⟨∅ ∪ ∅, {l} ∪ s⟩ : Mix.Frame a) = _
      rw [Finset.empty_union, Finset.insert_eq]
    rw [← e]
    exact hS.joint (h l) ih (MixAux.joint M rfl rfl hd) (MixAux.family M rfl)

end

/-- `markerEnergy` from the scoped laws. -/
theorem markerEnergyAt [T.CoreBridge] [Conjectures.Bsd.MegaC14C15.Coh.Coords W]
    {gs : GaugeSpec T.E} {hd : HorizontalData W T.E} {bm : BaseMultSpec T}
    (hneut : ∀ {s A}, MegaC14C15.hmatPD A s → W.Neutral (hd.horiz A))
    (hrank : ∀ {s A}, MegaC14C15.hmatPD A s →
      W.r (hd.horiz A) = MegaC14C15.hmatDet (A.restr s))
    (M : Mix T W a) [Mix.Core M gs hd bm] : Mix.MarkerEnergy M where
  rank {b Q} hq he := by
    have hp : Conjectures.Bsd.MegaC14C15.hmatPD Q b.mark := by
      refine ⟨?_, hq.pd⟩
      have := hq.width
      simpa [Mix.Frame.axes, Mix.Frame.aux, Mix.muSupp, he] using this
    change W.r ((M.pen b).obj Q) = _
    rw [Mix.Core.pen_marker (M := M) (gs := gs) (hd := hd) (bm := bm) hq.valid he]
    exact hrank hp
  neutral {b Q} hq he := by
    have hp : Conjectures.Bsd.MegaC14C15.hmatPD Q b.mark := by
      refine ⟨?_, hq.pd⟩
      have := hq.width
      simpa [Mix.Frame.axes, Mix.Frame.aux, Mix.muSupp, he] using this
    change W.Neutral ((M.pen b).obj Q)
    rw [Mix.Core.pen_marker (M := M) (gs := gs) (hd := hd) (bm := bm) hq.valid he]
    exact hneut hp

/-- The seed, copies and energy are constructed here. The two remaining
    geometric operations are supplied for this tower and these data only. -/
theorem mixedCopies_of_spectrum [T.Laws] [T.Levels] [T.Bridge]
    [dc : MegaC14C15.Coh.Coords W] [dt : W.TorComplete] [ds : W.Scaled]
    {P : GoodSet} [dr : MegaC14C15.Coh.RRegular W P]
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (S : Spectrum T W a) (hS : SpectrumLaws S)
    (sat : MegaC14C15.Coh.IsoSat W W.place)
    (book : Book2Keep.Bookable2 W) (scalar : Nonempty (W.Linear ℂ))
    (rules : AdmissibleRules gs (canonical T)) (center : CenterBounds T a gs)
    (test : TestAdmissible a gs)
    (hneut : ∀ {s A}, MegaC14C15.hmatPD A s → W.Neutral (hd.horiz A))
    (hrank : ∀ {s A}, MegaC14C15.hmatPD A s →
      W.r (hd.horiz A) = MegaC14C15.hmatDet (A.restr s))
    (extend : ∀ A : Mix.Lane a → Pen T W.C, SeedV A →
      ∃ M : Mix T W a, Mix.Core M gs hd (canonical T) ∧ ∀ l, M.pen ⟨∅, {l}⟩ = A l)
    (transfer : ∀ M : Mix T W a, Mix.Core M gs hd (canonical T) →
      Mix.Energy M → MegaC14C15.Coh.IsoSat W W.place → Mix.Transfer M gs) :
    MixedCopies T P a := by
  let : SeedService := seedService
  obtain ⟨A, seed, copies, shows⟩ := SeedService.exists_seed S hS
  obtain ⟨M, core, lanes⟩ := extend A seed
  let : Mix.Core M gs hd (canonical T) := core
  have r : Realizes M S := realizes_of_lanes hS fun l => (lanes l).symm ▸ shows l
  let : Mix.EnergyService := RankLowerIndependentRational.C13Verbatim.energyService
  have en : Mix.Energy M := Mix.EnergyService.build M
    (markerEnergyAt (gs := gs) (hd := hd) (bm := canonical T) hneut hrank M)
    (r.auxEnergy hS)
  exact ⟨W, dc, dt, ds, dr, gs, hd, M, core, en, transfer M core en sat,
    copies_of_lanes copies lanes, sat, book, scalar, rules, center, test⟩

/-- In the split version the comparison and its specialization are
    requested only for equal marker restrictions. -/
theorem mixedCopies_of_split [T.Laws] [T.Levels] [T.Bridge]
    [dc : MegaC14C15.Coh.Coords W] [dt : W.TorComplete] [ds : W.Scaled]
    {P : GoodSet} [dr : MegaC14C15.Coh.RRegular W P]
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (S : Spectrum T W a) (hS : SpectrumLaws S)
    (sat : MegaC14C15.Coh.IsoSat W W.place)
    (book : Book2Keep.Bookable2 W) (scalar : Nonempty (W.Linear ℂ))
    (rules : AdmissibleRules gs (canonical T)) (center : CenterBounds T a gs)
    (test : TestAdmissible a gs)
    (hneut : ∀ {s A}, MegaC14C15.hmatPD A s → W.Neutral (hd.horiz A))
    (hrank : ∀ {s A}, MegaC14C15.hmatPD A s →
      W.r (hd.horiz A) = MegaC14C15.hmatDet (A.restr s))
    (extend : ∀ A : Mix.Lane a → Pen T W.C, SeedV A →
      ∃ M : Mix T W a, Mix.Core M gs hd (canonical T) ∧ ∀ l, M.pen ⟨∅, {l}⟩ = A l)
    (wall : ∀ {b : Mix.Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), Mix.Frame.Row b v →
      0 ≤ r → MegaC14C15.LitMult.Adm gs (r • v.sq)
        (MegaC14C15.LitMult.wall T.E gs .E v P.val r))
    (split : ∀ M : Mix T W a, Mix.Core M gs hd (canonical T) → Mix.Energy M →
      ∀ {b Q}, Mix.Frame.OK b Q → Transport.Split b Q → Transport.TransferAt M gs b Q)
    (compare : ∀ M : Mix T W a, Mix.Core M gs hd (canonical T) → Mix.Energy M →
      MegaC14C15.Coh.IsoSat W W.place → ∀ {b Q R}, Mix.Frame.OK b Q → Mix.Frame.OK b R →
      MegaC14C15.hmatOnSet (↑b.mark) Q = MegaC14C15.hmatOnSet (↑b.mark) R →
      (b.mark = ∅ → Q = R) → ∀ {ι : Type} (m : ι → MegaC14C15.LitMult T.E),
      ∃ c : Transport.Comparison M gs b Q R m, c.RedComm) :
    MixedCopies T P a := by
  apply mixedCopies_of_spectrum gs hd S hS sat book scalar rules center test hneut hrank extend
  intro M hcore hen hsat
  exact Transport.transfer_of_split wall (split M hcore hen) (compare M hcore hen hsat)

end Conjectures.Bsd.SpineP677.Seeding
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/{C03/SpecArrow/Basic,Mix/Comparison,Mix/TransferProof}.
   Both sides of a square with vertical specializable isomorphisms
   specialize together. This also covers the zero fallback in shadow. -/

namespace Conjectures.Bsd.SpineP677.Transport

open SeedC03 SeedC03.Sheet
open LowerMixFixP461RestorationFixed
open ClosureC07LocalTheoryAux
open MegaC14C15 (Mix GaugeSpec LitMult)
open MegaC14C15.Coh.Place (shadow)

section

private theorem reverse_graph {C : Sheet} {f g : C.Arr} {X : C.Ob}
    (he : f.Epi) (hs : f.src = X) (ht : g.src = f.tgt)
    (hl : Arr.comp g f = f.src.id) :
    g.graph = (HasPlus.plus f X.id).map X.id.graph := by
  subst X
  change (g.src.id.pair g).im = (HasPlus.plus f f.src.id).map (f.src.id.pair f.src.id).im
  rw [← SheetAux.im_comp_epi (g := g.src.id.pair g) he ht.symm,
      pair_comp (f := g.src.id) (g := g) rfl, Arr.id_comp (f := f) ht.symm, hl, ← Arr.im_comp,
      arr_plus_pair (f := f.src.id) (g := f.src.id) (h := f) (k := f.src.id) rfl rfl rfl,
      Arr.comp_id (f := f) rfl, Arr.comp_id (f := f.src.id) (X := f.src) rfl]

variable {W : Coh} {v : W.Place} {h : ℝ} {A B C D : W.C.Ob}
  {f g x y : W.G.Arr} {f' x' y' : W.C.Arr}

private theorem toSpec (s : MegaC14C15.Coh.Place.Specializes v h A B f f') :
    v.Specializes h A B f f' := ⟨s.nonneg, s.left, s.right, s.on, s.on', s.graph⟩

private theorem toMega (s : v.Specializes h A B f f') :
    MegaC14C15.Coh.Place.Specializes v h A B f f' :=
  ⟨s.nonneg, s.left, s.right, s.on, s.on', s.graph⟩

private theorem shadow_spec (s : MegaC14C15.Coh.Place.Specializable v h A B f) :
    v.Specializes h A B f (shadow v h A B f) := by
  unfold MegaC14C15.Coh.Place.Specializable at s
  rw [shadow, dite_eq_left s]
  exact toSpec s.choose_spec

variable [W.Strict]

private theorem reverse_spec (e : v.Extended) (s : v.Specializes h A B f f')
    (i : f.Iso) (j : f'.Iso) :
    ∃ (g : W.G.Arr) (g' : W.C.Arr), v.Specializes h B A g g' ∧
      Arr.comp g f = (W.η.ob A).id ∧ Arr.comp f g = (W.η.ob B).id := by
  obtain ⟨g, hg, _, hl, hr⟩ := SheetAux.arr_inv_exists i
  obtain ⟨k, hk, _, kl, _⟩ := SheetAux.arr_inv_exists j
  have u : Arr.On g (W.η.ob B) (W.η.ob A) := ⟨hg.src.trans s.on.tgt, hg.tgt.trans s.on.src⟩
  have w : Arr.On k (v.red h B) (v.red h A) := ⟨hk.src.trans s.on'.tgt, hk.tgt.trans s.on'.src⟩
  refine ⟨g, k, ?_, by rw [hl, s.on.src], by rw [hr, s.on.tgt]⟩
  have one := specializes_id e s.nonneg s.left
  have eq := reverse_graph i.2 s.on.src hg.src hl
  refine specializes_of_ge e s.nonneg s.right s.left u w ?_
  rw [reverse_graph j.2 s.on'.src hk.src kl, ← one.graph]
  exact spec_map_spec (spec_plus s one e) e (dom_graph s.left s.left one.on).le
    (dom_graph s.right s.left u).le eq.ge

theorem shadow_square (e : v.Extended)
    (sx : v.Specializes h A C x x') (sy : v.Specializes h B D y y')
    (ix : x.Iso) (iy : y.Iso) (jx : x'.Iso) (jy : y'.Iso)
    (hf : Arr.On f (W.η.ob A) (W.η.ob B)) (hg : Arr.On g (W.η.ob C) (W.η.ob D))
    (eq : Arr.comp y f = Arr.comp g x) :
    Arr.comp y' (shadow v h A B f) = Arr.comp (shadow v h C D g) x' := by
  by_cases sf : MegaC14C15.Coh.Place.Specializable v h A B f
  · have p := spec_comp sy (shadow_spec sf) e
    rw [eq] at p
    obtain ⟨u, u', su, _, xu⟩ := reverse_spec e sx ix jx
    have q := spec_comp p su e
    rw [Arr.comp_assoc, xu, Arr.comp_id hg.src] at q
    exact spec_unique p (spec_comp (shadow_spec ⟨_, toMega q⟩) sx e)
  · have sg : ¬ MegaC14C15.Coh.Place.Specializable v h C D g := by
      intro sg
      obtain ⟨u, u', su, uy, _⟩ := reverse_spec e sy iy jy
      have q := spec_comp su (spec_comp (shadow_spec sg) sx e) e
      rw [← eq, ← Arr.comp_assoc, uy, Arr.id_comp hf.tgt] at q
      exact sf ⟨_, toMega q⟩
    unfold MegaC14C15.Coh.Place.Specializable at sf sg
    rw [shadow, shadow, dite_eq_right sf, dite_eq_right sg, Arr.comp_zero, Arr.zero_comp,
      sy.on'.tgt, sx.on'.src]

end

variable {a : ℕ} {T : SeedEcTower.Tower} {W : Coh} {M : Mix T W a} {gs : GaugeSpec T.E}

theorem Comparison.redComm [W.Here] {b : Mix.Frame a} {Q R} {ι : Type}
    {m : ι → LitMult T.E} (c : Comparison M gs b Q R m) : c.RedComm := by
  intro p h hh i d hf hm
  have x := c.g_spec hf
  have y := c.f_spec
  exact shadow_square (W.extended (some p)) (shadow_spec (x.specializable _ hh))
    (shadow_spec (y.specializable _ hh)) x.iso y.iso (x.shadow_iso _ hh) (y.shadow_iso _ hh)
    (M.act_typed b (Q-d) Q (m i)) (M.act_typed b (R-d) R (m i)) (c.comm i hf hm)

theorem transfer_of_comparison [MegaC14C15.Coh.Zonal W]
    (wall : ∀ {b : Mix.Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), Mix.Frame.Row b v →
      0 ≤ r → LitMult.Adm gs (r • v.sq) (LitMult.wall T.E gs .E v P.val r))
    (split : ∀ {b Q}, Mix.Frame.OK b Q → Split b Q → TransferAt M gs b Q)
    (compare : ∀ {b Q R}, Mix.Frame.OK b Q → Mix.Frame.OK b R →
      MegaC14C15.hmatOnSet (↑b.mark) Q = MegaC14C15.hmatOnSet (↑b.mark) R →
      (b.mark = ∅ → Q = R) → ∀ {ι : Type} (m : ι → LitMult T.E),
      Nonempty (Comparison M gs b Q R m)) :
    Mix.Transfer M gs := by
  apply transfer_of_split wall split
  intro b Q R hq hr he hem ι m
  obtain ⟨c⟩ := compare hq hr he hem m
  exact ⟨c, c.redComm⟩

end Conjectures.Bsd.SpineP677.Transport
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/{Mix/Comparison,Mix/TransferProof,C03/IsoSat/Defs,C13/BuildMix}.
   Apply saturation to the fitted widths simultaneously. Only the squares
   into the zero width are needed, and no reduced squares are assumed. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport

open Filter SeedC03 SeedC03.Sheet
open SeedEcTower (Tower)
open MegaC14C15 (Mix GaugeSpec LitMult hmatOnSet)
open MegaC14C15.Coh (IsoSat IsoSatParams ApproxSpecIso)
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame

variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a} {gs : GaugeSpec T.E}
variable {b : Mix.Frame a} {Q R : SeedEcTower.HMat ℕ}

theorem fits_zero (hq : b.OK Q) : b.Fits Q 0 := by
  refine ⟨hq, by rwa [sub_zero], ?_⟩
  constructor <;> intro i j h <;> exact (h rfl).elim

theorem fitted_bundles [W.Strict] [Mix.Laws M] [Mix.Energy M]
    (hr : b.OK R) (he : clip Q b.mark = clip R b.mark)
    {d : SeedEcTower.HMat ℕ} (hf : b.Fits Q d) :
    W.Bundle (M.obj b (Q-d)) ∧ W.Bundle (M.obj b (R-d)) ∧
      W.r (M.obj b (Q-d)) = W.r (M.obj b (R-d)) := by
  have ht := fits_of_equal hf hr he
  refine ⟨Mix.Laws.bundle hf.sub, Mix.Laws.bundle ht.sub, ?_⟩
  have eq : clip (Q-d) b.mark = clip (R-d) b.mark := by
    apply SeedEcTower.HMat.ext_apply
    intro i j
    rw [clipApply, clipApply]
    split
    · rename_i h
      have hij := congrArg (fun A : SeedEcTower.HMat ℕ => A i j) he
      simp only [clipApply, if_pos h] at hij
      rw [SeedEcTower.HMat.mat_sub, SeedEcTower.HMat.mat_sub,
        SeedEcTower.QMat.sub_apply, SeedEcTower.QMat.sub_apply, hij]
    · rfl
  rw [Mix.Energy.rank (M := M) hf.sub, Mix.Energy.rank (M := M) ht.sub,
    ← clipRestr (Q-d) b.mark, eq, clipRestr]

theorem comparison_of_approx [W.Here] (sat : IsoSat W W.place)
    (hq : b.OK Q) (hr : b.OK R) (he : clip Q b.mark = clip R b.mark)
    {ι : Type} (m : ι → LitMult T.E) (L : SeedEcTower.HMat ℕ → ℕ → W.G.Cut)
    (approx : ∀ d, b.Fits Q d →
      ApproxSpecIso W W.place (M.obj b (Q-d)) (M.obj b (R-d)) (L d))
    (maps : ∀ i d, b.Fits Q d → LitMult.Adm gs d (m i) →
      ∀ᶠ n in atTop, (HasPlus.plus (M.mult b Q d (m i))
        (M.mult b R d (m i))).map (L d n) ≤ L 0 n) :
    Nonempty (Comparison M gs b Q R m) := by
  classical
  let I := {d : SeedEcTower.HMat ℕ // b.Fits Q d}
  let z : I := ⟨0, fits_zero hq⟩
  let p : IsoSatParams W := {
    ga := Set.range fun u : SeedEcTower.HMat ℕ × SeedEcTower.HMat ℕ × ι => M.mult b u.1 u.2.1 (m u.2.2)
    ga_small := by infer_instance
    ca_small := by infer_instance
    gc_small := by infer_instance }
  obtain ⟨e, out⟩ := sat.realize p (fun d : I => M.obj b (Q-d.val))
    (fun d => M.obj b (R-d.val)) (fun d => L d.val) (fun d => approx d.val d.property)
  refine ⟨hq, hr, he, e z, fun d => if hd : b.Fits Q d then e ⟨d,hd⟩ else e z, ?_, ?_, ?_⟩
  · simpa only [z, sub_zero] using out.specIso z
  · intro d hd
    rw [dite_eq_left hd]
    exact out.specIso ⟨d,hd⟩
  · intro i d hd hm
    rw [dite_eq_left hd]
    apply out.natural ⟨d,hd⟩ z ⟨(Q,d,i),rfl⟩ ⟨(R,d,i),rfl⟩
    · simpa only [z, sub_zero] using! M.act_typed b (Q-d) Q (m i)
    · simpa only [z, sub_zero] using! M.act_typed b (R-d) R (m i)
    · exact maps i d hd hm

theorem transfer_of_approx [MegaC14C15.Coh.Zonal W] (sat : IsoSat W W.place)
    (wall : ∀ {b : Mix.Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), Mix.Frame.Row b v →
      0 ≤ r → LitMult.Adm gs (r • v.sq) (LitMult.wall T.E gs .E v P.val r))
    (split : ∀ {b Q}, Mix.Frame.OK b Q → Split b Q → TransferAt M gs b Q)
    (matchCuts : ∀ {b R}, Mix.Frame.OK b R → ¬ Split b R → b.mark.Nonempty →
      ∀ {ι : Type} (m : ι → LitMult T.E), let Q := clip R b.mark
      ∃ L : SeedEcTower.HMat ℕ → ℕ → W.G.Cut,
        (∀ d, b.Fits Q d → ApproxSpecIso W W.place (M.obj b (Q-d)) (M.obj b (R-d)) (L d)) ∧
        ∀ i d, b.Fits Q d → LitMult.Adm gs d (m i) →
          ∀ᶠ n in atTop, (HasPlus.plus (M.mult b Q d (m i))
            (M.mult b R d (m i))).map (L d n) ≤ L 0 n) :
    Mix.Transfer M gs := by
  rw [transfer_iff]
  intro b R hr
  by_cases h : Split b R
  · exact split hr h
  have hn : b.mark.Nonempty := by
    obtain ⟨u, _, hs, _, hm⟩ := exists_split hr
    exact Finset.nonempty_iff_ne_empty.mpr fun k => h (hm k ▸ hs)
  have hw := clipWidth hr.allowed b.mark
  have hq : b.OK (clip R b.mark) :=
    ⟨hr.valid, widthMono hw b.mark_sub, clipPd hr.pd⟩
  have he := clip_eq hw.on
  have hs : Split b (clip R b.mark) := by
    rw [Split, he, clip_disj hw.on hr.valid.disj, add_zero]
  apply (split hq hs).transport (wall (b := b))
  intro ι m
  obtain ⟨L, aL, ma⟩ := matchCuts hr h hn m
  obtain ⟨c⟩ := comparison_of_approx sat hq hr he m L aL ma
  exact ⟨c, c.redComm⟩

end Conjectures.Bsd.SpineP677.Transport

namespace Conjectures.Bsd.SpineP677.Seeding
open Filter SeedC03 SeedC03.Sheet
open SeedC04 (GoodSet)
open SeedEcTower (Tower)
open TowerUnified (Pen)
open MegaC14C15 (Mix GaugeSpec HorizontalData LitMult)
open MegaC14C15.Coh (ApproxSpecIso)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L

variable {T : Tower} {W : Coh} {a : ℕ}

theorem mixedCopies_of_approx [T.Laws] [T.Levels] [T.Bridge]
    [dc : MegaC14C15.Coh.Coords W] [dt : W.TorComplete] [ds : W.Scaled]
    {P : GoodSet} [dr : MegaC14C15.Coh.RRegular W P]
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (S : Spectrum T W a) (hS : SpectrumLaws S)
    (sat : MegaC14C15.Coh.IsoSat W W.place)
    (book : Book2Keep.Bookable2 W) (scalar : Nonempty (W.Linear ℂ))
    (rules : AdmissibleRules gs (canonical T)) (center : CenterBounds T a gs)
    (test : TestAdmissible a gs)
    (hneut : ∀ {s A}, MegaC14C15.hmatPD A s → W.Neutral (hd.horiz A))
    (hrank : ∀ {s A}, MegaC14C15.hmatPD A s →
      W.r (hd.horiz A) = MegaC14C15.hmatDet (A.restr s))
    (extend : ∀ A : Mix.Lane a → Pen T W.C, SeedV A →
      ∃ M : Mix T W a, Mix.Core M gs hd (canonical T) ∧ ∀ l, M.pen ⟨∅, {l}⟩ = A l)
    (wall : ∀ {b : Mix.Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), Mix.Frame.Row b v →
      0 ≤ r → MegaC14C15.LitMult.Adm gs (r • v.sq)
        (MegaC14C15.LitMult.wall T.E gs .E v P.val r))
    (split : ∀ M : Mix T W a, Mix.Core M gs hd (canonical T) → Mix.Energy M →
      ∀ {b Q}, Mix.Frame.OK b Q → Transport.Split b Q → Transport.TransferAt M gs b Q)
    (matchCuts : ∀ M : Mix T W a, Mix.Core M gs hd (canonical T) → Mix.Energy M →
      ∀ {b R}, Mix.Frame.OK b R → ¬ Transport.Split b R → b.mark.Nonempty →
      ∀ {ι : Type} (m : ι → LitMult T.E), let Q := MegaC14C15.hmatOnSet (↑b.mark) R
      ∃ L : SeedEcTower.HMat ℕ → ℕ → W.G.Cut,
        (∀ d, b.Fits Q d → ApproxSpecIso W W.place (M.obj b (Q-d)) (M.obj b (R-d)) (L d)) ∧
        ∀ i d, b.Fits Q d → LitMult.Adm gs d (m i) →
          ∀ᶠ n in atTop, (HasPlus.plus (M.mult b Q d (m i))
            (M.mult b R d (m i))).map (L d n) ≤ L 0 n) :
    MixedCopies T P a := by
  apply mixedCopies_of_spectrum gs hd S hS sat book scalar rules center test hneut hrank extend
  intro M hcore hen hsat
  exact Transport.transfer_of_approx hsat wall (split M hcore hen) (matchCuts M hcore hen)

end Conjectures.Bsd.SpineP677.Seeding
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C03/SpecArrow/Operations and Mix/TransferSplit.
   The right factor stays at the identity. The graph inclusion uses
   the rectangle and map laws of the given extended place. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport

open SeedC03 SeedC03.Sheet
open ClosureC07LocalTheoryAux
open MegaC14C15.Coh.Place (shadow)

section
variable {S : Sheet} [S.Tensor] {f g : S.Arr} {A B : S.Ob}

private def distR (X Y Z : S.Ob) : S.Arr :=
  (X.fst Y * Z.id).pair (X.snd Y * Z.id)

private theorem distR_on (X Y Z : S.Ob) :
    Arr.On (distR X Y Z) (X.plus Y * Z) ((X * Z).plus (Y * Z)) := by
  constructor
  · rw [distR, src_pair, src_mul, src_fst, Ob.src_id]
  · rw [distR, tgt_pair, tgt_mul, tgt_mul, tgt_fst, tgt_snd, Ob.tgt_id]

private theorem distR_pair (h : f.src = g.src) (Z : S.Ob) :
    Arr.comp (distR f.tgt g.tgt Z) (f.pair g * Z.id) =
      (f * Z.id).pair (g * Z.id) := by
  rw [distR, pair_comp (f := f.tgt.fst g.tgt * Z.id) (g := f.tgt.snd g.tgt * Z.id)
      (by rw [src_mul, src_mul, src_fst, src_snd]),
      ← comp_mul_id rfl, ← comp_mul_id rfl, fst_comp_pair h, snd_comp_pair h]

private theorem graph_tensor [S.Rectangle] (hf : Arr.On f A B) (Z : S.Ob) :
    (f * Z.id).graph = (distR A B Z).map (f.graph * Z.full) := by
  rw [Arr.graph, Arr.graph, ← Ob.im_id Z, ← im_mul, ← Arr.im_comp,
    ← hf.src, ← hf.tgt]
  have e := distR_pair (f := f.src.id) (g := f) rfl Z
  rw [Ob.tgt_id] at e
  rw [e, src_mul, Ob.src_id, id_mul]

private theorem cut_mul_mono [S.Rectangle] {X Y : S.Cut} (u : X ≤ Y) (V : S.Cut) :
    X * V ≤ Y * V :=
  sup_eq_right.mp ((Rectangle.sup_mul X Y V).symm.trans (congrArg (· * V) (sup_of_le_right u)))

end

variable {W : Coh} [W.Strict] {v : W.Place} {h : ℝ} {A B C : W.C.Ob}
  {f : W.G.Arr} {g : W.C.Arr}

private theorem eta_distR (A B C : W.C.Ob) :
    W.η.arr (distR A B C) = distR (W.η.ob A) (W.η.ob B) (W.η.ob C) := by
  rw [distR, arr_pairT W.η (f := A.fst B * C.id) (g := A.snd B * C.id)
    (by rw [src_mul, src_mul, src_fst, src_snd]),
    arr_mulT, arr_mulT, arr_fstT, arr_sndT, arr_idT]
  rfl

private theorem red_distR (hh : 0 ≤ h) (ha : W.Bundle A) (hb : W.Bundle B) (hc : W.Bundle C) :
    v.redArr h (distR A B C) = distR (v.red h A) (v.red h B) C := by
  have prod (u : W.C.Arr) : v.redArr h (u * C.id) = v.redArr h u * C.id :=
    (mul_assoc _ _ _).symm
  rw [distR, redArr_pair v hh (f := A.fst B * C.id) (g := A.snd B * C.id)
    (by rw [tgt_mul, tgt_fst, Ob.tgt_id]; exact W.over.mul ha hc)
    (by rw [tgt_mul, tgt_snd, Ob.tgt_id]; exact W.over.mul hb hc)
    (by rw [src_mul, src_mul, src_fst, src_snd]),
    prod, prod, redArr_fst v hh ha hb, redArr_snd v hh ha hb]
  rfl

private theorem killed_graph_mul (hh : 0 ≤ h) (ha : W.Bundle A) (hb : W.Bundle B)
    (hg : Arr.On g (v.red h A) (v.red h B)) (C : W.C.Ob) :
    g.graph * (v.red h C).full = g.graph * C.full := by
  let q := g.src.id.pair g
  have eq : (v.tape h).id * q = q := by
    apply killed_redArr_eq v (killed_red v hh A) (killed_red v hh (A.plus B))
    rw [red_plus v hh ha hb]
    exact pair_on (by rw [hg.src]; exact id_on _) hg
  have com : q * (v.tape h).id = (v.tape h).id * q :=
    commute_of_apart
      (by rw [Ob.src_id]; exact swap_apart_symm (central_tape v hh _))
      (by rw [Ob.tgt_id]; exact swap_apart_symm (central_tape v hh _))
  change q.im * _ = q.im * _
  rw [Coh.Place.red, full_mul, ← mul_assoc, ← Ob.im_id (v.tape h), ← im_mul, com, eq]

theorem specializes_tensor_id (e : v.Extended) (s : v.Specializes h A B f g) (hc : W.Bundle C) :
    v.Specializes h (A * C) (B * C) (f * (W.η.ob C).id) (g * C.id) := by
  have ha : W.Bundle (A * C) := W.over.mul s.left hc
  have hb : W.Bundle (B * C) := W.over.mul s.right hc
  have ht : Arr.On (f * (W.η.ob C).id) (W.η.ob (A * C)) (W.η.ob (B * C)) :=
    ⟨by rw [src_mul, s.on.src, Ob.src_id, ob_mulT],
      by rw [tgt_mul, s.on.tgt, Ob.tgt_id, ob_mulT]⟩
  have hr : Arr.On (g * C.id) (v.red h (A * C)) (v.red h (B * C)) :=
    ⟨by rw [src_mul, s.on'.src, Ob.src_id, Coh.Place.red, Coh.Place.red, mul_assoc],
      by rw [tgt_mul, s.on'.tgt, Ob.tgt_id, Coh.Place.red, Coh.Place.red, mul_assoc]⟩
  refine specializes_of_ge e s.nonneg ha hb ht hr ?_
  have u := dom_graph s.left s.right s.on
  have w : W.Host C (W.η.ob C).full := ⟨hc, le_rfl⟩
  have uw : W.Host (A.plus B * C) (f.graph * (W.η.ob C).full) :=
    ⟨W.over.mul u.bundle hc, by rw [ob_mulT, full_mul]; exact cut_mul_mono u.le _⟩
  have i := e.map_spec s.nonneg uw (dom_graph ha hb ht) (distR_on A B C)
    (by rw [eta_distR, ← graph_tensor s.on])
  rw [e.spec_mul s.nonneg u w, spec_full e s.nonneg hc,
    show v.spec h (A.plus B) f.graph = g.graph from s.graph,
    killed_graph_mul s.nonneg s.left s.right s.on', red_distR s.nonneg s.left s.right hc,
    ← graph_tensor s.on'] at i
  exact i

theorem shadow_tensor_id (e : v.Extended) (sf : MegaC14C15.Coh.Place.Specializable v h A B f)
    (hc : W.Bundle C) :
    shadow v h (A*C) (B*C) (f * (W.η.ob C).id) = shadow v h A B f * C.id := by
  have s : v.Specializes h A B f (shadow v h A B f) := by
    unfold MegaC14C15.Coh.Place.Specializable at sf
    rw [shadow, dite_eq_left sf]
    have t := sf.choose_spec
    exact ⟨t.nonneg, t.left, t.right, t.on, t.on', t.graph⟩
  have q := specializes_tensor_id e s hc
  have sq : MegaC14C15.Coh.Place.Specializable v h (A*C) (B*C) (f * (W.η.ob C).id) :=
    ⟨_, q.nonneg, q.left, q.right, q.on, q.on', q.graph⟩
  unfold MegaC14C15.Coh.Place.Specializable at sq
  rw [shadow, dite_eq_left sq]
  have t := sq.choose_spec
  exact spec_unique ⟨t.nonneg, t.left, t.right, t.on, t.on', t.graph⟩ q

end Conjectures.Bsd.SpineP677.Transport
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Mix/{Split,TransferSplit,TransferProof}, Cat/Tensor/Rectangle.
   Work only with the fixed gauge. The horizontal hypotheses are needed
   just on frames without auxiliary slots. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport
open SeedC03 (Coh Sheet)
open SeedC03.Sheet
open SeedEcTower (Tower HMat QMat)
open MegaC14C15 (Mix GaugeSpec LitMult CurveGood Zone)
open MegaC14C15.Mix (Frame)
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame
open ClosureC07LocalTheoryAux

variable {a : ℕ} {b : Frame a} {Q d : HMat ℕ}
  {T : Tower} {W : Coh} {M : Mix T W a} {gs : GaugeSpec T.E} {m : LitMult T.E}

def front (b : Frame a) : Frame a := ⟨b.mark, ∅⟩
def rear (b : Frame a) : Frame a := ⟨∅, b.slots⟩

theorem front_rear (b : Frame a) : front b ⊔ rear b = b := by
  apply RankLowerIndependentRational.C13Verbatim.EnergyPort.Frame.ext <;> simp [front, rear]

private theorem front_axes (b : Frame a) : (front b).axes = b.mark := by simp [front]
private theorem rear_axes (b : Frame a) : (rear b).axes = b.aux := by simp [rear, Frame.aux]

theorem front_apart (hv : b.Valid) : (front b).Apart (rear b) :=
  ⟨by rw [front_axes, rear_axes]; exact hv.disj⟩

theorem front_ok (hq : b.OK Q) : (front b).OK (clip Q b.mark) :=
  ⟨hq.valid.mono (le_sup_left.trans_eq (front_rear b)),
    by rw [front_axes]; exact clipWidth hq.allowed _, clipPd hq.pd⟩

theorem rear_ok (hq : b.OK Q) : (rear b).OK (clip Q b.aux) := by
  refine ⟨hq.valid.mono ?_, by rw [rear_axes]; exact clipWidth hq.allowed _, ?_⟩
  · exact le_sup_right.trans_eq (front_rear b)
  · intro z hz hn
    exact (hn (QMat.ext fun i j => hz.eq_zero (Finset.notMem_empty i) j)).elim

theorem clip_sub {s : Finset ℕ} (hd : d.On s) (Q : HMat ℕ) :
    clip (Q-d) s = clip Q s - d := by
  apply HMat.ext_apply
  intro i j
  rw [clipApply, HMat.mat_sub, HMat.mat_sub, QMat.sub_apply, QMat.sub_apply, clipApply]
  split
  · rfl
  · rename_i h
    have z : d i j = 0 := by
      by_contra nz
      exact h ⟨hd.1 nz, hd.2 nz⟩
    rw [z, sub_zero]

theorem front_fits (hf : b.Fits Q d) : (front b).Fits (clip Q b.mark) d :=
  ⟨front_ok hf.ok, by rw [← clip_sub hf.onMark]; exact front_ok hf.sub, hf.onMark⟩

section
variable [W.Strict]

theorem obj_split (M : Mix T W a) [Mix.Laws M] (hs : Split b Q) (hq : b.OK Q) :
    M.obj b Q = M.obj (front b) (clip Q b.mark) * M.obj (rear b) (clip Q b.aux) := by
  have h := Mix.Laws.obj_add (M := M) (front_apart hq.valid) (front_ok hq) (rear_ok hq)
  rw [front_rear, show clip Q b.mark + clip Q b.aux = Q from hs] at h
  exact h

theorem obj_split_sub (M : Mix T W a) [Mix.Laws M] (hs : Split b Q) (hf : b.Fits Q d) :
    M.obj b (Q-d) = M.obj (front b) (clip Q b.mark - d) * M.obj (rear b) (clip Q b.aux) := by
  have h := Mix.Laws.obj_add (M := M) (front_apart hf.ok.valid) (front_fits hf).sub (rear_ok hf.ok)
  have add : clip Q b.mark - d + clip Q b.aux = Q - d :=
    (sub_add_eq_add_sub ..).trans (congrArg (· - d) hs)
  rw [front_rear, add] at h
  exact h

end

section
variable [W.Here] [Mix.Action M gs]

theorem mult_split (M : Mix T W a) [Mix.Action M gs] (unit : LitMult.Adm gs 0 1)
    (hs : Split b Q) (hf : b.Fits Q d) (hm : LitMult.Adm gs d m) :
    M.mult b Q d m = M.mult (front b) (clip Q b.mark) d m *
      (W.η.ob (M.obj (rear b) (clip Q b.aux))).id := by
  have h := Mix.Action.mult_tensor (M := M) (front_apart hf.ok.valid)
    (front_fits hf) (fits_zero (rear_ok hf.ok)) hm unit
  rw [add_zero, mul_one, front_rear, show clip Q b.mark + clip Q b.aux = Q from hs,
    Mix.Action.mult_one (M := M) (gs := gs) (rear_ok hf.ok)] at h
  exact h

theorem redMult_split [Mix.Laws M] (unit : LitMult.Adm gs 0 1)
    {p : Nat.Primes} {h : ℝ} (hs : Split b Q) (hf : b.Fits Q d) (hm : LitMult.Adm gs d m)
    (sp : MegaC14C15.Coh.Place.Specializable (W.place (some p)) h
      (M.obj (front b) (clip Q b.mark-d)) (M.obj (front b) (clip Q b.mark))
      (M.mult (front b) (clip Q b.mark) d m)) :
    M.redMult (W.place (some p)) h b Q d m =
      M.redMult (W.place (some p)) h (front b) (clip Q b.mark) d m *
        (M.obj (rear b) (clip Q b.aux)).id := by
  unfold Mix.redMult
  rw [obj_split_sub M hs hf, obj_split M hs hf.ok, mult_split M unit hs hf hm]
  exact shadow_tensor_id (W.extended (some p)) sp (Mix.Laws.bundle (M := M) (rear_ok hf.ok))

end

section
variable {S : Sheet} [S.Tensor] [S.Rectangle]

private theorem sup_tensor {ι : Type} (t : Finset ι) (U : ι → S.Cut) (V : S.Cut) :
    t.sup U * V = t.sup fun i => U i * V := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty, Rectangle.bot_mul]
  | insert i t h ih => rw [Finset.sup_insert, Rectangle.sup_mul, ih, Finset.sup_insert]

private theorem image_tensor {ι : Type} [Fintype ι] {U : S.Cut} {f : ι → S.Arr}
    (g : S.Arr) (h : U ≤ Finset.univ.sup fun i => (f i).im) :
    U * g.im ≤ Finset.univ.sup fun i => (f i * g).im := by
  have e := (Rectangle.sup_mul U (Finset.univ.sup fun i => (f i).im) g.im).symm.trans
    (congrArg (· * g.im) (sup_of_le_right h))
  have k := sup_eq_right.mp e
  rw [sup_tensor] at k
  simpa only [im_mul] using k

omit [S.Rectangle] in
private theorem mono_tensor {X : S.Ob} {f : S.Arr}
    (hX : X.Flat) (hf : f.Mono) : (f * X.id).Mono := by
  have ex : Exact ((0 : S.Ob).zero f.src) f := ⟨Ob.tgt_zero _ _, by rw [Ob.im_zero, hf]⟩
  have hz : ((0 : S.Ob).zero f.src * X.id).im = ⊥ := by rw [zero_mul_arr, Ob.im_zero]
  exact (hX ex).eq.symm.trans hz

end

section
variable [MegaC14C15.Coh.Zonal W]

private theorem part_tensor {p : Nat.Primes} {h : ℝ} {S : Zone (some p)}
    {A B : W.C.Ob} {f : W.C.Arr} (hh : 0 ≤ h) (onf : f.tgt = (W.place (some p)).red h A) :
    MegaC14C15.Coh.part W S ((W.place (some p)).red h (A * B)) (f * B.id).im =
      MegaC14C15.Coh.part W S ((W.place (some p)).red h A) f.im * B.id.im := by
  have pr := (MegaC14C15.Coh.Zonal.kit (W := W)).left S
    ⟨h, killed_red (W.place (some p)) hh A⟩ B
  have eq : (W.place (some p)).red h (A * B) = (W.place (some p)).red h A * B :=
    (mul_assoc _ _ _).symm
  unfold MegaC14C15.Coh.part MegaC14C15.Coh.project
  rw [eq, pr, ← Arr.im_comp, ← comp_mul_id
    (onf.trans ((MegaC14C15.Coh.Zonal.kit (W := W)).on S _).src.symm), im_mul, Arr.im_comp]

theorem transferAt_split [Mix.Laws M] [Mix.Action M gs]
    (unit : LitMult.Adm gs 0 1)
    (wall : ∀ {b : Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), b.Row v →
      0 ≤ r → LitMult.Adm gs (r • v.sq) (LitMult.wall T.E gs .E v P.val r))
    (marker : ∀ {b Q}, Frame.OK b Q → b.slots = ∅ → TransferAt M gs b Q)
    (specialize : ∀ {p : Nat.Primes} {h : ℝ} {b Q d} {m : LitMult T.E},
      CurveGood T.E p → 0 ≤ h → Frame.Fits b Q d → b.slots = ∅ → LitMult.Adm gs d m →
        MegaC14C15.Coh.Place.Specializable (W.place (some p)) h
          (M.obj b (Q-d)) (M.obj b Q) (M.mult b Q d m))
    (hq : b.OK Q) (hs : Split b Q) : TransferAt M gs b Q := by
  have mark := marker (front_ok hq) rfl
  have eq : clip (clip Q b.mark) (front b).mark = clip Q b.mark :=
    clip_eq (clipWidth hq.allowed b.mark).on
  have red {p : Nat.Primes} {h : ℝ} {d} {m : LitMult T.E}
      (hp : CurveGood T.E p) (hh : 0 ≤ h) (hf : b.Fits Q d) (hm : LitMult.Adm gs d m) :=
    redMult_split (M := M) unit hs hf hm (specialize hp hh (front_fits hf) rfl hm)
  constructor
  · intro ι inst d m e t hf hm he ht le
    rw [mult_split M unit hs hf hm, im_mul]
    have img := mark.im_le (front_fits hf) hm (fun i => front_fits (he i)) ht
      (by change LitMult.ImgLE (clip (clip Q b.mark) (front b).mark) d m e t; rw [eq]; exact le)
    refine (image_tensor _ img).trans (Finset.sup_mono_fun fun i _ => ?_)
    rw [mult_split M unit hs (he i) (ht i)]
  · intro v r P hv hr hf
    rw [Mix.wallMult, mult_split M unit hs hf (wall (b := b) P hv hr)]
    exact mono_tensor (Biexact.flat _) (mark.wall_mono P ⟨hv.integral, hv.cols, hv.ne⟩ hr (front_fits hf))
  · intro p h S ι inst d m e t hp hh hf hm he ht le
    rw [red hp hh hf hm, obj_split M hs hq]
    have onf := Comparison.shadow_on (W := W) (W.place (some p)) h
      (M.obj (front b) (clip Q b.mark-d)) (M.obj (front b) (clip Q b.mark))
      (M.mult (front b) (clip Q b.mark) d m)
    rw [part_tensor (f := M.redMult (W.place (some p)) h (front b) (clip Q b.mark) d m)
      (A := M.obj (front b) (clip Q b.mark)) hh onf.tgt]
    have img := mark.im_le_at (S := S) hp hh (front_fits hf) hm
      (fun i => front_fits (he i)) ht (by
        intro x hx
        change LitMult.ImgLEAt gs x h (clip (clip Q b.mark) (front b).mark) d m e t
        rw [eq]
        exact le x hx)
    refine (image_tensor _ img).trans (Finset.sup_mono_fun fun i _ => ?_)
    rw [red hp hh (he i) (ht i)]
  · intro p h v r P hp hh hv hr hf
    rw [red hp hh hf (wall (b := b) P hv hr)]
    exact mono_tensor (Mix.Laws.bundle (M := M) (rear_ok hq)).flat
      (mark.wall_red_mono P hp hh ⟨hv.integral, hv.cols, hv.ne⟩ hr (front_fits hf))

end
end Conjectures.Bsd.SpineP677.Transport
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C03/{Loc/Coprime,SpecArrow/Places} and Mix/Shorten.
   An archimedean shift in the target of an integral lift can be
   removed at every finite place, for either sign of the cost. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport
open SeedC03 SeedC03.Sheet
open ClosureC07LocalTheoryAux
open LowerMixFixP461RestorationFixed
open MegaC14C15 (Mix GaugeSpec LitMult)

section
variable {W : Coh} [W.Strict] {v w : W.Place} {A B : W.C.Ob} {h t : ℝ}
    {g : W.C.Arr} {f : W.G.Arr}

omit [W.Strict] in
private theorem incoming_on (w : W.Place) (t : ℝ) (B : W.C.Ob) :
    Arr.On (w.incoming t B) (w.shift (-t) B) B := by
  unfold Coh.Place.incoming Coh.Place.shift
  constructor
  · rw [src_mul, (incl_on _ _).src, Ob.src_id]
  · rw [tgt_mul, (incl_on _ _).tgt, Ob.tgt_id, one_mul]

private theorem eta_shift (w : W.Place) (t : ℝ) (B : W.C.Ob) :
    W.η.ob (w.shift t B) = W.η.ob B := by
  rw [Coh.Place.shift, ob_mulT, line_eta, one_mul]

private theorem reduced_incoming_epi (cop : v.Coprime w) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (B : W.C.Ob) : (v.redArr h (w.incoming t B)).Epi := by
  have comm : (v.tape h).id * W.incl (w.line (-t)) 1 =
      W.incl (w.line (-t)) 1 * (v.tape h).id :=
    commute_of_apart (by rw [Ob.src_id]; exact central_tape v hh _)
      (by rw [Ob.tgt_id]; exact central_tape v hh _)
  have re : v.redArr h (w.incoming t B) = w.incoming t (v.red h B) := by
    rw [Coh.Place.redArr, Coh.Place.incoming, ← mul_assoc, comm, mul_assoc,
      Coh.Place.incoming, Coh.Place.red, id_mul]
  have pm (x : W.Place) (k : ℝ) (Z : W.C.Ob) : x.power k 1 * Z.full = x.power k Z := by
    simpa only [one_mul] using (power_mul x k 1 Z).symm
  have e := congrArg (fun U : W.C.Cut => U * (v.red h B).full) (cop hh ht)
  rw [Rectangle.sup_mul, pm, pm, (killed_red v hh B).power, bot_sup_eq, full_one, one_mul] at e
  rw [re, Arr.Epi, (incoming_on w t (v.red h B)).tgt]
  exact e

private theorem reduced_incoming_iso (cop : v.Coprime w) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hb : W.Bundle B) : (v.redArr h (w.incoming t B)).Iso := by
  have epi := reduced_incoming_epi cop hh ht B
  refine ⟨?_, epi⟩
  let q := v.redArr h (w.incoming t B)
  have onq := redArr_on v (h := h) (incoming_on w t B)
  have hs : W.Bundle (w.shift (-t) B) := W.over.mul (line_bundle w _) hb
  have deg : W.d q.src = W.d q.tgt := by
    rw [onq.src, onq.tgt, d_red v hh hs, d_red v hh hb, Coh.r, Coh.r, eta_shift]
  have len := W.charge.map q (le_refl q.src.full)
  rw [Arr.map_full rfl, inf_eq_right.mpr q.ker_le_full, epi_im_full epi] at len
  change W.d q.tgt + W.charge q.ker = W.d q.src at len
  rw [deg] at len
  have z : W.charge q.ker = 0 := add_left_cancel (len.trans (add_zero _).symm)
  have tor : W.Tor q.src := by rw [onq.src]; exact tor_red v hh _
  change q.ker = ⊥
  by_contra ne
  exact (charge_strict_mono_lt (tor_strict tor) q.ker_le_full (bot_lt_iff_ne_bot.mpr ne)).ne
    (W.charge.zero.trans z.symm)

private theorem reverse_identity (e : v.Extended)
    (s : v.Specializes h A B (W.η.ob B).id g) (i : g.Iso) :
    ∃ k, v.Specializes h B A (W.η.ob B).id k := by
  obtain ⟨k, hk, _, left, _⟩ := SheetAux.arr_inv_exists i
  have u : Arr.On k (v.red h B) (v.red h A) :=
    ⟨hk.src.trans s.on'.tgt, hk.tgt.trans s.on'.src⟩
  have onid : Arr.On (W.η.ob B).id (W.η.ob B) (W.η.ob A) := ⟨rfl, s.on.src⟩
  have one := specializes_id e s.nonneg s.left
  refine ⟨k, specializes_of_ge e s.nonneg s.right s.left onid u ?_⟩
  have r := spec_pair s one e
  have z := spec_map_spec r e (le_refl _) (dom_graph s.right s.left onid).le (by
    rw [Arr.map_full r.on.src, Arr.graph, Ob.src_id]
    rw [show W.η.ob A = W.η.ob B from s.on.src.symm])
  rw [spec_full e s.nonneg s.left, Arr.map_full r.on'.src] at z
  rw [Arr.graph, ← SheetAux.im_comp_epi (g := k.src.id.pair k) i.2 hk.src.symm,
    pair_comp (f := k.src.id) (g := k) rfl, Arr.id_comp (f := g) hk.src.symm, left, s.on'.src]
  exact z

private theorem undo_shift (e : v.Extended) (cop : v.Coprime w)
    (hh : 0 ≤ h) (hb : W.Bundle B) (t : ℝ) :
    ∃ g, v.Specializes h (w.shift t B) B (W.η.ob B).id g := by
  rcases le_total t 0 with ht | ht
  · have hp := neg_nonneg.mpr ht
    have z := specializes_arr e hh (W.over.mul (line_bundle w _) hb) hb
      (incoming_on w (-t) B)
    rw [eta_incoming w hp, neg_neg] at z
    exact ⟨_, z⟩
  · have hc : W.Bundle (w.shift t B) := W.over.mul (line_bundle w _) hb
    have he : w.shift (-t) (w.shift t B) = B := by
      rw [Coh.Place.shift, Coh.Place.shift, ← mul_assoc, ← w.add, neg_add_cancel, w.zero, one_mul]
    have hs : W.Bundle (w.shift (-t) (w.shift t B)) := he.symm ▸ hb
    have z := specializes_arr e hh hs hc (incoming_on w t (w.shift t B))
    rw [eta_incoming w ht, he] at z
    obtain ⟨g, hg⟩ := reverse_identity e z (reduced_incoming_iso cop hh ht hc)
    rw [eta_shift] at hg
    exact ⟨g, hg⟩

theorem specializable_of_shift (cop : v.Coprime w) (e : v.Extended) (hh : 0 ≤ h)
    (hb : W.Bundle B) (hf : W.Integral A (w.shift t B) f) :
    MegaC14C15.Coh.Place.Specializable v h A B f := by
  obtain ⟨g, hg⟩ := undo_shift e cop hh hb t
  obtain ⟨k, hk, eq⟩ := hf.lift
  have a := specializes_arr e hh hf.left hf.right hk
  rw [eq] at a
  have z := spec_comp hg a e
  have ft := hf.on.tgt.trans (eta_shift w t B)
  rw [Arr.id_comp ft] at z
  exact ⟨_, z.nonneg, z.left, z.right, z.on, z.on', z.graph⟩

end

variable {T : SeedEcTower.Tower} {W : Coh} [W.Here] {a : ℕ}
    {gs : GaugeSpec T.E} {M : Mix T W a} [Mix.Laws M] [Mix.Action M gs]

theorem spec_mult {p : Nat.Primes} {h : ℝ} {b : Mix.Frame a} {Q d} {m : LitMult T.E}
    (hh : 0 ≤ h) (hf : b.Fits Q d) (hm : LitMult.Adm gs d m) :
    MegaC14C15.Coh.Place.Specializable (W.place (some p)) h
      (M.obj b (Q-d)) (M.obj b Q) (M.mult b Q d m) := by
  obtain ⟨_, hgood⟩ := hm
  exact specializable_of_shift (W.coprime (by simp)) (W.extended (some p)) hh
    (Mix.Laws.bundle (M := M) hf.ok) (Mix.Action.integral (M := M) hf hgood)

end Conjectures.Bsd.SpineP677.Transport
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Mix/{TransferSplit,TransferProof}, C04/Horizontal/Walls
   and C13/BuildMix. All four horizontal estimates below refer to
   the same selected horizontal data as the marker of the core. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport

open SeedC03 (Coh)
open SeedEcTower (Tower HMat)
open MegaC14C15 (Mix GaugeSpec HorizontalData LitMult hmatPD CurveGood Zone)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame

variable {T : Tower} {W : Coh} {a : ℕ} {b : Mix.Frame a} {Q : HMat ℕ}

private theorem marker_pd (hq : b.OK Q) (he : b.slots = ∅) : hmatPD Q b.mark := by
  refine ⟨?_, hq.pd⟩
  simpa [Mix.Frame.axes, Mix.Frame.aux, Mix.muSupp, he] using hq.width

theorem split_of_horizontal [T.Laws] [T.Bridge] [MegaC14C15.Coh.Coords W]
    {M : Mix T W a} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    [Mix.Core M gs hd (canonical T)]
    (wall : ∀ {b : Mix.Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), Mix.Frame.Row b v →
      0 ≤ r → MegaC14C15.LitMult.Adm gs (r • v.sq)
        (MegaC14C15.LitMult.wall T.E gs .E v P.val r))
    (image : ∀ {ι : Type} [Fintype ι] {s} {A d : HMat ℕ} {e : ι → HMat ℕ}
      {m : LitMult T.E} {t : ι → LitMult T.E},
      hmatPD A s → hmatPD (A-d) s → (∀ i, hmatPD (A-e i) s) →
      LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) → LitMult.ImgLE A d m e t →
      (hd.act (A-d) A m).im ≤ Finset.univ.sup fun i => (hd.act (A-e i) A (t i)).im)
    (imageAt : ∀ {ι : Type} [Fintype ι] {p : Nat.Primes} {h} {Z : Zone (some p)}
      {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult T.E} {t : ι → LitMult T.E},
      CurveGood T.E p → 0 ≤ h → hmatPD A s → hmatPD (A-d) s → (∀ i, hmatPD (A-e i) s) →
      LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) →
      (∀ v ∈ Z, LitMult.ImgLEAt gs v h A d m e t) →
      MegaC14C15.Coh.part W Z ((W.place (some p)).red h (hd.horiz A))
        (hd.actAt p h (A-d) A m).im ≤ Finset.univ.sup fun i => (hd.actAt p h (A-e i) A (t i)).im)
    (mono : ∀ {b : Mix.Frame a} {A v r} (P : MegaC14C15.Ec.dyadic T.E),
      hmatPD A b.mark → b.Row v → 0 ≤ r →
        (hd.act A (A + r • v.sq) (LitMult.wall T.E gs .E v P.val r)).Mono)
    (monoAt : ∀ {p : Nat.Primes} {h} {b : Mix.Frame a} {A v r} (P : MegaC14C15.Ec.dyadic T.E),
      CurveGood T.E p → 0 ≤ h → hmatPD A b.mark → b.Row v → 0 ≤ r →
        (hd.actAt p h A (A + r • v.sq) (LitMult.wall T.E gs .E v P.val r)).Mono)
    (hq : b.OK Q) (hs : Split b Q) (rules : AdmissibleRules gs (canonical T)) :
    TransferAt M gs b Q := by
  refine transferAt_split (unitAdm rules) wall ?_ ?_ hq hs
  · intro k R hr he
    have pd := marker_pd hr he
    have mk (U : HMat ℕ) : M.obj k U = hd.horiz U := by
      unfold Mix.obj
      rw [Mix.Core.pen_marker (M := M) (gs := gs) (hd := hd) (bm := canonical T) hr.valid he]
      rfl
    have act {d m} (hf : k.Fits R d) (hm : LitMult.Adm gs d m) :
        M.mult k R d m = hd.act (R-d) R m :=
      Mix.Core.mult_marker (hd := hd) (bm := canonical T) hf he hm
    have actAt (p : Nat.Primes) (h : ℝ) {d m} (hf : k.Fits R d) (hm : LitMult.Adm gs d m) :
        M.redMult (W.place (some p)) h k R d m = hd.actAt p h (R-d) R m := by
      rw [Mix.redMult, act hf hm, mk, mk]
      rfl
    have eq : MegaC14C15.hmatOnSet (↑k.mark) R = R := clip_eq pd.1.on
    constructor
    · intro ι inst d m e t hf hm hu ht le
      rw [eq] at le
      rw [act hf hm]
      refine (image pd (marker_pd hf.sub he)
        (fun i => marker_pd (hu i).sub he) hm ht le).trans (Finset.sup_mono_fun fun i _ => ?_)
      rw [act (hu i) (ht i)]
    · intro v r P hv hpos hf
      rw [Mix.wallMult, act hf (wall (b := k) P hv hpos)]
      simpa only [sub_add_cancel] using mono (b := k) P (marker_pd hf.sub he) hv hpos
    · intro p h Z ι inst d m e t hp hh hf hm hu ht le
      rw [eq] at le
      rw [actAt p h hf hm, mk]
      refine (imageAt hp hh pd (marker_pd hf.sub he)
        (fun i => marker_pd (hu i).sub he) hm ht le).trans (Finset.sup_mono_fun fun i _ => ?_)
      rw [actAt p h (hu i) (ht i)]
    · intro p h v r P hp hh hv hpos hf
      rw [actAt p h hf (wall (b := k) P hv hpos)]
      simpa only [sub_add_cancel] using monoAt (b := k) P hp hh (marker_pd hf.sub he) hv hpos
  · intro p h k R d m _ hh hf _ hm
    exact spec_mult hh hf hm

end Conjectures.Bsd.SpineP677.Transport

namespace Conjectures.Bsd.SpineP677.Seeding
open Filter
open SeedC03 (Coh)
open SeedC03.Sheet
open SeedC04 (GoodSet)
open SeedEcTower (Tower HMat)
open TowerUnified (Pen)
open MegaC14C15 (Mix GaugeSpec HorizontalData LitMult hmatPD CurveGood Zone)
open MegaC14C15.Coh (ApproxSpecIso)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L

variable {T : Tower} {W : Coh} {a : ℕ}

theorem mixedCopies_of_horizontal [T.Laws] [T.Levels] [T.Bridge]
    [dc : MegaC14C15.Coh.Coords W] [dt : W.TorComplete] [ds : W.Scaled]
    {P : GoodSet} [dr : MegaC14C15.Coh.RRegular W P]
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (S : Spectrum T W a) (hS : SpectrumLaws S)
    (sat : MegaC14C15.Coh.IsoSat W W.place)
    (book : Book2Keep.Bookable2 W) (scalar : Nonempty (W.Linear ℂ))
    (rules : AdmissibleRules gs (canonical T)) (center : CenterBounds T a gs)
    (test : TestAdmissible a gs)
    (hneut : ∀ {s A}, MegaC14C15.hmatPD A s → W.Neutral (hd.horiz A))
    (hrank : ∀ {s A}, MegaC14C15.hmatPD A s →
      W.r (hd.horiz A) = MegaC14C15.hmatDet (A.restr s))
    (extend : ∀ A : Mix.Lane a → Pen T W.C, SeedV A →
      ∃ M : Mix T W a, Mix.Core M gs hd (canonical T) ∧ ∀ l, M.pen ⟨∅, {l}⟩ = A l)
    (wall : ∀ {b : Mix.Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), Mix.Frame.Row b v →
      0 ≤ r → MegaC14C15.LitMult.Adm gs (r • v.sq)
        (MegaC14C15.LitMult.wall T.E gs .E v P.val r))
    (image : ∀ {ι : Type} [Fintype ι] {s} {A d : HMat ℕ} {e : ι → HMat ℕ}
      {m : LitMult T.E} {t : ι → LitMult T.E},
      hmatPD A s → hmatPD (A-d) s → (∀ i, hmatPD (A-e i) s) →
      LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) → LitMult.ImgLE A d m e t →
      (hd.act (A-d) A m).im ≤ Finset.univ.sup fun i => (hd.act (A-e i) A (t i)).im)
    (imageAt : ∀ {ι : Type} [Fintype ι] {p : Nat.Primes} {h} {Z : Zone (some p)}
      {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult T.E} {t : ι → LitMult T.E},
      CurveGood T.E p → 0 ≤ h → hmatPD A s → hmatPD (A-d) s → (∀ i, hmatPD (A-e i) s) →
      LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) →
      (∀ v ∈ Z, LitMult.ImgLEAt gs v h A d m e t) →
      MegaC14C15.Coh.part W Z ((W.place (some p)).red h (hd.horiz A))
        (hd.actAt p h (A-d) A m).im ≤ Finset.univ.sup fun i => (hd.actAt p h (A-e i) A (t i)).im)
    (mono : ∀ {b : Mix.Frame a} {A v r} (P : MegaC14C15.Ec.dyadic T.E),
      hmatPD A b.mark → b.Row v → 0 ≤ r →
        (hd.act A (A + r • v.sq) (LitMult.wall T.E gs .E v P.val r)).Mono)
    (monoAt : ∀ {p : Nat.Primes} {h} {b : Mix.Frame a} {A v r} (P : MegaC14C15.Ec.dyadic T.E),
      CurveGood T.E p → 0 ≤ h → hmatPD A b.mark → b.Row v → 0 ≤ r →
        (hd.actAt p h A (A + r • v.sq) (LitMult.wall T.E gs .E v P.val r)).Mono)
    (matchCuts : ∀ M : Mix T W a, Mix.Core M gs hd (canonical T) → Mix.Energy M →
      ∀ {b R}, Mix.Frame.OK b R → ¬ Transport.Split b R → b.mark.Nonempty →
      ∀ {ι : Type} (m : ι → LitMult T.E), let Q := MegaC14C15.hmatOnSet (↑b.mark) R
      ∃ L : SeedEcTower.HMat ℕ → ℕ → W.G.Cut,
        (∀ d, b.Fits Q d → ApproxSpecIso W W.place (M.obj b (Q-d)) (M.obj b (R-d)) (L d)) ∧
        ∀ i d, b.Fits Q d → LitMult.Adm gs d (m i) →
          ∀ᶠ n in atTop, (HasPlus.plus (M.mult b Q d (m i))
            (M.mult b R d (m i))).map (L d n) ≤ L 0 n) :
    MixedCopies T P a := by
  apply mixedCopies_of_approx gs hd S hS sat book scalar rules center test hneut hrank extend wall
  · intro M core _ b Q hq hs
    exact Transport.split_of_horizontal gs hd wall image imageAt mono monoAt hq hs rules
  · exact matchCuts

end Conjectures.Bsd.SpineP677.Seeding
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   The two exported vocabularies for openai/math at
   25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM/EC/Tower and Pencil.
   Restrict the existing tower along the matrix equivalence. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport.Matching

open SeedC03 TowerUnified
open SeedEcTower (Tower)

theorem quad (A : HMat ℕ) (x : QCol ℕ) :
    (HMatEquiv ℕ A).quad (QMatEquiv ℕ Unit x) = A.quad x := by
  rw [SeedEcTower.HMat.quad, hmatEquiv_mat, ← qmatEquiv_adj,
    ← qmatEquiv_mul, ← qmatEquiv_mul]
  rfl

theorem order (A B : HMat ℕ) : HMatEquiv ℕ A ≤ HMatEquiv ℕ B ↔ A ≤ B := by
  rw [SeedEcTower.HMat.le_iff, HMat.le_iff]
  constructor
  · intro h x
    simpa only [quad] using h (QMatEquiv ℕ Unit x)
  · intro h y
    obtain ⟨x, rfl⟩ := (QMatEquiv ℕ Unit).surjective y
    simpa only [quad] using h x

theorem pos (A : HMat ℕ) (s : Finset ℕ) :
    (HMatEquiv ℕ A).PosDefOn s ↔ A.PosDefOn s := by
  constructor
  · intro h x hx hn
    rw [← quad]
    exact h (x := QMatEquiv ℕ Unit x) (fun {_ _} e => hx e)
      (fun e => hn ((QMatEquiv ℕ Unit).injective e))
  · intro h y
    obtain ⟨x,rfl⟩ := (QMatEquiv ℕ Unit).surjective y
    intro hx hn
    rw [quad]
    exact h (x := x) (fun {_ _} e => hx e) (fun e => hn (congrArg (QMatEquiv ℕ Unit) e))

variable {T : Tower}

theorem pencil {u : HMat ℕ} {s t : T.A} (h : (towerInv T).Pencil u s t) :
    T.Pencil (HMatEquiv ℕ u) s t :=
  ⟨h.left, h.right, h.bpf⟩

theorem curve_compat (T : Tower) (i : ℕ) :
    CurveEquiv ((towerInv T).curve i) = T.curve i := by
  rw [SeedC06.Tower.curve, ← colorCurve_equiv, colorEquiv_color, towerInv_E,
    Equiv.apply_symm_apply]

theorem tensor_eq (T : Tower) (A B : HMat ℕ) :
    (towerInv T).tensorMul A B = T.tensorMul (HMatEquiv ℕ A) (HMatEquiv ℕ B) := rfl

set_option maxHeartbeats 380000 in
theorem basic (T : Tower) [T.Laws] : (towerInv T).BasicLaws where
  pts_ext h := T.pts_ext h
  H_zero := T.H_zero
  mul_mem {A B s t} h k := T.mul_mem (W := HMatEquiv ℕ A) (V := HMatEquiv ℕ B) h k
  allowed {A s} hs hn := (hmat_allowed_iff A).mp (T.allowed (W := HMatEquiv ℕ A) (s := s) hs hn)
  pull_mem {P A s} hp hs := by
    change T.pull (QMatEquiv ℕ ℕ P) s ∈ T.H (HMatEquiv ℕ (A.pull P))
    rw [hmatEquiv_pull]
    exact T.pull_mem (W := HMatEquiv ℕ A) (s := s) ((qmat_allowed_iff P).mpr hp) hs
  pull_pts {P p} hp hx := T.pull_pts ((qmat_allowed_iff P).mpr hp) hx
  pull_pull {P Q} hq hp s := T.pull_pull ((qmat_allowed_iff Q).mpr hq)
    ((qmat_allowed_iff P).mpr hp) s
  pull_diagId {A I s} ha hs := by
    change T.pull (QMatEquiv ℕ ℕ (.diagId I)) s = s
    rw [qmatEquiv_diagId]
    exact T.pull_diagId ((hmat_on_iff A I).mpr ha) hs
  sx_mem i := by
    rw [towerInv_H, hmatEquiv_smul_nat, hmatEquiv_diagId]
    exact T.sx_mem i
  sy_mem i := by
    rw [towerInv_H, hmatEquiv_smul_nat, hmatEquiv_diagId]
    exact T.sy_mem i
  sz_mem i := by
    rw [towerInv_H, hmatEquiv_diagId]
    exact T.sz_mem i
  sx_bpf i := T.sx_bpf i
  sy_bpf i := T.sy_bpf i
  s_equation i := by
    have e := T.s_equation i
    rw [← curve_compat T i, curveEquiv_a, curveEquiv_b] at e
    exact e
  pull_coords {P i j} hp he := by
    apply T.pull_coords (i := i) (j := j) ((qmat_allowed_iff P).mpr hp)
    rw [← qmatEquiv_unitRow, ← qmatEquiv_unitRow, ← qmatEquiv_mul, he]
  tensorMul_range {A B I J} ha hb h := by
    rw [tensor_eq]
    exact T.tensorMul_range ((hmat_width_iff A I).mpr ha) ((hmat_width_iff B J).mpr hb) h
  tensorMul_injective {A B I J} ha hb h := by
    rw [tensor_eq]
    exact T.tensorMul_injective ((hmat_width_iff A I).mpr ha) ((hmat_width_iff B J).mpr hb) h

theorem invSub (T : Tower) (A B : HMat ℕ) :
    (towerInv T).H (A-B) = T.H (HMatEquiv ℕ A - HMatEquiv ℕ B) := rfl

theorem kernel [T.Laws] {A B : HMat ℕ} {s t a b : T.A}
    (hp : (towerInv T).Pencil A s t) (ha : a ∈ (towerInv T).H B)
    (hb : b ∈ (towerInv T).H B) (eq : s*b = t*a) :
    ∃ u : T.A, u ∈ (towerInv T).H (B-A) ∧ a = s*u ∧ b = t*u := by
  rw [invSub]
  exact T.pencil_kernel (V := HMatEquiv ℕ B) (W := HMatEquiv ℕ A) (s := s) (t := t)
    (a := a) (b := b) (pencil (T := T) (u := A) (s := s) (t := t) hp) ha hb eq

theorem lift [T.Laws] {A B : HMat ℕ} {s t a : T.A}
    (hp : (towerInv T).Pencil A s t) (h : A.Step) (ha : a ∈ (towerInv T).H B)
    (r : ∃ x : ℝ, 2 < x ∧ x • A ≤ B) :
    ∃ u : T.A, u ∈ (towerInv T).H (B-A) ∧ ∃ v : T.A, v ∈ (towerInv T).H (B-A) ∧ a = s*u + t*v := by
  obtain ⟨q,hq,le⟩ := r
  rw [invSub]
  exact T.pencil_lift (V := HMatEquiv ℕ B) (W := HMatEquiv ℕ A) (s := s) (t := t)
    (a := a) (pencil (T := T) (u := A) (s := s) (t := t) hp) ((hmat_step_iff A).mp h) ha
    ⟨q, hq, (order (q • A) B).mpr le⟩

set_option maxHeartbeats 260000 in
theorem laws (T : Tower) [T.Laws] : (towerInv T).Laws where
  toBasicLaws := basic T
  nonneg {A s} ha hn := (order 0 A).mp (T.nonneg (W := HMatEquiv ℕ A) (s := s) ha hn)
  pull_congr {P Q A s} hp hq hs he := by
    refine T.pull_congr (W := HMatEquiv ℕ A) ((qmat_allowed_iff P).mpr hp)
      ((qmat_allowed_iff Q).mpr hq) hs ?_
    rw [hmatEquiv_mat, ← qmatEquiv_mul, ← qmatEquiv_mul, he]
  exists_pencil {A} h := by
    obtain ⟨s,t,p⟩ := T.exists_pencil ((hmat_step_iff A).mp h)
    exact ⟨s,t,p.left,p.right,p.bpf⟩
  pencil_kernel {A B s t a b} hp ha hb eq :=
    kernel (T := T) (A := A) (B := B) (s := s) (t := t) (a := a) (b := b) hp ha hb eq
  pencil_lift {A B s t a} hp h ha r :=
    lift (T := T) (A := A) (B := B) (s := s) (t := t) (a := a) hp h ha r

/-- The restriction takes each section and each arrow to the very same value. -/
def restrictPen {C : Sheet} (F : Pen T C) : SeedC06.Pen (towerInv T) C where
  supp := F.supp
  dom := HMatEquiv ℕ ⁻¹' F.dom
  obj u := F.obj (HMatEquiv ℕ u)
  map u v x := F.map (HMatEquiv ℕ u) (HMatEquiv ℕ v) x
  map_on u v x := F.map_on (HMatEquiv ℕ u) (HMatEquiv ℕ v) x

set_option maxHeartbeats 300000 in
theorem domainPen {C : Sheet} {F : Pen T C} (h : MegaC14C15.PenExt.Ex F) :
    SeedC06.Pen.Domain F.supp (restrictPen F).dom where
  width {u} hu := (hmat_width_iff u _).mp (h.width (u := HMatEquiv ℕ u) hu)
  upper {u v} hu hv le := h.upper (u := HMatEquiv ℕ u) (v := HMatEquiv ℕ v) hu
    ((hmat_width_iff v F.supp).mpr hv) ((order u v).mpr le)
  lower {u} hu := by
    obtain ⟨q,hq,hd⟩ := h.lower (u := HMatEquiv ℕ u) hu
    refine ⟨q,hq,?_⟩
    rw [← hmatEquiv_diagId] at hd
    exact hd

theorem actPen {C : Sheet} {F : Pen T C} (h : MegaC14C15.PenExt.Ex F) :
    (restrictPen F).Act where
  toWidths := (domainPen h).toWidths
  map_one {u} hu := h.map_one (u := HMatEquiv ℕ u) hu
  map_add {u v s t} hu hv hs ht := by
    rw [invSub] at hs ht
    exact h.map_add (u := HMatEquiv ℕ u) (v := HMatEquiv ℕ v) (s := s) (t := t) hu hv hs ht
  map_comp {u v w s t} hu hv hw hs ht := by
    rw [invSub] at hs ht
    exact h.map_comp (u := HMatEquiv ℕ u) (v := HMatEquiv ℕ v) (w := HMatEquiv ℕ w)
      (s := s) (t := t) hu hv hw hs ht

set_option maxHeartbeats 300000 in
theorem exactPen {C : Sheet} {F : Pen T C} (h : MegaC14C15.PenExt.Ex F) :
    RadcomC11C13.PenExt.Ex (restrictPen F) where
  toDomain := domainPen h
  map_one hu := (actPen h).map_one hu
  map_add hu hv hs ht := (actPen h).map_add hu hv hs ht
  map_comp hu hv hw hs ht := (actPen h).map_comp hu hv hw hs ht
  lexAt {u d s t} hu hd st p := by
    have e := h.lexAt (u := HMatEquiv ℕ u) (d := HMatEquiv ℕ d) (s := s) (t := t) hu ((hmat_on_iff d F.supp).mpr hd)
      ((hmat_step_iff d).mp st) (pencil (T := T) (u := d) (s := s) (t := t) p)
    exact ⟨e.mono,e.exact⟩
  epi {u d s t} hu hd st p := h.epi (u := HMatEquiv ℕ u) (d := HMatEquiv ℕ d) (s := s) (t := t) hu ((hmat_on_iff d F.supp).mpr hd)
    ((hmat_step_iff d).mp st) (pencil (T := T) (u := d) (s := s) (t := t) p)

end Conjectures.Bsd.SpineP677.Transport.Matching
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Mix/Match and C13/MatchDefs. The auxiliary axes are read
   from the mixed frame in the target vocabulary. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport.Matching

open TowerUnified
open SeedC03 (Coh)
open SeedEcTower (Tower HMat)
open MegaC14C15 (Mix)
open RadcomC11C13
open SeedC10C13.C13 (mixedDom)
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame

variable {T : Tower} {W : Coh} {a : ℕ} {b : Mix.Frame a} {Q R : HMat ℕ}

theorem color_axes (hb : b.Valid) (i : ℕ) (hi : i ∈ b.mark ∪ b.aux) :
    SeedC03.color i = .E := by
  apply ColorEquiv.injective
  rw [colorEquiv_color]
  change SeedEcTower.color i = .E
  rcases Finset.mem_union.mp hi with hm | hu
  · exact hb.color_mark _ hm
  · obtain ⟨l,_,h⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact Seeding.lane_color l j

open Classical in
private theorem mask (s : Set ℕ) (A : SeedC03.HMat ℕ) (i j : ℕ) :
    (onSet s A) i j = (if i ∈ s ∧ j ∈ s then A i j else 0) := by
  rfl

theorem frame (hq : b.OK Q) (hr : b.OK R) (he : clip Q b.mark = clip R b.mark)
    (hem : b.mark = ∅ → Q = R) :
    Match.Frame b.mark b.aux ((HMatEquiv ℕ).symm (R-Q)) where
  disjoint := hq.valid.disj
  color := color_axes hq.valid
  width := by
    apply (hmat_width_iff _ _).mp
    rw [Equiv.apply_symm_apply, sub_eq_add_neg]
    exact widthSum hr.width (widthNeg hq.width)
  marker := by
    apply SeedC03.HMat.ext
    apply SeedC03.QMat.ext
    intro i j
    rw [mask]
    split
    · rename_i h
      have eq := congrArg (fun A : HMat ℕ => A i j) he
      have hh : i ∈ b.mark ∧ j ∈ b.mark := h
      rw [clipApply, clipApply, if_pos hh, if_pos hh] at eq
      change (R-Q) i j = 0
      rw [HMat.mat_sub, SeedEcTower.QMat.sub_apply, eq, sub_self]
    · rfl
  markerless h := by
    rw [hem h, sub_self]
    rfl

theorem mem (hb : b.Valid) (u : SeedC03.HMat ℕ) :
    u ∈ mixedDom b.mark b.aux 0 ↔ b.OK (HMatEquiv ℕ u) := by
  rw [SeedC10C13.C13.mem_mixedDom, sub_zero, ← pos, ← hmat_width_iff]
  exact ⟨fun h => ⟨hb,h.1,h.2⟩, fun h => ⟨h.width,h.pd⟩⟩

theorem ok_mem (hq : b.OK Q) :
    (HMatEquiv ℕ).symm Q ∈ mixedDom b.mark b.aux 0 := by
  rw [mem hq.valid, Equiv.apply_symm_apply]
  exact hq

variable (M : Mix T W a) [W.Strict] [M.Laws]

theorem dom (hb : b.Valid) :
    (restrictPen (M.pen b)).dom = mixedDom b.mark b.aux 0 := by
  ext u
  change HMatEquiv ℕ u ∈ (M.pen b).dom ↔ _
  rw [Mix.Laws.dom (M := M) hb, mem hb]
  exact ⟨fun h => ⟨hb, h.1, by simpa only [sub_zero] using h.2⟩, fun h => h.dom⟩

theorem ok_of_mem (hb : b.Valid) {u : SeedC03.HMat ℕ}
    (hu : u ∈ (restrictPen (M.pen b)).dom) : b.OK (HMatEquiv ℕ u) :=
  (mem hb u).mp ((dom M hb).subset hu)

theorem input [M.Energy] (hb : b.Valid) :
    Match.Input b.mark b.aux (restrictPen (M.pen b)) where
  toEx := exactPen (Mix.Laws.ex (M := M) hb)
  supp := Mix.Laws.supp (M := M) hb
  dom := dom M hb
  bun := by
    intro u hu
    exact Mix.Laws.bundle (M := M) (ok_of_mem M hb hu)
  rank := by
    refine ⟨1, fun q hq => ?_⟩
    have ok := (mem hb _).mp (StepComparison.basePos hq)
    change W.r (M.obj b (HMatEquiv ℕ ((q : ℝ) • SeedC03.HMat.diagId b.mark))) = _
    rw [Mix.Energy.rank (M := M) ok, hmatEquiv_smul_real, hmatEquiv_diagId]
    change (( (q : ℝ) • HMat.diagId b.mark).restr b.mark).det = _
    rw [HMat.smul_restr, HMat.restr_diagId, HMat.det_smul,
      HMat.det_one, abs_of_pos (by exact_mod_cast hq : 0 < (q : ℝ))]
    simp

end Conjectures.Bsd.SpineP677.Transport.Matching
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   For openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C13/Match/Comparison. On a short exact sequence of bundles,
   right exactness gives the kernel of the second reduced map. Strict
   charge on the first reduced object detects the remaining kernel. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport.Matching

open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR
open ClosureC07LocalTheoryAux
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame

variable {W : Coh} [W.Strict] {v : W.Place} {h : ℝ}
    {f g : W.C.Arr} {A B : W.C.Ob}

private theorem commute (p : 0 ≤ h) (f : W.C.Arr) :
    v.redArr h f = f * (v.tape h).id :=
  commute_of_apart (f := (v.tape h).id) (g := f)
    (by rw [Ob.src_id]; exact central_tape v p _)
    (by rw [Ob.tgt_id]; exact central_tape v p _)

private theorem charge_mono (hf : W.Tor f.src)
    (hx : Exact f g) (he : g.Epi) (e : W.d f.tgt = W.d f.src + W.d g.tgt) :
    f.Mono := by
  have ea := W.charge.map f (le_refl _)
  have eb := W.charge.map g (le_refl _)
  have ka : f.ker ≤ f.src.full := f.ker_le_full
  have kb : g.ker ≤ g.src.full := g.ker_le_full
  change W.charge f.im + W.charge (f.src.full ⊓ f.ker) = W.d f.src at ea
  change W.charge g.im + W.charge (g.src.full ⊓ g.ker) = W.d g.src at eb
  rw [inf_eq_right.mpr ka, hx.eq] at ea
  rw [inf_eq_right.mpr kb, he, ← hx.mid] at eb
  change W.d g.tgt + W.charge g.ker = W.d f.tgt at eb
  change f.ker = ⊥
  by_contra ne
  have z := charge_pos ka (tor_cut hf ka) ne
  linarith

theorem red_exact (v : W.Place) (p : 0 ≤ h) (hs : ShortExact f g)
    (ha : W.Bundle f.src) (hb : W.Bundle f.tgt) (hc : W.Bundle g.tgt) :
    ShortExact (v.redArr h f) (v.redArr h g) := by
  have he : (v.redArr h g).Epi := by
    rw [commute p]
    exact RightExact.epi _ hs.epi
  have hx : Exact (v.redArr h f) (v.redArr h g) := by
    rw [commute p, commute p]
    exact RightExact.exact _ hs.toExact hs.epi
  refine ⟨hx, charge_mono ?_ hx he ?_, he⟩
  · rw [src_redArr]
    exact tor_red v p _
  · rw [tgt_redArr, src_redArr, tgt_redArr, d_red v p ha, d_red v p hb, d_red v p hc,
      radd hs, mul_add]

theorem red_add (v : W.Place) (h : ℝ) (par : f.Par g) :
    v.redArr h (f+g) = v.redArr h f + v.redArr h g :=
  mul_add_arr (v.tape h).id par

theorem red_copair (v : W.Place) (p : 0 ≤ h)
    (ha : W.Bundle f.src) (hb : W.Bundle g.src) (he : f.tgt = g.tgt) :
    v.redArr h (f.copair g) = (v.redArr h f).copair (v.redArr h g) := by
  unfold Arr.copair
  rw [red_add v h (show (Arr.comp f (f.src.fst g.src)).Par
    (Arr.comp g (f.src.snd g.src)) from ⟨rfl,he⟩),
    redArr_comp v h (tgt_fst _ _), redArr_comp v h (tgt_snd _ _),
    redArr_fst v p ha hb, redArr_snd v p ha hb, src_redArr, src_redArr]

theorem spec_image (ev : v.Extended) (p : 0 ≤ h) (ha : W.Bundle A) (hb : W.Bundle B)
    (hf : Arr.On f A B) (hm : (W.η.arr f).Mono) (hm' : (v.redArr h f).Mono) :
    v.spec h B (W.η.arr f).im = (v.redArr h f).im := by
  have s := specializes_arr ev p ha hb hf
  have hy : W.Host B (W.η.arr f).im := ⟨hb, s.on.tgt ▸ (W.η.arr f).im_le_full⟩
  symm
  refine eq_of_charge_red v p (ev.spec_le p hy) (spec_im_le s ev) ?_
  rw [ev.charge_spec p hy, d_im s.on'.src hm', d_red v p ha, Arr.len_im,
    Arr.Mono.len_eq hm, s.on.src]
  exact le_rfl

end Conjectures.Bsd.SpineP677.Transport.Matching
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C13/Match/Comparison via ClosureC13MatchService. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport.Matching
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR RadcomC11C13 RadcomC11C13.Match
open SeedC06 SeedC10C13.C13
open ClosureC07KernelAux
open Filter Set Topology
open scoped Classical Quaternion
open StepComparison (twist nullFrame MixedPencil monoIm basePos)
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame (sendExact)

abbrev Plan (T : Tower) (m u : Finset ℕ) (D : HMat ℕ) := StepComparison.Plan T m u D

/- Comparison relations and naturality. -/

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}

namespace Plan
variable (P : Plan T m u D) {F G : Pen T C} {ℓ : C.LocLen} {n : ℕ}

include P in
theorem shiftMem (hq : Q ∈ mixedDom m u t) : Q+D ∈ mixedDom m u t :=
  twist hq P.frame.width (nullFrame P.frame)

def span (F : Pen T C) (Q : HMat ℕ) (n : ℕ) : C.Arr :=
  (F.map (Q - P.R n) Q (P.s n)).pair (F.map (Q - P.R n) (Q+D) (P.t n))

theorem spanOn (F : Pen T C) (Q n) :
    (P.span F Q n).On (F.obj (Q-P.R n)) ((F.obj Q).plus (F.obj (Q+D))) :=
  pair_on (F.map_on ..) (F.map_on ..)

theorem smem (Q) (n) : P.s n ∈ T.H (Q - (Q - P.R n)) := by simpa using (P.left n).mem

theorem tmem (Q) (n) : P.t n ∈ T.H (Q+D - (Q - P.R n)) := by
  rw [add_sub_right_comm, sub_sub_cancel]
  exact (P.right n).mem

theorem spanFst (F : Pen T C) (Q n) :
    ((F.obj Q).fst (F.obj (Q+D))).comp (P.span F Q n) =
    F.map (Q - P.R n) Q (P.s n) := by
  simpa only [span,Pen.tgt_map] using
    fst_comp_pair (f := F.map (Q-P.R n) Q (P.s n)) (g := F.map (Q-P.R n) (Q+D) (P.t n))
      (by simp [Pen.src_map])

theorem spanSnd (F : Pen T C) (Q n) :
    ((F.obj Q).snd (F.obj (Q+D))).comp (P.span F Q n) =
    F.map (Q - P.R n) (Q+D) (P.t n) := by
  simpa only [span,Pen.tgt_map] using
    snd_comp_pair (f := F.map (Q-P.R n) Q (P.s n)) (g := F.map (Q-P.R n) (Q+D) (P.t n))
      (by simp [Pen.src_map])

theorem spanShift (F : Pen T C) (d Q n) :
    P.span (F.shift d) Q n = P.span F (Q+d) n := by
  unfold span Pen.shift Pen.slice
  simp only
  rw [add_sub_right_comm Q, add_right_comm Q d]

theorem natural {a} (hf : F.Hom G a) (hq : Q ∈ F.dom ∩ G.dom)
    (hd : Q+D ∈ F.dom ∩ G.dom) (hn : Q - P.R n ∈ F.dom ∩ G.dom) :
    (HasPlus.plus (a Q) (a (Q+D))).map (P.span F Q n).im ≤ (P.span G Q n).im := by
  have h : (HasPlus.plus (a Q) (a (Q+D))).comp (P.span F Q n) =
      (P.span G Q n).comp (a (Q - P.R n)) := by
    unfold span
    rw [arr_plus_pair,pair_comp,hf.natural hn hq (P.smem ..),hf.natural hn hd (P.tmem ..)] <;> simp [Pen.src_map,Pen.tgt_map,(hf.on hq).src,(hf.on hd).src]
  rw [← Arr.im_comp,h,Arr.im_comp]
  exact Arr.map_le_im ..
end Plan
end

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}

namespace Plan
variable (P : Plan T m u D) {F G : Pen T C} {ℓ : C.LocLen} {n : ℕ}

variable [T.Laws] (H : MixedPencil m u F ℓ)
include P H

theorem same (hq : Q ∈ mixedDom m u 0) :
    ℓ.obj (F.obj Q) = ℓ.obj (F.obj (Q+D)) :=
  H.grow.control.shift hq P.frame.disjoint P.frame.width (nullFrame P.frame)

theorem converge (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ.obj (F.obj (Q-P.R n))) atTop (𝓝 (ℓ.obj (F.obj Q))) :=
  H.grow.control.limit P hq

variable [ℓ.Strict]

theorem firstMono (hn : Q - P.R n ∈ mixedDom m u 0) :
    (F.map (Q - P.R n) Q (P.s n)).Mono := by
  simpa using (P.left n).mono H (H.dom.symm.subset hn)

theorem mono (hn : Q - P.R n ∈ mixedDom m u 0) : (P.span F Q n).Mono :=
  mono_pair_left (P.firstMono H hn) (by simp [Pen.src_map])

theorem length (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ (P.span F Q n).im) atTop (𝓝 (ℓ.obj (F.obj Q))) := by
  refine (P.converge H hq).congr' ?_
  filter_upwards [P.lower hq] with n hn
  rw [← (P.spanOn F Q n).src]
  exact (monoIm (by rw [(P.spanOn F Q n).src]; exact H.loc (H.dom.symm.subset hn))
    (P.mono H hn)).symm

theorem fst (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ (((F.obj Q).fst (F.obj (Q+D))).map (P.span F Q n).im))
      atTop (𝓝 (ℓ.obj (F.obj Q))) := by
  refine (P.converge H hq).congr' ?_
  filter_upwards [P.lower hq] with n hn
  rw [← Arr.im_comp,spanFst]
  simpa only [Pen.src_map] using
    (monoIm (ℓ := ℓ) (by simpa only [Pen.src_map] using H.loc (H.dom.symm.subset hn)) (P.firstMono H hn)).symm

theorem snd (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ (((F.obj Q).snd (F.obj (Q+D))).map (P.span F Q n).im))
      atTop (𝓝 (ℓ.obj (F.obj (Q+D)))) := by
  rw [← P.same H hq]
  refine (P.converge H hq).congr' ?_
  filter_upwards [P.lower hq] with n hn
  rw [← Arr.im_comp,spanSnd]
  have hm := (P.right n).mono H (H.dom.symm.subset hn)
  rw [← add_assoc,sub_add_cancel] at hm
  simpa only [Pen.src_map] using
    (monoIm (ℓ := ℓ) (by simpa only [Pen.src_map] using H.loc (H.dom.symm.subset hn)) hm).symm
end Plan
end

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}


namespace Plan
variable (P : Plan T m u D)
structure Square (P : Plan T m u D) (F G : Pen T C) (Q R : HMat ℕ) (a b : C.Arr) : Prop where
  left : a.On (F.obj Q) (G.obj R)
  right : b.On (F.obj (Q+D)) (G.obj (R+D))
  map : ∀ᶠ n in atTop, (HasPlus.plus a b).map (P.span F Q n).im ≤ (P.span G R n).im

variable {F G : Pen T C} (hf : F.dom = mixedDom m u 0) (hg : G.dom = mixedDom m u 0)
    (hq : Q ∈ mixedDom m u 0) {a : HMat ℕ → C.Arr}
include hf hg hq

theorem square (ha : F.Hom G a) : P.Square F G Q Q (a Q) (a (Q+D)) := by
  have mem {B} (hb : B ∈ mixedDom m u 0) : B ∈ F.dom ∩ G.dom :=
    ⟨hf.symm.subset hb, hg.symm.subset hb⟩
  have hd := P.shiftMem hq
  refine ⟨ha.on (mem hq), ha.on (mem hd), ?_⟩
  filter_upwards [P.lower hq] with n hn
  exact P.natural ha (mem hq) (mem hd) (mem hn)

theorem squareShift (hs : G.supp = m ∪ u) {d} (hr : Q+d ∈ mixedDom m u 0)
    (ha : F.Hom (G.shift d) a) : P.Square F G Q (Q+d) (a Q) (a (Q+D)) := by
  have mem {B} (hb : B ∈ mixedDom m u 0) (hb' : B+d ∈ mixedDom m u 0) :
      B ∈ F.dom ∩ (G.shift d).dom :=
    ⟨hf.symm.subset hb, by rw [hs]; exact hb.1, hg.symm.subset hb'⟩
  have hi := mem hq hr
  have hj := mem (P.shiftMem hq) (by rw [add_right_comm]; exact P.shiftMem hr)
  refine ⟨ha.on hi, by rw [add_right_comm]; exact ha.on hj, ?_⟩
  filter_upwards [P.lower hq, P.lower hr] with n hn hn'
  rw [← P.spanShift]
  exact P.natural ha hi hj (mem hn (by rw [sub_add_eq_add_sub]; exact hn'))

end Plan
end

end Conjectures.Bsd.SpineP677.Transport.Matching
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C13/Match/Comparison via ClosureC13MatchService. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport.Matching
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR RadcomC11C13 RadcomC11C13.Match
open SeedC06 SeedC10C13.C13
open Filter Set Topology
open scoped Classical Quaternion
open StepComparison (MixedPencil basePos more)
open ClosureC07LocalTheoryAux
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame (sendExact)

/- Local length of a charge, from RADCOM/Cat via
   ClosureC08OptimizerTheory.M04_CatExtra, restricted to the used lemmas. -/
namespace LocalCharge
variable {C : Sheet} {q : C.Charge} {U V : C.Cut}

theorem strict_bot (q : C.Charge) : q.Strict ⊥ :=
  fun _ _ _ hy h => (not_lt_bot (h.trans_le hy)).elim

namespace Strict

theorem of_le (h : q.Strict V) (le : U ≤ V) : q.Strict U :=
  StrictMonoOn.mono h (Iic_subset_Iic.mpr le)

theorem mono_lt (h : q.Strict U) {x y : C.Cut} (hy : y ≤ U) (hxy : x < y) :
    q x < q y :=
  h (hxy.le.trans hy) hy hxy

theorem mono_le (h : q.Strict U) {x y : C.Cut} (hy : y ≤ U) (hxy : x ≤ y) :
    q x ≤ q y :=
  StrictMonoOn.monotoneOn h (hxy.trans hy) hy hxy

theorem of_strictMonoOn (h : q.Strict U) (le : U ≤ V)
    (h' : StrictMonoOn q (Icc U V)) : q.Strict V := by
  intro x hx y hy hxy
  rw [← add_lt_add_iff_right (q U), ← q.val x, ← q.val y]
  have hxs : x ⊔ U ∈ Icc U V := ⟨le_sup_right, sup_le hx le⟩
  have hys : y ⊔ U ∈ Icc U V := ⟨le_sup_right, sup_le hy le⟩
  rcases (show x ⊓ U ≤ y ⊓ U from inf_le_inf_right _ hxy.le).eq_or_lt with eq|lt
  · rw [eq]
    exact add_lt_add_right (h' hxs hys (sup_lt_sup_of_lt_of_inf_le_inf hxy eq.ge)) _
  · exact add_lt_add_of_lt_of_le (mono_lt h inf_le_right lt)
      (h'.monotoneOn hxs hys (sup_le_sup_right hxy.le U))

theorem sup (hu : q.Strict U) (hv : q.Strict V) : q.Strict (U ⊔ V) := by
  apply of_strictMonoOn hv le_sup_right
  intro x hx y hy hxy
  rw [← add_lt_add_iff_left (q U), ← q.val U x, ← q.val U y,
      show U ⊔ x = U ⊔ V from le_antisymm (sup_le le_sup_left hx.2) (sup_le_sup le_rfl hx.1),
      show U ⊔ y = U ⊔ V from le_antisymm (sup_le le_sup_left hy.2) (sup_le_sup le_rfl hy.1)]
  exact add_lt_add_left (mono_lt hu inf_le_left (inf_strictMonoOn_Icc_sup hx hy hxy)) _

theorem map (hU : q.Strict U) (f : C.Arr) : q.Strict (f.map U) := by
  intro x hx y hy hxy
  rw [← add_lt_add_iff_right (q (U ⊓ f.ker))]
  have heq (z) (hz : z ≤ f.map U) : q z + q (U ⊓ f.ker) = q (U ⊓ f.comap z) := by
    have h := q.map f (inf_le_right.trans (f.comap_le_full z) (a := U ⊓ f.comap z))
    rwa [f.map_inf_comap, inf_eq_right.mpr hz, inf_assoc, inf_eq_right.mpr (f.ker_le_comap _)] at h
  rw [heq x hx, heq y hy]
  apply mono_lt hU inf_le_left
  refine lt_of_le_of_ne (inf_le_inf le_rfl (f.comap_mono hxy.le)) (fun e => hxy.ne ?_)
  have e' := congrArg f.map e
  rwa [f.map_inf_comap, f.map_inf_comap, inf_eq_right.mpr hx, inf_eq_right.mpr hy] at e'

theorem comap_of_ker (hU : q.Strict U) {f : C.Arr} (hf : q.Strict f.ker) :
    q.Strict (f.comap U) := by
  apply of_strictMonoOn hf (f.ker_le_comap _)
  intro x hx y hy hxy
  have hx' := hx.2.trans (f.comap_le_full U)
  have hy' := hy.2.trans (f.comap_le_full U)
  rw [← q.map f hx', ← q.map f hy', inf_eq_right.mpr hx.1, inf_eq_right.mpr hy.1]
  apply add_lt_add_left
  apply mono_lt hU ((Arr.map_le_iff_le_comap hy').mpr hy.2)
  refine lt_of_le_of_ne (f.map_mono hxy.le) (fun e => hxy.ne ?_)
  have e' := congrArg f.comap e
  rwa [Arr.comap_map_of_le hx.1 hx', Arr.comap_map_of_le hy.1 hy'] at e'

theorem comap (hU : q.Strict U) {f : C.Arr} (hf : f.Mono) : q.Strict (f.comap U) :=
  comap_of_ker hU (hf.symm ▸ strict_bot q)

end Strict

 
def loc (q : C.Charge) : C.LocLen where
  eval := q
  Local := q.Strict
  local_bot := strict_bot q
  local_mono := Strict.of_le
  local_sup := Strict.sup
  local_map _ := fun h => Strict.map h _
  local_comap _ := fun hf h => Strict.comap h hf
  zero := q.zero
  mono h := Strict.mono_le h le_rfl
  val _ _ := q.val _ _
  map f _ _ := q.map f

instance : (loc q).Strict := ⟨fun h => Strict.mono_lt (q := q) h le_rfl⟩

end LocalCharge

/- Exactness on the generic fiber and each reduction. -/

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}


variable [W.Strict] {F : Pen T W.C} (H : Input m u F)
include H

omit [W.Strict] in
theorem short {a d : HMat ℕ} {s t : T.A}
    (ha : a ∈ F.dom) (ho : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t) :
    ShortExact (F.col a d s t) (F.row a d s t) :=
  ⟨(H.lexAt ha ho hd hp).exact,(H.lexAt ha ho hd hp).mono,H.epi ha ho hd hp⟩

theorem genShort {a d : HMat ℕ} {s t : T.A}
    (ha : a ∈ F.dom) (ho : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t) :
    ShortExact ((PenExt.gen F).col a d s t) ((PenExt.gen F).row a d s t) := by
  have h := sendExact W.η (short H ha ho hd hp)
  rw [Pen.col,Pen.row,arr_pairT W.η,arr_copairT W.η,arr_negT W.η] at h
  · exact h
  all_goals simp [Pen.src_map, Pen.tgt_map]

theorem generic : MixedPencil m u (PenExt.gen F) (Length.loc W.G) where
  supp := H.supp
  dom := H.dom
  loc := fun _ _ => trivial
  law := H.rank
  exact := by
    refine { toDomain := H.toDomain, map_one := ?_, map_add := ?_, map_comp := ?_, lexAt := ?_, epi := ?_ }
    · intro a ha
      change W.η.arr (F.map a a 1) = _
      rw [H.map_one ha,arr_idT W.η]
      rfl
    · intro a b s t ha hb hs ht
      change W.η.arr (F.map a b (s+t)) = _
      rw [H.map_add ha hb hs ht,arr_addT W.η]
      · rfl
      · exact ⟨by simp [Pen.src_map],by simp [Pen.tgt_map]⟩
    · intro a b c s t ha hb hc hs ht
      change _ = W.η.arr (F.map a c (t*s))
      rw [← H.map_comp ha hb hc hs ht,arr_compT W.η]
      · rfl
      · simp [Pen.src_map, Pen.tgt_map]
    · intro a d s t ha ho hd hp
      have h := genShort H ha ho hd hp
      exact ⟨h.mono,h.toExact⟩
    · intro a d s t ha ho hd hp
      exact (genShort H ha ho hd hp).epi
end

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}


variable [W.Strict] {F : Pen T W.C} (H : Input m u F)
include H

theorem redShort (v : W.Place) {h : ℝ} (p : 0 ≤ h) {a d : HMat ℕ} {s t : T.A}
    (ha : a ∈ F.dom) (ho : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t) :
    ShortExact ((PenExt.red F v h).col a d s t) ((PenExt.red F v h).row a d s t) := by
  have hb := more H.toLex ha ho hd
  have hc := more H.toLex hb ho hd
  have hB := H.bun hb
  have hC := H.bun hc
  have k := red_exact v p (short H ha ho hd hp)
    (by rw [Pen.col,src_pair,Pen.src_map]; exact H.bun ha)
    (by rw [Pen.col,tgt_pair,Pen.tgt_map,Pen.tgt_map]; exact bundle_plus hB hB)
    (by rw [Pen.row,tgt_copair,Arr.tgt_neg,Pen.tgt_map];exact hC)
  rw [Pen.col,Pen.row,redArr_pair v p,red_copair v p,redArr_neg] at k
  · exact k
  all_goals simp [Pen.src_map, Pen.tgt_map, hB]

theorem reduced (v : W.Place) {h : ℝ} (ph : 0 ≤ h) :
    MixedPencil m u (PenExt.red F v h) (LocalCharge.loc W.charge) where
  supp := H.supp
  dom := H.dom
  loc := fun _ _ => tor_strict (tor_red v ph _)
  law := by
    obtain ⟨c,hc⟩ := H.rank
    refine ⟨v.weight*h*c,fun q hq => ?_⟩
    change W.d (v.red h (F.obj _)) = _
    rw [d_red v ph (H.bun (H.dom.symm.subset (basePos hq))),hc q hq, ← mul_assoc]
  exact := by
    refine { toDomain := H.toDomain, map_one := ?_, map_add := ?_, map_comp := ?_, lexAt := ?_, epi := ?_ }
    · intro a ha
      change v.redArr h (F.map a a 1) = _
      rw [H.map_one ha,redArr_id]
      rfl
    · intro a b s t ha hb hs ht
      change v.redArr h (F.map a b (s+t)) = _
      rw [H.map_add ha hb hs ht,red_add]
      · rfl
      · exact ⟨by simp [Pen.src_map],by simp [Pen.tgt_map]⟩
    · intro a b c s t ha hb hc hs ht
      change _ = v.redArr h (F.map a c (t*s))
      rw [← H.map_comp ha hb hc hs ht,redArr_comp]
      · rfl
      · simp [Pen.src_map, Pen.tgt_map]
    · intro a d s t ha ho hd hp
      have h := redShort H v ph ha ho hd hp
      exact ⟨h.mono,h.toExact⟩
    · intro a d s t ha ho hd hp
      exact (redShort H v ph ha ho hd hp).epi
end

/- Specialization commutes with taking the image of each span. -/

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}


variable [W.Strict] {F : Pen T W.C} (H : Input m u F)
include H

omit [W.Strict] in
theorem bundle (hq : Q ∈ mixedDom m u 0) : W.Bundle (F.obj Q) :=
  H.bun (H.dom.symm.subset hq)

variable [T.Laws] (P : Plan T m u D)

theorem specialize (hq : Q ∈ mixedDom m u 0) (v : W.Place) (ev : v.Extended) {h : ℝ} (p : 0 ≤ h) :
    ∀ᶠ n in atTop,
      v.spec h (HasPlus.plus (F.obj Q) (F.obj (Q+D))) (P.span (PenExt.gen F) Q n).im =
        (P.span (PenExt.red F v h) Q n).im := by
  filter_upwards [P.lower hq] with n hn
  have a := bundle H hn
  have b := bundle H hq
  have c := bundle H (P.shiftMem hq)
  have eta : W.η.arr (P.span F Q n) = P.span (PenExt.gen F) Q n := by
    unfold Plan.span
    rw [arr_pairT W.η]
    · rfl
    · simp [Pen.src_map]
  have rho : v.redArr h (P.span F Q n) = P.span (PenExt.red F v h) Q n := by
    unfold Plan.span
    rw [redArr_pair v p]
    · rfl
    all_goals simp [Pen.src_map,Pen.tgt_map,b,c]
  have mono : (v.redArr h (P.span F Q n)).Mono := by
    rw [rho]
    exact P.mono (reduced H v p) hn
  have gm : (W.η.arr (P.span F Q n)).Mono := by
    rw [eta]
    exact P.mono (generic H) hn
  have e := spec_image ev p a (bundle_plus b c) (P.spanOn F Q n) gm mono
  rw [eta,rho] at e
  exact e
end

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}


variable [W.Strict] {F : Pen T W.C} (H : Input m u F)
include H

variable [T.Laws] (P : Plan T m u D)

theorem approximate (hq : Q ∈ mixedDom m u 0) (vs : α → W.Place)
    (ev : ∀ i, (vs i).Extended) :
    MegaC14C15.Coh.ApproxSpecIso W vs (F.obj Q) (F.obj (Q+D)) (fun n => (P.span (PenExt.gen F) Q n).im) where
  left := bundle H hq
  right := bundle H (P.shiftMem hq)
  rk := P.same (generic H) hq
  host := Eventually.of_forall fun n => by
    refine ⟨bundle_plus (bundle H hq) (bundle H (P.shiftMem hq)), ?_⟩
    rw [ob_plusT W.η]
    have le := (P.span (PenExt.gen F) Q n).im_le_full
    rw [(P.spanOn (PenExt.gen F) Q n).tgt] at le
    exact le
  length := P.length (generic H) hq
  fst := P.fst (generic H) hq
  snd := P.snd (generic H) hq
  red_fst k _ p := by
    refine (P.fst (reduced H (vs k) p) hq).congr' ?_
    filter_upwards [specialize H P hq (vs k) (ev k) p] with n e
    rw [← e]
    rfl
  red_snd k _ p := by
    refine (P.snd (reduced H (vs k) p) hq).congr' ?_
    filter_upwards [specialize H P hq (vs k) (ev k) p] with n e
    rw [← e]
    rfl
end

end Conjectures.Bsd.SpineP677.Transport.Matching
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Mix/Comparison and Mix/Match. Use one plan for every fitted
   width. Translation by the width gives the square at width zero. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport.Matching

open Filter TowerUnified
open SeedC03 (Coh)
open SeedC03.Sheet
open SeedEcTower (Tower HMat)
open MegaC14C15 (Mix GaugeSpec LitMult)
open MegaC14C15.Coh (ApproxSpecIso IsoSat)
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame

variable {T : Tower} {W : Coh} {a : ℕ} {b : Mix.Frame a} {Q R : HMat ℕ}
    {gs : GaugeSpec T.E} (M : Mix T W a) [W.Here] [M.Laws] [Mix.Action M gs]

set_option maxHeartbeats 500000 in
theorem multHom (hb : b.Valid) {d : SeedC03.HMat ℕ} (hd : (HMatEquiv ℕ d).On b.mark)
    {m : LitMult T.E} (hm : LitMult.Adm gs (HMatEquiv ℕ d) m) :
    (RadcomC11C13.PenExt.gen (restrictPen (M.pen b))).Hom
      ((RadcomC11C13.PenExt.gen (restrictPen (M.pen b))).shift d)
      (fun u => M.mult b (HMatEquiv ℕ u + HMatEquiv ℕ d) (HMatEquiv ℕ d) m) where
  on {u} _ := by
    rw [Mix.mult, add_sub_cancel_right]
    exact M.act_typed b (HMatEquiv ℕ u) (HMatEquiv ℕ u + HMatEquiv ℕ d) m
  natural {u v s} hu hv hs := by
    have h : b.Fits (HMatEquiv ℕ u + HMatEquiv ℕ d) (HMatEquiv ℕ d) :=
      ⟨ok_of_mem M hb (u := u+d) hu.2.2, by rw [add_sub_cancel_right]; exact ok_of_mem M hb hu.1, hd⟩
    have k : b.Fits (HMatEquiv ℕ v + HMatEquiv ℕ d) (HMatEquiv ℕ d) :=
      ⟨ok_of_mem M hb (u := v+d) hv.2.2, by rw [add_sub_cancel_right]; exact ok_of_mem M hb hv.1, hd⟩
    rw [invSub] at hs
    have z := Mix.Action.mult_natural (M := M) h k hm (s := s)
      (by rw [add_sub_add_right_eq_sub]; exact hs)
    rw [add_sub_cancel_right, add_sub_cancel_right] at z
    exact z

private theorem translate (Q R d : HMat ℕ) :
    (HMatEquiv ℕ).symm (Q-d) + (HMatEquiv ℕ).symm (R-Q) = (HMatEquiv ℕ).symm (R-d) := by
  apply (HMatEquiv ℕ).injective
  rw [hmatEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  abel

private theorem restore (Q d : HMat ℕ) :
    (HMatEquiv ℕ).symm (Q-d) + (HMatEquiv ℕ).symm d = (HMatEquiv ℕ).symm Q := by
  apply (HMatEquiv ℕ).injective
  rw [hmatEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    sub_add_cancel]

variable [T.Laws] [M.Energy]

set_option maxHeartbeats 650000 in
theorem cuts (hq : b.OK Q) (hr : b.OK R) (he : clip Q b.mark = clip R b.mark)
    (hem : b.mark = ∅ → Q = R) {ι : Type} (m : ι → LitMult T.E) :
    ∃ L : HMat ℕ → ℕ → W.G.Cut,
      (∀ d, b.Fits Q d → ApproxSpecIso W W.place (M.obj b (Q-d)) (M.obj b (R-d)) (L d)) ∧
      ∀ i d, b.Fits Q d → LitMult.Adm gs d (m i) →
        ∀ᶠ n in atTop, (HasPlus.plus (M.mult b Q d (m i))
          (M.mult b R d (m i))).map (L d n) ≤ L 0 n := by
  let _ : (towerInv T).Laws := laws T
  obtain ⟨P⟩ := StepComparison.makePlan (towerInv T) (frame hq hr he hem)
  let F := restrictPen (M.pen b)
  let G := RadcomC11C13.PenExt.gen F
  have H := input M hq.valid
  refine ⟨fun d n => (Plan.span P G ((HMatEquiv ℕ).symm (Q-d)) n).im, ?_, ?_⟩
  · intro d hf
    have z := approximate H P (ok_mem hf.sub) W.place W.extended
    rw [translate] at z
    simpa only [restrictPen, Equiv.apply_symm_apply] using! z
  · intro i d hf hm
    have hd : (HMatEquiv ℕ ((HMatEquiv ℕ).symm d)).On b.mark := by
      rw [Equiv.apply_symm_apply]
      exact hf.onMark
    have ha := multHom M hq.valid hd (m := m i) (gs := gs)
      (by rw [Equiv.apply_symm_apply]; exact hm)
    have z := Plan.squareShift P (F := G) (G := G) H.dom H.dom (ok_mem hf.sub) H.supp
      (d := (HMatEquiv ℕ).symm d) (by rw [restore]; exact ok_mem hq) ha
    have out := z.map
    rw [translate, restore] at out
    simpa only [Equiv.apply_symm_apply, sub_add_cancel, sub_zero] using! out

theorem comparison (sat : IsoSat W W.place) (hq : b.OK Q) (hr : b.OK R)
    (he : clip Q b.mark = clip R b.mark) (hem : b.mark = ∅ → Q = R)
    {ι : Type} (m : ι → LitMult T.E) : Nonempty (Comparison M gs b Q R m) := by
  obtain ⟨L,ap,mp⟩ := cuts (gs := gs) M hq hr he hem m
  exact comparison_of_approx sat hq hr he m L ap mp

end Conjectures.Bsd.SpineP677.Transport.Matching
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Mix/TransferProof and C13/BuildMix. The same core provides
   the two pencils and all literal maps used in the comparison. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Transport
open Filter
open SeedC03 (Coh)
open SeedC03.Sheet
open SeedEcTower (Tower HMat)
open MegaC14C15 (Mix GaugeSpec LitMult)
open MegaC14C15.Coh (ApproxSpecIso IsoSat)
open RankLowerIndependentRational.C13Verbatim.EnergyPort.ExactFrame

variable {T : Tower} {W : Coh} {a : ℕ} [T.Laws]

section
variable [W.Here]
    {gs : GaugeSpec T.E} {M : Mix T W a} [M.Laws] [Mix.Action M gs] [M.Energy]

theorem markerCuts {b : Mix.Frame a} {R : HMat ℕ} (hr : b.OK R)
    (hn : b.mark.Nonempty) {ι : Type} (m : ι → LitMult T.E) :
    let Q := clip R b.mark
    ∃ L : HMat ℕ → ℕ → W.G.Cut,
      (∀ d, b.Fits Q d → ApproxSpecIso W W.place (M.obj b (Q-d)) (M.obj b (R-d)) (L d)) ∧
      ∀ i d, b.Fits Q d → LitMult.Adm gs d (m i) →
        ∀ᶠ n in atTop, (HasPlus.plus (M.mult b Q d (m i))
          (M.mult b R d (m i))).map (L d n) ≤ L 0 n := by
  have hw := clipWidth hr.allowed b.mark
  have hq : b.OK (clip R b.mark) :=
    ⟨hr.valid, widthMono hw b.mark_sub, clipPd hr.pd⟩
  exact Matching.cuts M hq hr (clip_eq hw.on) (fun h => (hn.ne_empty h).elim) m

end

variable [MegaC14C15.Coh.Zonal W] {gs : GaugeSpec T.E} {M : Mix T W a}
    [M.Laws] [Mix.Action M gs] [M.Energy]

theorem transfer_of_split_and_saturation (sat : IsoSat W W.place)
    (wall : ∀ {b : Mix.Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), Mix.Frame.Row b v →
      0 ≤ r → LitMult.Adm gs (r • v.sq) (LitMult.wall T.E gs .E v P.val r))
    (split : ∀ {b Q}, Mix.Frame.OK b Q → Split b Q → TransferAt M gs b Q) :
    Mix.Transfer M gs := by
  apply transfer_of_approx sat wall split
  intro b R hr _ hn ι m
  exact markerCuts hr hn m

end Conjectures.Bsd.SpineP677.Transport

namespace Conjectures.Bsd.SpineP677.Seeding
open Filter
open SeedC03 (Coh)
open SeedC03.Sheet
open SeedC04 (GoodSet)
open SeedEcTower (Tower HMat)
open TowerUnified (Pen)
open MegaC14C15 (Mix GaugeSpec HorizontalData LitMult hmatPD CurveGood Zone)
open MegaC14C15.Coh (ApproxSpecIso)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L

variable {T : Tower} {W : Coh} {a : ℕ}

theorem mixedCopies_of_horizontal_estimates [T.Laws] [T.Levels] [T.Bridge]
    [dc : MegaC14C15.Coh.Coords W] [dt : W.TorComplete] [ds : W.Scaled]
    {P : GoodSet} [dr : MegaC14C15.Coh.RRegular W P]
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (S : Spectrum T W a) (hS : SpectrumLaws S)
    (sat : MegaC14C15.Coh.IsoSat W W.place)
    (book : Book2Keep.Bookable2 W) (scalar : Nonempty (W.Linear ℂ))
    (rules : AdmissibleRules gs (canonical T)) (center : CenterBounds T a gs)
    (test : TestAdmissible a gs)
    (hneut : ∀ {s A}, MegaC14C15.hmatPD A s → W.Neutral (hd.horiz A))
    (hrank : ∀ {s A}, MegaC14C15.hmatPD A s →
      W.r (hd.horiz A) = MegaC14C15.hmatDet (A.restr s))
    (extend : ∀ A : Mix.Lane a → Pen T W.C, SeedV A →
      ∃ M : Mix T W a, Mix.Core M gs hd (canonical T) ∧ ∀ l, M.pen ⟨∅, {l}⟩ = A l)
    (wall : ∀ {b : Mix.Frame a} {v r} (P : MegaC14C15.Ec.dyadic T.E), Mix.Frame.Row b v →
      0 ≤ r → MegaC14C15.LitMult.Adm gs (r • v.sq)
        (MegaC14C15.LitMult.wall T.E gs .E v P.val r))
    (image : ∀ {ι : Type} [Fintype ι] {s} {A d : HMat ℕ} {e : ι → HMat ℕ}
      {m : LitMult T.E} {t : ι → LitMult T.E},
      hmatPD A s → hmatPD (A-d) s → (∀ i, hmatPD (A-e i) s) →
      LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) → LitMult.ImgLE A d m e t →
      (hd.act (A-d) A m).im ≤ Finset.univ.sup fun i => (hd.act (A-e i) A (t i)).im)
    (imageAt : ∀ {ι : Type} [Fintype ι] {p : Nat.Primes} {h} {Z : Zone (some p)}
      {s} {A d : HMat ℕ} {e : ι → HMat ℕ} {m : LitMult T.E} {t : ι → LitMult T.E},
      CurveGood T.E p → 0 ≤ h → hmatPD A s → hmatPD (A-d) s → (∀ i, hmatPD (A-e i) s) →
      LitMult.Adm gs d m → (∀ i, LitMult.Adm gs (e i) (t i)) →
      (∀ v ∈ Z, LitMult.ImgLEAt gs v h A d m e t) →
      MegaC14C15.Coh.part W Z ((W.place (some p)).red h (hd.horiz A))
        (hd.actAt p h (A-d) A m).im ≤ Finset.univ.sup fun i => (hd.actAt p h (A-e i) A (t i)).im)
    (mono : ∀ {b : Mix.Frame a} {A v r} (P : MegaC14C15.Ec.dyadic T.E),
      hmatPD A b.mark → b.Row v → 0 ≤ r →
        (hd.act A (A + r • v.sq) (LitMult.wall T.E gs .E v P.val r)).Mono)
    (monoAt : ∀ {p : Nat.Primes} {h} {b : Mix.Frame a} {A v r} (P : MegaC14C15.Ec.dyadic T.E),
      CurveGood T.E p → 0 ≤ h → hmatPD A b.mark → b.Row v → 0 ≤ r →
        (hd.actAt p h A (A + r • v.sq) (LitMult.wall T.E gs .E v P.val r)).Mono) :
    MixedCopies T P a := by
  apply mixedCopies_of_horizontal gs hd S hS sat book scalar rules center test hneut hrank
    extend wall image imageAt mono monoAt
  intro M core en b R hr _ hn ι m
  exact Transport.markerCuts hr hn m

end Conjectures.Bsd.SpineP677.Seeding
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/Hub/Spine and C15/StageProof, using the p709 fixed gauge interfaces. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.P709

open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Rotation PhaseRF)
open SeedEcTower (Tower)
open RadcomC06Faithful (Monster RRegular)
open RadcomC08Spine (HasTapes rotor)
open RadcomMegaC07C08 (Coords cohN curveTr)
open MegaC14C15 (GaugeSpec HorizontalData Mix)
open MegaC14C15.Mix
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open RankLowerIndependentRational

/-- No choice of a second mix or a second gauge is needed for restoration. -/
def JointAt {T : Tower} [T.Bridge] {W : Coh} [MegaC14C15.Coh.Coords W]
    (Ps : GoodSet) {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E)
    (M : Mix T W a) : Prop :=
  Core M gs hd (canonical T) ∧ Energy M ∧ Transfer M gs ∧ Copies M ∧
  MegaC14C15.C15.Final T W Ps a ∧ AdmissibleRules gs (canonical T) ∧
  CenterBounds T a gs ∧ TestAdmissible a gs ∧ LowerMixFixV1.RestoresAt gs M

def Joint (T : Tower) [T.Bridge] (Ps : GoodSet) (a : ℕ) : Prop :=
  ∃ (W : Coh) (_ : MegaC14C15.Coh.Coords W) (_ : W.TorComplete) (_ : W.Scaled)
    (_ : MegaC14C15.Coh.RRegular W Ps)
    (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (M : Mix T W a),
    JointAt Ps gs hd M

variable {T : Tower} {W : Coh} {Ps : GoodSet} {a : ℕ}

theorem jointAt [T.Laws] [T.Bridge] [MegaC14C15.Coh.Coords W]
    {gs : GaugeSpec T.E} {hd : HorizontalData W T.E} {M : Mix T W a}
    (core : Core M gs hd (canonical T)) (en : Energy M) (tr : Transfer M gs)
    (copies : Copies M) (cfg : MegaC14C15.C15.Final T W Ps a)
    (rules : AdmissibleRules gs (canonical T)) (center : CenterBounds T a gs)
    (test : TestAdmissible a gs) : JointAt Ps gs hd M := by
  letI : Core M gs hd (canonical T) := core
  letI : Energy M := en
  exact ⟨core, en, tr, copies, cfg, rules, center, test, MixStage.restored cfg.scalars⟩

theorem Joint.mixedCopies [T.Bridge] (joint : Joint T Ps a) : MixedCopies T Ps a := by
  obtain ⟨D, dc, dt, ds, dr, gs, hd, M, core, en, tr, copies, cfg, rules, center, test, _⟩ :=
    joint
  exact ⟨D, dc, dt, ds, dr, gs, hd, M, core, en, tr, copies, cfg.sat, cfg.book,
    cfg.scalars, rules, center, test⟩

theorem finalOfInput [T.Bridge] [Coords W] [RRegular W Ps]
    {Y : TowerUnified.Tests T (cohN W)} {K : ℝ}
    (input : C07InputFixed Ps Y K) (ha : 0 < a)
    {D : Coh} [MegaC14C15.Coh.Coords D]
    (sat : MegaC14C15.Coh.IsoSat D D.place) (book : Book2Keep.Bookable2 D)
    (scalars : Nonempty (D.Linear ℂ)) : MegaC14C15.C15.Final T D Ps a :=
  ⟨ha, sat, book, scalars, fun {p} hp => input.primes .E p hp,
    fun {p} hp => input.primes .M p hp⟩

theorem jointOfMixedCopies [T.Laws] [T.Bridge] [Coords W] [RRegular W Ps]
    {Y : TowerUnified.Tests T (cohN W)} {K : ℝ}
    (input : C07InputFixed Ps Y K) (ha : 0 < a) (mix : MixedCopies T Ps a) :
    Joint T Ps a := by
  obtain ⟨D, dc, dt, ds, dr, gs, hd, M, core, en, tr, copies, sat, book, scalars,
    rules, center, test⟩ := mix
  exact ⟨D, dc, dt, ds, dr, gs, hd, M, jointAt core en tr copies
    (finalOfInput input ha sat book scalars) rules center test⟩

/-- Parameterize only the result of the p709 room statement. In particular Ps
    is selected before the room, and both colours stay on that set. -/
def ForRooms (goal : ∀ (T : Tower) [T.Bridge], GoodSet → ℕ → Prop) : Prop :=
  ∀ [EvalTheory] [UPTheory] (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
    ∀ (W : Coh) [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
      (P : GoodSet) [RRegular W P] (Y : TowerUnified.Tests T (cohN W)) (K : ℝ),
      Book2Keep.Bookable2 W → (∃ d, SeedC04.Sep.CatSep d (cohN W)) → C07InputFixed P Y K →
      ∀ (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
        G.Full → R.Haar → R.Trace (curveTr T.E) → F.Ready R → F.fam.ρ = 1 →
        FixedAllDet Y K R → HasTapes (rotor R) →
        ∀ r : C10.Room W G a, r.Φ = (rotor R).action → r.Good → goal T P a

theorem calibration_iff_joint : CalibrationTask ↔ ForRooms Joint := by
  constructor
  · intro cal ev up T laws levels bridge a ha W coords dense trimmed monster tor scaled P reg
      Y K book sep input G R F full haar trace ready unit fixed tapes r same good
    exact jointOfMixedCopies input ha (@cal ev up T laws levels bridge a ha W coords dense
      trimmed monster tor scaled P reg Y K book sep input G R F full haar trace ready unit
      fixed tapes r same good)
  · intro build ev up T laws levels bridge a ha W coords dense trimmed monster tor scaled P reg
      Y K book sep input G R F full haar trace ready unit fixed tapes r same good
    exact Joint.mixedCopies (@build ev up T laws levels bridge a ha W coords dense trimmed
      monster tor scaled P reg Y K book sep input G R F full haar trace ready unit fixed
      tapes r same good)

end Conjectures.Bsd.SpineP677.P709
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RankCircuits/Place/Basic and RADCOM/EC/Metric/Kappa.
   The common denominator works at every finite place simultaneously.
   The archimedean bound uses all embeddings of a single number field. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Gauge
open SeedC03 (RP NF Abs Sector)
open SeedC03.RankCircuits (Cp)
open SeedEcTower (KB)
open MegaC14C15 (kCost archLoss)
open scoped SeedC03.RankCircuits

theorem cost_mul (r : RP) (n m : ℕ) : kCost r (n*m) = kCost r n * kCost r m := by
  cases r <;> simp [kCost, norm_mul, mul_comm]

theorem cost_ge_one (r : RP) {n : ℕ} (hn : 0 < n) : 1 ≤ kCost r n := by
  cases r with
  | none =>
    change (1 : ℝ) ≤ n
    exact_mod_cast hn
  | some p =>
    change 1 ≤ ‖(n : ℚ_[p.val])‖⁻¹
    rw [one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne'))]
    simpa using Padic.norm_int_le_one (p := p.val) n

theorem cost_dvd (r : RP) {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    kCost r n ≤ kCost r m := by
  obtain ⟨k, rfl⟩ := h
  rw [cost_mul]
  exact le_mul_of_one_le_right
    (zero_le_one.trans (cost_ge_one r (Nat.pos_of_mul_pos_right hm)))
    (cost_ge_one r (Nat.pos_of_mul_pos_left hm))

private theorem integral_le {p : Nat.Primes} (v : Abs (some p)) {x : KB}
    (hx : IsIntegral ℤ x) : v.abs x ≤ 1 := by
  obtain ⟨σ, eq⟩ := v.isEmb
  rw [eq]
  have h : IsIntegral (PadicComplexInt p.val) (σ x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) σ (Subsingleton.elim ..) hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  change ‖(σ x : Cp p)‖ ≤ 1
  rw [← hy, PadicComplex.norm_eq_norm]
  exact Valued.toNormedField.norm_le_one_iff.mpr y.2

theorem ultrametric {p : Nat.Primes} (v : Abs (some p)) (x y : KB) :
    v.abs (x - y) ≤ max (v.abs x) (v.abs y) := by
  obtain ⟨σ, eq⟩ := v.isEmb
  rw [eq, eq, eq, map_sub, sub_eq_add_neg]
  simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max (σ x : Cp p) (-σ y)

private theorem bound_finite (x : KB) :
    ∃ n : ℕ, 0 < n ∧ ∀ p (v : Abs (some p)), v.abs x ≤ kCost (some p) n := by
  have ha := (IsFractionRing.isAlgebraic_iff ℤ ℚ KB).mpr
    (Algebra.IsIntegral.isIntegral (R := ℚ) x).isAlgebraic
  obtain ⟨z, hz, hi⟩ := ha.exists_integral_multiple
  rw [zsmul_eq_mul] at hi
  refine ⟨z.natAbs, Int.natAbs_pos.mpr hz, fun p v => ?_⟩
  have le := integral_le v hi
  rw [map_mul] at le
  have hn : v.abs z = ‖(z.natAbs : ℚ_[p.val])‖ := by
    obtain ⟨σ, eq⟩ := v.isEmb
    rw [eq, map_intCast]
    have norm : ‖(z : Cp p)‖ = ‖(z : ℚ_[p.val])‖ := by
      simpa using norm_algebraMap (Cp p) (z : ℚ_[p.val])
    change ‖(z : Cp p)‖ = _
    rw [norm]
    cases z <;> simp
    rw [← neg_add_rev, norm_neg]
  change v.abs x ≤ ‖(z.natAbs : ℚ_[p.val])‖⁻¹
  rw [← hn, ← one_div, le_div_iff₀ (v.abs.pos (Int.cast_ne_zero.mpr hz)), mul_comm]
  exact le

theorem uniform_cost (x : KB) :
    ∃ n : ℕ, 0 < n ∧ ∀ r (v : Abs r), v.abs x ≤ kCost r n := by
  obtain ⟨d, hd, fin⟩ := bound_finite x
  obtain ⟨F, hx⟩ := NF.exists_mem x
  let y : F := ⟨x, hx⟩
  obtain ⟨u, hu⟩ := Finite.exists_max fun v : Sector F none => v.abs y
  obtain ⟨m, hm⟩ := exists_nat_gt (u.abs y)
  have hpos : 0 < m := by exact_mod_cast (lt_of_le_of_lt (u.abs.nonneg _) hm)
  refine ⟨d * m, Nat.mul_pos hd hpos, ?_⟩
  rintro (_ | p) v
  · have ub : v.abs x ≤ kCost none m := (hu (v.restr F)).trans hm.le
    exact ub.trans (cost_dvd _ (Nat.mul_pos hd hpos) (dvd_mul_left m d))
  · exact (fin p v).trans (cost_dvd _ (Nat.mul_pos hd hpos) (dvd_mul_right d m))

end Conjectures.Bsd.SpineP677.Gauge
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/LitMult/Basic and EC/Tower/BridgeAPI.
   Arithmetic of the literal sequences at the origin gauge of W32.
   On a cofinal family of levels the canonical numerator at the
   origin is constant. The nonarchimedean estimate uses a single
   common denominator, even for differences of two sequences. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.Gauge
open Filter
open SeedC03 (RP NF Abs)
open SeedEcTower (KB HMat Tower Curve divFilter)
open SeedEcTower.AG (Line LR)
open MegaC14C15 (LitMult archLoss kCost)
open MegaC14C15.Ec (world dLine)
open MegaC14C15.LitMult (Adm Good LineLE)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open scoped Classical

variable {E : Curve} {A B : HMat ℕ} {s t : LitMult E}

private theorem estimate {r : RP} {v : Abs r} {f : (world E).Fn} {b : ℝ}
    {L : Line (world E)} (h : LineLE (origin E) L v f b) :
    v.abs (atO f) ≤ b :=
  (le_max_left _ _).trans (h (R := LR.self KB) 0)

private theorem estimate_of {r : RP} {v : Abs r} {f : (world E).Fn} {b : ℝ}
    {L : Line (world E)} (h : v.abs (atO f) ≤ b) (hb : 1 ≤ b) :
    LineLE (origin E) L v f b := by
  intro R x
  change max (v.abs (atO f)) (if f x = 0 then (0:ℝ) else 1) ≤ b
  apply max_le h
  split
  · exact zero_le_one.trans hb
  · exact hb

private theorem price_ge_one {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    (D : ℕ) (r : RP) :
    1 ≤ kCost r n * archLoss r (Real.exp (c * (D : ℝ)^2)) := by
  apply one_le_mul_of_one_le_of_one_le (cost_ge_one r hn)
  cases r with
  | some p => exact le_rfl
  | none => exact Real.one_le_exp_iff.mpr (mul_nonneg hc (sq_nonneg _))

theorem origin_of_constant {x : KB} (ha : A.Allowed)
    (hm : ∀ᶠ D in divFilter, s D ∈ (dLine E D A).sects)
    (he : ∀ᶠ D in divFilter, atO (s D) = x) : Good (origin E) A s 0 := by
  obtain ⟨F, hx⟩ := NF.exists_mem x
  obtain ⟨n, hn, bound⟩ := uniform_cost x
  refine ⟨ha, hm, ⟨F, ?_⟩, n, hn, ?_⟩
  · filter_upwards [he] with D eq
    change atO (s D) ∈ F
    exact eq.symm ▸ hx
  · filter_upwards [he] with D eq
    intro r v
    refine estimate_of (f := s D) (v := v) ?_ (price_ge_one hn le_rfl D r)
    rw [eq, zero_mul, Real.exp_zero, show archLoss r 1 = 1 by cases r <;> rfl, mul_one]
    exact bound r v

theorem canonical_good (T : Tower) [T.Levels] [T.Bridge] {a : T.A}
    (h : A.Allowed) (ha : a ∈ T.H A) :
    Good (origin T.E) A ((canonical T).baseMult A a) 0 := by
  obtain ⟨D, hd, hmem⟩ := (divFilter.eventually_pos.and (T.eventually_level ha)).exists
  refine origin_of_constant (x := atO (T.levelSection D A a)) h
    (Eventually.of_forall fun _ => (canonical T).baseMult_mem ..) ?_
  filter_upwards [divFilter.eventually_dvd hd, divFilter.eventually_pos] with d dvd pos
  obtain ⟨k, rfl⟩ := dvd
  change atO (T.levelSection (D*k) A a) = _
  rw [T.levelSection_transition (Nat.pos_of_mul_pos_left pos) hmem, CenterProof.pullNO]

private theorem origin_mul_bound {r : RP} (v : Abs r) {x y : KB} {n m D : ℕ} {a b : ℝ}
    (hx : v.abs x ≤ kCost r n * archLoss r (Real.exp (a * (D : ℝ)^2)))
    (hy : v.abs y ≤ kCost r m * archLoss r (Real.exp (b * (D : ℝ)^2))) :
    v.abs (x*y) ≤ kCost r (n*m) * archLoss r (Real.exp ((|a|+|b|) * (D : ℝ)^2)) := by
  apply (le_trans (map_mul v.abs x y).le)
  apply (mul_le_mul hx hy (v.abs.nonneg y) ((v.abs.nonneg x).trans hx)).trans
  rw [cost_mul, mul_mul_mul_comm]
  cases r with
  | some p => simp [archLoss]
  | none =>
    simp only [archLoss, ← Real.exp_add, ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (add_le_add (le_abs_self _) (le_abs_self _)) (sq_nonneg _))) (by simp only [kCost]; positivity)

theorem product (hs : Adm (origin E) A s) (ht : Adm (origin E) B t) :
    Adm (origin E) (A+B) (s*t) := by
  obtain ⟨a, h⟩ := hs
  obtain ⟨b, k⟩ := ht
  refine ⟨|a|+|b|, h.allowed.add k.allowed, ?_, ?_, ?_⟩
  · filter_upwards [h.mem, k.mem, HMat.Graded.eventually_doubled_sq k.allowed] with D u w d
    change s D * t D ∈ (dLine E D (A + B)).sects
    rw [lineAdd d.standard]
    exact Line.mul_mem u w
  · obtain ⟨F, f⟩ := h.isOver
    obtain ⟨G, g⟩ := k.isOver
    refine ⟨F ⊔ G, ?_⟩
    filter_upwards [f,g] with D hf hg
    change atO (s D) * atO (t D) ∈ F ⊔ G
    exact mul_mem (show atO (s D) ∈ F ⊔ G from IsConcreteLE.le_iff.mp (show F ≤ F ⊔ G from le_sup_left) hf)
      (show atO (t D) ∈ F ⊔ G from IsConcreteLE.le_iff.mp (show G ≤ F ⊔ G from le_sup_right) hg)
  · obtain ⟨n, hn, f⟩ := h.bound
    obtain ⟨m, hm, g⟩ := k.bound
    refine ⟨n*m, Nat.mul_pos hn hm, ?_⟩
    filter_upwards [f,g] with D hf hg
    intro r v
    exact estimate_of (origin_mul_bound v (estimate (hf v)) (estimate (hg v)))
      (price_ge_one (Nat.mul_pos hn hm) (by positivity) D r)

private theorem estimate_mono {r : RP} {x : KB} {n m : ℕ} {D : ℕ} {a c : ℝ}
    (v : Abs r) (h : v.abs x ≤ kCost r n * archLoss r (Real.exp (a * (D : ℝ)^2)))
    (hm : 0 < m) (hd : n ∣ m) (hc : a ≤ c) :
    v.abs x ≤ kCost r m * archLoss r (Real.exp (c * (D : ℝ)^2)) := by
  apply h.trans
  have z : 0 ≤ archLoss r (Real.exp (a * (D : ℝ)^2)) := by
    cases r <;> simp [archLoss, Real.exp_nonneg]
  apply mul_le_mul (cost_dvd r hm hd) _ z (zero_le_one.trans (cost_ge_one r hm))
  cases r with
  | none => exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  | some p => exact le_rfl

private theorem diff_bound {r : RP} (v : Abs r) {x y : KB} {n m D : ℕ} {a b : ℝ}
    (hn : 0 < n) (hm : 0 < m)
    (hx : v.abs x ≤ kCost r n * archLoss r (Real.exp (a * (D : ℝ)^2)))
    (hy : v.abs y ≤ kCost r m * archLoss r (Real.exp (b * (D : ℝ)^2))) :
    v.abs (x - y) ≤ kCost r (2*(n*m)) *
      archLoss r (Real.exp (max |a| |b| * (D : ℝ)^2)) := by
  have lhs := estimate_mono v hx (Nat.mul_pos hn hm) (dvd_mul_right n m)
    ((le_abs_self a).trans (le_max_left |a| |b|))
  have rhs := estimate_mono v hy (Nat.mul_pos hn hm) (dvd_mul_left m n)
    ((le_abs_self b).trans (le_max_right |a| |b|))
  cases r with
  | none =>
    apply (v.abs.sub_le_add x y).trans
    apply (add_le_add lhs rhs).trans
    rw [← two_mul, cost_mul none 2 (n*m), mul_assoc]
    exact le_of_eq (by simp [kCost])
  | some p =>
    apply (ultrametric v x y).trans
    apply (max_le lhs rhs).trans
    simp only [archLoss, mul_one]
    exact cost_dvd _ (Nat.mul_pos (by decide) (Nat.mul_pos hn hm)) (dvd_mul_left _ _)

theorem difference (hs : Adm (origin E) A s) (ht : Adm (origin E) A t) :
    Adm (origin E) A (s-t) := by
  obtain ⟨a, h⟩ := hs
  obtain ⟨b, k⟩ := ht
  refine ⟨max |a| |b|, h.allowed, ?_, ?_, ?_⟩
  · filter_upwards [h.mem, k.mem] with D u w
    exact Submodule.sub_mem _ u w
  · obtain ⟨F, f⟩ := h.isOver
    obtain ⟨G, g⟩ := k.isOver
    refine ⟨F ⊔ G, ?_⟩
    filter_upwards [f,g] with D hf hg
    change atO (s D) - atO (t D) ∈ F ⊔ G
    exact sub_mem (show atO (s D) ∈ F ⊔ G from IsConcreteLE.le_iff.mp (show F ≤ F ⊔ G from le_sup_left) hf)
      (show atO (t D) ∈ F ⊔ G from IsConcreteLE.le_iff.mp (show G ≤ F ⊔ G from le_sup_right) hg)
  · obtain ⟨n, hn, f⟩ := h.bound
    obtain ⟨m, hm, g⟩ := k.bound
    have pos : 0 < 2*(n*m) := by positivity
    refine ⟨_, pos, ?_⟩
    filter_upwards [f,g] with D hf hg
    intro r v
    exact estimate_of (diff_bound v hn hm (estimate (hf v)) (estimate (hg v)))
      (price_ge_one pos (le_max_of_le_left (abs_nonneg a)) D r)

theorem rules (T : Tower) [T.Levels] [T.Bridge] :
    AdmissibleRules (origin T.E) (canonical T) where
  base h ha := ⟨0, canonical_good T h ha⟩
  product := product
  difference := difference

theorem arithmetic (T : Tower) [T.Laws] [T.Levels] [T.Bridge] {a : ℕ} (ha : 0 < a) :
    AdmissibleRules (origin T.E) (canonical T) ∧ CenterBounds T a (origin T.E) ∧
    TestAdmissible a (origin T.E) := by
  obtain ⟨bounds, _, tests, _⟩ := Stage3AxisCenterL1 T a ha
  exact ⟨rules T, bounds, tests⟩

end Conjectures.Bsd.SpineP677.Gauge
end
end
