import Mathlib
import Conjectures.Bsd.W28ValidTransportPriceFinite
import Conjectures.Bsd.W28JetTransport
import Conjectures.Bsd.W28JetGlobalSupply
import Conjectures.Bsd.W28JetHybrid

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace E356Aux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Conjectures.Bsd.SeedEcTower

theorem finite_pair_set {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0) (a b : F) :
    {z : F × F | p.eval z.1 = 0 ∧ z.2 ^ 2 = z.1 ^ 3 + a * z.1 + b}.Finite := by
  have hroots : {x : F | p.eval x = 0}.Finite := by
    simpa [Polynomial.IsRoot] using Polynomial.finite_setOf_isRoot hp
  apply Set.Finite.subset (s := ⋃ x ∈ {x : F | p.eval x = 0},
    {x} ×ˢ {y : F | y ^ 2 = x ^ 3 + a * x + b})
  · apply hroots.biUnion
    intro x _
    apply Set.Finite.prod (Set.finite_singleton x)
    have hsub : {y : F | y ^ 2 = x ^ 3 + a * x + b} ⊆
        {y : F | (X ^ 2 - C (x ^ 3 + a * x + b)).eval y = 0} := by
      intro y hy
      show (X ^ 2 - C (x ^ 3 + a * x + b)).eval y = 0
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      have hy' : y ^ 2 = x ^ 3 + a * x + b := hy
      linear_combination hy'
    apply Set.Finite.subset _ hsub
    have hne : (X ^ 2 - C (x ^ 3 + a * x + b) : F[X]) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (x ^ 3 + a * x + b) (by norm_num)).ne_zero
    simpa [Polynomial.IsRoot] using Polynomial.finite_setOf_isRoot hne
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact Set.mem_biUnion hx ⟨rfl, hy⟩

theorem curve_elliptic (E : SeedEcTower.Curve) :
    (curveWeier E SeedEcTower.KB).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, curveWeier, WeierstrassCurve.map_Δ]
  have hΔ : (curveIntegral E).Δ = -16 * (4 * E.a ^ 3 + 27 * E.b ^ 2) := by
    change (⟨0, 0, 0, E.a, E.b⟩ : WeierstrassCurve ℤ).Δ =
      -16 * (4 * E.a ^ 3 + 27 * E.b ^ 2)
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ, map_mul, map_neg, map_ofNat, eq_intCast]
  exact (isUnit_iff_ne_zero.mpr (by norm_num)).neg.mul
    (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr E.disc))

theorem finite_double_fiber (E : SeedEcTower.Curve) (R : curvePoint E) :
    (letI : AddCommGroup (curvePoint E) := curvePointAdd E
     {P : curvePoint E | (2 : ℕ) • P = R}.Finite) := by
  letI : DecidableEq SeedEcTower.KB := Classical.decEq _
  haveI : (curveWeier E SeedEcTower.KB).toAffine.IsElliptic := curve_elliptic E
  have h2ne : (2 : SeedEcTower.KB) ≠ 0 := by
    have hmap : algebraMap ℚ SeedEcTower.KB 2 = 2 := by simp
    rw [← hmap, ← map_zero (algebraMap ℚ SeedEcTower.KB)]
    exact (algebraMap ℚ SeedEcTower.KB).injective.ne_iff.mpr (by norm_num)
  have hc1 : (curveWeier E SeedEcTower.KB).toAffine.a₁ = 0 := by simp [curveWeier, RadcomC06Faithful.curveIntegral]
  have hc2 : (curveWeier E SeedEcTower.KB).toAffine.a₂ = 0 := by simp [curveWeier, RadcomC06Faithful.curveIntegral]
  have hc3 : (curveWeier E SeedEcTower.KB).toAffine.a₃ = 0 := by simp [curveWeier, RadcomC06Faithful.curveIntegral]
  have hc4 : (curveWeier E SeedEcTower.KB).toAffine.a₄ =
      ((E.a : ℤ) : SeedEcTower.KB) := by simp [curveWeier, RadcomC06Faithful.curveIntegral]
  have hc6 : (curveWeier E SeedEcTower.KB).toAffine.a₆ =
      ((E.b : ℤ) : SeedEcTower.KB) := by simp [curveWeier, RadcomC06Faithful.curveIntegral]
  obtain ⟨p, hp, hkey⟩ : ∃ p : SeedEcTower.KB[X], p ≠ 0 ∧
      ∀ x y : SeedEcTower.KB,
        ∀ h : (curveWeier E SeedEcTower.KB).toAffine.Nonsingular x y,
        (2 : ℕ) • (Point.some x y h : (curveWeier E SeedEcTower.KB).toAffine.Point) = R →
        p.eval x = 0 ∧
          y ^ 2 = x ^ 3 + ((E.a : ℤ) : SeedEcTower.KB) * x +
            ((E.b : ℤ) : SeedEcTower.KB) := by
    cases R with
    | zero =>
        refine ⟨X ^ 3 + C ((E.a : ℤ) : SeedEcTower.KB) * X +
          C ((E.b : ℤ) : SeedEcTower.KB), by
          have hdeg : (X ^ 3 + C ((E.a : ℤ) : SeedEcTower.KB) * X +
              C ((E.b : ℤ) : SeedEcTower.KB)).degree = 3 := by compute_degree!
          intro hzero
          rw [hzero] at hdeg
          simp at hdeg, ?_⟩
        intro x y h h2
        have heq : y ^ 2 = x ^ 3 + ((E.a : ℤ) : SeedEcTower.KB) * x +
            ((E.b : ℤ) : SeedEcTower.KB) := by
          have h1 := h.1
          rw [equation_iff, hc1, hc2, hc3, hc4, hc6] at h1
          simpa using h1
        refine ⟨?_, heq⟩
        have hy : y = 0 := by
          by_contra hy
          have hcond : ¬ y = -y := by
            intro hcond
            apply hy
            have h2y : 2 * y = 0 := by linear_combination hcond
            exact (mul_eq_zero.mp h2y).resolve_left h2ne
          have hxy : ¬ (x = x ∧ y =
              (curveWeier E SeedEcTower.KB).toAffine.negY x y) := by
            rintro ⟨-, hcond'⟩
            exact hcond (by simpa [WeierstrassCurve.Affine.negY, hc1, hc3] using hcond')
          rw [two_nsmul] at h2
          have hadd : ∃ X Y : SeedEcTower.KB,
              ∃ hXY : (curveWeier E SeedEcTower.KB).toAffine.Nonsingular X Y,
              Point.some x y h + Point.some x y h = Point.some X Y hXY := by
            cases hsum : Point.some x y h + Point.some x y h with
            | zero =>
                exfalso
                have hneg : Point.some x y h = -Point.some x y h :=
                  eq_neg_of_add_eq_zero_left hsum
                rw [Point.neg_some] at hneg
                injection hneg with _ hyy
                exact hcond (by
                  simpa [WeierstrassCurve.Affine.negY, hc1, hc3] using hyy)
            | some X Y hXY => exact ⟨X, Y, hXY, rfl⟩
          obtain ⟨X, Y, hXY, hadd⟩ := hadd
          rw [hadd] at h2
          simp at h2
        simp [hy] at heq
        simp [heq]
    | some u v hv =>
        refine ⟨X ^ 4 - C (4 * u) * X ^ 3 -
          C (2 * ((E.a : ℤ) : SeedEcTower.KB)) * X ^ 2 -
          C (8 * ((E.b : ℤ) : SeedEcTower.KB) +
            4 * ((E.a : ℤ) : SeedEcTower.KB) * u) * X +
          C (((E.a : ℤ) : SeedEcTower.KB) ^ 2 -
            4 * u * ((E.b : ℤ) : SeedEcTower.KB)), by
          have hdeg : (X ^ 4 - C (4 * u) * X ^ 3 -
              C (2 * ((E.a : ℤ) : SeedEcTower.KB)) * X ^ 2 -
              C (8 * ((E.b : ℤ) : SeedEcTower.KB) +
                4 * ((E.a : ℤ) : SeedEcTower.KB) * u) * X +
              C (((E.a : ℤ) : SeedEcTower.KB) ^ 2 -
                4 * u * ((E.b : ℤ) : SeedEcTower.KB))).degree = 4 := by
            compute_degree!
          intro hzero
          rw [hzero] at hdeg
          simp at hdeg, ?_⟩
        intro x y h h2
        have heq : y ^ 2 = x ^ 3 + ((E.a : ℤ) : SeedEcTower.KB) * x +
            ((E.b : ℤ) : SeedEcTower.KB) := by
          have h1 := h.1
          rw [equation_iff, hc1, hc2, hc3, hc4, hc6] at h1
          simpa using h1
        refine ⟨?_, heq⟩
        have hy : y ≠ 0 := by
          rintro rfl
          have hneg : -(Point.some x 0 h :
              (curveWeier E SeedEcTower.KB).toAffine.Point) = Point.some x 0 h := by
            simp [Point.neg_some, negY, hc1, hc3]
          rw [two_nsmul] at h2
          have hzero : Point.some x 0 h + Point.some x 0 h =
              (0 : (curveWeier E SeedEcTower.KB).toAffine.Point) := by
            rw [← congrArg (fun Q => Q + Point.some x 0 h) hneg]
            exact neg_add_cancel _
          rw [hzero] at h2
          simp at h2
        have hcond : ¬ y = -y := by
          intro hcond
          apply hy
          have h2y : 2 * y = 0 := by linear_combination hcond
          exact (mul_eq_zero.mp h2y).resolve_left h2ne
        have hxy : ¬ (x = x ∧ y =
            (curveWeier E SeedEcTower.KB).toAffine.negY x y) := by
          rintro ⟨-, hcond'⟩
          exact hcond (by simpa [WeierstrassCurve.Affine.negY, hc1, hc3] using hcond')
        rw [two_nsmul] at h2
        have hadd : ∃ X Y : SeedEcTower.KB,
            ∃ hXY : (curveWeier E SeedEcTower.KB).toAffine.Nonsingular X Y,
            Point.some x y h + Point.some x y h = Point.some X Y hXY ∧
            X = (curveWeier E SeedEcTower.KB).toAffine.addX x x
              ((curveWeier E SeedEcTower.KB).toAffine.slope x x y y) := by
          cases hsum : Point.some x y h + Point.some x y h with
          | zero =>
              exfalso
              have hneg : Point.some x y h = -Point.some x y h :=
                eq_neg_of_add_eq_zero_left hsum
              rw [Point.neg_some] at hneg
              injection hneg with _ hyy
              exact hcond (by
                simpa [WeierstrassCurve.Affine.negY, hc1, hc3] using hyy)
          | some X Y hXY =>
              refine ⟨X, Y, hXY, rfl, ?_⟩
              have hc : (match Point.some x y h + Point.some x y h with
                  | Point.zero => (0 : SeedEcTower.KB)
                  | Point.some X _ _ => X) = X :=
                congrArg (fun P : (curveWeier E SeedEcTower.KB).toAffine.Point =>
                  match P with
                  | Point.zero => (0 : SeedEcTower.KB)
                  | Point.some X _ _ => X) hsum
              have hc2 : (match Point.some x y h + Point.some x y h with
                  | Point.zero => (0 : SeedEcTower.KB)
                  | Point.some X _ _ => X) =
                  (curveWeier E SeedEcTower.KB).toAffine.addX x x
                    ((curveWeier E SeedEcTower.KB).toAffine.slope x x y y) := by
                have hsum2 : Point.some x y h + Point.some x y h =
                    Point.add (Point.some x y h) (Point.some x y h) := rfl
                unfold WeierstrassCurve.Affine.Point.add at hsum2
                simp [hxy] at hsum2
                rw [hsum2]
                simp [hc1, hc3, hcond, WeierstrassCurve.Affine.addX]
              exact hc.symm.trans hc2
        obtain ⟨X, Y, hXY, hadd, hXeq⟩ := hadd
        rw [hadd] at h2
        injection h2 with hXu _
        have hx : (curveWeier E SeedEcTower.KB).toAffine.addX x x
            ((curveWeier E SeedEcTower.KB).toAffine.slope x x y y) = u :=
          hXeq.symm.trans hXu
        have hslope : (curveWeier E SeedEcTower.KB).toAffine.slope x x y y =
            (3 * x ^ 2 + ((E.a : ℤ) : SeedEcTower.KB)) / (2 * y) := by
          simp [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY, hcond, hc1, hc2, hc3, hc4]
          field_simp
          ring
        rw [hslope] at hx
        have hx' : ((3 * x ^ 2 + ((E.a : ℤ) : SeedEcTower.KB)) / (2 * y)) ^ 2 -
            2 * x = u := by
          have hx'' := hx
          simp [WeierstrassCurve.Affine.addX, hc1, hc2] at hx''
          linear_combination hx''
        have hquartic : (3 * x ^ 2 + ((E.a : ℤ) : SeedEcTower.KB)) ^ 2 =
            (8 * x + 4 * u) * (x ^ 3 + ((E.a : ℤ) : SeedEcTower.KB) * x +
              ((E.b : ℤ) : SeedEcTower.KB)) := by
          have hstep : (3 * x ^ 2 + ((E.a : ℤ) : SeedEcTower.KB)) ^ 2 =
              4 * y ^ 2 * (u + 2 * x) := by
            have hx2 : ((3 * x ^ 2 + ((E.a : ℤ) : SeedEcTower.KB)) / (2 * y)) ^ 2 =
                u + 2 * x := by
              linear_combination hx'
            rw [div_pow] at hx2
            field_simp at hx2
            linear_combination hx2
          rw [heq] at hstep
          linear_combination hstep
        simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        linear_combination hquartic
  classical
  letI : AddCommGroup (curvePoint E) := curvePointAdd E
  show {P : curvePoint E | (2 : ℕ) • P = R}.Finite
  have hfin : (insert 0 ((fun z : SeedEcTower.KB × SeedEcTower.KB =>
      if h : (curveWeier E SeedEcTower.KB).toAffine.Nonsingular z.1 z.2 then
        (Point.some z.1 z.2 h : curvePoint E) else 0) ''
      {z : SeedEcTower.KB × SeedEcTower.KB | p.eval z.1 = 0 ∧
        z.2 ^ 2 = z.1 ^ 3 + ((E.a : ℤ) : SeedEcTower.KB) * z.1 +
          ((E.b : ℤ) : SeedEcTower.KB)})).Finite :=
    ((finite_pair_set hp _ _).image _).insert 0
  apply hfin.subset
  intro P hP
  cases P with
  | zero => exact Set.mem_insert 0 _
  | some x y h =>
      apply Set.mem_insert_of_mem
      exact ⟨(x, y), hkey x y h hP, by simp [h]⟩

theorem finite_curveGrid (E : SeedEcTower.Curve) (n : ℕ) :
    Finite (curveGrid E (2 ^ n)) := by
  letI : AddCommGroup (curvePoint E) := curvePointAdd E
  have huniv : ∀ n : ℕ, (Set.univ : Set (curveGrid E (2 ^ n))).Finite := by
    intro n
    induction n with
    | zero =>
        apply Set.Finite.subset (Set.finite_singleton (0 : curveGrid E (2 ^ 0)))
        intro P _
        show P = (0 : curveGrid E (2 ^ 0))
        have hP : P.1 = 0 := by
          have h := P.2
          simp only [curveGrid, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
            pow_zero, one_nsmul] at h
          exact h
        exact Subtype.ext hP
    | succ n ih =>
        letI : AddCommGroup (curvePoint E) := curvePointAdd E
        let f : curveGrid E (2 ^ (n + 1)) → curveGrid E (2 ^ n) :=
          fun P => ⟨2 • P.1, by
            show (2 : ℕ) • P.1 ∈ curveGrid E (2 ^ n)
            simp only [curveGrid, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
            have hP : (2 ^ (n + 1)) • P.1 = 0 := by
              have h := P.2
              simpa [curveGrid] using h
            show (2 ^ n) • ((2 : ℕ) • P.1) = 0
            rw [← mul_nsmul]
            have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
            rw [hpow]
            exact hP⟩
        have hf : ∀ P, (f P).1 = (2 : ℕ) • P.1 := fun P => rfl
        apply Set.Finite.of_finite_fibers f
        · exact ih.subset (Set.subset_univ _)
        · intro Q _
          apply Set.Finite.of_finite_image
            (f := fun P : curveGrid E (2 ^ (n + 1)) => P.1)
          · apply (finite_double_fiber E Q.1).subset
            rintro R ⟨P, hP, rfl⟩
            have hPQ : f P = Q := Set.mem_singleton_iff.mp hP.2
            have hval := congrArg Subtype.val hPQ
            rw [hf] at hval
            simp only [Set.mem_setOf_eq]
            exact hval
          · intro P _ Q' _ h
            exact Subtype.ext h
  haveI : Finite (Set.univ : Set (curveGrid E (2 ^ n))) :=
    Set.finite_coe_iff.mpr (huniv n)
  exact Finite.of_equiv _ (Equiv.Set.univ (curveGrid E (2 ^ n)))

end E356Aux

theorem Conjectures.Bsd.W28ValidTransportUnifiedYkerTaylorBasedPaysFullPrice : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.CoreBridge] {h : Conjectures.Bsd.SeedEcTower.Color} {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {ys : Finset ℕ} {c K : ℝ} (f : W.Strong V) [f.Here] [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap] (v : Conjectures.Bsd.RadcomMegaC07C08.VMark T h W P), (v.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v.q ys c) → (∀ (A : Conjectures.Bsd.SeedEcTower.HMat ℕ), Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ (r : ℚ), 0 ≤ r → ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) ≤ (((v.vertical B w).push W.η).obj (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})).full) → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound v.q ys c K → (∀ (w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint (h.curve T.E)) (b : ℝ), 0 < b → b < w → ∃ J' : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b), (∀ (D : ℕ) (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)), J' D i j = Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor (h.curve T.E) (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint (h.curve T.E) g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band (h.curve T.E) Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j)))) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries J') ∧ ∃ d, Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries J')) → ∃ Φ : (Conjectures.Bsd.RadcomC06Faithful.R W P).Map (Conjectures.Bsd.RadcomC06Faithful.R V P), ∃ v' : Conjectures.Bsd.RadcomMegaC07C08.VMark T h V P, (∀ (X : (Conjectures.Bsd.RadcomC06Faithful.R W P).Ob), Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob X) = f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W X)) ∧ (∀ (g : (Conjectures.Bsd.RadcomC06Faithful.R W P).Arr) (i : Conjectures.Bsd.SeedC04.SlotV), (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr g) = f.c.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P i).arr g)) ∧ v'.V = v.V.push Φ ∧ (∀ (A : Conjectures.Bsd.SeedC04.HMat ℕ), v'.q.X A = Φ.ob (v.q.X A)) ∧ (∀ (p : Conjectures.Bsd.SeedC04.Wall ℤ) (A : Conjectures.Bsd.SeedC04.HMat ℕ), v'.q.d p A = Φ.arr (v.q.d p A)) ∧ (∀ (A : Conjectures.Bsd.SeedC03.HMat ℕ) (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (x : Conjectures.Bsd.SeedC03.QRow ℕ) (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ), v'.q.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) ∧ v'.Actions ys ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic v'.q ys c ∧ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound v'.q ys c K ∧ (∀ (t w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint (h.curve T.E)) (z : ℝ), Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet V (h.curve T.E) t w g z = f.g.cut (Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet W (h.curve T.E) t w g z))) := by
  intro T _ h W V _ _ P _ _ ys c K f _ _ v hv hunified hprice hsupply
  have hspec' : ∀ (w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint (h.curve T.E))
      (b : ℝ), ∃ J : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat
        (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b),
        Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.JetSpec (h.curve T.E) w g b J := by
    intro w g b
    by_cases hwb : w ≤ b
    · exact (Conjectures.Bsd.W28JetHybrid.2 w b g).2.1 hwb
    · by_cases hb0 : 0 < b
      · obtain ⟨J', hJ', hbased, hpays⟩ := hsupply w g b hb0 (lt_of_not_ge hwb)
        exact (Conjectures.Bsd.W28JetGlobalSupply w b g).2.2 J' hJ' hb0.le
          (lt_of_not_ge hwb) hbased hpays
      · have hb : b ≤ 0 := le_of_not_gt hb0
        refine ⟨fun D => 0, ?_, fun D x => ?_⟩
        · apply ((Conjectures.Bsd.W28JetGlobalSupply w b g).1 (fun D => 0)).mpr
          have hx0 : ∀ (D : ℕ) (x : SeedC03.KB),
              x ∈ Budget.entries (fun D =>
                (0 : Matrix (Fin (usize b D)) (Fin (usize w D)) SeedC03.KB)) D →
              x = 0 := by
            intro D x hx
            obtain ⟨i, j, hij⟩ := hx
            rw [← hij]
            simp
          refine ⟨⟨⟨⊥, inferInstance⟩, le_top,
            Filter.Eventually.of_forall fun D x hx => ?_⟩, 0, ?_⟩
          · rw [hx0 D x hx]
            simpa using (zero_mem (⊥ : IntermediateField ℚ SeedC03.KB))
          · intro ε hε
            refine Filter.Eventually.of_forall fun D => ⟨0, le_refl 0, ?_, ?_⟩
            · have hdeg : Bill.deg 0 = 0 := by
                simp [Bill.deg, Bill.localDeg]
              rw [hdeg]
              exact le_of_lt hε
            · intro x hx
              rw [hx0 D x hx]
              simp [Budget.Covers]
        · have hb0' : usize b D = 0 := by
            show 8 * ⌊b * (D : ℝ) ^ 2 / 8⌋₊ = 0
            have h1 : b * (D : ℝ) ^ 2 / 8 ≤ 0 := by
              apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
              exact mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)
            rw [Nat.floor_eq_zero.mpr (by linarith)]
          constructor
          · intro _
            by_cases hlt : usize b D < usize w D
            · rw [if_pos hlt]
              show CurveJet.Van (h.curve T.E) (toTowerPoint (h.curve T.E) g).toProj
                (usize b D) _
              rw [hb0']
              exact one_dvd _
            · rw [if_neg hlt]
              have hw0 : usize w D = 0 := by omega
              funext j
              rw [hw0] at j
              exact j.elim0
          · intro _
            show ((0 : Matrix ((Mold.unary b).ix D) ((Mold.unary w).ix D)
              SeedC03.KB).mulVec x = 0)
            exact Matrix.zero_mulVec x
  have hker : (∀ (A : Conjectures.Bsd.SeedEcTower.HMat ℕ),
        Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys →
        ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ)
        (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ),
        v.yKer B w i g b A ≤ (((v.vertical B w).push W.η).obj A).full) ∧
      (∀ (A : Conjectures.Bsd.SeedEcTower.HMat ℕ),
        Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ (r : ℚ), 0 < r →
        ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ)
        (g : ↥(Conjectures.Bsd.RadcomC06Faithful.curveDyadic (h.curve T.E))) (b : ℝ),
        v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) ≤
          (((v.vertical B w).push W.η).obj
            (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})).full) := by
    refine ⟨fun A hA i hi B w g b => ?_, fun A hA i hi r hr B w g b => ?_⟩
    · simpa using hunified A hA i hi 0 le_rfl B w g b
    · exact hunified A hA i hi r hr.le B w g b
  have hjet := (Conjectures.Bsd.W28JetTransport f).2 hspec'
  obtain ⟨Φ, v', hrf, hvertex, hV, hqX, hqd, hqcut, hact, hbasicV, hgrid, hdb⟩ :=
    Conjectures.Bsd.W28ValidTransportPriceFinite f v hv hker hprice hjet
  refine ⟨Φ, v', hrf, hvertex, hV, hqX, hqd, hqcut, hact, hbasicV, ?_, hjet⟩
  intro r hr
  cases r with
  | grid g =>
      haveI : Finite (Conjectures.Bsd.RadcomC06Faithful.curveGrid (h.curve T.E) (2 ^ g.n)) :=
        E356Aux.finite_curveGrid (h.curve T.E) g.n
      exact hgrid g hr (Set.toFinite g.cells)
  | db d =>
      exact hdb d hr
