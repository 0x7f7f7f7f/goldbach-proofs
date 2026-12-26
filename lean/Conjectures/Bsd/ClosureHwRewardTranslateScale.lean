import Mathlib
import Conjectures.Bsd.ClosureHwGaussianRewardStepSum
import Conjectures.Bsd.ClosureHwMeetTrapezoidFiber
import Conjectures.Bsd.ClosureHwEllScaleLegal
import Conjectures.Bsd.ClosureHwXTranslateLegal
import Conjectures.Bsd.ClosureHwMomentEllBmCover

/- Reward under translation and scaling, via
pay and meet.  For Gaussian tracks, translating
every slot x by c leaves reward exactly
invariant: f, bankAt and clipAt depend only on
relative position and the meet set translates
as a whole, so each integral in the exact
formula is invariant.  Reward does not break
x-translation symmetry.  Scaling every ell by
r bounds the meet volume by r min ell, the
bank and ff integrals by coefficients times
the volume, and hence reward by r times an
explicit step sum, while cover shrinks at the
r ^ 2 scale.  Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwRewardTranslateScaleAux

def shiftStrip (c : ℝ) (q : Strip) : Strip where
  x := q.x + c
  ℓ := q.ℓ
  m := q.m
  C := q.C
  b := q.b
  σ := q.σ
  pos := q.pos
  short := q.short
  weight := q.weight
  clip := q.clip
  bank := q.bank
  sign := q.sign

def shiftLayout {I E : Type} (c : ℝ) (L : Layout I E) :
    Layout I E where
  d := L.d
  ret := L.ret
  slot := fun j => shiftStrip c (L.slot j)
  step := L.step

def scaleStrip (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (q : Strip) :
    Strip where
  x := q.x
  ℓ := r * q.ℓ
  m := q.m
  C := q.C
  b := q.b
  σ := q.σ
  pos := mul_pos hr q.pos
  short := le_trans (mul_le_of_le_one_left q.pos.le hr1) q.short
  weight := q.weight
  clip := q.clip
  bank := q.bank
  sign := q.sign

def scaleLayout {I E : Type} (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (L : Layout I E) : Layout I E where
  d := L.d
  ret := L.ret
  slot := fun j => scaleStrip r hr hr1 (L.slot j)
  step := L.step

lemma legal_shift {I E : Type} {S : Set Nat.Primes}
    (L : Layout I E) (hL : L.Legal S) (c : ℝ) :
    (shiftLayout c L).Legal S := by
  refine ⟨hL.prime, fun i => ?_, fun hrank => ?_,
    fun j j' y hy hy' => ?_, fun i j => ?_, hL.edges,
    hL.injective, hL.route⟩
  · have hp := hL.pairs i
    refine ⟨?_, hp.ℓ, hp.m, hp.C, hp.b, hp.σ⟩
    show (L.slot (i, true)).x + c =
      (L.slot (i, false)).x + c - L.ret.gap
    linarith only [hp.x]
  · obtain ⟨hζ, hσ⟩ := hL.rank hrank
    exact ⟨hζ, fun j => hσ j⟩
  · apply hL.separate j j' (y - c)
    · have h1 : (L.slot j).x + c < y := hy.1
      have h2 : y ≤ (L.slot j).x + c + (L.slot j).ℓ := hy.2
      constructor <;> linarith only [h1, h2]
    · have h1 : (L.slot j').x + c < y := hy'.1
      have h2 : y ≤ (L.slot j').x + c + (L.slot j').ℓ := hy'.2
      constructor <;> linarith only [h1, h2]
  · have h := hL.span i j
    show (L.slot (i, false)).x + c + (L.slot (i, false)).ℓ <
      (L.slot (j, false)).x + c + logp L.ret.p
    linarith only [h]

lemma legal_scale {I E : Type} {S : Set Nat.Primes}
    (L : Layout I E) (hL : L.Legal S) (r : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1) : (scaleLayout r hr hr1 L).Legal S := by
  refine ⟨hL.prime, fun i => ?_, fun hrank => ?_,
    fun j j' y hy hy' => ?_, fun i j => ?_, hL.edges,
    hL.injective, hL.route⟩
  · have hp := hL.pairs i
    refine ⟨hp.x, ?_, hp.m, hp.C, hp.b, hp.σ⟩
    show r * (L.slot (i, true)).ℓ = r * (L.slot (i, false)).ℓ
    rw [hp.ℓ]
  · obtain ⟨hζ, hσ⟩ := hL.rank hrank
    exact ⟨hζ, fun j => hσ j⟩
  · apply hL.separate j j' y
    · have h1 : (L.slot j).x < y := hy.1
      have h2 : y ≤ (L.slot j).x + r * (L.slot j).ℓ := hy.2
      have h3 : r * (L.slot j).ℓ ≤ (L.slot j).ℓ :=
        mul_le_of_le_one_left (L.slot j).pos.le hr1
      exact ⟨h1, by linarith only [h2, h3]⟩
    · have h1 : (L.slot j').x < y := hy'.1
      have h2 : y ≤ (L.slot j').x + r * (L.slot j').ℓ := hy'.2
      have h3 : r * (L.slot j').ℓ ≤ (L.slot j').ℓ :=
        mul_le_of_le_one_left (L.slot j').pos.le hr1
      exact ⟨h1, by linarith only [h2, h3]⟩
  · have h := hL.span i j
    have h3 : r * (L.slot (i, false)).ℓ ≤ (L.slot (i, false)).ℓ :=
      mul_le_of_le_one_left (L.slot (i, false)).pos.le hr1
    show (L.slot (i, false)).x + r * (L.slot (i, false)).ℓ <
      (L.slot (j, false)).x + logp L.ret.p
    linarith only [h, h3]

lemma cover_eq_of_slots {I E : Type} [Fintype I] [Fintype E]
    {L L' : Layout I E}
    (hslots : ∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧
      (L'.slot j).ℓ = (L.slot j).ℓ ∧
      (L'.slot j).m = (L.slot j).m ∧
      (L'.slot j).b = (L.slot j).b) :
    L'.cover = L.cover := by
  have hneg : L'.moment (-1 / 2) = L.moment (-1 / 2) := by
    rw [(Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L').2.1,
      (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hx, hℓ, hm, hb⟩ := hslots j
    rw [hx, hℓ, hm, hb]
  have hpos : L'.moment (1 / 2) = L.moment (1 / 2) := by
    rw [(Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L').1,
      (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).1]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hx, hℓ, hm, hb⟩ := hslots j
    rw [hx, hℓ, hm, hb]
  unfold Layout.cover
  rw [hneg, hpos]

lemma integral_Ioc_shift (g : ℝ → ℝ) (a b c : ℝ) :
    (∫ x in Set.Ioc (a + c) (b + c), g (x - c)) =
      ∫ x in Set.Ioc a b, g x := by
  by_cases hab : a ≤ b
  · rw [← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le (by linarith only [hab] :
        a + c ≤ b + c)]
    have h := intervalIntegral.integral_comp_sub_right
        (a := a + c) (b := b + c) g c
    simpa using h
  · have h1 : Set.Ioc a b = ∅ :=
      Set.Ioc_eq_empty (by linarith only [hab])
    have h2 : Set.Ioc (a + c) (b + c) = ∅ :=
      Set.Ioc_eq_empty (by linarith only [hab])
    rw [h1, h2]
    simp

lemma meet_shift (q q' : Strip) (p : PPIdx) (c : ℝ) :
    (shiftStrip c q).meet (shiftStrip c q') p =
      Set.Ioc (max q.x (q'.x - shift p) + c)
        (min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) + c) := by
  have h := (Conjectures.Bsd.ClosureHwMeetKernelExact.1
    (shiftStrip c q) (shiftStrip c q') p).1
  rw [h]
  congr 1
  · show max (q.x + c) (q'.x + c - shift p) =
      max q.x (q'.x - shift p) + c
    rw [show q'.x + c - shift p = (q'.x - shift p) + c by ring,
      max_add_add_right]
  · show min (q.x + c + q.ℓ) (q'.x + c + q'.ℓ - shift p) =
      min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) + c
    rw [show q.x + c + q.ℓ = (q.x + q.ℓ) + c by ring,
      show q'.x + c + q'.ℓ - shift p =
        (q'.x + q'.ℓ - shift p) + c by ring,
      min_add_add_right]

lemma integral_meet_shift (q q' : Strip) (p : PPIdx) (c : ℝ)
    (H : ℝ → ℝ) :
    (∫ x in (shiftStrip c q).meet (shiftStrip c q') p,
        H (x - c)) =
      ∫ x in q.meet q' p, H x := by
  rw [meet_shift q q' p c,
    (Conjectures.Bsd.ClosureHwMeetKernelExact.1 q q' p).1]
  exact integral_Ioc_shift H _ _ c

lemma f_shift (q : Strip) (c x : ℝ) :
    (shiftStrip c q).f x = q.f (x - c) := by
  unfold Strip.f
  show q.m * Real.exp (q.x + c - x) =
    q.m * Real.exp (q.x - (x - c))
  congr 2
  ring

lemma bankAt_shift (q : Strip) (c x : ℝ) :
    (shiftStrip c q).bankAt x = q.bankAt (x - c) := by
  unfold Strip.bankAt
  show q.b * Real.exp ((x - (q.x + c)) / 2) =
    q.b * Real.exp (((x - c) - q.x) / 2)
  congr 2
  ring

lemma clipAt_shift (q : Strip) (c x : ℝ) :
    (shiftStrip c q).clipAt x = q.clipAt (x - c) := by
  unfold Strip.clipAt
  show q.C * Real.exp ((x - (q.x + c)) / 2) =
    q.C * Real.exp (((x - c) - q.x) / 2)
  congr 2
  ring

lemma bank_integral_shift (q q' : Strip) (p : PPIdx) (c : ℝ) :
    (∫ x in (shiftStrip c q).meet (shiftStrip c q') p,
        (shiftStrip c q).f x * (shiftStrip c q').f (x + shift p) *
          ((shiftStrip c q).bankAt x *
            (shiftStrip c q').bankAt (x + shift p))) =
      ∫ x in q.meet q' p,
        q.f x * q'.f (x + shift p) *
          (q.bankAt x * q'.bankAt (x + shift p)) := by
  have h := integral_meet_shift q q' p c
    (fun x => q.f x * q'.f (x + shift p) *
      (q.bankAt x * q'.bankAt (x + shift p)))
  rw [← h]
  refine MeasureTheory.setIntegral_congr_fun ?_ fun x _ => ?_
  · rw [meet_shift]
    exact measurableSet_Ioc
  · show (shiftStrip c q).f x *
        (shiftStrip c q').f (x + shift p) *
        ((shiftStrip c q).bankAt x *
          (shiftStrip c q').bankAt (x + shift p)) =
      q.f (x - c) * q'.f (x - c + shift p) *
        (q.bankAt (x - c) * q'.bankAt (x - c + shift p))
    rw [f_shift q c x, f_shift q' c (x + shift p),
      bankAt_shift q c x, bankAt_shift q' c (x + shift p),
      show x + shift p - c = x - c + shift p by ring]

lemma clip_integral_shift (q q' : Strip) (p : PPIdx) (c : ℝ)
    (θ : Nat.Primes → ℝ) (χ : Color) :
    (∫ x in (shiftStrip c q).meet (shiftStrip c q') p,
        (shiftStrip c q).f x * (shiftStrip c q').f (x + shift p) *
          ((shiftStrip c q).σ * (shiftStrip c q').σ * hue χ p *
            clipCov (ppAngle θ p) ((shiftStrip c q).clipAt x)
              ((shiftStrip c q').clipAt (x + shift p)))) =
      ∫ x in q.meet q' p,
        q.f x * q'.f (x + shift p) *
          (q.σ * q'.σ * hue χ p *
            clipCov (ppAngle θ p) (q.clipAt x)
              (q'.clipAt (x + shift p))) := by
  have h := integral_meet_shift q q' p c
    (fun x => q.f x * q'.f (x + shift p) *
      (q.σ * q'.σ * hue χ p *
        clipCov (ppAngle θ p) (q.clipAt x)
          (q'.clipAt (x + shift p))))
  rw [← h]
  refine MeasureTheory.setIntegral_congr_fun ?_ fun x _ => ?_
  · rw [meet_shift]
    exact measurableSet_Ioc
  · show (shiftStrip c q).f x *
        (shiftStrip c q').f (x + shift p) *
        ((shiftStrip c q).σ * (shiftStrip c q').σ * hue χ p *
          clipCov (ppAngle θ p) ((shiftStrip c q).clipAt x)
            ((shiftStrip c q').clipAt (x + shift p))) =
      q.f (x - c) * q'.f (x - c + shift p) *
        (q.σ * q'.σ * hue χ p *
          clipCov (ppAngle θ p) (q.clipAt (x - c))
            (q'.clipAt (x - c + shift p)))
    rw [f_shift q c x, f_shift q' c (x + shift p),
      clipAt_shift q c x, clipAt_shift q' c (x + shift p),
      show x + shift p - c = x - c + shift p by ring]
    rfl

lemma eta_integral_shift (q q' : Strip) (p : PPIdx) (c : ℝ)
    (θ : Nat.Primes → ℝ) (η : ℝ) :
    (∫ x in (shiftStrip c q).meet (shiftStrip c q') p,
        (shiftStrip c q).f x * (shiftStrip c q').f (x + shift p) *
          (η ^ 2 / 3 *
            clipCov (ppAngle θ p) ((shiftStrip c q).clipAt x / η)
              ((shiftStrip c q').clipAt (x + shift p) / η))) =
      ∫ x in q.meet q' p,
        q.f x * q'.f (x + shift p) *
          (η ^ 2 / 3 *
            clipCov (ppAngle θ p) (q.clipAt x / η)
              (q'.clipAt (x + shift p) / η)) := by
  have h := integral_meet_shift q q' p c
    (fun x => q.f x * q'.f (x + shift p) *
      (η ^ 2 / 3 *
        clipCov (ppAngle θ p) (q.clipAt x / η)
          (q'.clipAt (x + shift p) / η)))
  rw [← h]
  refine MeasureTheory.setIntegral_congr_fun ?_ fun x _ => ?_
  · rw [meet_shift]
    exact measurableSet_Ioc
  · show (shiftStrip c q).f x *
        (shiftStrip c q').f (x + shift p) *
        (η ^ 2 / 3 *
          clipCov (ppAngle θ p) ((shiftStrip c q).clipAt x / η)
            ((shiftStrip c q').clipAt (x + shift p) / η)) =
      q.f (x - c) * q'.f (x - c + shift p) *
        (η ^ 2 / 3 *
          clipCov (ppAngle θ p) (q.clipAt (x - c) / η)
            (q'.clipAt (x - c + shift p) / η))
    rw [f_shift q c x, f_shift q' c (x + shift p),
      clipAt_shift q c x, clipAt_shift q' c (x + shift p),
      show x + shift p - c = x - c + shift p by ring]


end ClosureHwRewardTranslateScaleAux

open ClosureHwRewardTranslateScaleAux in
theorem Conjectures.Bsd.ClosureHwRewardTranslateScale :
    (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), (∀ c : ℝ, ∃ L' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L'.Legal S ∧ L'.d = L.d ∧ L'.ret = L.ret ∧ L'.step = L.step ∧ (∀ j : I × Bool, (L'.slot j).x = (L.slot j).x + c ∧ (L'.slot j).ℓ = (L.slot j).ℓ ∧ (L'.slot j).m = (L.slot j).m ∧ (L'.slot j).C = (L.slot j).C ∧ (L'.slot j).b = (L.slot j).b ∧ (L'.slot j).σ = (L.slot j).σ) ∧ L'.reward R χ = L.reward R χ ∧ L'.cover = L.cover) ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ L' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L'.Legal S ∧ L'.d = L.d ∧ L'.ret = L.ret ∧ L'.step = L.step ∧ (∀ j : I × Bool, (L'.slot j).x = (L.slot j).x ∧ (L'.slot j).ℓ = r * (L.slot j).ℓ ∧ (L'.slot j).m = (L.slot j).m ∧ (L'.slot j).C = (L.slot j).C ∧ (L'.slot j).b = (L.slot j).b ∧ (L'.slot j).σ = (L.slot j).σ) ∧ |L'.reward R χ| ≤ r * (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ∧ (r ^ 2 / 2) * L.cover ≤ L'.cover ∧ L'.cover ≤ (2 * r ^ 2) * L.cover) := by
  intro S θ
  obtain ⟨R, hgauss, hstrip, hlayout⟩ :=
    Conjectures.Bsd.ClosureHwGaussianRewardStepSum S θ
  refine ⟨R, hgauss, fun {I E} _ _ L hL χ => ⟨fun c => ?_,
    fun r hr hr1 => ?_⟩⟩
  · set L' := shiftLayout c L with hL'def
    have hlegal : L'.Legal S := legal_shift L hL c
    have hedges : ∀ a : E, (L.step a).q.1 ∈ S :=
      fun a => (hL.edges a).1
    have hexact := (hlayout L χ hedges).1
    have hexact' := (hlayout L' χ hedges).1
    have hreward : L'.reward R χ = L.reward R χ := by
      rw [hexact', hexact]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hstep : L'.step = L.step := rfl
      rw [hstep]
      have hterm1 :
          (∫ x in (L'.slot (L.step a).low).meet
              (L'.slot (L.step a).high) (L.step a).q,
            (L'.slot (L.step a).low).f x *
              (L'.slot (L.step a).high).f (x + shift (L.step a).q) *
              ((L'.slot (L.step a).low).bankAt x *
                (L'.slot (L.step a).high).bankAt
                  (x + shift (L.step a).q))) =
          ∫ x in (L.slot (L.step a).low).meet
              (L.slot (L.step a).high) (L.step a).q,
            (L.slot (L.step a).low).f x *
              (L.slot (L.step a).high).f (x + shift (L.step a).q) *
              ((L.slot (L.step a).low).bankAt x *
                (L.slot (L.step a).high).bankAt
                  (x + shift (L.step a).q)) :=
        bank_integral_shift (L.slot (L.step a).low)
          (L.slot (L.step a).high) (L.step a).q c
      have hterm2 :
          (∫ x in (L'.slot (L.step a).low).meet
              (L'.slot (L.step a).high) (L.step a).q,
            (L'.slot (L.step a).low).f x *
              (L'.slot (L.step a).high).f (x + shift (L.step a).q) *
              ((L'.slot (L.step a).low).σ *
                (L'.slot (L.step a).high).σ * hue χ (L.step a).q *
                clipCov (ppAngle θ (L.step a).q)
                  ((L'.slot (L.step a).low).clipAt x)
                  ((L'.slot (L.step a).high).clipAt
                    (x + shift (L.step a).q)))) =
          ∫ x in (L.slot (L.step a).low).meet
              (L.slot (L.step a).high) (L.step a).q,
            (L.slot (L.step a).low).f x *
              (L.slot (L.step a).high).f (x + shift (L.step a).q) *
              ((L.slot (L.step a).low).σ *
                (L.slot (L.step a).high).σ * hue χ (L.step a).q *
                clipCov (ppAngle θ (L.step a).q)
                  ((L.slot (L.step a).low).clipAt x)
                  ((L.slot (L.step a).high).clipAt
                    (x + shift (L.step a).q))) :=
        clip_integral_shift (L.slot (L.step a).low)
          (L.slot (L.step a).high) (L.step a).q c θ χ
      have hterm3 :
          (∫ x in (L'.slot (L.step a).low).meet
              (L'.slot (L.step a).high) (L.step a).q,
            (L'.slot (L.step a).low).f x *
              (L'.slot (L.step a).high).f (x + shift (L.step a).q) *
              (L'.d.η ^ 2 / 3 *
                clipCov (ppAngle θ (L.step a).q)
                  ((L'.slot (L.step a).low).clipAt x / L'.d.η)
                  ((L'.slot (L.step a).high).clipAt
                    (x + shift (L.step a).q) / L'.d.η))) =
          ∫ x in (L.slot (L.step a).low).meet
              (L.slot (L.step a).high) (L.step a).q,
            (L.slot (L.step a).low).f x *
              (L.slot (L.step a).high).f (x + shift (L.step a).q) *
              (L.d.η ^ 2 / 3 *
                clipCov (ppAngle θ (L.step a).q)
                  ((L.slot (L.step a).low).clipAt x / L.d.η)
                  ((L.slot (L.step a).high).clipAt
                    (x + shift (L.step a).q) / L.d.η)) :=
        eta_integral_shift (L.slot (L.step a).low)
          (L.slot (L.step a).high) (L.step a).q c θ L.d.η
      rw [hterm1, hterm2, hterm3]
    obtain ⟨L'', -, -, -, hslots'', -, -, hcover'', -, -,
      -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwXTranslateLegal L hL c
    have hcover : L'.cover = L.cover := by
      have h1 : L'.cover = L''.cover := by
        apply cover_eq_of_slots
        intro j
        obtain ⟨hx, hℓ, hm, -, hb, -⟩ := hslots'' j
        exact ⟨hx.symm, hℓ.symm, hm.symm, hb.symm⟩
      rw [h1, hcover'']
    exact ⟨L', hlegal, rfl, rfl, rfl,
      fun j => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hreward, hcover⟩
  · set L' := scaleLayout r hr hr1 L with hL'def
    have hlegal : L'.Legal S := legal_scale L hL r hr hr1
    have hbound : |L'.reward R χ| ≤ r *
        (∑ a, weight (L.step a).q *
          min (L.slot (L.step a).low).ℓ
            (L.slot (L.step a).high).ℓ *
          (((L.slot (L.step a).low).m *
              (L.slot (L.step a).low).b *
              (L.slot (L.step a).high).m *
              (L.slot (L.step a).high).b) +
            (2 + 2 * (L.d.η ^ 2 / 3)) *
              ((L.slot (L.step a).low).m *
                (L.slot (L.step a).high).m))) := by
      have hreward_eq : L'.reward R χ =
          ∑ a, (L'.slot (L.step a).low).reward
            (L'.slot (L.step a).high) L'.d R χ (L.step a).q := rfl
      rw [hreward_eq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun a _ => ?_
      set q := L.slot (L.step a).low with hqdef
      set q' := L.slot (L.step a).high with hq'def
      set p := (L.step a).q with hpdef
      have hpS : p.1 ∈ S := (hL.edges a).1
      obtain ⟨hlower, hupper, -, hlower2⟩ :=
        hstrip (scaleStrip r hr hr1 q) (scaleStrip r hr hr1 q')
          L.d χ p hpS
      have hmeet := Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.1
        (scaleStrip r hr hr1 q) (scaleStrip r hr hr1 q') p
      obtain ⟨-, hvol_le, -, -, -, -, hbank_le, hff_le, -⟩ := hmeet
      have hvol_r : (MeasureTheory.volume
            ((scaleStrip r hr hr1 q).meet
              (scaleStrip r hr hr1 q') p)).toReal ≤
          r * min q.ℓ q'.ℓ := by
        refine hvol_le.trans ?_
        show min (r * q.ℓ) (r * q'.ℓ) ≤ r * min q.ℓ q'.ℓ
        rw [← mul_min_of_nonneg _ _ hr.le]
      have hweight_nonneg : (0 : ℝ) ≤ weight p :=
        (weight_pos p).le
      have hcoef_nonneg : (0 : ℝ) ≤
          q.m * q.b * q'.m * q'.b :=
        mul_nonneg (mul_nonneg (mul_nonneg q.weight.le
          (le_trans zero_le_one q.bank_one)) q'.weight.le)
          (le_trans zero_le_one q'.bank_one)
      have hmm_nonneg : (0 : ℝ) ≤ q.m * q'.m :=
        mul_nonneg q.weight.le q'.weight.le
      have heta_nonneg : (0 : ℝ) ≤ 2 + 2 * (L.d.η ^ 2 / 3) := by
        have h : (0 : ℝ) ≤ L.d.η ^ 2 / 3 :=
          div_nonneg (sq_nonneg _) (by norm_num)
        linarith only [h]
      have hbank_bound :
          (∫ x in (scaleStrip r hr hr1 q).meet
              (scaleStrip r hr hr1 q') p,
            (scaleStrip r hr hr1 q).f x *
              (scaleStrip r hr hr1 q').f (x + shift p) *
              ((scaleStrip r hr hr1 q).bankAt x *
                (scaleStrip r hr hr1 q').bankAt (x + shift p))) ≤
          (q.m * q.b * q'.m * q'.b) * (r * min q.ℓ q'.ℓ) := by
        refine hbank_le.trans ?_
        show (q.m * q.b * q'.m * q'.b) *
              (MeasureTheory.volume
                ((scaleStrip r hr hr1 q).meet
                  (scaleStrip r hr hr1 q') p)).toReal ≤
            (q.m * q.b * q'.m * q'.b) * (r * min q.ℓ q'.ℓ)
        exact mul_le_mul_of_nonneg_left hvol_r hcoef_nonneg
      have hff_bound :
          (∫ x in (scaleStrip r hr hr1 q).meet
              (scaleStrip r hr hr1 q') p,
            (scaleStrip r hr hr1 q).f x *
              (scaleStrip r hr hr1 q').f (x + shift p)) ≤
          (q.m * q'.m) * (r * min q.ℓ q'.ℓ) := by
        refine hff_le.trans ?_
        show (q.m * q'.m) *
              (MeasureTheory.volume
                ((scaleStrip r hr hr1 q).meet
                  (scaleStrip r hr hr1 q') p)).toReal ≤
            (q.m * q'.m) * (r * min q.ℓ q'.ℓ)
        exact mul_le_mul_of_nonneg_left hvol_r hmm_nonneg
      have hff_nonneg :
          (0 : ℝ) ≤ ∫ x in (scaleStrip r hr hr1 q).meet
              (scaleStrip r hr hr1 q') p,
            (scaleStrip r hr hr1 q).f x *
              (scaleStrip r hr hr1 q').f (x + shift p) :=
        (Conjectures.Bsd.ClosureHwMeetKernelExact.1
          (scaleStrip r hr hr1 q) (scaleStrip r hr hr1 q')
          p).2.2.2.2.2.2.1
      have hbank_nonneg :
          (0 : ℝ) ≤ ∫ x in (scaleStrip r hr hr1 q).meet
              (scaleStrip r hr hr1 q') p,
            (scaleStrip r hr hr1 q).f x *
              (scaleStrip r hr hr1 q').f (x + shift p) *
              ((scaleStrip r hr hr1 q).bankAt x *
                (scaleStrip r hr hr1 q').bankAt (x + shift p)) :=
        (Conjectures.Bsd.ClosureHwMeetKernelExact.1
          (scaleStrip r hr hr1 q) (scaleStrip r hr hr1 q')
          p).2.2.2.2.2.2.2.2.1
      have habs : |(scaleStrip r hr hr1 q).reward
            (scaleStrip r hr hr1 q') L.d R χ p| ≤
          weight p * ((q.m * q.b * q'.m * q'.b) *
              (r * min q.ℓ q'.ℓ) +
            (2 + 2 * (L.d.η ^ 2 / 3)) *
              ((q.m * q'.m) * (r * min q.ℓ q'.ℓ))) := by
        rw [abs_le]
        constructor
        · have h1 : weight p * (-((2 + 2 * (L.d.η ^ 2 / 3)) *
                ∫ x in (scaleStrip r hr hr1 q).meet
                  (scaleStrip r hr hr1 q') p,
                (scaleStrip r hr hr1 q).f x *
                  (scaleStrip r hr hr1 q').f (x + shift p))) ≤
              (scaleStrip r hr hr1 q).reward
                (scaleStrip r hr hr1 q') L.d R χ p := hlower2
          have h2 : -(weight p * ((q.m * q.b * q'.m * q'.b) *
                  (r * min q.ℓ q'.ℓ) +
                (2 + 2 * (L.d.η ^ 2 / 3)) *
                  ((q.m * q'.m) * (r * min q.ℓ q'.ℓ)))) ≤
              weight p * (-((2 + 2 * (L.d.η ^ 2 / 3)) *
                ∫ x in (scaleStrip r hr hr1 q).meet
                  (scaleStrip r hr hr1 q') p,
                (scaleStrip r hr hr1 q).f x *
                  (scaleStrip r hr hr1 q').f (x + shift p))) := by
            have hff' : (2 + 2 * (L.d.η ^ 2 / 3)) *
                  (∫ x in (scaleStrip r hr hr1 q).meet
                    (scaleStrip r hr hr1 q') p,
                  (scaleStrip r hr hr1 q).f x *
                    (scaleStrip r hr hr1 q').f (x + shift p)) ≤
                (2 + 2 * (L.d.η ^ 2 / 3)) *
                  ((q.m * q'.m) * (r * min q.ℓ q'.ℓ)) :=
              mul_le_mul_of_nonneg_left hff_bound heta_nonneg
            have hbank' : (0 : ℝ) ≤
                (q.m * q.b * q'.m * q'.b) * (r * min q.ℓ q'.ℓ) :=
              mul_nonneg hcoef_nonneg
                (mul_nonneg hr.le (le_min q.pos.le q'.pos.le))
            nlinarith only [hff', hbank', hweight_nonneg,
              mul_nonneg hweight_nonneg hbank']
          linarith only [h1, h2]
        · refine hupper.trans ?_
          have hff' : (2 + 2 * (L.d.η ^ 2 / 3)) *
                (∫ x in (scaleStrip r hr hr1 q).meet
                  (scaleStrip r hr hr1 q') p,
                (scaleStrip r hr hr1 q).f x *
                  (scaleStrip r hr hr1 q').f (x + shift p)) ≤
              (2 + 2 * (L.d.η ^ 2 / 3)) *
                ((q.m * q'.m) * (r * min q.ℓ q'.ℓ)) :=
            mul_le_mul_of_nonneg_left hff_bound heta_nonneg
          have hsum : (∫ x in (scaleStrip r hr hr1 q).meet
                  (scaleStrip r hr hr1 q') p,
                (scaleStrip r hr hr1 q).f x *
                  (scaleStrip r hr hr1 q').f (x + shift p) *
                  ((scaleStrip r hr hr1 q).bankAt x *
                    (scaleStrip r hr hr1 q').bankAt
                      (x + shift p))) +
                (2 + 2 * (L.d.η ^ 2 / 3)) *
                  (∫ x in (scaleStrip r hr hr1 q).meet
                    (scaleStrip r hr hr1 q') p,
                  (scaleStrip r hr hr1 q).f x *
                    (scaleStrip r hr hr1 q').f (x + shift p)) ≤
              (q.m * q.b * q'.m * q'.b) * (r * min q.ℓ q'.ℓ) +
                (2 + 2 * (L.d.η ^ 2 / 3)) *
                  ((q.m * q'.m) * (r * min q.ℓ q'.ℓ)) := by
            linarith only [hbank_bound, hff']
          exact mul_le_mul_of_nonneg_left hsum hweight_nonneg
      refine habs.trans ?_
      have heq : weight p * ((q.m * q.b * q'.m * q'.b) *
              (r * min q.ℓ q'.ℓ) +
            (2 + 2 * (L.d.η ^ 2 / 3)) *
              ((q.m * q'.m) * (r * min q.ℓ q'.ℓ))) =
          r * (weight p * min q.ℓ q'.ℓ *
            ((q.m * q.b * q'.m * q'.b) +
              (2 + 2 * (L.d.η ^ 2 / 3)) * (q.m * q'.m))) := by
        ring
      rw [heq]
    obtain ⟨L'', -, -, -, hslots'', -, -, -, hcov_lo, hcov_hi,
      -, -, -, -⟩ :=
      Conjectures.Bsd.ClosureHwEllScaleLegal L hL r hr hr1
    have hcover_eq : L'.cover = L''.cover := by
      apply cover_eq_of_slots
      intro j
      obtain ⟨hx, hℓ, hm, -, hb, -⟩ := hslots'' j
      exact ⟨hx.symm, hℓ.symm, hm.symm, hb.symm⟩
    exact ⟨L', hlegal, rfl, rfl, rfl,
      fun j => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hbound,
      by rw [hcover_eq]; exact hcov_lo,
      by rw [hcover_eq]; exact hcov_hi⟩
