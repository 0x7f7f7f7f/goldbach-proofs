import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Patterns
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Probe1
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Poles
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Cutoff
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Selection
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Network
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Sieve4

-- Rational.Probe.Joint
section

/-!
The rank input below is exactly the same as the hypothesis of
HqqPT.paired_of_triangles. It is only used on areas with a prescribed
nontrivial first descent class.
-/

namespace Hqq17.Probe
open HqqPT

def Triangles : Prop :=
  ∀ N j : ℕ, Squarefree N → N % 8 = 5 → j ∣ N → j % 8 = 7 →
    Rigid N.primeFactors j.primeFactors → Triangle N

theorem rigid_of_both {N j e : ℕ} (h : Both N j e) :
    Rigid N.primeFactors j.primeFactors := by
  intro A B hAB
  exact (h A B hAB).imp_right fun h p hp => (h p hp).1

def Networks : Prop :=
  ∀ {j k r w : ℕ}, Hexagon.Inputs j k r w → Hexagon.Result j k r w

private theorem scaled {b B j w m k e f L r : ℚ} (hk : IsSquare ((1-b)/k))
    (hk0 : 0 < k) (hb : 0 < b) (hb' : b < 1) (hp : 0 < B)
    (hj : 0 < j) (hw : 0 < w) (hm : 0 < m) (hr : r ≠ 0)
    (hJ : IsSquare (b/j)) (hB : IsSquare (B/w))
    (hR : IsSquare (r/L)) (hEF : IsSquare (e*f/r))
    {a x y c z v : ℚ} (hx : x ≠ 0) (hz : z ≠ 0)
    (ha : a^4-(j*w)^2=m*x^2) (ha' : a^2+j*w=2*e*y^2)
    (hc : c^4-j^2=m*k*z^2) (hc' : c^2+j=2*f*v^2) :
    ∃ s t : ℚ, crossTest b B L s t := by
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp hJ
  obtain ⟨d,hd⟩ := (isSquare_iff_exists_sq _).mp hB
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp hk
  have hu0 : u ≠ 0 := fun h => (div_pos hb hj).ne' (by rw [hu,h]; norm_num)
  have hd0 : d ≠ 0 := fun h => (div_pos hp hw).ne' (by rw [hd,h]; norm_num)
  have ht0 : t ≠ 0 := fun h => (div_pos (sub_pos.mpr hb') hk0).ne' (by rw [ht,h]; norm_num)
  have hbu := (div_eq_iff hj.ne').mp hu
  have hBd := (div_eq_iff hw.ne').mp hd
  have hkt := (div_eq_iff hk0.ne').mp ht
  have hprod : (1-b)*((a*(u*d))^4-(B*b)^2)*((c*u)^4-b^2) =
      (m*k*t*x*z*u^4*d^2)^2 := by
    rw [hkt,show (a*(u*d))^4-(B*b)^2 = (a^4-(j*w)^2)*(u*d)^4 by rw [hbu,hBd]; ring,
      show (c*u)^4-b^2 = (c^4-j^2)*u^4 by rw [hbu]; ring,ha,hc]
    ring
  refine ⟨a*(u*d),c*u,(isSquare_iff_exists_sq _).mpr ⟨_,hprod⟩,
    by rw [hprod]; positivity,?_,by positivity⟩
  have hf := hEF.mul hR
  rw [div_mul_div_cancel₀ hr] at hf
  rw [show (a*(u*d))^2+B*b = (a^2+j*w)*(u*d)^2 by rw [hbu,hBd]; ring,
    show (c*u)^2+b = (c^2+j)*u^2 by rw [hbu]; ring,ha',hc']
  convert hf.mul (IsSquare.sq (2*y*v*u^2*d)) using 1
  ring

theorem joint (tri : Triangles) (net : Networks) {j k r w : ℕ} (h : Hexagon.Inputs j k r w)
    {b B L : ℚ} (hb : 0 < b) (hb' : b < 1) (hp : 0 < B) (hL : 0 < L)
    (hJ : IsSquare (b/j)) (hK : IsSquare ((1-b)/k)) (hR : IsSquare ((r:ℚ)/L))
    (hB : IsSquare (B/w)) : ∃ s t : ℚ, pass b B L s t := by
  obtain ⟨m,e,f,hm,he,hf,hs₁,hs₂,h₁,h₂,h₃,h₄,h₅⟩ := net h
  have hj := h.input.jpos
  have hw := h.hβ
  have hk := h.input.kpos
  have h8 : j*w % 8 = 7 := by rw [Nat.mul_mod,h.input.j8,h.b8]
  have ha := tri _ _ hs₁ h₁ (dvd_mul_right _ _) h8 (rigid_of_both h₃)
  obtain ⟨a,x,y,hx,ea,ea'⟩ :=
    h₃.parameter (Nat.mul_pos hj (by omega)) he hs₁ h₁ ha
  rw [Nat.mul_assoc j m k] at hf hs₂ h₂ h₄
  have ht := tri _ _ hs₂ h₂ (dvd_mul_right _ _) h.input.j8 (rigid_of_both h₄)
  obtain ⟨c,z,v,hz,ec,ec'⟩ := h₄.parameter hj hf hs₂ h₂ ht
  rw [Nat.cast_mul] at ea ea' ec
  obtain ⟨s,t,hst⟩ := scaled hK (by positivity) hb hb' hp (by positivity) (by positivity)
    (by positivity) (Nat.cast_ne_zero.mpr h.rsq.ne_zero) hJ hB hR h₅ hx hz ea ea' ec ec'
  exact ⟨s,t,hp.ne',hL.ne',Or.inl hst⟩

end Hqq17.Probe

end

-- Rational.Probe.Forward
section

/-!
The grid is chosen after the triple and nonnegative parameter determine
the progression offset.
Only the two free points depend on the simultaneous reduction orders.
-/

namespace Hqq17.Probe

theorem positive_grid (tri : Triangles) (net : Networks)
    {t : Fin 2 → ℚ} (g : Grid t) (ht : ∀ i, 12 < t i) (l : ℕ) (x : Data)
    (hD : modulus (largeIndex l) ∣ g.D)
    (hp : ∀ i, g.p i % (origin (largeIndex l)*batch (largeIndex l)) = 1)
    (hu : ∀ i, active g x i) :
    ∃ s r : ℚ, check t (largeIndex l) s r x := by
  let n := largeIndex l
  let q := damp (batch n) (marked t) (signal t x)
  obtain ⟨hn,hb,hb'⟩ := g.bounds ht n q
  have hB : 0 < mix n := by rw [← batch_cast]; exact Nat.cast_pos.mpr (batch_pos n)
  have ok : ∃ s r : ℚ, pass (value t n q) (mix n) (signClass n) s r := by
    rcases g.branches l (signal t x) hD hp hu hb hb' with h | ⟨j,k,r,w,h,hw⟩
    · exact fallback n h hB.ne'
    exact joint tri net (hw.inputs h) hb hb' hB (tag_pos n) h.hJ h.hK h.hR hw.ratio
  obtain ⟨s,r,h⟩ := ok
  refine ⟨s,r,?_⟩
  change bottom (dye n*marked t) (signClass n) (damp (mix n) (marked t) (signal t x)) ≠ 0 ∧
    pass (value t n (damp (mix n) (marked t) (signal t x))) (mix n) (signClass n) s r
  have he : damp (mix n) (marked t) (signal t x) = q := by simp only [q,batch_cast]
  rw [he]
  exact ⟨hn,h⟩

theorem complete (tri : Triangles) (net : Networks) {C : ℕ} (hc : 0 < C)
    (avail : Available C) (cal : Calibration (fixed C)) (b : Base) :
    Complete cal b := by
  intro n l
  let u := integerTriple n
  let N := samples b n
  obtain ⟨η,g,ho,ht,hD,hm,hp,hs⟩ := choose_grid avail cal u N (largeIndex l)
  obtain ⟨a,z,hr,hu⟩ := aligned g b hc hm hs n
  obtain ⟨s,r,h⟩ := positive_grid tri net g ht l _ hD hp hu
  exact ⟨(η,s,r),a,z,ho,hr,h⟩

end Hqq17.Probe

end

-- Rational.Probe.Graphs
section

/-! Graphs for finite sums and products of the local functions, the
additional quadratic character, and the two square conditions. -/

namespace Hqq17.Formula
open HqqDSL (Chart)
open HqqField HqqGlobal Probe
noncomputable section

variable {X : Type} [Chart X]

namespace AF
variable {F : Type} [Field F] [Chart F] [AField F] {ι : Type}

theorem prod (s : Finset ι) {f : X → ι → F} (hf : ∀ i, AF (fun x => f x i)) :
    AF (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact AF.const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).fmul ih

theorem sum (s : Finset ι) {f : X → ι → F} (hf : ∀ i, AF (fun x => f x i)) :
    AF (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact AF.const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).fadd ih

end AF

namespace PointMap

variable {H U V W : X → G}

theorem pole (h : PointMap H) : AF (fun x => Anchor.pole (H x)) :=
  h.1.finv

theorem param (h : PointMap H) : AF (fun x => Anchor.param (H x)) := by
  have he (P : G) : Anchor.param P = -(P.xRep 0) / HqqDSL.ordinate P := by
    cases P with
    | zero => exact (div_zero _).symm
    | some x y hp => rfl
  simp_rw [he]
  exact h.1.fneg.fdiv h.2.2

theorem reg (hh : PointMap H) (hu : PointMap U) (hv : PointMap V) (hw : PointMap W) :
    AP (fun x => Anchor.regular (H x) (U x) (V x) (W x)) := by
  have hn := AF.const (X := X) (0 : K)
  exact (hh.pole.ne hn).and ((hu.pole.ne hn).and ((hv.pole.ne hn).and (hw.pole.ne hn)))

theorem entry {q : X → ℚ} (hq : AF q)
    (hh : PointMap H) (hu : PointMap U) (hv : PointMap V) (hw : PointMap W) (i : Fin 6) :
    AF (fun x => entries (q x) (H x) (U x) (V x) (W x) i) := by
  fin_cases i
  · exact hh.pole
  · exact hu.pole
  · exact hv.pole.star
  · exact hw.pole.star
  · exact (hu.param.fdiv hh.param).fsub hq.ratK
  · exact (hw.param.fdiv hv.param).star.fsub hq.ratK

end PointMap

namespace AF

variable {t : X → Fin 2 → ℚ} {J L q : X → ℚ}

theorem markGroup (ht : ∀ i, AF (fun x => t x i)) (a : Fin 12) :
    AF (fun x => group (t x) a) :=
  ((ht 0).sub (AF.const _)).mul ((ht 1).sub (AF.const _))

theorem markProduct (ht : ∀ i, AF (fun x => t x i)) :
    AF (fun x => marked (t x)) :=
  (AF.const _).mul (AF.prod _ (markGroup ht))

theorem wt {z : X → K} (hJ : AF J) (hz : AF z) :
    AF (fun x => weight (J x) (z x)) := by
  have h := (AF.const (11:K)).fmul hJ.ratK
  exact h.fdiv (h.fadd (hz.fpow 4))

theorem traceK {z : X → K} (hz : AF z) : AF (fun x => trace (z x)) :=
  ((AF.const 2).mul hz.re).add hz.im

theorem sig {z : X → Data} (ht : ∀ i, AF (fun x => t x i))
    (hz : ∀ a i, AF (fun x => z x a i)) :
    AF (fun x => signal (t x) (z x)) := by
  have hJ := markProduct ht
  apply traceK
  apply AF.sum
  intro a
  exact (hJ.wt (markGroup ht a).ratK).fmul (AF.prod _ (fun i => hJ.wt (hz a i)))

theorem tag {τ : X → ℚ} (ht : AF τ) : AF (fun x => orderTag (τ x)) :=
  (AF.const _).add ((AF.const _).mul ht)

theorem signLabel {τ : X → ℚ} (ht : AF τ) : AF (fun x => signClass (τ x)) :=
  ht.tag.div (AF.const _)

theorem color {τ : X → ℚ} (ht : AF τ) : AF (fun x => dye (τ x)) :=
  (((((AF.const 16).mul ht.tag).add (AF.const 31)).mul ht.tag).add (AF.const 16)).div (AF.const 63)

theorem denominator (hj : AF J) (hl : AF L) (hq : AF q) :
    AF (fun x => bottom (J x) (L x) (q x)) :=
  ((hq.pow 4).add hj).add (((AF.const 14).mul (hj.pow 9)).div (hl.pow 2))

theorem tester (hj : AF J) (hl : AF L) (hq : AF q) :
    AF (fun x => testValue (J x) (L x) (q x)) :=
  ((AF.const 112).mul hj).div ((denominator hj hl hq).pow 2)

end AF
end
end Hqq17.Formula

end

-- Rational.Probe.Formula
section

/-!
Explicit algebraic graphs for the whole query, including the fixed
exceptional locus. All point operations are by fixed integers.
-/

namespace Hqq17.Probe

open Formula HqqField HqqGlobal
open HqqDSL (Chart)
noncomputable section

variable {X : Type} [Chart X] {N : X → Points} {H U : X → G}
    {t : X → Fin 2 → ℚ} {u : X → Triple} {τ η : X → ℚ}

private theorem sample_graph (hn : ∀ i, PointMap (fun x => N x i)) (a : Fin 12) :
    PointMap (fun x => sample (N x) a) :=
  ((hn 0).add ((hn 1).zsmul a.val)).add ((hn 2).zsmul ((a.val:ℤ)^2))

theorem gap_graph (R : GapPolynomial) (hu : AF u)
    (hn : ∀ i, PointMap (fun x => N x i)) (ht : AF τ) :
    AF (fun x => gap R (u x) (N x) (τ x)) := by
  have he : AF (fun x => offset R (u x) (N x)) := by
    apply AF.aeval_int
    rintro (i|⟨i,h⟩)
    · exact hu.atIndex i
    · cases h
      · exact (hn i).1.im
      · exact (hn i).1.re
  have hz := (he.pow 24).add (ht.pow 24)
  exact (AF.const 13).add (hz.pow 8)

theorem clear_graph (ht : ∀ i, AF (fun x => t x i)) :
    AP (fun x => clearMarks (t x)) := by
  refine AP.all (fun x i => ∀ a : Fin 12, t x i ≠ (a.val : ℚ)) fun i => ?_
  exact AP.all (fun x (a : Fin 12) => t x i ≠ (a.val : ℚ))
    (fun _ => (ht i).ne (AF.const _))

theorem outside_graph (P : MvPolynomial (Fin 3) ℚ) {A : X → ℚ} (he : AF η) (ha : AF A) :
    AP (fun x => outside P (η x) (A x)) := by
  have hl : ∀ i : Fin 2, AF (fun x => lines (η x) (A x) i) := by
    intro i
    fin_cases i
    · exact he
    · exact he.add ha
  have hv : ∀ i : Fin 3, AF (fun x => ![η x,η x+A x,1] i) := by
    intro i
    fin_cases i
    · exact he
    · exact he.add ha
    · exact AF.const _
  exact (clear_graph hl).and ((AF.eval_rat hv P).ne (AF.const 0))

theorem data_graph (b : Base) (c : ℤ) (hu : AF u)
    (hn : ∀ i, PointMap (fun x => N x i)) (hh : PointMap H) (hz : PointMap U)
    (a : Fin 12) (j : Fin 6) : AF (fun x => data b c (u x) (N x) (H x) (U x) a j) := by
  have hq : AF (fun x => ratSample (u x) a) :=
    ((hu.atIndex 0).add ((AF.const (a.val:ℚ)).mul (hu.atIndex 1))).add
      ((AF.const ((a.val:ℚ)^2)).mul (hu.atIndex 2))
  exact PointMap.entry hq hh hz (hh.sub (PointMap.const _))
    (hz.sub ((sample_graph hn a).zsmul c)) j

theorem regular_graph (b : Base) (c : ℤ) (hn : ∀ i, PointMap (fun x => N x i))
    (hh : PointMap H) (hz : PointMap U) :
    AP (fun x => regular b c (N x) (H x) (U x)) :=
  AP.all (fun x a => Anchor.regular (H x) (U x) (H x - c • b.Q) (U x - c • sample (N x) a))
    (fun a => PointMap.reg hh hz (hh.sub (PointMap.const _)) (hz.sub ((sample_graph hn a).zsmul c)))

private theorem cross_graph {b B L s r : X → ℚ} (hb : AF b) (hB : AF B)
    (hL : AF L) (hs : AF s) (hr : AF r) :
    AP (fun x => crossTest (b x) (B x) (L x) (s x) (r x)) := by
  have hc := hB.mul hb
  have h₁ := (((AF.const (1:ℚ)).sub hb).mul ((hs.pow 4).sub (hc.pow 2))).mul
    ((hr.pow 4).sub (hb.pow 2))
  have h₂ := ((hs.pow 2).add hc).mul ((hr.pow 2).add hb)
  have hzero := AF.const (X := X) (0 : ℚ)
  exact h₁.isSquare.and ((h₁.ne hzero).and ((h₂.div hL).isSquare.and (h₂.ne hzero)))

theorem check_graph {s r : X → ℚ} {Y : X → Data} (ht : ∀ i, AF (fun x => t x i))
    (hc : AF τ) (hs : AF s) (hr : AF r) (hy : ∀ a i, AF (fun x => Y x a i)) :
    AP (fun x => check (t x) (τ x) (s x) (r x) (Y x)) := by
  have hM := AF.markProduct ht
  have hJ := hc.color.mul hM
  have hL := hc.signLabel
  have hB : AF (fun x => mix (τ x)) := (AF.const 1).add
    ((((AF.const 63).mul hc.color).mul ((hc.tag.pow 2).sub (AF.const 1))).div (AF.const 8))
  have hsig := AF.sig ht hy
  have hq := hsig.div ((AF.const 1).add ((hB.mul hM).mul (hsig.pow 2)))
  have hb := AF.tester hJ hL hq
  have hd := ((hL.sub (hs.pow 2)).sub (hr.pow 2)).isSquare
  have hzero := AF.const (X := X) (0 : ℚ)
  exact ((AF.denominator hJ hL hq).ne hzero).and
    ((hB.ne hzero).and ((hL.ne hzero).and
      ((cross_graph hb hB hL hs hr).or (((AF.const 1).sub hb).isSquare.and hd))))

theorem accept_graph {c : ℤ} (g : Calibration c) (b : Base) {r : X → Params}
    (hu : AF u) (hc : AF τ) (hr : AF r)
    (hn : ∀ i, PointMap (fun x => N x i)) (hh : PointMap H) (hz : PointMap U) :
    AP (fun x => accept g b (u x) (τ x) (r x) (N x) (H x) (U x)) := by
  have ha := gap_graph g.R hu hn hc
  have ht : ∀ i, AF (fun x => lines (r x).1 (gap g.R (u x) (N x) (τ x)) i) := by
    intro i
    fin_cases i
    · exact hr.fst
    · exact hr.fst.add ha
  refine (outside_graph g.P hr.fst ha).and ((regular_graph b c hn hh hz).and ?_)
  exact check_graph ht hc hr.snd.fst hr.snd.snd (data_graph b c hu hn hh hz)

theorem formula {c : ℤ} (g : Calibration c) (b : Base) :
    AP (readTest (test g b)) := by
  have hx := AF.id (X := Args)
  let v := fun x : Args => readPoints x.2.2.1 x.2.2.2
  have hp (i : Fin 5) : PointMap (fun x => b.m • v x i) :=
    ((PointMap.decode D).comp
      ((hx.snd.snd.fst.atIndex i).pair (hx.snd.snd.snd.atIndex i))).zsmul b.m
  have hn : ∀ i, PointMap (fun x => indices b (v x) i) := by
    intro i
    fin_cases i
    · exact hp 0
    · exact hp 1
    · exact hp 2
  have hshift : AF (fun x : Args => shift x.1.2) :=
    (AF.const 1709).add ((AF.const 1849).mul hx.fst.snd)
  exact accept_graph g b hx.fst.fst hshift hx.snd.fst hn (hp 3) (hp 4)

end
end Hqq17.Probe

end

-- Rational.Probe.Safety
section

/-! Soundness of the compressed contact check at arbitrary rational
coordinates. No restriction on the prime supports is part of the query. -/

namespace Hqq17.Probe

open HqqGlobal HqqField
noncomputable section

private theorem unit_value {p : ℕ} [Fact p.Prime] {x : ℚ}
    (h : ¬ p ∣ x.num.natAbs * x.den) : padicValRat p x = 0 := by
  have hn : ¬ p ∣ x.num.natAbs := fun hp => h (dvd_mul_of_dvd_left hp _)
  have hd : ¬ p ∣ x.den := fun hp => h (dvd_mul_of_dvd_right hp _)
  rw [padicValRat_def,padicValInt,Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr hn)),
    Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr hd))]
  norm_num

private theorem damp_small {p : ℕ} [Fact p.Prime] {B J q : ℚ}
    (hb : B ≠ 0) (hB : padicValRat p B = 0) (hJ : padicValRat p J = 1)
    (hq : ‖(q : ℚ_[p])‖ < 1) : ‖(damp B J q : ℚ_[p])‖ < 1 := by
  have hj : J ≠ 0 := by intro h; simp [h] at hJ
  have hs : ‖(B : ℚ_[p]) * J‖ < 1 := by
    have h := HqqFilter.norm_cmp (p := p) (mul_ne_zero hb hj) (one_ne_zero : (1:ℚ) ≠ 0)
      (by rw [padicValRat.mul hb hj,hB,hJ,padicValRat.one]; decide)
    simpa only [Rat.cast_mul,Rat.cast_one,norm_one] using h
  have hm : ‖(B : ℚ_[p]) * J * (q : ℚ_[p])^2‖ < 1 := by
    rw [norm_mul,norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) hs
      (pow_le_one₀ (norm_nonneg _) hq.le)
  rw [damp,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_mul,
    Rat.cast_pow,norm_div,HqqShort.norm_plus (a := (1:ℚ_[p])) (hm.trans_eq norm_one.symm),
    norm_one, div_one]
  exact hq

private theorem mask_valuation {p : ℕ} [Fact p.Prime] {τ : ℚ} (h : ¬ p ∣ baseTag τ) :
    padicValRat p (signClass τ) ≤ 0 ∧ padicValRat p (dye τ) = 0 := by
  have hn : ¬ p ∣ (dye τ).num.natAbs := fun hp =>
    h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp _) _)
  have hd : ¬ p ∣ (dye τ).den := fun hp =>
    h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp _) _)
  refine ⟨le_of_not_gt fun hs => h (dvd_mul_of_dvd_left (num_positive hs) _),?_⟩
  rw [padicValRat_def,padicValInt,
    Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr hn)),
    Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr hd))]
  norm_num

theorem recognized (b : Base) (c : ℤ) (u : Triple) (n : Fin 3 → ℤ)
    (τ s r : ℚ) (h z : ℤ) (t : Fin 2 → ℚ) (ht : clearMarks t)
    (hr : regular b c (samples b n) (h • b.Q) (z • b.Q))
    (hx : check t τ s r (data b c u (samples b n) (h • b.Q) (z • b.Q))) :
    Masked c u n τ t := by
  classical
  intro p hm hc hl
  obtain ⟨hs,h25,_⟩ := Finset.mem_filter.mp hm
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  have hp := Nat.prime_of_mem_primeFactors hj
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hJ,hv⟩ := contact_value ht hm
  obtain ⟨hL,hC⟩ := mask_valuation (τ := τ) (p := p)
    (fun h => hl (dvd_mul_of_dvd_left h _))
  have hB := unit_value (x := mix τ) (p := p) (fun h => hl (dvd_mul_of_dvd_right h _))
  have hscale : padicValRat p (dye τ * marked t) = 1 := by
    rw [padicValRat.mul (dye_pos τ).ne' (marked_ne ht),hC,hJ,zero_add]
  obtain ⟨hn,hq⟩ := hx
  have hgood := no_bad_signal h25 hscale hL hq.2.1 (hq.avoid hB) hn
  obtain ⟨f,a,ha,hall⟩ := recover hv (fun hs => hgood (damp_small hq.1 hB hJ hs))
  rw [rat_local p] at ha
  refine ⟨a,group_touched ht a ha,?_⟩
  specialize hr a
  unfold data at hall
  rw [sample_eq] at hr
  simp only [sample_eq] at hall
  exact Anchor.sound hp f (int_local p _) b _ h z c (intSample n a) hc hr hall

theorem sound {c : ℤ} (g : Calibration c) (b : Base) (u : Triple) (τ : ℚ)
    (r : Params) (v : EPoints) (h : test g b u τ r v) :
    (∃ n, u = integerTriple n) ∧ -1 < τ := by
  obtain ⟨n,a,z,hv,ha,hz⟩ := as_indices b v
  rw [test,hv,ha,hz] at h
  obtain ⟨ho,hr,hx⟩ := h
  refine ⟨⟨n,funext ?_⟩,hx.2.bound⟩
  apply g.sound b u n (shift τ) r.1 ho hx.2.2.1 hx.2.1
  exact recognized b c u n (shift τ) r.2.1 r.2.2 a z _ ho.1 hr hx

end
end Hqq17.Probe

end

-- Rational.Probe.Reduction
section

namespace Hqq17.Probe
open MvPolynomial

theorem guard_of_radical (tri : Triangles) (net : Networks) (sel : Align.GridSelection)
    {P : MvPolynomial (Fin 3) ℚ} {d : ℕ} {C : ℝ}
    (hp : P ≠ 0) (hh : P.IsHomogeneous d) (h : RadicalEstimate P C) :
    Nonempty Guard := by
  obtain ⟨b,_⟩ := base_exists 1 one_ne_zero
  obtain ⟨m,hm,avail⟩ := sel
  have hn : fixed m ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hm.ne')
  obtain ⟨g⟩ := calibrate hp hh h (fixed m) hn
  exact ⟨⟨test g b,formula g b,full (complete tri net hm avail g b),sound g b⟩⟩

end Hqq17.Probe

end

-- Rational.Join
section

/-! Putting together the mixed integer source, the prime tuples,
the two labelled graphs, and the common local guard. -/

namespace Hqq17

theorem of_triangles_and_radical (tri : Probe.Triangles)
    {P : MvPolynomial (Fin 3) ℚ} {d : ℕ} {C : ℝ}
    (hp : P ≠ 0) (hh : P.IsHomogeneous d) (h : RadicalEstimate P C) :
    ¬ ComputablePred (Soluble 17) := by
  obtain ⟨g⟩ := Probe.guard_of_radical tri (fun h => hexagon h) Align.grid_selection hp hh h
  exact of_mixed_source g mixed_source

end Hqq17

end
