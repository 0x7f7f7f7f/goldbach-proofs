import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.CharP.Reduced
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup

/- 齐次多项式曲线、稠密性判据和切空间中的中心化子。 -/

namespace LiuWeyl

noncomputable section
namespace WG
open WY Polynomial

abbrev Weight (n : ℕ) := (Fin n → ℤ) → ℤ
def wt {n : ℕ} (i j : Fin n) : Weight n := fun w => w i - w j

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {d : ℕ} {A : Weight n}

def fits (G : Set (M k n)) (A : Weight n) (r : ℕ) (i j : Fin n) : Prop :=
  ∀ w, co G w → w i - w j = A w * ↑r

def aligned (G : Set (M k n)) (A : Weight n) (d : ℕ) (F : M k[X] n) : Prop :=
  ∀ r < d, ∀ i j, ¬ fits G A r i j → (F i j).coeff r = 0

def appJet (G : Set (M k n)) (d : ℕ) (F : M k[X] n) := point G (F.map (jet k d))

theorem eq_jet {F H : M k[X] n} :
    F.map (jet k d) = H.map (jet k d) ↔
    ∀ i j r, r < d → (F i j).coeff r = (H i j).coeff r := by
  rw [← Matrix.ext_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [Matrix.map_apply,Matrix.map_apply,← sub_eq_zero, ← map_sub, jet_zero, X_pow_dvd_iff]
  simp only [coeff_sub,sub_eq_zero]

def rescaleJ (k : Type) [Field k] (d : ℕ) (a : k) : Jet k d →ₐ[k] Jet k d :=
  Ideal.Quotient.liftₐ (XI k ^ d) ((jet k d).comp (aeval (C a * X))) (by
    intro f hf
    rw [XI, Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hf
    obtain ⟨g,rfl⟩ := hf
    rw [AlgHom.comp_apply,jet_zero,map_mul,map_pow,aeval_X,mul_pow]
    exact (dvd_mul_left _ _).mul_right _)

def twirl (A : Weight n) (w : Fin n → ℤ) (c : kˣ) (F : M k[X] n) : M k[X] n :=
  Ad w c (F.map (aeval (C ((c ^ (- A w) : kˣ) : k) * X)))

theorem twirl_coeff (A : Weight n) (w : Fin n → ℤ) (c : kˣ) (F : M k[X] n)
    (i j : Fin n) (r : ℕ) :
    (twirl A w c F i j).coeff r =
      ((c ^ (w i - w j - A w * ↑r) : kˣ) : k) * (F i j).coeff r := by
  rw [twirl,Ad_apply,Matrix.map_apply]
  simp only [algebraMap_eq,coeff_C_mul,← comp_eq_aeval,
    comp_C_mul_X_coeff]
  rw [sub_eq_add_neg (w i-w j), ← neg_mul,zpow_add,zpow_mul,zpow_natCast,
    Units.val_mul,Units.val_pow_eq_pow_val]
  ring

theorem twirl_jet (h : GroupData G) {w : Fin n → ℤ} (hw : co G w)
    (c : kˣ) {F : M k[X] n} (hf : appJet G d F) : appJet G d (twirl A w c F) := by
  let a := ((c ^ (- A w) : kˣ) : k)
  have he : (twirl A w c F).map (jet k d) =
      Ad w c ((F.map (jet k d)).map (rescaleJ k d a)) := by
    ext i j
    rw [Matrix.map_apply,twirl,Ad_apply,map_mul,AlgHom.commutes,Ad_apply]
    rfl
  unfold appJet
  rw [he]
  exact Ad_point h hw c (point_map hf _)

theorem twirl_low {w : Fin n → ℤ} (hw : co G w)
    (c : kˣ) {F : M k[X] n} (hf : aligned G A d F) :
    (twirl A w c F).map (jet k d) = F.map (jet k d) := by
  apply eq_jet.mpr
  intro i j r hr
  rw [twirl_coeff]
  by_cases ha : fits G A r i j
  · rw [ha w hw,sub_self,zpow_zero,Units.val_one,one_mul]
  · rw [hf r hr i j ha,mul_zero]

end WG
end

noncomputable section
namespace WG
open WY Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {d : ℕ} {A : Weight n}

def edit (a : k) (H F : M k[X] n) := F + (C a) • (H-F)

theorem edit_coeff (a : k) (H F : M k[X] n) (i j : Fin n) (r : ℕ) :
    (edit a H F i j).coeff r =
    (F i j).coeff r + a*((H i j).coeff r - (F i j).coeff r) := by
  rw [edit, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    coeff_add,coeff_C_mul,coeff_sub]

theorem edit_jet (hd : 1 ≤ d) (a : k) {H F : M k[X] n}
    (hf : appJet G (d+1) F) (hh : appJet G (d+1) H)
    (he : H.map (jet k d) = F.map (jet k d)) :
    appJet G (d+1) (edit a H F) := by
  have hc : (H.map (jet k (d+1))).map (cut k d.le_succ) =
      (F.map (jet k (d+1))).map (cut k d.le_succ) := by
    ext i j
    exact congrArg (fun v : M (Jet k d) n => v i j) he
  have hp := affine_point (cut_sq hd) hf hh hc (jet k (d+1) (C a))
  have e : (edit a H F).map (jet k (d+1)) =
      F.map (jet k (d+1)) + jet k (d+1) (C a) •
      (H.map (jet k (d+1)) - F.map (jet k (d+1))) := by
    ext i j
    simp only [edit,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.sub_apply,map_add,map_mul,map_sub]
  unfold appJet
  rw [e]
  exact hp

theorem align_next [Infinite k] (h : GroupData G) (hd : 1 ≤ d)
    {F : M k[X] n} (hf : appJet G (d+1) F) (ha : aligned G A d F) :
    ∃ H, appJet G (d+1) H ∧ H.map (jet k d) = F.map (jet k d) ∧
      aligned G A (d+1) H ∧
      ∀ i j, fits G A d i j → (H i j).coeff d = (F i j).coeff d := by
  have step (s : Finset (IX n)) :
      ∃ H, appJet G (d+1) H ∧ H.map (jet k d) = F.map (jet k d) ∧
        (∀ l ∈ s, ¬ fits G A d l.1 l.2 → (H l.1 l.2).coeff d = 0) ∧
        ∀ i j, fits G A d i j → (H i j).coeff d = (F i j).coeff d := by
    induction s using Finset.induction_on with
    | empty => exact ⟨F,hf,rfl,by simp,fun _ _ _ => rfl⟩
    | @insert u s _ ih =>
      obtain ⟨Y,hy,he,hs,ht⟩ := ih
      by_cases hfit : fits G A d u.1 u.2
      · refine ⟨Y,hy,he,?_,ht⟩
        intro i hi hno
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact (hno hfit).elim
        exact hs _ hi hno
      unfold fits at hfit
      push Not at hfit
      obtain ⟨w,hw,hn⟩ := hfit
      let b := w u.1 - w u.2 - A w * ↑d
      have hc : ∃ c : kˣ, ((c^b : kˣ) : k) ≠ 1 := by
        by_contra! ht'
        exact hn (sub_eq_zero.mp (zpow_eq_ext (k:=k) (a:=b) (b:=0)
          (fun c => by rw [ht',zpow_zero,Units.val_one])))
      obtain ⟨c,hc⟩ := hc
      let a := (1 - ((c^b : kˣ) : k))⁻¹
      have hal : aligned G A d Y := fun r hr i j hno =>
        (eq_jet.mp he i j r hr).trans (ha r hr i j hno)
      have et := twirl_low hw c hal
      refine ⟨_,edit_jet hd a hy (twirl_jet h hw c hy) et,?_,?_,?_⟩
      · refine Eq.trans (eq_jet.mpr ?_) he
        intro i j r hr
        rw [edit_coeff,eq_jet.mp et i j r hr,sub_self,mul_zero,add_zero]
      · intro l hl hno
        rw [edit_coeff, twirl_coeff]
        rcases Finset.mem_insert.mp hl with rfl|hl
        · have hu : a * (1 - ((c^b : kˣ) : k)) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hc.symm)
          calc
            _ = (1-a*(1-((c^b : kˣ) : k))) * (Y l.1 l.2).coeff d := by dsimp only [b]; ring
            _ = _ := by rw [hu,sub_self,zero_mul]
        · rw [hs l hl hno,mul_zero,sub_self,mul_zero,add_zero]
      · intro i j hfit
        rw [edit_coeff,twirl_coeff,hfit w hw,sub_self,zpow_zero,Units.val_one,one_mul,
          sub_self,mul_zero,add_zero,ht i j hfit]
  obtain ⟨H,hh,he,hs,ht⟩ := step Finset.univ
  refine ⟨H,hh,he,?_,ht⟩
  intro r hr i j hn
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hr'|rfl
  · exact (eq_jet.mp he i j r hr').trans (ha r hr' i j hn)
  · exact hs (i,j) (Finset.mem_univ _) hn

end WG
end

noncomputable section
namespace WG
open WY Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {d : ℕ} {A : Weight n}

theorem aligned.eq {F H : M k[X] n} (ha : aligned G A d F)
    (he : H.map (jet k d) = F.map (jet k d)) : aligned G A d H :=
  fun r hr i j hn => (eq_jet.mp he i j r hr).trans (ha r hr i j hn)

theorem jet_const (hd : 0 < d) (F : M k[X] n) :
    (F.map (jet k d)).map (eps k hd) = F.map (evalRingHom 0) := by
  ext i j
  rw [Matrix.map_apply,Matrix.map_apply,Matrix.map_apply,eps_jet]
  simp

theorem eq_const (hd : 0 < d) {F H : M k[X] n} (he : H.map (jet k d) = F.map (jet k d)) :
    H.map (evalRingHom 0) = F.map (evalRingHom 0) := by
  rw [← jet_const hd H,← jet_const hd F,he]

theorem prolong [PerfectField k] [Infinite k] (h : GroupData G) (hi : irred G) (hd : 1 ≤ d)
    {F : M k[X] n} (hf : appJet G d F) (ha : aligned G A d F)
    (h0 : F.map (evalRingHom 0) = 1) :
    ∃ H, appJet G (d+1) H ∧ H.map (jet k d) = F.map (jet k d) ∧
      aligned G A (d+1) H := by
  obtain ⟨z,hz,hc⟩ := lift_identity h hi (cut k d.le_succ) (cut_surj _)
    ⟨2,cut_sq hd⟩ _ (eps_unit hd) hf ((jet_const hd F).trans h0)
  choose f hF using fun i j => jet_surj (z i j)
  let Y := Matrix.of f
  have hY : Y.map (jet k (d+1)) = z := Matrix.ext hF
  have e : Y.map (jet k d) = F.map (jet k d) := by
    rw [← hc,← hY]
    rfl
  have hp : appJet G (d+1) Y := by unfold appJet; rw [hY]; exact hz
  obtain ⟨H,hh,he,ha',_⟩ := align_next h hd hp (ha.eq e)
  exact ⟨H,hh,he.trans e,ha'⟩

theorem prolong_to [PerfectField k] [Infinite k] (h : GroupData G) (hi : irred G)
    {F : M k[X] n} (hf : appJet G 2 F) (ha : aligned G A 2 F)
    (h0 : F.map (evalRingHom 0) = 1) (hd : 2 ≤ d) :
    ∃ H, appJet G d H ∧ H.map (jet k 2) = F.map (jet k 2) ∧ aligned G A d H := by
  induction d,hd using Nat.le_induction with
  | base => exact ⟨F,hf,rfl,ha⟩
  | succ d hd ih =>
    obtain ⟨Y,hy,he,hY⟩ := ih
    obtain ⟨H,hh,he',hH⟩ := prolong h hi (by omega : 1 ≤ d) hy hY
      ((eq_const (by decide) he).trans h0)
    refine ⟨H,hh,?_,hH⟩
    exact (eq_jet.mpr fun i j r hr => eq_jet.mp he' i j r (by omega)).trans he

def chop (d : ℕ) (F : M k[X] n) : M k[X] n := Matrix.of fun i j =>
  ∑ r ∈ Finset.range d, C ((F i j).coeff r) * X^r

theorem chop_coeff (F : M k[X] n) (i j : Fin n) (r : ℕ) :
    (chop d F i j).coeff r = if r < d then (F i j).coeff r else 0 := by
  rw [chop,Matrix.of_apply,finsetSum_coeff]
  simp

theorem chop_jet (d : ℕ) (F : M k[X] n) :
    (chop d F).map (jet k d) = F.map (jet k d) :=
  eq_jet.mpr fun i j r hr => by rw [chop_coeff,ite_eq_left hr]

end WG
end

noncomputable section
namespace WG
open WY Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {A : Weight n}

theorem of_jet2 {F : M k[X] n} (h : GroupData G) (hf : appJet G 2 F)
    (h0 : F.map (evalRingHom 0) = 1) :
    lie G (Matrix.of fun i j => (F i j).coeff 1) := by
  let x : M k n := Matrix.of fun i j => (F i j).coeff 1
  have he : (line x).map (jet k 2) = F.map (jet k 2) := by
    apply eq_jet.mpr
    intro i j r hr
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [line,Matrix.of_apply,coeff_add,coeff_C_zero,coeff_mul_X_zero,add_zero,
        coeff_zero_eq_eval_zero]
      exact congrArg (fun u : M k n => u i j) h0.symm
    · simp [line,x]
  rw [lie_jet h.one,firstJet,he]
  exact hf

theorem project_line [Infinite k] (h : GroupData G) {x : M k n} (hx : lie G x)
    (A : Weight n) :
    ∃ F, appJet G 2 F ∧ aligned G A 2 F ∧ F.map (evalRingHom 0) = 1 ∧
      ∀ i j, fits G A 1 i j → (F i j).coeff 1 = x i j := by
  have hp : appJet G (1+1) (line x) := (lie_jet h.one x).mp hx
  have h0 : (line x).map (evalRingHom 0) = 1 := by ext i j; simp [line]
  have ha : aligned G A 1 (line x) := by
    intro r hr i j hn
    have ne : i ≠ j := fun e => hn (fun _ _ => by simp [e,show r=0 by omega])
    have he : r = 0 := by omega
    simp [he,line,Matrix.one_apply_ne ne]
  obtain ⟨F,hf,he,hF,ht⟩ := align_next h le_rfl hp ha
  refine ⟨F,hf,hF,(eq_const (by decide) he).trans h0, fun i j hfit => ?_⟩
  rw [ht i j hfit]
  simp [line]

theorem wt_nonzero [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {x : M k n} (hx : lie G x)
    {i j : Fin n} (hij : i ≠ j) (hn : x i j ≠ 0) : ∃ w, co G w ∧ wt i j w ≠ 0 := by
  by_contra! hs
  obtain ⟨F,hf,hF,h0,he⟩ := project_line h hx (wt i j)
  have hd := of_jet2 h hf h0
  have hfix : fixed {w | co G w} (Matrix.of fun a b => (F a b).coeff 1) := by
    intro w hw a b hab
    apply hF 1 (by decide) a b
    intro hv
    have e := hv w hw
    rw [hs w hw,zero_mul] at e
    exact hab (sub_eq_zero.mp e)
  have e := central_lie_diag h hi hc ht hm hd hfix i j hij
  exact hn ((he i j (fun w _ => by simp [wt])).symm.trans e)

end WG
end

noncomputable section
namespace WG
open WY Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {d : ℕ} {A : Weight n}

theorem weight_bound (hn : ∃ w, co G w ∧ A w ≠ 0) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ r ≥ d, ∀ i j, ¬ fits G A r i j := by
  obtain ⟨w,hw,hne⟩ := hn
  let f : IX n → ℕ := fun a => (w a.1 - w a.2).natAbs
  let m := ∑ l, f l
  refine ⟨m+2,by omega,?_⟩
  intro r hr i j hf
  have hle : (w i - w j).natAbs ≤ m :=
    Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j))
  rw [hf w hw, Int.natAbs_mul,Int.natAbs_natCast] at hle
  have hl : r ≤ (A w).natAbs * r := Nat.le_mul_of_pos_left r (Int.natAbs_pos.mpr hne)
  omega

theorem jet_all {F : M k[X] n} (h : ∀ r ≥ d, appJet G r F) : point G F := by
  intro f hf
  ext r
  have hz := h (d+r+1) (by omega) f hf
  rw [← ev_map,jet_zero,X_pow_dvd_iff] at hz
  exact (hz r (by omega)).trans (coeff_zero _).symm

theorem terminates [PerfectField k] [Infinite k] (h : GroupData G) (hi : irred G)
    (hd : 2 ≤ d) (hb : ∀ r ≥ d, ∀ i j, ¬ fits G A r i j)
    {F : M k[X] n} (hf : appJet G d F) (ha : aligned G A d F)
    (h0 : F.map (evalRingHom 0) = 1) (hhi : ∀ r ≥ d, ∀ i j, (F i j).coeff r = 0) :
    point G F := by
  apply jet_all (d:=d)
  intro r hr
  induction r,hr using Nat.le_induction with
  | base => exact hf
  | succ r hr ih =>
    have ha' : aligned G A r F := by
      intro s hs i j hn
      rcases lt_or_ge s d with he|he
      · exact ha _ he i j hn
      · exact hhi _ he _ _
    obtain ⟨H,hh,he,hH⟩ := prolong h hi (by omega : 1 ≤ r) ih ha' h0
    have ee : F.map (jet k (r+1)) = H.map (jet k (r+1)) := by
      apply eq_jet.mpr
      intro i j s hs
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hs'|hs'
      · exact (eq_jet.mp he i j s hs').symm
      subst s
      rw [hhi r hr,hH r r.lt_succ_self i j (hb r hr i j)]
    unfold appJet
    rw [ee]
    exact hh

theorem polynomial_lift [PerfectField k] [Infinite k] (h : GroupData G) (hi : irred G)
    (hn : ∃ w, co G w ∧ A w ≠ 0) {F : M k[X] n} (hf : appJet G 2 F)
    (ha : aligned G A 2 F) (h0 : F.map (evalRingHom 0) = 1) :
    ∃ H : M k[X] n, point G H ∧ H.map (jet k 2) = F.map (jet k 2) ∧
      ∀ r i j, ¬ fits G A r i j → (H i j).coeff r = 0 := by
  obtain ⟨d,hd,hb⟩ := weight_bound hn
  obtain ⟨Z,hz,he,hZ⟩ := prolong_to h hi hf ha h0 hd
  have hz' : appJet G d (chop d Z) := by unfold appJet; rw [chop_jet]; exact hz
  have he' : (chop d Z).map (jet k 2) = F.map (jet k 2) :=
    (eq_jet.mpr fun i j r hr => eq_jet.mp (chop_jet d Z) i j r (by omega)).trans he
  have hal : aligned G A d (chop d Z) := hZ.eq (chop_jet _ _)
  have hall : ∀ r ≥ d, ∀ i j, (chop d Z i j).coeff r = 0 := by
    intro r hr i j
    simp [chop_coeff,not_lt.mpr hr]
  refine ⟨_,terminates h hi hd hb hz' hal ((eq_const (by decide) he').trans h0) hall,he',?_⟩
  intro r i j hn'
  rcases lt_or_ge r d with hr|hr
  · exact hal r hr i j hn'
  · exact hall _ hr _ _

end WG
end

noncomputable section
namespace WG
open WY Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {A : Weight n}
variable {B : Type} [CommRing B] [Algebra k B]

theorem Ad_det (w : Fin n → ℤ) (c : kˣ) (F : M B n) :
    (Ad w c F).det = F.det := by
  have he : pt w c * pt (-w) c = 1 := by rw [←pt_add,add_neg_cancel,pt_zero]
  rw [Ad,Matrix.det_mul,Matrix.det_mul,mul_right_comm,←Matrix.det_mul,←Matrix.map_mul,he,
    Matrix.map_one _ (map_zero _) (map_one _),Matrix.det_one,one_mul]

theorem homogeneous_det [Infinite k] (hn : ∃ w, co G w ∧ A w ≠ 0)
    {F : M k[X] n} (h0 : F.map (evalRingHom 0) = 1)
    (hf : ∀ r i j, ¬ fits G A r i j → (F i j).coeff r = 0) : F.det = 1 := by
  obtain ⟨w,hw,hne⟩ := hn
  have htw (c : kˣ) : twirl A w c F = F := by
    ext i j r
    rw [twirl_coeff]
    by_cases ha : fits G A r i j
    · rw [ha w hw,sub_self,zpow_zero,Units.val_one,one_mul]
    · rw [hf r i j ha,mul_zero]
  ext r
  by_cases hr : r = 0
  · subst r
    rw [coeff_zero_eq_eval_zero,coeff_one,ite_eq_left rfl]
    change evalRingHom 0 F.det = 1
    rw [RingHom.map_det]
    change (F.map (evalRingHom 0)).det = 1
    rw [h0,Matrix.det_one]
  rw [coeff_one,ite_eq_right hr]
  by_contra hnz
  have hz : -A w * (r : ℤ) = 0 := by
    apply zpow_eq_ext (k:=k)
    intro c
    have e := congrArg Matrix.det (htw c)
    rw [twirl,Ad_det] at e
    let a := ((c ^ (-A w) : kˣ) : k)
    have hcomp : F.det.comp (C a * X) = F.det := by
      rw [comp_eq_aeval,AlgHom.map_det]
      exact e
    have eq := congrArg (fun p : k[X] => p.coeff r) hcomp
    change (F.det.comp (C a * X)).coeff r = F.det.coeff r at eq
    rw [comp_C_mul_X_coeff] at eq
    rw [zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val,zpow_zero,Units.val_one]
    exact mul_left_cancel₀ hnz (eq.trans (mul_one _).symm)
  exact (mul_ne_zero (neg_ne_zero.mpr hne) (Int.ofNat_ne_zero.mpr hr)) hz

theorem root_curve_full [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {x : M k n} (hx : lie G x)
    {i j : Fin n} (hij : i ≠ j) (hn : x i j ≠ 0) :
    ∃ F : M k[X] n, point G F ∧ F.map (evalRingHom 0) = 1 ∧ F.det = 1 ∧
      (∀ a b, fits G (wt i j) 1 a b → (F a b).coeff 1 = x a b) ∧
      ∀ r a b, ¬ fits G (wt i j) r a b → (F a b).coeff r = 0 := by
  have hwt := wt_nonzero h hi hc ht hm hx hij hn
  obtain ⟨Y,hy,ha,h0,he⟩ := project_line h hx (wt i j)
  obtain ⟨F,hf,he',hf'⟩ := polynomial_lift h hi hwt hy ha h0
  have hF := (eq_const (by decide) he').trans h0
  exact ⟨F,hf,hF,homogeneous_det hwt hF hf',
    fun a b hab => (eq_jet.mp he' a b 1 (by decide)).trans (he a b hab),hf'⟩

open scoped Classical in
theorem root_curve [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {x : M k n} (hx : lie G x)
    {i j : Fin n} (hij : i ≠ j) (hn : x i j ≠ 0) :
    ∃ F : M k[X] n, point G F ∧ F.map (evalRingHom 0) = 1 ∧
      (∀ a b, (F a b).coeff 1 =
        if (∀ w, co G w → w a - w b = w i - w j) then x a b else 0) ∧ F.det = 1 := by
  obtain ⟨F,hf,h0,hd,he,hf'⟩ := root_curve_full h hi hc ht hm hx hij hn
  refine ⟨F,hf,h0,?_,hd⟩
  intro a b
  split
  · next hfit => exact he a b (by simpa [fits,wt] using hfit)
  · next hfit => exact hf' 1 a b (by simpa [fits,wt] using hfit)

end WG
end

noncomputable section
namespace WG

variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

def DiffAt (x : A →ₐ[k] k) (d : A →ₗ[k] k) : Prop :=
  ∀ a b, d (a*b) = x a * d b + x b * d a

def TangentFull (q : A →ₐ[k] B) (x : B →ₐ[k] k) : Prop :=
  ∀ d : A →ₗ[k] k, DiffAt (x.comp q) d → ∀ a, q a = 0 → d a = 0

theorem full_smooth [IsDomain A] [IsNoetherianRing A] [Algebra.Smooth k B]
    (q : A →ₐ[k] B) (hq : Function.Surjective q)
    (x : B →ₐ[k] k) (hfull : TangentFull q x) : ∀ a, q a = 0 → a = 0 := by
  let J := RingHom.ker q
  let y := x.comp q
  let m := RingHom.ker y
  let L := m*J
  have hj : J ≤ m := fun a ha => RingHom.mem_ker.mpr (by
    rw [AlgHom.comp_apply, RingHom.mem_ker.mp ha,map_zero])
  have hL : L ≤ J := Ideal.mul_le_right
  let p := Ideal.Quotient.mkₐ k L
  let u : (A ⧸ L) →ₐ[k] B := Ideal.Quotient.liftₐ L q (fun _ ha => RingHom.mem_ker.mp (hL ha))
  have hu (a) : u (p a) = q a := rfl
  have hs : Function.Surjective u := fun b => by
    obtain ⟨a,ha⟩ := hq b
    exact ⟨p a,ha⟩
  have hz (a : A) (ha : a ∈ m) (b : A ⧸ L) (hb : u b = 0) : p a*b = 0 := by
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
    change p a * p c = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul ha
      (show c ∈ J from RingHom.mem_ker.mpr hb))
  have hn : IsNilpotent (RingHom.ker u) := by
    refine ⟨2,?_⟩
    rw [pow_two,Ideal.zero_eq_bot,eq_bot_iff,Ideal.mul_le]
    intro a ha b hb
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.mem_bot.mpr (hz c (hj (RingHom.mem_ker.mpr (RingHom.mem_ker.mp ha)))
      _ (RingHom.mem_ker.mp hb))
  let e := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k B) u hs hn
  have he (b) : u (e b) = b := Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _
  let t := e.comp q
  let D := p.toLinearMap - t.toLinearMap
  have hD (a) : D a = p a - t a := rfl
  have ha (a) : u (D a) = 0 := by rw [hD,map_sub,hu,AlgHom.comp_apply,he,sub_self]
  have hc (a) (v : A ⧸ L) (hv : u v = 0) :
      p a * v = y a • v ∧ t a * v = y a • v := by
    have h₁ := hz (a - algebraMap k A (y a)) (RingHom.mem_ker.mpr
      (by rw [map_sub,y.commutes]; exact sub_self _)) _ hv
    rw [map_sub,p.commutes,sub_mul,sub_eq_zero,← Algebra.smul_def] at h₁
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (D a)
    have h₂ := hz b (hj (RingHom.mem_ker.mpr (show u (p b) = 0 by rw [show p b = _ from hb,ha]))) _ hv
    rw [show p b = _ from hb,hD,sub_mul,sub_eq_zero] at h₂
    exact ⟨h₁,h₂.symm.trans h₁⟩
  have hsub : J ≤ L := by
    intro a ha'
    have hpa : p a = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff k]
      intro f
      have hf : DiffAt y (f.comp D) := by
        intro b c
        have hd : D (b*c) = p b * D c + t c * D b := by
          rw [hD,hD,hD,map_mul,map_mul]
          ring
        rw [LinearMap.comp_apply,hd,(hc b _ (ha c)).1,(hc c _ (ha b)).2,
          map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        rfl
      have h := hfull (f.comp D) hf a (RingHom.mem_ker.mp ha')
      rwa [LinearMap.comp_apply,hD,AlgHom.comp_apply,RingHom.mem_ker.mp ha',map_zero,sub_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp hpa
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    m J (IsNoetherian.noetherian J) hsub
  have hr0 : r ≠ 0 := by
    intro e'
    have h := RingHom.mem_ker.mp hr
    rw [e',map_sub,map_zero,map_one,zero_sub,neg_eq_zero] at h
    exact one_ne_zero h
  exact fun a ha' => (mul_eq_zero.mp (hr' a (RingHom.mem_ker.mpr ha'))).resolve_left hr0

end WG
end

noncomputable section
namespace WG
variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem full_away [IsDomain A] [IsDomain B] [IsNoetherianRing A]
    (q : A →ₐ[k] B) (hq : Function.Surjective q)
    (x : B →ₐ[k] k) (hfull : TangentFull q x)
    (r : A) (hu : x (q r) ≠ 0) [Algebra.Smooth k (Localization.Away (q r))] :
    ∀ a, q a = 0 → a = 0 := by
  let S := Localization.Away r
  let R := Localization.Away (q r)
  let t := IsScalarTower.toAlgHom k A S
  let s := IsScalarTower.toAlgHom k B R
  have hr : q r ≠ 0 := fun h => hu (by rw [h,map_zero])
  have hr' : r ≠ 0 := fun h => hr (by rw [h,map_zero])
  let _ : IsDomain S := Localization.Away.isDomain hr'
  have ti : Function.Injective t := IsLocalization.injective S
    (powers_le_nonZeroDivisors_of_noZeroDivisors hr')
  have si : Function.Injective s := IsLocalization.injective R
    (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  let p := IsLocalization.Away.mapₐ S R q r
  have ps : Function.Surjective p := IsLocalization.Away.mapₐ_surjective_of_surjective r hq
  have pt (a) : p (t a) = s (q a) := by
    change IsLocalization.Away.map S R q.toRingHom r (algebraMap A S a) = _
    rw [IsLocalization.Away.map,IsLocalization.map_eq]
    rfl
  let hux : IsUnit (x (q r)) := isUnit_iff_ne_zero.mpr hu
  let y : R →ₐ[k] k := IsLocalization.Away.liftAlgHom (q r) hux
  have ys (b) : y (s b) = x b := IsLocalization.Away.lift_eq (q r) (g:=x.toRingHom) hux b
  have ys' (a) : (y.comp p) (t a) = (x.comp q) a := by
    rw [AlgHom.comp_apply,pt,ys,AlgHom.comp_apply]
  have hp : TangentFull p y := by
    intro d hd z hz
    have hd' : DiffAt (x.comp q) (d.comp t.toLinearMap) := by
      intro a b
      simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
      rw [hd,ys',ys']
    obtain ⟨m,a,hma⟩ := IsLocalization.Away.surj r z
    change z * t r ^ m = t a at hma
    have hqa : q a = 0 := si (by rw [← pt,← hma,map_mul,hz,zero_mul,map_zero])
    have hda : d (t a) = 0 := hfull _ hd' _ hqa
    rw [← hma,hd,AlgHom.comp_apply,hz,map_zero,zero_mul,zero_add,map_pow,ys',AlgHom.comp_apply] at hda
    exact (mul_eq_zero.mp hda).resolve_left (pow_ne_zero _ hu)
  intro a ha
  apply ti
  rw [map_zero]
  exact full_smooth p ps y hp _ (by rw [pt,ha,map_zero])

theorem full_dense [PerfectField k] [IsDomain A] [IsDomain B] [IsNoetherianRing A]
    [Algebra.FiniteType k B] (q : A →ₐ[k] B) (hq : Function.Surjective q)
    (h : ∀ b : B, b ≠ 0 → ∃ x : B →ₐ[k] k, x b ≠ 0 ∧ TangentFull q x) :
    ∀ a, q a = 0 → a = 0 := by
  obtain ⟨b,hb,hs⟩ := smooth_principal (k := k) B
  obtain ⟨r,rfl⟩ := hq b
  obtain ⟨x,hx,hf⟩ := h _ hb
  exact full_away q hq x hf r hx

end WG
end

noncomputable section
namespace WC
open MvPolynomial

variable {k ι : Type} [Field k]

theorem euler_coeff (f : MvPolynomial ι k) (i : ι) (d : ι →₀ ℕ) :
    (X i * pderiv i f).coeff d = f.coeff d * (d i : k) := by
  classical
  rw [coeff_X_mul']
  by_cases h : d i = 0
  · rw [ite_eq_right (Finsupp.notMem_support_iff.mpr h), h, Nat.cast_zero, mul_zero]
  rw [ite_eq_left (Finsupp.mem_support_iff.mpr h), coeff_pderiv,
    Finsupp.sub_add_single_one_cancel h]
  have he := DFunLike.congr_fun (Finsupp.sub_add_single_one_cancel h) i
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at he
  rw [← Nat.cast_one (R := k), ← Nat.cast_add, he]

theorem pderiv_lt (f : MvPolynomial ι k) (i : ι) (hi : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  have hs : (X i * pderiv i f).support ⊆ f.support := by
    intro d hd
    rw [mem_support_iff, euler_coeff] at hd
    exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
  have h := totalDegree_le_of_support_subset hs
  rw [totalDegree_mul_of_isDomain (X_ne_zero i) hi, totalDegree_X] at h
  omega

theorem degree_pow (f : MvPolynomial ι k) (hf : f ≠ 0) (n : ℕ) :
    (f ^ n).totalDegree = n * f.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hf) hf, ih, Nat.succ_mul]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]

theorem pth_of_deriv (f : MvPolynomial ι k) (h : ∀ i, pderiv i f = 0) :
    ∃ g : MvPolynomial ι k, g ^ p = f := by
  classical
  let e (d : ι →₀ ℕ) := d.mapRange (fun n => n / p) (Nat.zero_div _)
  have hd (d) (hd : d ∈ f.support) : p • e d = d := by
    ext i
    have hc := euler_coeff f i d
    rw [h i, mul_zero] at hc
    change (0 : k) = _ at hc
    have hv := (mul_eq_zero.mp hc.symm).resolve_left (mem_support_iff.mp hd)
    have hv' : p ∣ d i := (CharP.cast_eq_zero_iff k p (d i)).mp hv
    change p • (d i / p) = d i
    exact Nat.mul_div_cancel' hv'
  have hp := (Fact.out : p.Prime).pos
  choose c hc using fun d => IsAlgClosed.exists_pow_nat_eq (f.coeff d) hp
  refine ⟨∑ d ∈ f.support, monomial (e d) (c d), ?_⟩
  rw [sum_pow_char p]
  refine (Finset.sum_congr rfl ?_).trans (as_sum f).symm
  intro d hdf
  rw [monomial_pow,hd d hdf,hc]

theorem detect (S : MvPolynomial ι k → Prop)
    (hC : ∀ a, S (C a) → a = 0) (hd : ∀ f, S f → ∀ i, S (pderiv i f))
    (hp : ∀ f, S (f ^ p) → S f) (f : MvPolynomial ι k) (hf : S f) : f = 0 := by
  induction f using WellFounded.induction (measure totalDegree).wf with
  | h f ih =>
    by_cases he : f.totalDegree = 0
    · rw [totalDegree_eq_zero_iff_eq_C.mp he] at hf ⊢
      rw [hC _ hf, map_zero]
    have hz (i : ι) : pderiv i f = 0 := by
      by_contra hne
      exact hne (ih _ (pderiv_lt f i hne) (hd f hf i))
    obtain ⟨g,rfl⟩ := pth_of_deriv p f hz
    have hg : g ≠ 0 := by
      intro h
      rw [h, zero_pow (Fact.out : p.Prime).ne_zero, totalDegree_zero] at he
      exact he rfl
    rw [degree_pow _ hg] at he
    have hlt : g.totalDegree < (g ^ p).totalDegree := by
      rw [degree_pow _ hg]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul he))
        (Fact.out : p.Prime).one_lt
    exact (hg (ih _ hlt (hp g hf))).elim

end WC
end

noncomputable section
namespace WC
open scoped TensorProduct nonZeroDivisors

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem tensor_field (F C : Type) [Field F] [CommRing C] [Nontrivial C]
    [Algebra A F] [Algebra A C] [Algebra F C] [IsScalarTower A F C]
    (i : B →ₐ[A] C) (x : B) (hx : x ⊗ₜ[A] 1 = 1 ⊗ₜ[A] x) :
    ∃ y : F, algebraMap F C y = i x := by
  obtain ⟨q,hq⟩ := (Algebra.linearMap F C).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F C).injective)
  have h1 : q 1 = 1 := by
    have h := LinearMap.congr_fun hq 1
    simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, map_one, LinearMap.id_apply] using h
  let t : B →ₗ[A] C := ((Algebra.linearMap F C).comp q).restrictScalars A ∘ₗ i.toLinearMap
  have ht : t 1 = 1 := by
    change algebraMap F C (q (i 1)) = 1
    rw [map_one, h1, map_one]
  refine ⟨q (i x), ?_⟩
  have h := congrArg (fun z => LinearMap.mul' A C (TensorProduct.map t i.toLinearMap z)) hx
  change t x * i 1 = t 1 * i x at h
  rw [map_one, ht, mul_one, one_mul] at h
  exact h

theorem integral_equalizer [IsDomain A] [IsIntegrallyClosed A] [Nontrivial B]
    (ht : ∀ s : A, s ≠ 0 → algebraMap A B s ∈ B⁰)
    (x : B) (hi : IsIntegral A x) (hx : x ⊗ₜ[A] 1 = 1 ⊗ₜ[A] x) :
    ∃ a : A, algebraMap A B a = x := by
  let S := Algebra.algebraMapSubmonoid B A⁰
  let C := Localization S
  have hs : S ≤ B⁰ := by
    rintro _ ⟨a,ha,rfl⟩
    exact ht a (nonZeroDivisors.ne_zero ha)
  have inj : Function.Injective (algebraMap B C) := IsLocalization.injective C hs
  have hC : Nontrivial C := Function.Injective.nontrivial inj
  let F := FractionRing A
  have hu (s : A⁰) : IsUnit (algebraMap A C s) := by
    rw [IsScalarTower.algebraMap_apply A B C]
    exact IsLocalization.map_units C (⟨algebraMap A B s, s, s.property, rfl⟩ : S)
  let f : F →+* C := IsLocalization.lift hu
  let : Algebra F C := f.toAlgebra
  have hFC : IsScalarTower A F C := IsScalarTower.of_algebraMap_eq
    fun a => (IsLocalization.lift_eq (S := F) hu a).symm
  let i := IsScalarTower.toAlgHom A B C
  obtain ⟨y,hy⟩ := tensor_field F C i x hx
  have hint : IsIntegral A (algebraMap F C y) := hy.symm ▸ hi.map i
  have hy' : IsIntegral A y := (isIntegral_algebraMap_iff (B := C)).mp hint
  obtain ⟨a,ha⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed A) hy'
  refine ⟨a,inj ?_⟩
  rw [← IsScalarTower.algebraMap_apply A B C, IsScalarTower.algebraMap_apply A F C, ha, hy]
  rfl

end WC
end

noncomputable section
namespace WC
open scoped TensorProduct nonZeroDivisors

variable (k : Type) [Field k] [IsAlgClosed k]
variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem nil_of_points [Algebra.FiniteType k B] (x : B)
    (h : ∀ e : B →ₐ[k] k, e x = 0) : IsNilpotent x := by
  have hB : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  rw [← mem_nilradical, nilradical, Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  rintro J ⟨_,hJ⟩
  let : Field (B ⧸ J) := Ideal.Quotient.field J
  have hdim : Module.Finite k (B ⧸ J) := finite_of_finite_type_of_isJacobsonRing k _
  let e : (B ⧸ J) →ₐ[k] k := IsAlgClosed.lift
  exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective
    ((h (e.comp (Ideal.Quotient.mkₐ k J))).trans (map_zero e).symm))

variable [Algebra A B] [IsScalarTower k A B] [Algebra.FiniteType k B]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem tensor_separation (x : B) (h : ∀ f g : B →ₐ[k] k,
    (∀ a : A, f (algebraMap A B a) = g (algebraMap A B a)) → f x = g x) :
    ∃ e : ℕ, (x ^ (p ^ e)) ⊗ₜ[A] 1 = 1 ⊗ₜ[A] (x ^ (p ^ e)) := by
  let C := B ⊗[A] B
  let i : B →ₐ[A] C := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[A] C := Algebra.TensorProduct.includeRight
  have hf : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  have ht : Algebra.FiniteType k C := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k B) (inferInstance : Algebra.FiniteType B C)
  have hz : IsNilpotent (i x - j x) := by
    apply nil_of_points k
    intro e
    rw [map_sub, sub_eq_zero]
    refine h (e.comp (i.restrictScalars k)) (e.comp (j.restrictScalars k)) ?_
    intro a
    change e (i (algebraMap A B a)) = e (j (algebraMap A B a))
    rw [i.commutes,j.commutes]
  obtain ⟨n,hn⟩ := hz
  have hge : n ≤ p ^ n := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hpow := pow_eq_zero_of_le hge hn
  refine ⟨n,?_⟩
  rcases subsingleton_or_nontrivial C with hC | hC
  · exact Subsingleton.elim _ _
  have ch : CharP C p := charP_of_injective_algebraMap (algebraMap k C).injective p
  rw [sub_pow_char_pow, sub_eq_zero, ← map_pow, ← map_pow] at hpow
  exact hpow

theorem integral_separation [IsDomain A] [IsIntegrallyClosed A] [Nontrivial B]
    (ht : ∀ s : A, s ≠ 0 → algebraMap A B s ∈ B⁰) (x : B) (hi : IsIntegral A x)
    (h : ∀ f g : B →ₐ[k] k,
      (∀ a : A, f (algebraMap A B a) = g (algebraMap A B a)) → f x = g x) :
    ∃ (e : ℕ) (a : A), algebraMap A B a = x ^ (p ^ e) := by
  obtain ⟨e,he⟩ := tensor_separation k p x h
  exact ⟨e,integral_equalizer ht _ (hi.pow _) he⟩

end WC
end

noncomputable section
namespace WC
open MvPolynomial
open scoped nonZeroDivisors

variable {k ι B : Type} [Field k] [CommRing B] [Algebra k B]
variable (p : ℕ) (t : MvPolynomial ι k →ₐ[k] B)

def FullDiff : Prop :=
  ∀ f b c, t f * b ^ p = c ^ p → ∀ i, t (pderiv i f) * b = 0

variable [IsAlgClosed k] [Fact p.Prime] [CharP k p] [IsReduced B] [Nontrivial B]

omit [IsReduced B] [Nontrivial B] in
theorem pow_factor {z b : B} (h : z * b = 0) (hp : p ≠ 0) : z * b ^ p = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [pow_succ', ← mul_assoc, h, zero_mul]

omit [Nontrivial B] in
theorem nondivisor (h : FullDiff p t) (f : MvPolynomial ι k) (hf : f ≠ 0) :
    t f ∈ B⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro b hb
  by_contra hne
  apply hf
  refine detect p (fun g => t g * b = 0) ?_ ?_ ?_ f hb
  · intro a ha
    by_contra h₀
    have hu := (isUnit_iff_ne_zero.mpr h₀).map (t.toRingHom.comp C)
    exact hne ((hu.mul_right_eq_zero).mp ha)
  · intro g hg i
    exact h g b 0 ((pow_factor p hg (Fact.out : p.Prime).ne_zero).trans
      (zero_pow (Fact.out : p.Prime).ne_zero).symm) i
  · intro g hg
    apply IsNilpotent.eq_zero
    refine ⟨p, ?_⟩
    rw [mul_pow, ← map_pow]
    exact pow_factor p hg (Fact.out : p.Prime).ne_zero

theorem injective (h : FullDiff p t) : Function.Injective t := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  exact nonZeroDivisors.ne_zero (nondivisor p t h f hne) hf

theorem unsaturate (h : FullDiff p t) (z : B) (e : ℕ)
    (f : MvPolynomial ι k) (hf : t f = z ^ (p ^ e)) : ∃ g, t g = z := by
  induction e generalizing f with
  | zero => exact ⟨f,by simpa using hf⟩
  | succ e ih =>
    rw [pow_succ, pow_mul] at hf
    have hd (i) : pderiv i f = 0 := by
      apply injective p t h
      have he := h f 1 (z ^ (p ^ e)) (by rw [one_pow, mul_one, hf]) i
      rwa [map_zero, ← mul_one (t (pderiv i f))]
    obtain ⟨g,rfl⟩ := pth_of_deriv p f hd
    have ch : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
    rw [map_pow] at hf
    exact ih g (frobenius_inj B p hf)

theorem descent [Algebra.FiniteType k B] (h : FullDiff p t) (x : B)
    (hi : let := t.toAlgebra; IsIntegral (MvPolynomial ι k) x)
    (hs : ∀ f g : B →ₐ[k] k, (∀ i, f (t (X i)) = g (t (X i))) → f x = g x) :
    ∃ a, t a = x := by
  let : Algebra (MvPolynomial ι k) B := t.toAlgebra
  have ht : IsScalarTower k (MvPolynomial ι k) B :=
    IsScalarTower.of_algebraMap_eq (fun a => (t.commutes a).symm)
  have hc (f g : B →ₐ[k] k)
      (hfg : ∀ a, f (algebraMap (MvPolynomial ι k) B a) = g (algebraMap _ B a)) :
      f x = g x := hs f g (fun i => hfg (X i))
  obtain ⟨e,a,ha⟩ := integral_separation k p (nondivisor p t h) x hi hc
  exact unsaturate p t h x e a ha

end WC
end

noncomputable section
namespace WC
open WG MvPolynomial

abbrev J (k : Type) [Field k] := Jet k 2
abbrev drop (k : Type) [Field k] : J k →ₐ[k] k := eps k (by decide : 0 < 2)

variable {k ι B : Type} [Field k] [CommRing B] [Algebra k B]

def τ (k : Type) [Field k] : J k := jet k 2 Polynomial.X
def jet2 (a b : k) : J k := algebraMap k (J k) a + algebraMap k (J k) b * τ k

theorem τ_sq (k : Type) [Field k] : τ k ^ 2 = 0 := by
  rw [τ, ← map_pow, jet_zero]

theorem jet2_eq (a b : k) :
    jet2 a b = jet k 2 (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
  rw [map_add, map_mul]
  rfl

theorem jet2_drop (a b : k) : drop k (jet2 a b) = a := by
  rw [jet2_eq, drop, eps_jet]
  simp

theorem jet2_right {a b c d : k} (h : jet2 a b = jet2 c d) : b = d := by
  rw [jet2_eq, jet2_eq, ← sub_eq_zero, ← map_sub, jet_zero, Polynomial.X_pow_dvd_iff] at h
  have he := h 1 (by decide)
  simpa [Polynomial.coeff_C, sub_eq_zero] using he

theorem jet2_repr (x : J k) : ∃ b : k, x = jet2 (drop k x) b := by
  obtain ⟨f,rfl⟩ := jet_surj x
  refine ⟨f.coeff 1, ?_⟩
  rw [jet2_eq, drop, eps_jet, ← sub_eq_zero, ← map_sub, jet_zero, Polynomial.X_pow_dvd_iff]
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simp [Polynomial.coeff_zero_eq_eval_zero]
  · simp [Polynomial.coeff_C]

theorem jet2_add (a b c d : k) : jet2 a b + jet2 c d = jet2 (a+c) (b+d) := by
  simp only [jet2, map_add]
  ring

theorem jet2_mul (a b c d : k) : jet2 a b * jet2 c d = jet2 (a*c) (b*c+a*d) := by
  unfold jet2
  rw [map_add, map_mul, map_mul, map_mul]
  calc
    _ = algebraMap k (J k) a * algebraMap k (J k) c +
        (algebraMap k (J k) b * algebraMap k (J k) c +
        algebraMap k (J k) a * algebraMap k (J k) d) * τ k +
        algebraMap k (J k) b * algebraMap k (J k) d * τ k ^ 2 := by ring
    _ = _ := by rw [τ_sq, mul_zero, add_zero]

theorem jet2_base (a : k) : jet2 a 0 = algebraMap k (J k) a := by simp [jet2]

theorem jet2_p (p : ℕ) [Fact p.Prime] [CharP k p] (x : J k) :
    x ^ p = jet2 (drop k x ^ p) 0 := by
  obtain ⟨b,h⟩ := jet2_repr x
  have h0 : Nontrivial (J k) := (drop k).toRingHom.domain_nontrivial
  have ch : CharP (J k) p := charP_of_injective_algebraMap (algebraMap k (J k)).injective p
  have ht := pow_eq_zero_of_le (Fact.out : p.Prime).two_le (τ_sq k)
  conv => lhs; rw [h, jet2]
  rw [add_pow_char, mul_pow, ht, mul_zero, add_zero, jet2_base, map_pow]

def JetFull (t : MvPolynomial ι k →ₐ[k] B) : Prop :=
  ∀ (a : B →ₐ[k] k) (i : ι), ∃ u : B →ₐ[k] J k,
    (∀ b, drop k (u b) = a b) ∧
    ∀ j, u (t (X j)) = jet2 (a (t (X j))) (a (t (pderiv i (X j))))

theorem eval_jet (t : MvPolynomial ι k →ₐ[k] B) (a : B →ₐ[k] k) (i : ι) (u : B →ₐ[k] J k)
    (hu : ∀ j, u (t (X j)) = jet2 (a (t (X j))) (a (t (pderiv i (X j)))))
    (f : MvPolynomial ι k) :
    u (t f) = jet2 (a (t f)) (a (t (pderiv i f))) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    change u (t (algebraMap k _ c)) = _
    rw [t.commutes, u.commutes, pderiv_C, map_zero, map_zero, jet2_base]
    rw [show t (C c) = algebraMap k B c from t.commutes c, a.commutes]
    rfl
  | add f g hf hg =>
    simp only [map_add, hf, hg, jet2_add]
  | mul_X f j hf =>
    rw [map_mul, map_mul, hf, hu j, jet2_mul, pderiv_mul]
    simp only [map_add,map_mul]

theorem full_diff [IsAlgClosed k] [Algebra.FiniteType k B] [IsReduced B]
    (p : ℕ) [Fact p.Prime] [CharP k p] (t : MvPolynomial ι k →ₐ[k] B)
    (ht : JetFull t) : FullDiff p t := by
  intro f b c he i
  apply IsNilpotent.eq_zero
  apply nil_of_points k
  intro a
  obtain ⟨u,hua,hu⟩ := ht a i
  have h := congrArg u he
  rw [map_mul, map_pow, map_pow, jet2_p, jet2_p, hua, hua, eval_jet t a i u hu,
    jet2_mul] at h
  have hz := jet2_right h
  rw [mul_zero,add_zero] at hz
  rw [map_mul]
  rcases mul_eq_zero.mp hz with h'|h'
  · exact mul_eq_zero.mpr (Or.inl h')
  · exact mul_eq_zero.mpr (Or.inr (eq_zero_of_pow_eq_zero h'))

end WC
end

noncomputable section
namespace WC
open WY WG

variable {k : Type} [Field k] {n : ℕ}

structure Frame (U : Submodule k (M k n)) where
  d : ℕ
  make : (Fin d → k) →ₗ[k] M k n
  read : M k n →ₗ[k] (Fin d → k)
  mem : ∀ v, make v ∈ U
  read_make : ∀ v, read (make v) = v
  make_read : ∀ x ∈ U, make (read x) = x

def frame (U : Submodule k (M k n)) : Frame U := by
  let Q := U.exists_isCompl.choose
  have hc : IsCompl U Q := U.exists_isCompl.choose_spec
  let e := (Module.finBasis k U).equivFun
  refine ⟨Module.finrank k U, U.subtype.comp e.symm.toLinearMap,
    e.toLinearMap.comp (U.projectionOnto Q hc), fun v => (e.symm v).property, ?_, ?_⟩
  · intro v
    change e (U.projectionOnto Q hc (e.symm v)) = _
    rw [Submodule.projectionOnto_apply_left, e.apply_symm_apply]
  · intro x hx
    change (e.symm (e (U.projectionOnto Q hc x)) : M k n) = x
    rw [e.symm_apply_apply, Submodule.projectionOnto_apply_of_mem_left hc hx]

namespace Frame
variable {U : Submodule k (M k n)} (F : Frame U)
variable {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]

def assemble (z : Fin F.d → B) : M B n := Matrix.of fun i j =>
  ∑ a, algebraMap k B (F.make (Pi.single a 1) i j) * z a

def project (x : M B n) (a : Fin F.d) : B :=
  ∑ i, ∑ j, algebraMap k B (F.read (Matrix.single i j 1) a) * x i j

theorem assemble_map (z : Fin F.d → B) (e : B →ₐ[k] C) :
    (F.assemble z).map e = F.assemble (fun a => e (z a)) := by
  ext i j
  simp only [assemble, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, AlgHom.commutes]

theorem project_map (x : M B n) (a : Fin F.d) (e : B →ₐ[k] C) :
    e (F.project x a) = F.project (x.map e) a := by
  simp only [project, map_sum, map_mul, AlgHom.commutes, Matrix.map_apply]

theorem assemble_base (z : Fin F.d → k) : F.assemble z = F.make z := by
  have he : (∑ a, z a • (Pi.single a 1 : Fin F.d → k)) = z := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i j
  have h := congrArg (fun y => F.make y i j) he
  simpa only [assemble, Matrix.of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    show algebraMap k k = RingHom.id k from rfl, RingHom.id_apply, smul_eq_mul, mul_comm] using h

theorem project_base (x : M k n) : F.project x = F.read x := by
  have he : (∑ i, ∑ j, x i j • (Matrix.single i j 1 : M k n)) = x := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using (Matrix.matrix_eq_sum_single x).symm
  funext a
  have h := congrArg (fun y => F.read y a) he
  simpa only [project, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    show algebraMap k k = RingHom.id k from rfl, RingHom.id_apply, smul_eq_mul, mul_comm] using h

def poly (z : P k n) : MvPolynomial (Fin F.d) k :=
  ev (F.assemble (MvPolynomial.X (R := k))) z

theorem poly_eval (z : P k n) (v : Fin F.d → k) :
    MvPolynomial.aeval v (F.poly z) = ev (F.make v) z := by
  rw [poly, ev_map, assemble_map, assemble_base]
  simp only [MvPolynomial.aeval_X]

def lift (f : MvPolynomial (Fin F.d) k) : P k n :=
  MvPolynomial.aeval (F.project (Matrix.of fun i j => (MvPolynomial.X (i,j) : P k n))) f

theorem lift_eval (f : MvPolynomial (Fin F.d) k) (x : M k n) :
    ev x (F.lift f) = MvPolynomial.aeval (F.read x) f := by
  let X : M (P k n) n := Matrix.of fun i j => MvPolynomial.X (i,j)
  have h : X.map (ev x) = x := by
    ext i j
    simp only [X, Matrix.map_apply, Matrix.of_apply, ev, MvPolynomial.aeval_X, coords]
  have he : (ev x).comp (MvPolynomial.aeval (F.project X)) = MvPolynomial.aeval (F.read x) := by
    ext a
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, project_map, h, project_base,
      MvPolynomial.aeval_X]
  exact DFunLike.congr_fun he f

end Frame
end WC
end

noncomputable section
namespace WC
open WY WG

variable {k : Type} [Field k] {n : ℕ}

theorem jet2_sum {α : Type} (s : Finset α) (a b : α → k) :
    (∑ i ∈ s, jet2 (a i) (b i)) = jet2 (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  simp only [jet2, map_sum, Finset.sum_mul, Finset.sum_add_distrib]

theorem jet2_mul_base (a b c : k) :
    algebraMap k (J k) a * jet2 b c = jet2 (a*b) (a*c) := by
  rw [← jet2_base, jet2_mul, zero_mul, zero_add]

def path (x y : M k n) : M (J k) n := Matrix.of fun i j => jet2 (x i j) (y i j)

theorem path_drop (x y : M k n) : (path x y).map (drop k) = x := by
  ext i j
  exact jet2_drop _ _

theorem path_zero (x : M k n) : path x 0 = x.map (algebraMap k (J k)) := by
  ext i j
  exact jet2_base _

theorem path_mul (x y a b : M k n) :
    path x y * path a b = path (x*a) (y*a + x*b) := by
  ext i j
  simp only [path, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, jet2_mul,
    jet2_sum, Finset.sum_add_distrib]

theorem path_inv {g : M k n} (hg : IsUnit g.det) (y : M k n) :
    (path g (g*y))⁻¹ = path g⁻¹ (-(y*g⁻¹)) := by
  apply Matrix.inv_eq_right_inv
  rw [path_mul, Matrix.mul_nonsing_inv _ hg, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel,
    path_zero]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem path_conj {g : M k n} (hg : IsUnit g.det) (y t u : M k n) :
    path g (g*y) * path t u * (path g (g*y))⁻¹ =
      path (g*t*g⁻¹) (g*(y*t - t*y + u)*g⁻¹) := by
  rw [path_inv hg, path_mul, path_mul]
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg, Matrix.neg_mul]
  rw [add_right_comm]

theorem path_point {G : Set (M k n)} (h : GroupData G)
    {g y : M k n} (hg : g ∈ G) (hy : lie G y) : point G (path g (g*y)) := by
  have hJ : firstJet y = path 1 y := by
    ext i j
    exact (jet2_eq _ _).symm
  have hu := point_left h hg ((lie_jet h.one _).mp hy)
  rwa [hJ, ← path_zero, path_mul, Matrix.mul_one, Matrix.zero_mul, zero_add] at hu

namespace Frame
variable {U : Submodule k (M k n)} (F : Frame U)

theorem assemble_jet (a b : Fin F.d → k) :
    F.assemble (fun i => jet2 (a i) (b i)) = path (F.make a) (F.make b) := by
  rw [← F.assemble_base, ← F.assemble_base b]
  ext i j
  simp only [assemble, path, Matrix.of_apply, jet2_mul_base, jet2_sum,
    show algebraMap k k = RingHom.id k from rfl, RingHom.id_apply]

theorem project_jet (a b : M k n) (i : Fin F.d) :
    F.project (path a b) i = jet2 (F.read a i) (F.read b i) := by
  rw [← F.project_base, ← F.project_base b]
  simp only [project, path, Matrix.of_apply, jet2_mul_base, jet2_sum,
    show algebraMap k k = RingHom.id k from rfl, RingHom.id_apply]

end Frame
end WC
end

noncomputable section
namespace WG

open WC WY

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

def jetAlg (x : A →ₐ[k] k) (d : A →ₗ[k] k) (hd : DiffAt x d) : A →ₐ[k] J k where
  toFun a := jet2 (x a) (d a)
  map_zero' := by simp [jet2_base]
  map_one' := by
    have h := hd 1 1
    simp only [one_mul,map_one] at h
    have h' := (add_eq_left.mp h.symm)
    simp [h',jet2_base]
  map_add' a b := by rw [map_add,map_add,jet2_add]
  map_mul' a b := by rw [hd,jet2_mul,map_mul,mul_comm (d a),add_comm (x a * d b)]
  commutes' a := by
    have h := hd 1 1
    simp only [one_mul,map_one] at h
    have h' := add_eq_left.mp h.symm
    have hd0 : d (algebraMap k A a) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one,map_smul,h',smul_zero]
    rw [hd0,jet2_base,x.commutes]
    rfl

variable {n : ℕ} {S H : Set (M k n)}

theorem prime_nonempty (h : S.Nonempty) (hs : irred S) : (I S).IsPrime := by
  refine ⟨fun ht => ?_, fun {f g} hfg => ?_⟩
  · have h' : (1 : P k n) ∈ I S := ht.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one _).symm.trans (mem_I.mp h' _ h.choose_spec))
  · rw [mem_I] at hfg
    rw [mem_I,mem_I]
    exact hs _ _ hfg

def fullPath (H S : Set (M k n)) (x : M k n) : Prop :=
  ∀ v, point H (path x v) → point S (path x v)

theorem path_dense [PerfectField k] (hne : S.Nonempty) (hsub : S ⊆ H)
    (hi : irred H) (hs : irred S)
    (hall : ∀ f : P k n, ¬zero S f → ∃ x ∈ S, ev x f ≠ 0 ∧ fullPath H S x) :
    ∀ f, zero S f → zero H f := by
  have : (I H).IsPrime := prime_nonempty (hne.mono hsub) hi
  have : (I S).IsPrime := prime_nonempty hne hs
  have hle : I H ≤ I S := fun _ h => mem_I.mpr fun _ h' => mem_I.mp h _ (hsub h')
  let q : CoordRing H →ₐ[k] CoordRing S :=
    Ideal.Quotient.liftₐ (I H) (Ideal.Quotient.mkₐ k (I S))
      (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (hle h))
  have hq : Function.Surjective q := by
    intro b
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk (I H) g,rfl⟩
  have hfull (b : CoordRing S) (hb : b ≠ 0) :
      ∃ x : CoordRing S →ₐ[k] k, x b ≠ 0 ∧ TangentFull q x := by
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨x,hx,hg,hpath⟩ := hall g fun hz =>
      hb (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_I.mpr hz))
    let a := pointAlg (rational_point hx)
    refine ⟨a,hg,?_⟩
    intro d hd z hz
    let u := jetAlg (a.comp q) d hd
    let v : M k n := Matrix.of fun i j => d (Ideal.Quotient.mk (I H) (MvPolynomial.X (i,j)))
    have he : matrixOf u = path x v := by
      ext i j
      change jet2 (ev x (MvPolynomial.X (i,j))) _ = _
      rw [ev,MvPolynomial.aeval_X]
      rfl
    have hp := matrixOf_point u
    rw [he] at hp
    have hc := hpath v hp
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hf := hc f (mem_I.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))
    have ee : ev (matrixOf u) = u.comp (Ideal.Quotient.mkₐ k (I H)) := by
      ext i
      rw [ev,MvPolynomial.aeval_X]
      rfl
    rw [← he,ee] at hf
    exact jet2_right (hf.trans (show (0:J k) = jet2 (0:k) 0 by simp [jet2_base]))
  intro f hf
  apply mem_I.mp
  exact Ideal.Quotient.eq_zero_iff_mem.mp (full_dense q hq hfull (Ideal.Quotient.mk (I H) f)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_I.mpr hf)))

end WG
end

noncomputable section
namespace WG
open PrimeSpectrum Topology

variable {A B : Type} [CommRing A] [CommRing B] [IsDomain A]

theorem principal_generic {s : Set (PrimeSpectrum A)} (hs : IsConstructible s) :
    ∃ r : A, r ≠ 0 ∧ ∀ P : PrimeSpectrum A, r ∉ P.asIdeal →
      (P ∈ s ↔ (⟨⊥,inferInstance⟩ : PrimeSpectrum A) ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases he : U.Nonempty
    · obtain ⟨x,hx⟩ := he
      obtain ⟨_,⟨r,rfl⟩,hr,hr'⟩ := isTopologicalBasis_basic_opens.isOpen_iff.mp hU x hx
      have hn : r ≠ 0 := fun e => hr (e ▸ x.asIdeal.zero_mem)
      exact ⟨r,hn,fun _ h => iff_of_true (hr' h) (hr' (show r ∉ (⊥ : Ideal A) by simpa))⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp he]
      exact ⟨1,one_ne_zero,by simp⟩
  | union s _ t _ h₁ h₂ =>
    obtain ⟨a,ha,ha'⟩ := h₁
    obtain ⟨b,hb,hb'⟩ := h₂
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    intro P hp
    exact or_congr (ha' P (fun e => hp (P.asIdeal.mul_mem_right b e)))
      (hb' P (fun e => hp (P.asIdeal.mul_mem_left a e)))
  | compl s _ h =>
    obtain ⟨a,ha,ha'⟩ := h
    exact ⟨a,ha,fun P hp => not_congr (ha' P hp)⟩

variable {k : Type} [Field k] [IsAlgClosed k] [Algebra k A] [Algebra k B]

theorem over_open [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (q : A →ₐ[k] B) (hq : Function.Injective q) :
    ∃ r : A, r ≠ 0 ∧ ∀ x : A →ₐ[k] k, x r ≠ 0 →
      ∃ y : B →ₐ[k] k, ∀ a, y (q a) = x a := by
  let _ : Algebra A B := q.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun a => (q.commutes a).symm)
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hp : q.toRingHom.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp ‹Algebra.FiniteType A B›)
  obtain ⟨r,hr,h⟩ := principal_generic (isConstructible_range_comap hp)
  let S := (⊥ : Ideal A).primeCompl.map q.toRingHom
  have hs : Disjoint ((⊥ : Ideal B) : Set B) S := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨a,ha,rfl⟩
    exact ha (Ideal.mem_bot.mpr (hq ((Ideal.mem_bot.mp hz).trans (map_zero _).symm)))
  obtain ⟨P,hP,_,hd⟩ := Ideal.exists_le_prime_disjoint ⊥ S hs
  have hg : (⟨⊥,inferInstance⟩ : PrimeSpectrum A) ∈ Set.range (comap q.toRingHom) := by
    refine ⟨⟨P,hP⟩,PrimeSpectrum.ext (eq_bot_iff.mpr ?_)⟩
    intro a ha
    by_contra hn
    exact Set.disjoint_left.mp hd ha ⟨a,hn,rfl⟩
  refine ⟨r,hr,?_⟩
  intro x hx
  let p : PrimeSpectrum A := ⟨RingHom.ker x,RingHom.ker_isPrime x⟩
  obtain ⟨Q,hQ⟩ := (h p (fun h' => hx (RingHom.mem_ker.mp h'))).mpr hg
  let B' := B ⧸ Q.asIdeal
  have : Nontrivial B' := inferInstanceAs (Nontrivial (B ⧸ Q.asIdeal))
  have hn : ∃ v : B' →ₐ[k] k, v 1 ≠ 0 := by
    by_contra! he
    exact not_isNilpotent_one (WC.nil_of_points k 1 he)
  obtain ⟨v,_⟩ := hn
  let y := v.comp (Ideal.Quotient.mkₐ k Q.asIdeal)
  refine ⟨y,fun a => ?_⟩
  have hz : a - algebraMap k A (x a) ∈ p.asIdeal :=
    RingHom.mem_ker.mpr (by rw [map_sub,x.commutes]; exact sub_self _)
  rw [← hQ] at hz
  have h0 : y (q (a - algebraMap k A (x a))) = 0 :=
    (congrArg v (Ideal.Quotient.eq_zero_iff_mem.mpr hz)).trans (map_zero _)
  rw [map_sub,map_sub,q.commutes,y.commutes,sub_eq_zero] at h0
  exact h0

end WG
end

noncomputable section
namespace WG
open MvPolynomial WY
variable {k B S ι : Type} [Field k] [CommRing B] [Algebra k B]

def van (v : S → ι → k) (f : MvPolynomial ι k) := ∀ s, eval (v s) f = 0

def primeRange (v : S → ι → k) : Prop :=
  ∀ f g, van v (f*g) → van v f ∨ van v g

def limitOf (v : S → ι → k) (x : ι → k) : Prop :=
  ∀ f, van v f → eval x f = 0

def separating (u : S → B →ₐ[k] k) : Prop := ∀ a, (∀ s, u s a = 0) → a = 0

theorem eval_map (v : ι → B) (f : MvPolynomial ι k) (u : B →ₐ[k] k) :
    u (aeval v f) = eval (fun i => u (v i)) f := by
  have e : u.comp (aeval v) = aeval (fun i => u (v i)) := by
    ext i
    simp
  rw [← aeval_eq_eval,← e,AlgHom.comp_apply]

theorem open_image [IsAlgClosed k] [Algebra.FiniteType k B] [Finite ι] [Nonempty S]
    (u : S → B →ₐ[k] k) (hu : separating u) (v : ι → B)
    (hp : primeRange fun s i => u s (v i)) :
    ∃ f, ¬ van (fun s i => u s (v i)) f ∧
      ∀ x, limitOf (fun s i => u s (v i)) x → eval x f ≠ 0 →
        ∃ e : B →ₐ[k] k, ∀ i, e (v i) = x i := by
  let t : MvPolynomial ι k →ₐ[k] B := aeval v
  let L := RingHom.ker t
  have hl (f) : f ∈ L ↔ van (fun s i => u s (v i)) f := by
    rw [RingHom.mem_ker]
    constructor
    · intro h s
      rw [← eval_map,h,map_zero]
    · intro h
      exact hu _ fun s => (eval_map _ _ _).trans (h s)
  let _ : L.IsPrime := by
    constructor
    · intro ht
      have h1 := (hl 1).mp (by rw [ht];exact Submodule.mem_top)
      exact one_ne_zero ((map_one _).symm.trans (h1 (Classical.arbitrary S)))
    · intro f g he
      rw [hl,hl]
      exact hp f g ((hl _).mp he)
  let q : (MvPolynomial ι k ⧸ L) →ₐ[k] B :=
    Ideal.Quotient.liftₐ L t (fun _ h => RingHom.mem_ker.mp h)
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ha)
  obtain ⟨r,hr,h⟩ := over_open q hq
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨f,fun hf => hr (Ideal.Quotient.eq_zero_iff_mem.mpr ((hl f).mpr hf)),?_⟩
  intro x hx hf
  let y : (MvPolynomial ι k ⧸ L) →ₐ[k] k :=
    Ideal.Quotient.liftₐ L (aeval x) (fun g hg => by rw [aeval_eq_eval]; exact hx _ ((hl _).mp hg))
  obtain ⟨e,he⟩ := h y (by change aeval x f ≠ 0; rw [aeval_eq_eval];exact hf)
  refine ⟨e,fun i => ?_⟩
  have h' : e (aeval v (X i)) = aeval x (X i) := he (Ideal.Quotient.mk L (X i))
  rwa [aeval_X,aeval_X] at h'

variable {κ : Type} [Finite κ]

theorem finite_coords (f : κ → S → k) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (u : S → B →ₐ[k] k) (x : κ → B), separating u ∧ ∀ s i, u s (x i) = f i s := by
  let B := Algebra.adjoin k (Set.range f)
  let u : S → B →ₐ[k] k := fun s => (Pi.evalAlgHom k (fun _ : S => k) s).comp B.val
  let x : κ → B := fun i => ⟨f i,Algebra.subset_adjoin (Set.mem_range_self _)⟩
  refine ⟨B,inferInstance,inferInstance,Algebra.FiniteType.adjoin_of_finite
    (Set.finite_range f),u,x,?_,fun _ _ => rfl⟩
  exact fun a h => Subtype.ext (funext h)

end WG
end

noncomputable section
namespace WG
open WY

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

def splits (v : Fin n → k) := {w : Fin n → ℤ | ∀ i j, v i = v j → w i = w j}

omit [Field k] in
theorem split_iff {B : Type} [CommRing B] (v : Fin n → k) (y : M B n) :
    fixed (splits v) y ↔ ∀ i j, v i ≠ v j → y i j = 0 := by
  classical
  constructor
  · intro h i j hv
    let w := fun l => if v i = v l then (1:ℤ) else 0
    have hw : w ∈ splits v := fun i j e => by simp [w,e]
    exact h w hw i j (by simp [w,hv])
  · exact fun h w hw i j he => h i j (fun e => he (hw _ _ e))

theorem pts_central [PerfectField k] (h : GroupData G) (hi : irred G)
    {v : Fin n → k} (hv : lie G (Matrix.diagonal v)) (x : M k n) (hl : lie G x) (hfx : fixed (splits v) x) (a : ℕ) :
    ∃ y : M (Jet k (a+2)) n, point G y ∧ fixed (splits v) y ∧
      short (show 2 ≤ a+2 by omega) y = firstJet x ∧
      y.map (eps k (show 0 < a+2 by omega)) = 1 := by
  induction a with
  | zero =>
    refine ⟨firstJet x, (lie_jet h.one x).mp hl,fixed_first hfx,?_,eps_first x⟩
    ext i j
    exact cut_jet (show 2 ≤ 0+2 by omega) (line x i j)
  | succ a ih =>
    obtain ⟨y,hy,hyf,hys,hye⟩ := ih
    let q := cut k (a+2).le_succ
    obtain ⟨z,hz,hzq,hzf⟩ := block_v_lift h hi hv q (cut_surj _) (cut_sq (by omega))
      _ (eps_unit _) hy hye ((split_iff v _).mp hyf)
    refine ⟨z,hz,(split_iff v _).mpr hzf,?_,?_⟩
    · rw [← hys, ← hzq]
      ext i j
      change cut k (show 2 ≤ a+2+1 by omega) (z i j) =
        cut k (show 2 ≤ a+2 by omega) (q (z i j))
      obtain ⟨f,e⟩ := jet_surj (z i j)
      rw [← e]
      rfl
    · rw [← hye, ← hzq]
      ext i j
      exact (eps_cut (a+2).le_succ (by omega) (by omega) (z i j)).symm

theorem lie_split [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    {v : Fin n → k} (hv : lie G (Matrix.diagonal v)) {x : M k n} (hl : lie G x) (hfx : fixed (splits v) x) :
    lie (fixedGroup G (splits v)) x := by
  have h1 : (1 : M k n) ∈ fixedGroup G (splits v) := by
    refine ⟨h.one,?_⟩
    intro w _ i j hne
    exact Matrix.one_apply_ne (fun e => hne (congrArg w e))
  rw [lie_jet h1]
  intro f hf
  obtain ⟨a,ha⟩ := fixed_radical hc hf
  obtain ⟨y,hy,hyf,hys,_⟩ := pts_central h hi hv x hl hfx a
  have hz := mem_fixedIdeal.mp ha (a+2) y hy hyf
  rw [map_pow] at hz
  have e := jet_nth _ hz
  rw [ev_map] at e
  change ev (short _ y) _ = 0 at e
  rw [hys,map_mul,ev_detPoly] at e
  have hu : IsUnit (firstJet x).det := by
    apply eps_unit (show 0 < 2 by decide)
    rw [AlgHom.map_det]
    change ((firstJet x).map (eps k (show 0 < 2 by decide))).det ≠ 0
    rw [eps_first,Matrix.det_one]
    exact one_ne_zero
  exact hu.mul_right_eq_zero.mp e


theorem central_lie [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    {x y : M k n} (hx : lie G x) (hd : diag x) (hy : lie G y) (he : Commute y x) :
    lie {g | g ∈ G ∧ Commute g x} y := by
  let v := fun i => x i i
  have hv : lie G (Matrix.diagonal v) := (diag_eq hd) ▸ hx
  have e (g : M k n) : Commute g x ↔ fixed (splits v) g := by
    rw [diag_comm hd, split_iff]
    exact ⟨fun h i j hij => Classical.byContradiction fun hg => hij (h _ _ hg),
      fun h i j hg => Classical.byContradiction fun hij => hg (h _ _ hij)⟩
  simp_rw [e]
  exact lie_split h hi hc hv hy ((e _).mp he)

theorem central_criterion [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    {x : M k n} (hx : lie G x) (hd : diag x)
    {w : Fin n → ℤ} (h₁ : ∀ g ∈ G, Commute g x → block w g)
    (h₂ : ∀ y : M k n, block w y → Commute y x) :
    (∀ g ∈ G, Commute g x ↔ block w g) ∧ ∀ y, lie G y → (Commute y x ↔ block w y) := by
  refine ⟨fun g hg => ⟨h₁ g hg,h₂ g⟩, fun y hy => ⟨?_,h₂ y⟩⟩
  intro he i j hij
  exact lie_zero_coord (central_lie h hi hc hx hd hy he)
    (fun g hg => h₁ g hg.1 hg.2 i j hij)

end WG
end

end LiuWeyl
