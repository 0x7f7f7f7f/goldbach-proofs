import Conjectures.Bsd.ClosureErFoundW28Reserve.EcExist_04_Metric
import Conjectures.Goldbach.BsdClosureExportArithEnv

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.EC.Model
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.EC.Model
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.EC.Steps
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.RankCircuits.EC.Steps
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.OAI.NumberTheory.Transcendence.MixedTate.Elliptic

section
open Conjectures.Bsd.SeedEc
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace Conjectures.Bsd.SeedEc.Transfer
abbrev oldBar : Z →+ Z := OAI.NumberTheory.RankCircuits.EC.bar
lemma old_period {z : Z} (h : pr z = 0) : oldBar z = z :=
  OAI.NumberTheory.RankCircuits.EC.bar_period h
lemma new_period {z : Z} (h : pr z = 0) : bar z = z :=
  hamel_exists.some.period z h
lemma up_pr (P : Pt) : pr P.up = P :=
  OAI.NumberTheory.RankCircuits.EC.pr_up P
def deltaBar : Z →+ Z where
  toFun z := bar z - oldBar z
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel
def kerBar : Z →+ Z where
  toFun z := z - oldBar z
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel
lemma delta_period {z : Z} (hz : pr z = 0) : deltaBar z = 0 := by
  change bar z - oldBar z = 0
  rw [new_period hz, old_period hz, sub_self]
lemma ker_period {z : Z} (hz : pr z = 0) : kerBar z = 0 := by
  change z - oldBar z = 0
  rw [old_period hz, sub_self]
def factor (f : Z →+ Z) (hf : ∀ z, pr z = 0 → f z = 0) : Pt →+ Z where
  toFun P := f P.up
  map_zero' := hf _ (up_pr 0)
  map_add' P Q := by
    have h : pr ((P + Q).up - (P.up + Q.up)) = 0 := by
      rw [map_sub,map_add,up_pr,up_pr,up_pr,sub_self]
    have e := hf _ h
    rw [map_sub,map_add,sub_eq_zero] at e
    exact e
lemma factor_on_cover (f : Z →+ Z) (hf : ∀ z, pr z = 0 → f z = 0) (z : Z) :
    factor f hf (pr z) = f z := by
  change f (pr z).up = f z
  have h : pr ((pr z).up - z) = 0 := by
    rw [map_sub,up_pr,sub_self]
  have e := hf _ h
  rwa [map_sub,sub_eq_zero] at e
lemma area_add_left (u v w : Z) : Z.area (u+v) w = Z.area u w + Z.area v w := by
  simp only [Z.area,map_add]; ring
lemma area_add_right (u v w : Z) : Z.area u (v+w) = Z.area u v + Z.area u w := by
  simp only [Z.area,map_add]; ring
def gauge (T : OAI.NumberTheory.RankCircuits.EC.Theta) : Bichar Pt ℂ where
  toFun P Q := T.gauge P Q * turn (Z.area (factor deltaBar (fun _ h => delta_period h) P)
    (factor kerBar (fun _ h => ker_period h) Q))
  nz P Q := mul_ne_zero (T.gauge.ne_zero P Q) (turn_ne _)
  left P Q R := by
    have h : T.gauge (P + Q) R = T.gauge P R * T.gauge Q R := T.gauge.add_left P Q R
    rw [h,map_add,area_add_left,AddChar.map_add_eq_mul]
    ring
  right P Q R := by
    have h : T.gauge P (Q + R) = T.gauge P Q * T.gauge P R := T.gauge.add_right P Q R
    rw [h,map_add,area_add_right,AddChar.map_add_eq_mul]
    ring
def theta (T : OAI.NumberTheory.RankCircuits.EC.Theta) : Theta :=
  ⟨T.tau,T.s,T.sne,gauge T⟩
lemma area_integral {u v : Z} (hu : pr u = 0) (hv : pr v = 0) :
    ∃ i : ℤ, Z.area u v = i := by
  obtain ⟨a,b,rfl⟩ := (pr_eq_zero_iff _).mp hu
  obtain ⟨c,d,rfl⟩ := (pr_eq_zero_iff _).mp hv
  exact ⟨a*d-b*c, by simp [Z.area,Z.u_mk,Z.v_mk]⟩
lemma turn_area_power {u v : Z} {n : ℕ}
    (hu : pr (n • u) = 0) (hv : pr (n • v) = 0) :
    turn (Z.area u v) ^ (n^2*2) = 1 := by
  have h : turn (Z.area (n • u) (n • v)) ^ 2 = 1 :=
    (OAI.NumberTheory.RankCircuits.EC.turn_sq _).mpr (area_integral hu hv)
  have e : Z.area (n • u) (n • v) = (n^2 : ℕ) • Z.area u v := by
    simp only [Z.area,map_nsmul,nsmul_eq_mul,Nat.cast_pow]
    ring
  rwa [e,AddChar.map_nsmul_eq_pow,← pow_mul] at h
end Conjectures.Bsd.SeedEc.Transfer
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
open Conjectures.Bsd.SeedEc
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
open scoped BigOperators
noncomputable section
namespace Conjectures.Bsd.SeedEc.Transfer
theorem shrink_bar_ok {S : AddSubgroup Pt} {ι : Type} [Finite ι] (gen : ι → Z)
    (hgen : AddSubgroup.closure (Set.range gen) = S.comap pr) :
    ∃ M : ℕ, 0 < M ∧ ∀ z, pr z ∈ S.map (nsmulAddMonoidHom M) → pr (bar z) = 0 := by
  classical
  let := Fintype.ofFinite ι
  choose m hmpos hm using fun i : ι => hamel_exists.some.tors (gen i)
  change ∀ i, pr (m i • bar (gen i)) = 0 at hm
  let M : ℕ := ∏ i, m i
  have hM : 0 < M := Finset.prod_pos fun i _ => hmpos i
  have hg (i : ι) : pr (M • bar (gen i)) = 0 := by
    have hd : m i ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    obtain ⟨a,ha⟩ := hd
    rw [ha,mul_nsmul,map_nsmul,hm i,smul_zero]
  let G : Z →+ Pt := (nsmulAddMonoidHom M).comp (pr.comp bar)
  have hle : AddSubgroup.closure (Set.range gen) ≤ G.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    change M • pr (bar (gen i)) = 0
    rw [← map_nsmul]
    exact hg i
  have hzero (z : Z) (hz : pr z ∈ S) : pr (M • bar z) = 0 := by
    have hz' : z ∈ AddSubgroup.closure (Set.range gen) := by
      rw [hgen]
      exact hz
    have hh := hle hz'
    change M • pr (bar z) = 0 at hh
    simpa only [map_nsmul] using hh
  refine ⟨M,hM,?_⟩
  intro z hz
  obtain ⟨P,hP,hEq⟩ := hz
  let u := P.up
  have hup : pr u = P := up_pr P
  change M • P = pr z at hEq
  have hp0 : pr (z - M • u) = 0 := by
    rw [map_sub,map_nsmul,hup,hEq,sub_self]
  have hu : pr (M • bar u) = 0 := hzero u (by rw [hup]; exact hP)
  calc
    pr (bar z) = pr (bar (z-M•u) + bar (M•u)) := by
      rw [← map_add,sub_add_cancel]
    _ = 0 := by rw [map_add,new_period hp0,hp0,map_nsmul,hu,zero_add]
end Conjectures.Bsd.SeedEc.Transfer
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
open Conjectures.Bsd.SeedEc
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace Conjectures.Bsd.SeedEc.Transfer
lemma q_diag (T : OAI.NumberTheory.RankCircuits.EC.Theta) (z : Z) :
    (theta T).q z z = T.q z z * turn (-Z.area (deltaBar z) (oldBar z)) := by
  change Complex.exp (((Z.v z : ℂ) * T.coord z - (Z.area (bar z) z : ℂ)) * (Real.pi * Complex.I)) *
      (T.gauge (pr z) (pr z) * turn (Z.area (factor deltaBar (fun _ h => delta_period h) (pr z))
        (factor kerBar (fun _ h => ker_period h) (pr z)))) =
    (Complex.exp (((Z.v z : ℂ) * T.coord z - (Z.area (oldBar z) z : ℂ)) * (Real.pi * Complex.I)) *
      T.gauge (pr z) (pr z)) * turn (-Z.area (deltaBar z) (oldBar z))
  rw [factor_on_cover,factor_on_cover]
  have e : (((Z.v z : ℂ) * T.coord z - (Z.area (bar z) z : ℂ)) * (Real.pi * Complex.I)) +
      (Z.area (deltaBar z) (kerBar z) : ℂ) * (Real.pi * Complex.I) =
    (((Z.v z : ℂ) * T.coord z - (Z.area (oldBar z) z : ℂ)) * (Real.pi * Complex.I)) +
      ((-Z.area (deltaBar z) (oldBar z) : ℝ) : ℂ) * (Real.pi * Complex.I) := by
    change (((Z.v z : ℂ) * T.coord z - (Z.area (bar z) z : ℂ)) * (Real.pi * Complex.I)) +
        (Z.area (bar z - oldBar z) (z - oldBar z) : ℂ) * (Real.pi * Complex.I) =
      (((Z.v z : ℂ) * T.coord z - (Z.area (oldBar z) z : ℂ)) * (Real.pi * Complex.I)) +
        ((-Z.area (bar z - oldBar z) (oldBar z) : ℝ) : ℂ) * (Real.pi * Complex.I)
    simp only [Z.area,map_sub]
    push_cast
    ring
  have h := congrArg Complex.exp e
  simp only [Complex.exp_add] at h
  simp only [turn,AddChar.coe_mk]
  linear_combination T.gauge (pr z) (pr z) * h
lemma sigma_transfer (T : OAI.NumberTheory.RankCircuits.EC.Theta) (z : Z) :
    (theta T).sigma z = T.sigma z * turn (-Z.area (deltaBar z) (oldBar z)) := by
  change T.s * Conjectures.Bsd.SeedEc.theta T.tau (T.coord z) * (theta T).q z z =
    (T.s * Conjectures.Bsd.SeedEc.theta T.tau (T.coord z) * T.q z z) *
      turn (-Z.area (deltaBar z) (oldBar z))
  rw [q_diag]
  ring
lemma x_transfer (T : OAI.NumberTheory.RankCircuits.EC.Theta) (P : Pt) :
    (theta T).x P = T.x P := rfl
lemma y_transfer (T : OAI.NumberTheory.RankCircuits.EC.Theta) (P : Pt) :
    (theta T).y P = T.y P := rfl
lemma old_tors (z : Z) : ∃ n : ℕ, 0 < n ∧ pr (n • oldBar z) = 0 :=
  OAI.NumberTheory.RankCircuits.EC.bar_tors z
lemma new_tors (z : Z) : ∃ n : ℕ, 0 < n ∧ pr (n • bar z) = 0 :=
  hamel_exists.some.tors z
lemma kill_multiple {z : Z} {a b : ℕ} (h : pr (a • z) = 0) (hab : a ∣ b) :
    pr (b • z) = 0 := by
  obtain ⟨k,rfl⟩ := hab
  rw [Nat.mul_comm a k,mul_smul,map_nsmul,h,nsmul_zero]
lemma sigma_correction_pow {z : Z} {n : ℕ}
    (hn : pr (n • bar z) = 0) (ho : pr (n • oldBar z) = 0) :
    turn (-Z.area (deltaBar z) (oldBar z)) ^ (n^2*2) = 1 := by
  have hd : pr (n • deltaBar z) = 0 := by
    change pr (n • (bar z - oldBar z)) = 0
    rw [smul_sub,map_sub,hn,ho,sub_self]
  rw [AddChar.map_neg_eq_inv,inv_pow,turn_area_power hd ho,inv_one]
lemma abs_root_one (v : AbsoluteValue ℂ ℝ) {u : ℂ} {n : ℕ} (hn : 0 < n)
    (hu : u^n = 1) : v u = 1 := by
  apply (pow_left_inj₀ (v.nonneg u) zero_le_one hn.ne').mp
  rw [← map_pow,hu,map_one,one_pow]
lemma sigma_abs_transfer (T : OAI.NumberTheory.RankCircuits.EC.Theta)
    (v : AbsoluteValue ℂ ℝ) (z : Z) :
    v ((theta T).sigma z) = v (T.sigma z) := by
  obtain ⟨a,ha,hn⟩ := new_tors z
  obtain ⟨b,hb,ho⟩ := old_tors z
  have hn' := kill_multiple hn (dvd_mul_right a b)
  have ho' := kill_multiple ho (dvd_mul_left b a)
  have h := abs_root_one v (show 0 < (a*b)^2*2 by positivity) (sigma_correction_pow hn' ho')
  rw [sigma_transfer,map_mul,h,mul_one]
end Conjectures.Bsd.SeedEc.Transfer
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
open Conjectures.Bsd.SeedEc
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace Conjectures.Bsd.SeedEc.Transfer
abbrev OldBase := OAI.NumberTheory.RankCircuits.EC.Base
abbrev shrink (S : AddSubgroup Pt) (M : ℕ) : AddSubgroup Pt :=
  S.map (nsmulAddMonoidHom M)
abbrev shrunkLevel (S : AddSubgroup Pt) (M n : ℕ) : AddSubgroup Pt :=
  (shrink S M).comap (nsmulAddMonoidHom n)
lemma shrink_le (S : AddSubgroup Pt) (M : ℕ) : shrink S M ≤ S := by
  rintro _ ⟨P,hP,rfl⟩
  exact nsmul_mem hP M
lemma shrink_level_le (B : OldBase) (M n : ℕ) :
    shrunkLevel B.seed M n ≤ B.level n := by
  intro P hP
  change n • P ∈ shrink B.seed M at hP
  change n • P ∈ B.seed
  exact shrink_le B.seed M hP
lemma shrink_dense (B : OldBase) {M : ℕ} (hM : 0 < M)
    (v : EuclideanSpace ℝ (Fin B.r)) :
    ∃ P ∈ shrink B.seed M, dist (B.vec P) v ≤ ((M*B.C:ℕ):ℝ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  obtain ⟨P,hP,hD⟩ := B.dense ((M:ℝ)⁻¹ • v)
  refine ⟨M • P,⟨P,hP,rfl⟩,?_⟩
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
  calc
    dist ((M:ℝ) • B.vec P) v =
        dist ((M:ℝ) • B.vec P) ((M:ℝ) • ((M:ℝ)⁻¹ • v)) :=
      congrArg (dist ((M:ℝ) • B.vec P)) (smul_inv_smul₀ hm.ne' v).symm
    _ = ‖(M:ℝ)‖ * dist (B.vec P) ((M:ℝ)⁻¹ • v) := dist_smul₀ _ _ _
    _ ≤ (M:ℝ) * (B.C:ℝ) := by
      rw [Real.norm_eq_abs,abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left hD hm.le
    _ = _ := by rw [Nat.cast_mul]
lemma shrunk_bars {S : AddSubgroup Pt} {M n : ℕ}
    (ho : ∀ z : Z, pr z ∈ S → pr (oldBar z) = 0)
    (hn : ∀ z : Z, pr z ∈ shrink S M → pr (bar z) = 0)
    {z : Z} (hz : pr z ∈ shrunkLevel S M n) :
    pr (n • bar z) = 0 ∧ pr (n • oldBar z) = 0 := by
  have hz' : pr (n • z) ∈ shrink S M := by
    rw [map_nsmul]
    exact hz
  have h₁ := hn (n • z) hz'
  have h₂ := ho (n • z) (shrink_le S M hz')
  simpa only [map_nsmul] using And.intro h₁ h₂
lemma sigma_mem_shrink {B : OldBase} {k M : ℕ} {S : Subfield ℂ}
    (A : OAI.NumberTheory.RankCircuits.EC.Adequate B k S)
    (ho : ∀ z : Z, pr z ∈ B.seed → pr (oldBar z) = 0)
    (hn : ∀ z : Z, pr z ∈ shrink B.seed M → pr (bar z) = 0)
    (z : Z) (hz : pr z ∈ shrunkLevel B.seed M
      (OAI.NumberTheory.RankCircuits.EC.fullLevel B k)) :
    (theta B.T).sigma z ∈ S := by
  have H := shrunk_bars ho hn hz
  have hc := OAI.NumberTheory.RankCircuits.EC.adequate_grid_roots A
    (sigma_correction_pow H.1 H.2)
  rw [sigma_transfer]
  exact S.mul_mem (A.sigma z (shrink_level_le B M _ hz)) hc
lemma phase_mem_shrink {B : OldBase} {k M : ℕ} {S : Subfield ℂ}
    (A : OAI.NumberTheory.RankCircuits.EC.Adequate B k S)
    (hn : ∀ z : Z, pr z ∈ shrink B.seed M → pr (bar z) = 0)
    (z w : Z)
    (hz : pr z ∈ shrunkLevel B.seed M (OAI.NumberTheory.RankCircuits.EC.fullLevel B k))
    (hw : pr w ∈ shrunkLevel B.seed M (OAI.NumberTheory.RankCircuits.EC.fullLevel B k)) :
    phase z w ∈ S := by
  let n := OAI.NumberTheory.RankCircuits.EC.fullLevel B k
  have b (u : Z) (hu : pr u ∈ shrunkLevel B.seed M n) : pr (n • bar u) = 0 := by
    have h : pr (n • u) ∈ shrink B.seed M := by
      rw [map_nsmul]
      exact hu
    simpa only [map_nsmul] using hn (n • u) h
  change turn (Z.area (bar z) (bar w)) ∈ S
  exact OAI.NumberTheory.RankCircuits.EC.adequate_grid_roots A
    (turn_area_power (b z hz) (b w hw))
lemma shrink_degree {B : OldBase} {k M : ℕ} {S : Subfield ℂ}
    (A : OAI.NumberTheory.RankCircuits.EC.Adequate B k S) (hM : 0 < M) :
    Module.finrank ℚ S ∣ (M*B.C)*B.ℓ^(k*(M*B.C)) := by
  have hC : B.C ≤ M*B.C := Nat.le_mul_of_pos_left _ hM
  exact A.degree.trans (mul_dvd_mul (dvd_mul_left B.C M)
    (pow_dvd_pow _ (Nat.mul_le_mul_left k hC)))
end Conjectures.Bsd.SeedEc.Transfer
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
open Conjectures.Bsd.SeedEc
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace Conjectures.Bsd.SeedEc.Transfer
abbrev OldModel := OAI.NumberTheory.RankCircuits.EC.Model
abbrev OldGeo := OAI.NumberTheory.RankCircuits.EC.Geo
abbrev OldWorld := OAI.NumberTheory.RankCircuits.EC.World
abbrev OldEnv := OAI.NumberTheory.RankCircuits.EC.Env
def worldOld : World → OldWorld
  | .inf g => .inf g
  | @World.fin p e => @OAI.NumberTheory.RankCircuits.EC.World.fin p e
lemma worldOld_v (w : World) : (worldOld w).v = w.v := by
  cases w <;> rfl
def frozenModel (B : OldModel) : Model where
  T := theta B.T
  a := B.a
  b := B.b
  g2 := B.g2
  g3 := B.g3
  disc := B.disc
  auto := B.auto
  auto_x g P :=
    (x_transfer B.T (B.auto g P)).trans
      ((B.auto_x g P).trans (congrArg g (x_transfer B.T P).symm))
  auto_y g P :=
    (y_transfer B.T (B.auto g P)).trans
      ((B.auto_y g P).trans (congrArg g (y_transfer B.T P).symm))
def frozenGeo (G : OldGeo) : Geo where
  toModel := frozenModel G.toModel
  delta w P := G.delta (worldOld w) P
  logN w P := G.logN (worldOld w) P
  metric w z := by
    change w.v ((theta G.T).sigma z) =
      G.delta (worldOld w) (pr z) * Real.exp (G.logN (worldOld w) (pr z))
    rw [← worldOld_v w,sigma_abs_transfer]
    exact G.metric (worldOld w) z
  quadratic w P Q := G.quadratic (worldOld w) P Q
  Cgeo := G.Cgeo
  Cgeo_pos := G.Cgeo_pos
  coeff := G.coeff
  x_metric w P h := by
    change G.delta (worldOld w) P ^ 2 * max 1 (w.v ((theta G.T).x P)) ∈
      Set.Icc ((1:ℝ)/G.Cgeo) G.Cgeo
    rw [x_transfer,← worldOld_v w]
    exact G.x_metric (worldOld w) P h
  arch_upper g P := G.arch_upper g P
  arch_lower g P := G.arch_lower g P
  x_exact := by
    intro p g P h ht
    change G.toModel.Good p ∨ 1 < ‖g ((theta G.T).x P)‖ at ht
    rw [x_transfer] at ht
    change G.delta (@OAI.NumberTheory.RankCircuits.EC.World.fin p g) P ^ 2 *
      max 1 ‖g ((theta G.T).x P)‖ = 1
    rw [x_transfer]
    exact G.x_exact g P h ht
def frozenBase (B : OldBase) {M : ℕ} (hM : 0 < M) : Base where
  toGeo := frozenGeo B.toGeo
  r := B.r
  r_pos := B.r_pos
  seed := shrink B.seed M
  seed_torsion P hp ht := B.seed_torsion P (shrink_le B.seed M hp) ht
  seed_fixed g P hp := B.seed_fixed g P (shrink_le B.seed M hp)
  vec := B.vec
  arch_seed g P hp := B.arch_seed g P (shrink_le B.seed M hp)
  fin_seed := by
    intro p g P hp
    exact B.fin_seed g P (shrink_le B.seed M hp)
  ell := B.ell
  ell_large := B.ell_large
  ell_good := B.ell_good
  ell_seed g P hp := B.ell_seed g P (shrink_le B.seed M hp)
  rad := B.rad
  rad_ne := B.rad_ne
  ell_rad := B.ell_rad
  root := B.root
  root_sq := B.root_sq
  bad := B.bad
  ell_bad := B.ell_bad
  clean_good := B.clean_good
  clean_large := B.clean_large
  clean_rad := B.clean_rad
  C := M*B.C
  C_large := B.C_large.trans (Nat.le_mul_of_pos_left _ hM)
  C_dom := B.C_dom.trans (Nat.le_mul_of_pos_left _ hM)
  bad_le p hp := (B.bad_le p hp).trans (Nat.le_mul_of_pos_left _ hM)
  dense := shrink_dense B hM
  sep p hp g P ne ht := by
    have hC : B.C ≤ M*B.C := Nat.le_mul_of_pos_left _ hM
    have hCpos : 0 < (B.C:ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 100) B.C_large)
    have hn : (B.C:ℝ) ≤ ((M*B.C:ℕ):ℝ) := by exact_mod_cast hC
    exact (one_div_le_one_div_of_le hCpos hn).trans (B.sep p hp g P ne ht)
theorem frozenAdequate {B : OldBase} {M k : ℕ} {S : Subfield ℂ}
    (A : OAI.NumberTheory.RankCircuits.EC.Adequate B k S) (hM : 0 < M)
    (ho : ∀ z : Z, pr z ∈ B.seed → pr (oldBar z) = 0)
    (hn : ∀ z : Z, pr z ∈ shrink B.seed M → pr (bar z) = 0) :
    Adequate (frozenBase B hM) k S where
  nf := A.nf
  gal := A.gal
  unr := A.unr
  degree := shrink_degree A hM
  roots := A.roots
  root := A.root
  x P hp := by
    change (theta B.T).x P ∈ S
    rw [x_transfer]
    exact A.x P (shrink_level_le B M _ hp)
  y P hp := by
    change (theta B.T).y P ∈ S
    rw [y_transfer]
    exact A.y P (shrink_level_le B M _ hp)
  sigma z hz := sigma_mem_shrink A ho hn z hz
  phase z w hz hw := phase_mem_shrink A hn z w hz hw
def frozenEnv (E : OldEnv) {M : ℕ} (hM : 0 < M)
    (ho : ∀ z : Z, pr z ∈ E.seed → pr (oldBar z) = 0)
    (hn : ∀ z : Z, pr z ∈ shrink E.seed M → pr (bar z) = 0) : Env where
  toBase := frozenBase E.toBase hM
  sub := E.sub
  adequate k hk := by
    have hC : E.C ≤ M*E.C := Nat.le_mul_of_pos_left _ hM
    exact frozenAdequate (E.adequate k (hC.trans hk)) hM ho hn
lemma frozen_matches {E : OldEnv} {M r : ℕ} {W : WeierstrassCurve ℤ}
    (hM : 0 < M) (ho : ∀ z : Z, pr z ∈ E.seed → pr (oldBar z) = 0)
    (hn : ∀ z : Z, pr z ∈ shrink E.seed M → pr (bar z) = 0)
    (h : E.Matches W r) : (frozenEnv E hM ho hn).Matches W r := by
  constructor
  · exact h.rank_or
  · intro p hp
    exact h.cos p hp
theorem exists_frozenEnv {E : OldEnv} {ι : Type} [Finite ι] (gen : ι → Z)
    (hgen : AddSubgroup.closure (Set.range gen) = E.seed.comap pr)
    (ho : ∀ z : Z, pr z ∈ E.seed → pr (oldBar z) = 0) :
    ∃ F : Env, F.a = E.a ∧ F.b = E.b ∧ F.r = E.r ∧ F.rad = E.rad ∧
      ∀ (W : WeierstrassCurve ℤ) (r : ℕ), E.Matches W r → F.Matches W r := by
  obtain ⟨M,hM,hn⟩ := shrink_bar_ok gen hgen
  exact ⟨frozenEnv E hM ho hn,rfl,rfl,rfl,rfl,fun _ _ h => frozen_matches hM ho hn h⟩
end Conjectures.Bsd.SeedEc.Transfer
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Steps Model
variable {r : ℕ} {S : Shoots r} {bad : Finset Nat.Primes}
namespace Shoots
def gen (S : Shoots r) : Fin r ⊕ Bool → Z
  | .inl i => S.lift (step i)
  | .inr false => Z.mk 1 0
  | .inr true => Z.mk 0 1
lemma mem_lift (S : Shoots r) (x) :
    S.lift x ∈ AddSubgroup.closure (Set.range (fun i => S.lift (step i))) := by
  induction x using Steps.induction with
  | basis i => exact AddSubgroup.subset_closure (Set.mem_range_self i)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg _ hx => rw [map_neg]; exact neg_mem hx
lemma generates (S : Shoots r) :
    AddSubgroup.closure (Set.range S.gen) = S.point.range.comap pr := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le,Set.range_subset_iff]
    rintro (i|(_|_))
    · exact ⟨step i,rfl⟩
    · exact ⟨0,by simpa [gen] using (period 1 0).symm⟩
    · exact ⟨0,by simpa [gen] using (period 0 1).symm⟩
  · rintro z ⟨x,hx⟩
    obtain ⟨i,j,h⟩ := (pr_eq_zero_iff (z-S.lift x)).mp (by rw [map_sub,S.pr_lift,hx,sub_self])
    have k : Z.mk i j = i • S.gen (.inr false) + j • S.gen (.inr true) := by
      apply Z.ext <;> simp [gen]
    rw [sub_eq_iff_eq_add.mp h,k]
    exact add_mem (add_mem (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _)
      (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _))
      (AddSubgroup.closure_mono (k := Set.range S.gen) (Set.range_subset_iff.mpr fun l => ⟨.inl l,rfl⟩) (S.mem_lift x))
end Shoots
namespace Model.Primed
variable {E : Model} (H : E.Primed S bad)
include H
lemma bar_ok (z) (hz : pr z ∈ S.point.range) : pr (bar z) = 0 := by
  obtain ⟨x,hx⟩ := hz
  have hp : pr (z-S.lift x) = 0 := by rw [map_sub,S.pr_lift,hx,sub_self]
  rw [← sub_add_cancel z (S.lift x),map_add,map_add,bar_period hp,hp,H.flat,zero_add]
lemma lead_lift (g : Aut.G) (x) :
    g (E.T.lead (S.lift x)) = E.T.lead (S.lift x) := by
  have aux y (hy : Key y) :
      g (E.T.lead (S.lift y)) = E.T.lead (S.lift y) := by
    rw [E.T.lead_of_ne (H.point_ne hy),H.fixed _ hy]
  refine E.lead_fixed ?_ ?_ ?_ (S.mem_lift x)
  · exact fun _ => H.rat _ g
  · exact fun _ => aux _ (.one _)
  · intro i j ne
    simpa using aux _ (.pair i j ne)
lemma all_fixed (g : Aut.G) (z) (hz : pr z ∈ S.point.range) :
    g (E.T.lead z) = E.T.lead z := by
  obtain ⟨x,hx⟩ := hz
  have sq := lead_sq_congr E.T (H.flat x) (w:=z) hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq.symm with he|he <;>
    simp [he,H.lead_lift]
lemma sigma_fixed (g : Aut.G) (x) :
    g (E.T.sigma (S.lift x)) = E.T.sigma (S.lift x) := by
  rcases eq_or_ne (pr (S.lift x)) 0 with h|h
  · rw [(E.T.sigma_eq_zero _).mpr h,map_zero]
  rw [← E.T.lead_of_ne h,H.lead_lift]
end Model.Primed
namespace Geo
structure Planted (E : Geo) (S : Shoots r) (bad : Finset Nat.Primes) : Prop
    extends E.toModel.Primed S bad where
  good : ∀ p, p ∉ bad → E.Good p
namespace Planted
variable {E : Geo} (H : E.Planted S bad)
include H
lemma delta_fin (p) (e : ℂ ≃+* Cp p) (x) :
    E.delta (.fin e) (S.point x) = E.rho (.fin e) (S.point x) := by
  by_cases hp : p ∈ bad
  · exact E.delta_small _ (H.small p hp e x)
  exact E.delta_good e (H.good p hp) _
lemma log_fin (p) (e : ℂ ≃+* Cp p) (x) :
    E.logN (.fin e) (S.point x) = 0 := by
  have aux y (hy : Key y) : E.logN (.fin e) (S.point y) = 0 := by
    have pos := E.delta_pos (.fin e) (H.point_ne hy)
    have eq := H.norm y hy p e
    rw [S.pr_lift] at pos
    rw [E.metric,S.pr_lift,← H.delta_fin] at eq
    apply Real.exp_injective
    rw [Real.exp_zero]
    apply mul_left_cancel₀ pos.ne'
    simpa only [mul_one] using eq
  exact ((E.quad _).comp S.point).vanishes
    (fun _ => aux _ (.one _)) (fun _ _ ne => aux _ (.pair _ _ ne)) x
lemma log_arch (g k : Aut.G) (x) :
    E.logN (.inf g) (S.point x) ≤ E.logN (.inf k) (S.point x) := by
  let C := (E.slack (.inf g)) * E.slack (.inf k)
  have bd y : Real.exp (E.logN (.inf g) (S.point y) - E.logN (.inf k) (S.point y)) ≤ C := by
    unfold C
    rcases eq_or_ne (S.point y) 0 with h|h
    · rw [h,logN_zero,logN_zero,sub_self,Real.exp_zero]
      have hg := E.one_le_slack (.inf g)
      have hk := E.one_le_slack (.inf k)
      simpa only [one_mul] using mul_le_mul hg hk zero_le_one (zero_le_one.trans hg)
    have eq : (World.inf g).v (E.T.sigma (S.lift y)) =
        (World.inf k).v (E.T.sigma (S.lift y)) := by
      rw [World.v_inf,World.v_inf,H.sigma_fixed,H.sigma_fixed]
    rw [E.metric,E.metric,S.pr_lift] at eq
    have dist : E.rho (.inf g) (S.point y) = E.rho (.inf k) (S.point y) := by
      rw [rho_inf,rho_inf,H.rat y g,H.rat y k]
    have dg := E.delta_pos (.inf g) h
    have dkb := (E.delta_compare (.inf k) (S.point y)).1
    rw [←dist] at dkb
    have rgb := (E.delta_compare (.inf g) (S.point y)).2
    have dk : E.delta (.inf k) (S.point y) ≤
        (E.slack (.inf g) * E.slack (.inf k)) * E.delta (.inf g) (S.point y) := calc
      _ ≤ E.slack (.inf k) * E.rho (.inf g) (S.point y) := dkb
      _ ≤ E.slack (.inf k) * (E.slack (.inf g) * E.delta (.inf g) (S.point y)) :=
        mul_le_mul_of_nonneg_left rgb (zero_le_one.trans (E.one_le_slack (.inf k)))
      _ = _ := by ring
    rw [Real.exp_sub]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    apply le_of_mul_le_mul_left _ dg
    calc
      _ = E.delta (.inf k) (S.point y) * Real.exp (E.logN (.inf k) (S.point y)) := eq
      _ ≤ ((E.slack (.inf g)*E.slack (.inf k))*E.delta (.inf g) (S.point y)) *
          Real.exp (E.logN (.inf k) (S.point y)) :=
        mul_le_mul_of_nonneg_right dk (Real.exp_pos _).le
      _ = _ := by ring
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log C /
    (E.logN (.inf g) (S.point x) - E.logN (.inf k) (S.point x)))
  have sq : (n:ℝ) ≤ n^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have b := Real.log_le_log (Real.exp_pos _) (bd (n • x))
  rw [Real.log_exp,map_nsmul,logN_nsmul,logN_nsmul,← mul_sub] at b
  exact not_lt_of_ge b ((div_lt_iff₀ (sub_pos.mpr lt)).mp (hn.trans_le sq))
lemma northcott (C : ℝ) : {x | E.logN (.inf 1) (S.point x) ≤ C}.Finite := by
  let s x := E.T.sigma (S.lift x)
  let X x := s x ^ 2 * E.T.x (S.point x)
  let Y x := s x ^ 3 * E.T.y (S.point x)
  let f x := (s x, X x, Y x)
  have zero x : s x = 0 ↔ S.point x = 0 := E.T.sigma_eq_zero _
  have inj : Function.Injective f := by
    intro x y h
    simp only [f,X,Y,Prod.mk.injEq] at h
    obtain ⟨hs,hx,hy⟩ := h
    have eq : S.point x = 0 ↔ S.point y = 0 := by rw [← zero,← zero,hs]
    apply H.inj
    by_cases hz : s y = 0
    · rw [zero] at hz; rw [eq.mpr hz,hz]
    rw [hs] at hx hy
    exact E.curve.ext eq (mul_left_cancel₀ (pow_ne_zero _ hz) hx)
      (mul_left_cancel₀ (pow_ne_zero _ hz) hy)
  let B := E.slack (.inf 1) ^ 5 * Real.exp (3 * max C 0)
  have fin := finite_boundedRats B
  refine Set.Finite.of_finite_image ((fin.prod (fin.prod fin)).subset ?_) inj.injOn
  rintro _ ⟨x,h,rfl⟩
  change E.logN _ _ ≤ C at h
  have pad (p) (e : ℂ ≃+* Cp p) :
      (World.fin e).v (s x) ≤ 1 ∧ (World.fin e).v (X x) ≤ 1 ∧ (World.fin e).v (Y x) ≤ 1 := by
    unfold X Y
    rcases eq_or_ne (S.point x) 0 with hz|ne
    · simp [(zero x).mpr hz]
    have v : (World.fin e).v (s x) = E.rho (.fin e) (S.point x) := by
      unfold s
      rw [E.metric,S.pr_lift,H.delta_fin,H.log_fin,Real.exp_zero,mul_one]
    refine ⟨?_,?_,?_⟩
    · rw [v]
      exact E.rho_le_one (.fin e) _
    · rw [map_mul,map_pow,v]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)).trans_eq
        (E.rho_x (.fin e) ne)
    · rw [map_mul,map_pow,v]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (pow_nonneg (E.rho_nonneg (.fin e) _) _)).trans_eq (E.rho_y (.fin e) ne)
  have arch :
      (World.inf 1).v (s x) ≤ B ∧ (World.inf 1).v (X x) ≤ B ∧ (World.inf 1).v (Y x) ≤ B := by
    unfold X Y s B
    have eq := E.metric (.inf 1) (S.lift x)
    rw [S.pr_lift] at eq
    let A := max C 0
    let D := E.delta (.inf 1) (S.point x)
    let Q := E.logN (.inf 1) (S.point x)
    let L := E.slack (.inf 1)
    have hA : 0 ≤ A := le_max_right _ _
    have hQ : Q ≤ A := h.trans (le_max_left _ _)
    have hL : 1 ≤ L := E.one_le_slack (.inf 1)
    have hL0 : 0 ≤ L := zero_le_one.trans hL
    have hLp : L ≤ L^5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ (5:ℕ))
    have exp1 : Real.exp Q ≤ Real.exp (3*A) := Real.exp_le_exp.mpr (by linarith)
    have exp2 : Real.exp (2*Q) ≤ Real.exp (3*A) := Real.exp_le_exp.mpr (by linarith)
    have exp3 : Real.exp (3*Q) ≤ Real.exp (3*A) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (2*Q) = Real.exp Q ^ 2 := by rw [two_mul,Real.exp_add,pow_two]
    have he3 : Real.exp (3*Q) = Real.exp Q ^ 3 := by
      rw [show 3*Q = Q+Q+Q by ring,Real.exp_add,Real.exp_add]
      ring
    refine ⟨?_,?_,?_⟩
    · rw [eq]
      calc
        _ ≤ L * Real.exp Q := mul_le_mul_of_nonneg_right (E.delta_le (.inf 1) _) (Real.exp_pos _).le
        _ ≤ L^5*Real.exp (3*A) :=
          mul_le_mul hLp exp1 (Real.exp_pos _).le (pow_nonneg hL0 _)
    · rw [map_mul,map_pow,eq]
      calc
        _ = (D^2 * (World.inf 1).v (E.T.x (S.point x))) * Real.exp (2*Q) := by rw [he2]; ring
        _ ≤ L * Real.exp (2*Q) :=
          mul_le_mul_of_nonneg_right (E.delta_xy (.inf 1) (S.point x)).1 (Real.exp_pos _).le
        _ ≤ L^5*Real.exp (3*A) :=
          mul_le_mul hLp exp2 (Real.exp_pos _).le (pow_nonneg hL0 _)
    · rw [map_mul,map_pow,eq]
      calc
        _ = (D^3 * (World.inf 1).v (E.T.y (S.point x))) * Real.exp (3*Q) := by rw [he3]; ring
        _ ≤ L^5 * Real.exp (3*Q) :=
          mul_le_mul_of_nonneg_right (E.delta_xy (.inf 1) (S.point x)).2 (Real.exp_pos _).le
        _ ≤ L^5*Real.exp (3*A) := mul_le_mul_of_nonneg_left exp3 (pow_nonneg hL0 _)
  refine ⟨⟨fun g => H.sigma_fixed g x,fun p e => (pad p e).1,arch.1⟩,
    ⟨?_,fun p e => (pad p e).2.1,arch.2.1⟩,⟨?_,fun p e => (pad p e).2.2,arch.2.2⟩⟩
  · intro g
    change g (X x) = X x
    unfold X s
    rw [map_mul,map_pow,H.sigma_fixed,← E.auto_x,H.rat x g]
  · intro g
    change g (Y x) = Y x
    unfold Y s
    rw [map_mul,map_pow,H.sigma_fixed,← E.auto_y,H.rat x g]
lemma vector :
    ∃ v : Pt →+ EuclideanSpace ℝ (Fin r), ∃ C : ℝ,
      (∀ g x, E.logN (.inf g) (S.point x) = ‖v (S.point x)‖ ^ 2) ∧
      ∀ t, ∃ x, dist (v (S.point x)) t ≤ C := by
  obtain ⟨v,C,hv,hC⟩ := ((E.quad (.inf 1)).comp S.point).euclidean H.northcott H.inj
  exact ⟨v,C,fun g x => ((H.log_arch g 1 x).antisymm (H.log_arch 1 g x)).trans (hv x),hC⟩
end Planted
end Geo
end OAI.NumberTheory.RankCircuits.EC
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Model
variable (E : Model) (w : World)
section
variable [Mist.Ultra (World.v w)]
private lemma fm_add_le (x y : ℂ) : w.v (x+y) ≤ max (w.v x) (w.v y) := by
  simpa only [World.loss_ultra w 2,one_mul] using w.v_add x y
private lemma fm_sub_le (x y : ℂ) : w.v (x-y) ≤ max (w.v x) (w.v y) := by
  simpa only [World.loss_ultra w 2,one_mul] using w.v_sub x y
private lemma fm_scale (r : ℝ) (hr : 0 < r) (k : ℕ) (a : ℝ)
    (e : r^k * max 1 a = 1) : max 1 a = r⁻¹^k := by
  rw [inv_pow,inv_eq_one_div]
  exact (eq_div_iff (pow_ne_zero k hr.ne')).mpr (by simpa only [mul_comm] using e)
private lemma fm_xmax {P} (hp : P ≠ 0) :
    max 1 (w.v (E.T.x P)) = (E.rho w P)⁻¹^2 :=
  fm_scale (E.rho w P) (E.rho_pos w hp) 2 _ (E.rho_x w hp)
private lemma fm_ymax {P} (hp : P ≠ 0) :
    max 1 (w.v (E.T.y P)) = (E.rho w P)⁻¹^3 :=
  fm_scale (E.rho w P) (E.rho_pos w hp) 3 _ (E.rho_y w hp)
private lemma fm_mul_max_le (a b c e : ℝ) (hab : a*b ≤ e) (hac : a*c ≤ e) :
    a * max b c ≤ e := by
  rcases le_total b c with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
private lemma fm_inv_cancel_le (a r e : ℝ) (hr : 0 < r)
    (h : a * r⁻¹ ≤ e) : a ≤ e * r :=
  (div_le_iff₀ hr).mp (by simpa only [div_eq_mul_inv] using h)
private lemma fm_pow_cancel (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    r^k * r⁻¹^k = 1 := by
  rw [←mul_pow,mul_inv_cancel₀ hr,one_pow]
lemma slope_norm {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hn : P+Q ≠ 0) (eq : E.rho w P = E.rho w Q) :
    (E.rho w (P+Q))⁻¹ = max (E.rho w P)⁻¹ (w.v (E.T.slope P Q)) := by
  have r := E.rho_pos w hp
  have s := E.rho_pos w hn
  have hsr : E.rho w (P+Q) ≤ E.rho w P := by simpa only [←eq,max_self] using E.rho_ultra w P Q
  have hri : (E.rho w P)⁻¹ ≤ (E.rho w (P+Q))⁻¹ := inv_anti₀ s hsr
  have hri2 := pow_le_pow_left₀ (inv_nonneg.mpr r.le) hri 2
  have xp : w.v (E.T.x P) ≤ (E.rho w P)⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have xq : w.v (E.T.x Q) ≤ (E.rho w P)⁻¹^2 := (le_max_right _ _).trans_eq ((E.fm_xmax w hq).trans (by rw [eq]))
  have xs : w.v (E.T.x (P+Q)) ≤ (E.rho w (P+Q))⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hn)
  have one : 1 ≤ (E.rho w P)⁻¹^2 := (le_max_left _ _).trans_eq (E.fm_xmax w hp)
  have em : E.T.slope P Q ^2 = E.T.x (P+Q) + E.T.x P + E.T.x Q := by
    linear_combination -(E.chord hp hq hn).sum
  have hm : w.v (E.T.slope P Q)^2 ≤ (E.rho w (P+Q))⁻¹^2 := by
    rw [←map_pow,em]
    exact (fm_add_le w _ _).trans (max_le
      ((fm_add_le w _ _).trans (max_le xs (xp.trans hri2))) (xq.trans hri2))
  have hslope : w.v (E.T.slope P Q) ≤ (E.rho w (P+Q))⁻¹ := by
    by_contra! h
    exact (not_lt_of_ge hm) (pow_lt_pow_left₀ h (inv_nonneg.mpr s.le) (by decide : 2 ≠ 0))
  have hh : w.v (E.T.x (P+Q)) ≤ max ((E.rho w P)⁻¹^2) (w.v (E.T.slope P Q)^2) := by
    rw [(E.chord hp hq hn).sum]
    exact (fm_sub_le w _ _).trans (max_le
      ((fm_sub_le w _ _).trans (max_le
        (by rw [map_pow]; exact le_max_right _ _) (xp.trans (le_max_left _ _))))
      (xq.trans (le_max_left _ _)))
  have H : (E.rho w (P+Q))⁻¹^2 ≤ max ((E.rho w P)⁻¹^2) (w.v (E.T.slope P Q)^2) := by
    rw [←E.fm_xmax w hn]
    exact max_le (one.trans (le_max_left _ _)) hh
  apply le_antisymm ?_ (max_le hri hslope)
  by_contra! h
  have h1 : (E.rho w P)⁻¹ < (E.rho w (P+Q))⁻¹ := (le_max_left _ _).trans_lt h
  have h2 : w.v (E.T.slope P Q) < (E.rho w (P+Q))⁻¹ := (le_max_right _ _).trans_lt h
  exact (not_lt_of_ge H) (max_lt
    (pow_lt_pow_left₀ h1 (inv_nonneg.mpr r.le) (by decide : 2 ≠ 0))
    (pow_lt_pow_left₀ h2 (w.v.nonneg _) (by decide : 2 ≠ 0)))
lemma dx_mul {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hn : P+Q ≠ 0) (eq : E.rho w P = E.rho w Q) :
    w.v (E.T.x P - E.T.x Q) * E.rho w P ^ 3 ≤ E.rho w (P+Q) ∧
    w.v (E.T.y P + E.T.y Q) * E.rho w P ^ 4 ≤ E.rho w (P+Q) := by
  let r := E.rho w P
  let m := w.v (E.T.slope P Q)
  have hr : 0 < r := E.rho_pos w hp
  have hs := E.rho_pos w hn
  have xp : w.v (E.T.x P) ≤ r⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have xq : w.v (E.T.x Q) ≤ r⁻¹^2 := (le_max_right _ _).trans_eq ((E.fm_xmax w hq).trans (by rw [← eq]))
  have yp : w.v (E.T.y P) ≤ r⁻¹^3 := (le_max_right _ _).trans_eq (E.fm_ymax w hp)
  have yq : w.v (E.T.y Q) ≤ r⁻¹^3 := (le_max_right _ _).trans_eq ((E.fm_ymax w hq).trans (by rw [← eq]))
  have rone : 1 ≤ r⁻¹ := by
    exact (one_le_inv₀ hr).mpr (E.rho_le_one w P)
  have one4 : 1 ≤ r⁻¹^4 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one rone 4
  have hx : w.v (E.T.x P - E.T.x Q) ≤ r⁻¹^2 := (fm_sub_le w _ _).trans (max_le xp xq)
  have hy : w.v (E.T.y P + E.T.y Q) ≤ r⁻¹^3 := (fm_add_le w _ _).trans (max_le yp yq)
  have c := E.chord hp hq hn
  have es : m * w.v (E.T.x P - E.T.x Q) = w.v (E.T.y P - E.T.y Q) := by
    simpa only [m,map_mul] using congrArg w.v c.slope
  have ed : m * w.v (E.T.y P + E.T.y Q) = w.v (E.T.x P^2 + E.T.x P*E.T.x Q + E.T.x Q^2 + E.a) := by
    simpa only [m,map_mul] using congrArg w.v c.dual
  have hys : m * w.v (E.T.x P - E.T.x Q) ≤ r⁻¹^3 := es.le.trans
    ((fm_sub_le w _ _).trans (max_le yp yq))
  have h4 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (ha' : a ≤ r⁻¹^2) (hb' : b ≤ r⁻¹^2) : a*b ≤ r⁻¹^4 := by
    calc
      a*b ≤ r⁻¹^2 * r⁻¹^2 := mul_le_mul ha' hb' hb (by positivity)
      _ = _ := by ring
  have ha : w.v (E.a:ℂ) ≤ 1 := Mist.Ultra.int w.v _
  have hxd : m * w.v (E.T.y P + E.T.y Q) ≤ r⁻¹^4 := by
    rw [ed]
    exact (fm_add_le w _ _).trans (max_le
      ((fm_add_le w _ _).trans (max_le
        ((fm_add_le w _ _).trans (max_le
          (by rw [map_pow,sq]; exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xp xp)
          (by rw [map_mul]; exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xp xq)))
        (by rw [map_pow,sq]; exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xq xq)))
      (ha.trans one4))
  have mx : (E.rho w (P+Q))⁻¹ = max r⁻¹ m := E.slope_norm w hp hq hn eq
  have pair (a : ℝ) (k : ℕ) (h : a ≤ r⁻¹^k) (hm : m*a ≤ r⁻¹^(k+1)) :
      a*r^(k+1) ≤ E.rho w (P+Q) := by
    rw [← one_mul (E.rho w (P+Q))]; apply fm_inv_cancel_le _ _ _ hs
    rw [mx]
    apply fm_mul_max_le
    · calc
        a*r^(k+1)*r⁻¹ = a*r^k := by rw [pow_succ]; field_simp [hr.ne']
        _ ≤ r⁻¹^k * r^k := mul_le_mul_of_nonneg_right h (by positivity)
        _ = 1 := by rw [mul_comm,fm_pow_cancel r hr.ne' k]
    · calc
        a*r^(k+1)*m = (m*a)*r^(k+1) := by ring
        _ ≤ r⁻¹^(k+1)*r^(k+1) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ = 1 := by rw [mul_comm,fm_pow_cancel r hr.ne' (k+1)]
  exact ⟨pair _ 2 hx hys,pair _ 3 hy hxd⟩
private lemma fm_rho_add_right {P Q : Pt} (h : E.rho w P < E.rho w Q) : E.rho w (P+Q) = E.rho w Q := by
  have upper := E.rho_ultra w P Q
  rw [max_eq_right h.le] at upper
  have lower := E.rho_ultra w (-P) (P+Q)
  rw [neg_add_cancel_left,rho_neg] at lower
  exact le_antisymm upper (by
    rcases le_total (E.rho w P) (E.rho w (P+Q)) with hh|hh
    · simpa only [max_eq_right hh] using lower
    · rw [max_eq_left hh] at lower
      exact (not_lt_of_ge lower h).elim)
lemma chordal_upper {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (h1 : P+Q ≠ 0) (h2 : P-Q ≠ 0) :
    w.v (E.T.x P - E.T.x Q) * E.rho w P ^ 2 * E.rho w Q ^ 2 ≤ E.rho w (P+Q) * E.rho w (P-Q) := by
  have ltcase (P Q : Pt) (hp : P ≠ 0) (hq : Q ≠ 0) (h : E.rho w P < E.rho w Q) :
      w.v (E.T.x P - E.T.x Q) * E.rho w P ^ 2 * E.rho w Q ^ 2 ≤ E.rho w (P+Q) * E.rho w (P-Q) := by
    have hn : E.rho w (P-Q) = E.rho w Q := by
      simpa [←sub_eq_add_neg] using E.fm_rho_add_right w (P := P) (Q := -Q)
        (by simpa using h)
    rw [E.fm_rho_add_right w h,hn]
    have hi := inv_anti₀ (E.rho_pos w hp) h.le
    have hi2 := pow_le_pow_left₀ (inv_nonneg.mpr (E.rho_nonneg w Q)) hi 2
    have hx : w.v (E.T.x P - E.T.x Q) ≤ (E.rho w P)⁻¹^2 := (fm_sub_le w _ _).trans
      (max_le ((le_max_right _ _).trans_eq (E.fm_xmax w hp))
        (((le_max_right _ _).trans_eq (E.fm_xmax w hq)).trans hi2))
    calc
      _ ≤ ((E.rho w P)⁻¹^2 * E.rho w P^2) * E.rho w Q^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)
      _ = _ := by rw [mul_comm ((E.rho w P)⁻¹^2),fm_pow_cancel (E.rho w P) (E.rho_pos w hp).ne' 2,one_mul]; ring
  rcases lt_trichotomy (E.rho w P) (E.rho w Q) with h|eq|h
  · exact ltcase P Q hp hq h
  · let r := E.rho w P
    have hr : 0 < r := E.rho_pos w hp
    have hs := E.rho_pos w h1
    have h2' : P + -Q ≠ 0 := by rwa [←sub_eq_add_neg]
    obtain ⟨dx,dy⟩ := E.dx_mul w hp (neg_ne_zero.mpr hq) h2' (by simpa)
    rw [Theta.x_neg,←sub_eq_add_neg] at dx
    rw [Theta.y_neg,←sub_eq_add_neg,←sub_eq_add_neg] at dy
    have es : w.v (E.T.slope P Q)*w.v (E.T.x P-E.T.x Q) = w.v (E.T.y P-E.T.y Q) := by
      simpa only [map_mul] using congrArg w.v (E.chord hp hq h1).slope
    have hA : (w.v (E.T.x P-E.T.x Q)*r^4) * (E.rho w (P+Q))⁻¹ ≤ E.rho w (P-Q) := by
      rw [E.slope_norm w hp hq h1 eq]
      apply fm_mul_max_le
      · calc
          _ = w.v (E.T.x P-E.T.x Q)*r^3 := by change _ * r⁻¹ = _; field_simp [hr.ne']
          _ ≤ _ := dx
      · calc
          _ = (w.v (E.T.slope P Q)*w.v (E.T.x P-E.T.x Q))*r^4 := by ring
          _ ≤ _ := by rw [es]; exact dy
    calc
      _ = w.v (E.T.x P-E.T.x Q)*r^4 := by
        change w.v (E.T.x P-E.T.x Q)*E.rho w P^2*E.rho w Q^2 = w.v (E.T.x P-E.T.x Q)*E.rho w P^4
        rw [←eq]; ring
      _ ≤ _ := by simpa only [mul_comm] using fm_inv_cancel_le _ _ _ hs hA
  · have hh := ltcase Q P hq hp h
    rw [←neg_sub (E.T.x P),w.v.map_neg,add_comm Q P,E.rho_sub_swap w Q P] at hh
    calc
      _ = w.v (E.T.x P-E.T.x Q)*E.rho w Q^2*E.rho w P^2 := by ring
      _ ≤ _ := hh
def correction (P) :=
  max (w.v (3*E.T.x P^2+E.a) * E.rho w P ^ 4) (w.v (2 * E.T.y P) * E.rho w P ^ 3)
private lemma fm_v_three (P : Pt) (hp : P ≠ 0) :
    w.v (3*E.T.x P^2+E.a) ≤ (E.rho w P)⁻¹^4 := by
  let r := E.rho w P
  have hr : 0 < r := E.rho_pos w hp
  have xp : w.v (E.T.x P) ≤ r⁻¹^2 := (le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have rone : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr (E.rho_le_one w P)
  have one4 : 1 ≤ r⁻¹^4 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one rone 4
  have h3 : w.v (3:ℂ) ≤ 1 := Mist.Ultra.num w.v 3
  have ha : w.v (E.a:ℂ) ≤ 1 := Mist.Ultra.int w.v _
  have hx : w.v (3*E.T.x P^2) ≤ r⁻¹^4 := by
    rw [map_mul,map_pow]
    calc
      _ ≤ 1 * (r⁻¹^2)^2 := mul_le_mul h3
        (pow_le_pow_left₀ (w.v.nonneg _) xp 2) (by positivity) zero_le_one
      _ = _ := by ring
  exact (fm_add_le w _ _).trans (max_le hx (ha.trans one4))
private lemma fm_v_two (P : Pt) (hp : P ≠ 0) :
    w.v (2*E.T.y P) ≤ (E.rho w P)⁻¹^3 := by
  have h2 : w.v (2:ℂ) ≤ 1 := Mist.Ultra.num w.v 2
  rw [map_mul]
  calc
    _ ≤ 1 * ((E.rho w P)⁻¹^3) := mul_le_mul h2
      ((le_max_right _ _).trans_eq (E.fm_ymax w hp)) (w.v.nonneg _) zero_le_one
    _ = _ := one_mul _
lemma correction_upper {P} (hp : P ≠ 0) : E.correction w P ≤ 1 := by
  unfold correction
  refine max_le ?_ ?_
  · calc
      _ ≤ (E.rho w P)⁻¹^4 * E.rho w P^4 := mul_le_mul_of_nonneg_right (E.fm_v_three w P hp) (by positivity)
      _ = 1 := by rw [mul_comm,fm_pow_cancel _ (E.rho_pos w hp).ne' 4]
  · calc
      _ ≤ (E.rho w P)⁻¹^3 * E.rho w P^3 := mul_le_mul_of_nonneg_right (E.fm_v_two w P hp) (pow_nonneg (E.rho_nonneg w P) 3)
      _ = 1 := by rw [mul_comm,fm_pow_cancel _ (E.rho_pos w hp).ne' 3]
private lemma fm_add_eq_left {x y : ℂ} (h : w.v y < w.v x) :
    w.v (x+y) = w.v x := by
  have u := fm_add_le w x y
  rw [max_eq_left h.le] at u
  have l := fm_sub_le w (x+y) y
  rw [add_sub_cancel_right] at l
  exact le_antisymm u (by
    rcases le_total (w.v y) (w.v (x+y)) with hh|hh
    · simpa only [max_eq_left hh] using l
    · rw [max_eq_right hh] at l
      exact (not_lt_of_ge l h).elim)
lemma correction_exact {P} (hp : P ≠ 0) (small : E.rho w P < 1) : E.correction w P = 1 := by
  have hr := E.rho_pos w hp
  have ri : 1 < (E.rho w P)⁻¹ := (one_lt_inv₀ hr).mpr small
  have one2 : 1 < (E.rho w P)⁻¹^2 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide : 2 ≠ 0)
  have one3 : 1 < (E.rho w P)⁻¹^3 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide : 3 ≠ 0)
  have one4 : 1 < (E.rho w P)⁻¹^4 := by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide : 4 ≠ 0)
  have hx : w.v (E.T.x P) = (E.rho w P)⁻¹^2 := by
    have e := E.fm_xmax w hp
    rcases le_total 1 (w.v (E.T.x P)) with h|h
    · rwa [max_eq_right h] at e
    · rw [max_eq_left h] at e
      exact (ne_of_lt one2 e).elim
  have hy : w.v (E.T.y P) = (E.rho w P)⁻¹^3 := by
    have e := E.fm_ymax w hp
    rcases le_total 1 (w.v (E.T.y P)) with h|h
    · rwa [max_eq_right h] at e
    · rw [max_eq_left h] at e
      exact (ne_of_lt one3 e).elim
  have h2 : w.v (2:ℂ) ≤ 1 := Mist.Ultra.num w.v 2
  have h3 : w.v (3:ℂ) ≤ 1 := Mist.Ultra.num w.v 3
  apply le_antisymm (E.correction_upper w hp)
  unfold correction
  rcases eq_or_lt_of_le h2 with h2|h2
  · have hh : w.v (2*E.T.y P)*E.rho w P^3 = 1 := by
      rw [map_mul,h2,one_mul,hy,mul_comm,fm_pow_cancel _ hr.ne' 3]
    exact hh.ge.trans (le_max_right _ _)
  · have he := fm_sub_le w (3:ℂ) 2
    rw [show (3:ℂ)-2=1 by norm_num,map_one] at he
    have h3' : w.v (3:ℂ) = 1 := le_antisymm h3 (by
      rcases le_total (w.v (2:ℂ)) (w.v (3:ℂ)) with h|h
      · simpa only [max_eq_left h] using he
      · rw [max_eq_right h] at he
        exact (not_lt_of_ge he h2).elim)
    have hvx : w.v (3*E.T.x P^2) = (E.rho w P)⁻¹^4 := by rw [map_mul,map_pow,h3',one_mul,hx]; ring
    have ha : w.v (E.a:ℂ) ≤ 1 := Mist.Ultra.int w.v _
    have hv : w.v (E.a:ℂ) < w.v (3*E.T.x P^2) := by rw [hvx]; exact ha.trans_lt one4
    have h := fm_add_eq_left w hv
    have hh : w.v (3*E.T.x P^2+E.a) * E.rho w P^4 = 1 := by
      rw [h,hvx,mul_comm,fm_pow_cancel _ hr.ne' 4]
    exact hh.ge.trans (le_max_left _ _)
lemma correction_lower {P} (hp : P ≠ 0) : w.v ((discriminant E.a E.b):ℂ) ≤ E.correction w P := by
  rcases lt_or_eq_of_le (E.rho_le_one w P) with small|big
  · rw [E.correction_exact w hp small]
    exact Mist.Ultra.int w.v _
  · have hc := E.correction_upper w hp
    have hnon : 0 ≤ E.correction w P := by
      unfold correction
      exact (mul_nonneg (w.v.nonneg _) (pow_nonneg (E.rho_nonneg w P) 4)).trans (le_max_left _ _)
    have hj := E.jac w big
    have he : E.correction w P =
        max (w.v (3*E.T.x P^2+E.a)) (w.v (2*E.T.y P)) := by simp only [correction,big,one_pow,mul_one]
    rw [←he] at hj
    exact hj.trans (by nlinarith [mul_nonneg hnon (sub_nonneg.mpr hc)])
lemma correction_of_ne {P} (hp : P ≠ 0) (hn : P+P ≠ 0) :
    E.correction w P * E.rho w (P+P) = w.v (2 * E.T.y P) * E.rho w P ^ 4 := by
  have dual : E.T.slope P P * (2 * E.T.y P) = 3*E.T.x P^2 + E.a := by
    linear_combination (E.chord hp hp hn).dual
  have ed := congrArg w.v dual
  rw [map_mul] at ed
  let a := w.v (2*E.T.y P)*E.rho w P^4
  let r := E.rho w P
  have hr : 0 < r := E.rho_pos w hp
  have ha : 0 ≤ a := mul_nonneg (w.v.nonneg _) (pow_nonneg hr.le 4)
  have hs := E.rho_pos w hn
  have eq : E.correction w P = a * max r⁻¹ (w.v (E.T.slope P P)) := by
    unfold correction
    rw [←ed]
    have ex : w.v (E.T.slope P P)*w.v (2*E.T.y P)*E.rho w P^4 = a*w.v (E.T.slope P P) := by unfold a; ring
    have ey : w.v (2*E.T.y P)*E.rho w P^3 = a*r⁻¹ := by unfold a r; field_simp [hr.ne']
    rw [ex,ey,←mul_max_of_nonneg _ _ ha,max_comm]
  rw [eq,←E.slope_norm w hp hp hn rfl,mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]
end
def raw (P : Pt) := Real.log (w.v (E.T.sigma P.up) / E.rho w P)
@[simp] lemma raw_zero : E.raw w 0 = 0 := by simp [raw]
@[simp] lemma raw_neg (P) : E.raw w (-P) = E.raw w P := by
  rw [raw,E.v_sigma_congr w (show pr (-P).up = pr (-P.up) by simp),Theta.sigma_neg]
  simp [raw]
lemma sigma_raw {P : Pt} {z} (hz : pr z = P) :
    w.v (E.T.sigma z) = E.rho w P * Real.exp (E.raw w P) := by
  rw [raw, E.v_sigma_congr w ((pr_up P).trans hz.symm)]
  rcases eq_or_ne P 0 with rfl|hp
  · rw [(E.T.sigma_eq_zero _).mpr hz,map_zero,rho_zero,zero_mul]
  · have hn : E.T.sigma z ≠ 0 := by rw [Ne,Theta.sigma_eq_zero,hz]; exact hp
    have hpos : 0 < w.v (E.T.sigma z) :=
      lt_of_le_of_ne (w.v.nonneg _) (Ne.symm (fun h ↦ hn ((w.v.eq_zero).mp h)))
    rw [Real.exp_log (div_pos hpos (E.rho_pos w hp))]
    field_simp [(E.rho_pos w hp).ne']
section
variable [Mist.Ultra (World.v w)]
lemma raw_double {P} (hp : P ≠ 0) :
    Real.exp (E.raw w (P+P) - 4*E.raw w P) = E.correction w P := by
  have s := E.sigma_raw w (pr_up P)
  have hz : pr (P.up+P.up) = P+P := by simp
  rw [Real.exp_sub,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
  apply (div_eq_iff (pow_ne_zero 4 (Real.exp_pos _).ne')).mpr
  rcases ne_or_eq (P+P) 0 with hn|h
  · have q := E.sigma_raw w hz
    rw [Theta.sigma_double,pr_up,map_mul,show (-2:ℂ)*E.T.y P = -(2*E.T.y P) by ring,
      w.v.map_neg,map_pow,s] at q
    have hc := E.correction_of_ne w hp hn
    apply mul_left_cancel₀ (E.rho_pos w hn).ne'
    calc
      _ = w.v (2*E.T.y P)*(E.rho w P*Real.exp (E.raw w P))^4 := q.symm
      _ = (w.v (2*E.T.y P)*E.rho w P^4)*Real.exp (E.raw w P)^4 := by ring
      _ = _ := by rw [←hc]; ring
  · have q := w.v_eps (hz.trans h)
    rw [E.T.eps_double (by simpa) (by simpa),pr_up,E.fits.A,map_mul,w.v.map_neg,map_pow,s] at q
    rw [h,raw_zero,Real.exp_zero,correction,(E.T.y_eq_zero _).mpr h,mul_zero,map_zero,zero_mul]
    have hc : 0 ≤ w.v (3*E.T.x P^2+E.a)*E.rho w P^4 :=
      mul_nonneg (w.v.nonneg _) (pow_nonneg (E.rho_nonneg w P) 4)
    rw [max_eq_left hc]
    calc
      _ = w.v (3*E.T.x P^2+E.a)*(E.rho w P*Real.exp (E.raw w P))^4 := q.symm
      _ = _ := by ring
lemma raw_le_double (P) : E.raw w (P+P) ≤ 4*E.raw w P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  have h : Real.exp (E.raw w (P+P)-4*E.raw w P) ≤ Real.exp 0 := by
    rw [E.raw_double w ne,Real.exp_zero]
    exact E.correction_upper w ne
  have hh := Real.exp_le_exp.mp h
  linarith
lemma raw_add (P Q) : E.raw w (P+Q) + E.raw w (P-Q) ≤ 2*(E.raw w P + E.raw w Q) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp; linarith
  rcases eq_or_ne Q 0 with rfl|hq
  · simp; linarith
  rcases eq_or_ne (P+Q) 0 with h|h1
  · rw [h, eq_neg_of_add_eq_zero_right h, sub_neg_eq_add, raw_zero, raw_neg]
    linarith [E.raw_le_double w P]
  rcases eq_or_ne (P-Q) 0 with h|h2
  · rw [h, sub_eq_zero.mp h,raw_zero]
    linarith [E.raw_le_double w Q]
  have a := congrArg w.v (E.T.add_sigma' (u := P.up) (v := Q.up) (by simpa) (by simpa))
  rw [map_mul, map_mul w.v _ (_-_),map_mul w.v (_^_), map_pow, map_pow,
    E.sigma_raw w (pr_up P),E.sigma_raw w (pr_up Q),
    E.sigma_raw w (show pr (P.up+Q.up) = P+Q by simp),
    E.sigma_raw w (show pr (P.up-Q.up) = P-Q by simp),
    pr_up,pr_up,←neg_sub (E.T.x P),AbsoluteValue.map_neg] at a
  have ch := E.chordal_upper w hp hq h1 h2
  have hh : E.rho w (P+Q) * E.rho w (P-Q) * (Real.exp (E.raw w (P+Q))*Real.exp (E.raw w (P-Q))) ≤
      E.rho w (P+Q) * E.rho w (P-Q) * (Real.exp (E.raw w P)^2 * Real.exp (E.raw w Q)^2) := by
    calc
      _ = (E.rho w (P+Q) * Real.exp (E.raw w (P+Q))) * (E.rho w (P-Q) * Real.exp (E.raw w (P-Q))) := by ring
      _ = (E.rho w P * Real.exp (E.raw w P))^2 * (E.rho w Q * Real.exp (E.raw w Q))^2 * w.v (E.T.x P-E.T.x Q) := a
      _ = (w.v (E.T.x P-E.T.x Q) * E.rho w P^2 * E.rho w Q^2) *
          (Real.exp (E.raw w P)^2 * Real.exp (E.raw w Q)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ch (by positivity)
  have he := le_of_mul_le_mul_left hh (mul_pos (E.rho_pos w h1) (E.rho_pos w h2))
  have e : Real.exp (E.raw w (P+Q)+E.raw w (P-Q)) ≤ Real.exp (2*(E.raw w P+E.raw w Q)) := by
    rw [Real.exp_add,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,mul_pow]
    exact he
  exact Real.exp_le_exp.mp e
omit [Mist.Ultra w.v] in
lemma exact_or (P) (hex : E.ExactAt w P) : E.rho w P < 1 ∨ w.v ((discriminant E.a E.b):ℂ) = 1 := by
  cases w with
  | inf => exact hex.elim
  | fin => exact hex.elim (fun h ↦ .inr (Good.unit h _)) Or.inl
lemma finite_metric : ∃ q D, E.MetricAt w (|((discriminant E.a E.b):ℝ)|^2) q D := by
  let safe (P) := E.rho w P < 1 ∨ w.v ((discriminant E.a E.b):ℂ) = 1
  obtain ⟨one,low,-⟩ := w.v_int_both _ E.disc_ne
  have stable (P) : safe P → safe (P+P) := by
    intro h
    rcases h with h|h
    · left
      have e := E.rho_ultra w P P
      rw [max_self] at e
      exact e.trans_lt h
    · exact Or.inr h
  have sharp (P) (hs : safe P) : E.raw w (P+P) = 4*E.raw w P := by
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have corr : E.correction w P = 1 := hs.elim (E.correction_exact w hp)
      (fun h ↦ le_antisymm (E.correction_upper w hp) (h.ge.trans (E.correction_lower w hp)))
    have he := E.raw_double w hp
    rw [corr,←Real.exp_zero] at he
    have e := Real.exp_injective he
    linarith
  have blog : 0 ≤ Real.log |((discriminant E.a E.b):ℝ)| := Real.log_nonneg one
  have lo (P) : 4*E.raw w P - Real.log |((discriminant E.a E.b):ℝ)| ≤ E.raw w (P+P) := by
    rcases eq_or_ne P 0 with rfl|hp
    · simp only [zero_add,raw_zero,mul_zero]; linarith
    have ha : 0 < |((discriminant E.a E.b):ℝ)| := zero_lt_one.trans_le one
    have h : Real.exp (- Real.log |((discriminant E.a E.b):ℝ)|) ≤ Real.exp (E.raw w (P+P)-4*E.raw w P) := by
      rw [Real.exp_neg,Real.exp_log ha,E.raw_double w hp]
      exact low.trans (E.correction_lower w hp)
    have he := Real.exp_le_exp.mp h
    linarith
  obtain ⟨q,quad,b,ex⟩ := Quadratic.exists_of_upper (E.raw_zero w) (E.raw_add w)
    safe stable sharp _ lo
  have ha : 0 < |((discriminant E.a E.b):ℝ)| := zero_lt_one.trans_le one
  have hs : 1 ≤ |((discriminant E.a E.b):ℝ)|^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (abs_nonneg ((discriminant E.a E.b):ℝ))]
  have loexp (P : Pt) : 1 ≤ Real.exp (E.raw w P-q P) := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonneg.mpr (b P).2)
  have hiexp (P : Pt) : Real.exp (E.raw w P-q P) ≤ |((discriminant E.a E.b):ℝ)| := by
    rw [←Real.exp_log ha]
    exact Real.exp_le_exp.mpr (by linarith [(b P).1])
  refine ⟨q,fun P ↦ E.rho w P * Real.exp (E.raw w P-q P),hs,quad,?_,?_,?_,?_,?_⟩
  · intro z
    rw [E.sigma_raw w (z := z) rfl,mul_assoc,←Real.exp_add,sub_add_cancel]
  · intro P
    have hd := E.rho_nonneg w P
    calc
      _ = 1*E.rho w P := by ring
      _ ≤ |((discriminant E.a E.b):ℝ)|^2 * (E.rho w P * Real.exp (E.raw w P-q P)) := by
        apply mul_le_mul hs _ hd (zero_le_one.trans hs)
        rw [mul_comm]
        exact le_mul_of_one_le_left hd (loexp P)
  · intro P
    calc
      _ ≤ E.rho w P * |((discriminant E.a E.b):ℝ)| := mul_le_mul_of_nonneg_left (hiexp P) (E.rho_nonneg w P)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr one) (abs_nonneg ((discriminant E.a E.b):ℝ))])
          (E.rho_nonneg w P)
  · intro P hp
    rw [Set.mem_Icc]
    have e : (E.rho w P * Real.exp (E.raw w P-q P))^2 * max 1 (w.v (E.T.x P)) =
        Real.exp (E.raw w P-q P)^2 := by
      rw [mul_pow,mul_right_comm,E.rho_x w hp,one_mul]
    rw [e]
    constructor
    · exact ((div_le_one (show 0 < |((discriminant E.a E.b):ℝ)|^2 by positivity)).mpr hs).trans
        (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (loexp P) 2)
    · exact pow_le_pow_left₀ (Real.exp_pos _).le (hiexp P) 2
  · intro P hex
    rw [ex P (E.exact_or w P hex),sub_self,Real.exp_zero,mul_one]
end
end OAI.NumberTheory.RankCircuits.EC.Model
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Model
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
variable (E : Model)
def archQ (P) := Real.log ‖E.T.gauge P P‖
lemma exp_archQ (P) : Real.exp (E.archQ P) = ‖E.T.gauge P P‖ :=
  Real.exp_log (norm_pos_iff.mpr (E.T.gauge.ne_zero _ _))
lemma archQuad : Quadratic E.archQ := by
  intro P Q
  rw [←Real.exp_eq_exp,Real.exp_add,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_add]
  simp only [exp_archQ, ← norm_mul, ← norm_pow]
  congr 1
  simp only [Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right]
  field_simp [E.T.gauge.ne_zero] <;> ring
def archD (P : Pt) := ‖E.T.sigma P.up‖ / Real.exp (E.archQ P)
lemma archMetric (z) : ‖E.T.sigma z‖ = E.archD (pr z) * Real.exp (E.archQ (pr z)) := by
  rw [archD,div_mul_cancel₀ _ (Real.exp_pos _).ne']
  exact E.v_sigma_congr (.inf 1) (pr_up _).symm
lemma archD_nonneg (P) : 0 ≤ E.archD P := by unfold archD; positivity
lemma archD_eq_zero (P) : E.archD P = 0 ↔ P = 0 := by simp [archD,pr_up]
lemma archFactor : ∃ f : Z → ℝ, Continuous f ∧ f 0 = 1 ∧ (∀ z, 0 ≤ f z) ∧
    ∀ z, E.archD (pr z) = ‖E.T.chart z‖ * f z := by
  have hs : Continuous (dslope (theta E.T.tau) 0) := by
    rw [←continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨fun x _ ↦ (joint_theta _ _).slice.continuousAt.continuousWithinAt,
      (deriv_theta_zero _).differentiableAt⟩
  refine ⟨fun z ↦ ‖dslope (theta E.T.tau) 0 (E.T.coord z)‖ *
    Real.exp (-(Z.v z * (E.T.coord z).im) * Real.pi), ?_,?_,fun z ↦ by positivity, ?_⟩
  · have hc := E.T.coord.continuous_of_finiteDimensional
    exact ((hs.comp hc).norm).mul (by fun_prop)
  · simp [(deriv_theta_zero _).deriv]
  intro z
  apply mul_right_cancel₀ (Real.exp_pos _).ne'
  rw [←E.archMetric z, Theta.sigma, E.exp_archQ, Theta.chart_def]
  have e : E.T.coord z * dslope (theta E.T.tau) 0 (E.T.coord z) = theta E.T.tau (E.T.coord z) := by
    simpa [theta_zero] using sub_smul_dslope (theta E.T.tau) 0 (E.T.coord z)
  rw [←e]
  change ‖_ * (Complex.exp _ * E.T.gauge _ _)‖ = _
  simp [Complex.norm_exp]
  ring
lemma archContinuous : Continuous E.archD := by
  obtain ⟨f,c,-,-,e⟩ := E.archFactor
  rw [isQuotientMap_pr.continuous_iff]
  exact (E.T.chart.continuous.norm.mul c).congr (fun z ↦ (e z).symm)
private lemma bound_pos {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → ℝ} (c : IsCompact s) (hf : Continuous f) (pos : ∀ x ∈ s, 0 < f x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ s, f x ∈ Set.Icc (1 / C) C := by
  obtain ⟨A,a⟩ := c.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn
    (hf.continuousOn.inv₀ (fun x hx ↦ (pos x hx).ne'))
  simp only [Real.norm_eq_abs,Pi.inv_apply] at a b
  let C := max 1 (max A B)
  have c1 : 1 ≤ C := le_max_left _ _
  have cp : 0 < C := zero_lt_one.trans_le c1
  refine ⟨C,c1,fun x hx ↦ ?_⟩
  rw [Set.mem_Icc]
  have p := pos x hx
  have ha : f x ≤ A := by simpa only [abs_of_pos p] using a x hx
  have hb : (f x)⁻¹ ≤ B := by simpa only [abs_of_pos (inv_pos.mpr p)] using b x hx
  have aC : A ≤ C := (le_max_left A B).trans (le_max_right 1 _)
  have bC : B ≤ C := (le_max_right A B).trans (le_max_right 1 _)
  have hbf : 1 ≤ C * f x := by
    have t := (div_le_iff₀ p).mp (show 1 / f x ≤ C from by
      simpa only [one_div] using hb.trans bC)
    simpa only [mul_comm] using t
  exact ⟨(div_le_iff₀ cp).mpr (by simpa only [mul_comm] using hbf),ha.trans aC⟩
lemma arch_compare : ∃ A : ℝ, 1 ≤ A ∧ ∀ P,
    E.archD P ≤ A * ‖P‖ ∧ ‖P‖ ≤ A * E.archD P := by
  obtain ⟨f,c,z0,nn,e⟩ := E.archFactor
  obtain ⟨C,one,h⟩ := bound_pos (isCompact_closedBall (0 : Z) (1/2)) c (by
    intro z hz
    apply (nn z).lt_of_ne
    intro eq
    have p := (E.archD_eq_zero _).mp (by rw [e z, ←eq,mul_zero])
    have n := norm_pr (z := z) (by simpa using hz)
    rw [p,norm_zero,eq_comm,norm_eq_zero] at n
    exact zero_ne_one (eq.trans (by simp [n,z0])))
  let A := ‖E.T.chart.toContinuousLinearMap‖
  let B := ‖E.T.chart.symm.toContinuousLinearMap‖
  let D := max 1 (max A B)
  have d1 : 1 ≤ D := le_max_left _ _
  have d0 : 0 ≤ D := zero_le_one.trans d1
  have c0 : 0 < C := zero_lt_one.trans_le one
  have hCD : 1 ≤ C*D := by
    simpa only [one_mul] using mul_le_mul one d1 zero_le_one c0.le
  refine ⟨C*D,hCD,fun P ↦ ?_⟩
  obtain ⟨l,r⟩ := h P.up (by simpa [Pt.norm_up] using P.norm_le)
  have s := e P.up; rw [pr_up] at s

  have a : ‖E.T.chart P.up‖ ≤ A * ‖P.up‖ :=
    E.T.chart.toContinuousLinearMap.le_opNorm _
  have b : ‖E.T.chart.symm (E.T.chart P.up)‖ ≤ B * ‖E.T.chart P.up‖ :=
    E.T.chart.symm.toContinuousLinearMap.le_opNorm _
  rw [ContinuousLinearEquiv.symm_apply_apply] at b
  rw [P.norm_up] at a b
  have aD : A ≤ D := (le_max_left A B).trans (le_max_right 1 _)
  have bD : B ≤ D := (le_max_right A B).trans (le_max_right 1 _)
  have af : ‖E.T.chart P.up‖ ≤ D * ‖P‖ :=
    a.trans (mul_le_mul_of_nonneg_right aD (norm_nonneg _))
  have bf : ‖P‖ ≤ D * ‖E.T.chart P.up‖ :=
    b.trans (mul_le_mul_of_nonneg_right bD (norm_nonneg _))
  have hcf : 1 ≤ C * f P.up := by
    simpa only [mul_comm] using (div_le_iff₀ c0).mp l
  constructor
  · calc
      _ = ‖E.T.chart P.up‖ * f P.up := s
      _ ≤ (D*‖P‖)*C := mul_le_mul af r (nn _) (mul_nonneg d0 (norm_nonneg _))
      _ = _ := by ring
  · have hc : ‖E.T.chart P.up‖ ≤ C * E.archD P := by
      rw [s]
      calc
        _ = ‖E.T.chart P.up‖ * 1 := by ring
        _ ≤ ‖E.T.chart P.up‖ * (C*f P.up) :=
          mul_le_mul_of_nonneg_left hcf (norm_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ D*‖E.T.chart P.up‖ := bf
      _ ≤ D*(C*E.archD P) := mul_le_mul_of_nonneg_left hc d0
      _ = _ := by ring
lemma arch_chord {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) :
    E.archD (P+Q) * E.archD (P-Q) =
      E.archD P ^ 2 * E.archD Q ^ 2 * ‖E.T.x Q - E.T.x P‖ := by
  have a := congrArg (fun x ↦ ‖x‖) (E.T.add_sigma' (u := P.up) (v := Q.up)
    (by simpa) (by simpa))
  simp only [norm_mul,norm_pow,E.archMetric,map_add,map_sub,pr_up] at a
  have he : Real.exp (E.archQ (P+Q)) * Real.exp (E.archQ (P-Q)) =
      Real.exp (E.archQ P)^2 * Real.exp (E.archQ Q)^2 := by
    rw [←Real.exp_add,E.archQuad P Q,two_mul,Real.exp_add,Real.exp_add]
    ring
  apply mul_right_cancel₀ (show Real.exp (E.archQ P)^2 *
      Real.exp (E.archQ Q)^2 ≠ 0 by positivity)
  calc
    _ = (E.archD (P+Q)*Real.exp (E.archQ (P+Q))) *
        (E.archD (P-Q)*Real.exp (E.archQ (P-Q))) := by rw [←he]; ring
    _ = (E.archD P*Real.exp (E.archQ P))^2 *
        (E.archD Q*Real.exp (E.archQ Q))^2 * ‖E.T.x Q - E.T.x P‖ := a
    _ = _ := by ring
lemma arch_x : ∃ C : ℝ, 1 ≤ C ∧ ∀ P, P ≠ 0 →
    E.archD P ^ 2 * max 1 ‖E.T.x P‖ ∈ Set.Icc (1/C) C := by
  obtain ⟨Q,nq,x⟩ := E.T.x_surj 0
  let f P := max (E.archD P ^ 2) (E.archD (P+Q) * E.archD (P-Q) / E.archD Q ^ 2)
  have c : Continuous f := (E.archContinuous.pow _).max
    (((E.archContinuous.comp' (by fun_prop)).mul
      (E.archContinuous.comp' (by fun_prop))).div_const _)

  have pos {P} (ne : P ≠ 0) : 0 < E.archD P :=
    lt_of_le_of_ne (E.archD_nonneg P) (Ne.symm ((E.archD_eq_zero _).not.mpr ne))
  obtain ⟨C,one,h⟩ := bound_pos isCompact_univ c (by
    intro P _
    rcases ne_or_eq P 0 with ne|rfl
    · exact (pow_pos (pos ne) 2).trans_le (le_max_left _ _)
    · unfold f; rw [zero_add,zero_sub]
      exact (div_pos (mul_pos (pos nq) (pos (neg_ne_zero.mpr nq))) (pow_pos (pos nq) 2)).trans_le
        (le_max_right _ _))
  refine ⟨C,one,fun P np ↦ ?_⟩
  have chord := E.arch_chord np nq
  rw [x,zero_sub,norm_neg] at chord
  have hd : E.archD (P+Q)*E.archD (P-Q)/E.archD Q^2 =
      E.archD P^2*‖E.T.x P‖ := by
    rw [chord]
    field_simp [(pos nq).ne'] <;> ring
  have he : E.archD P^2 * max 1 ‖E.T.x P‖ = f P := by
    change _ = max _ (E.archD (P+Q)*E.archD (P-Q)/E.archD Q^2)
    rw [hd]
    rcases le_total ‖E.T.x P‖ 1 with hx|hx
    · have hh : E.archD P^2 * ‖E.T.x P‖ ≤ E.archD P^2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (E.archD P))
      rw [max_eq_left hx,max_eq_left hh,mul_one]
    · have hh : E.archD P^2 ≤ E.archD P^2 * ‖E.T.x P‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (E.archD P))
      rw [max_eq_right hx,max_eq_right hh]
  rw [he]
  exact h P (Set.mem_univ _)
lemma arch_transport (g : ℂ ≃+* ℂ) : ∃ q : Pt → ℝ, Quadratic q ∧ ∀ z,
    (World.inf g).v (E.T.sigma z) = E.archD (E.auto g (pr z)) * Real.exp (q (pr z)) := by
  let d P := E.archD (E.auto g P)
  have nz P : d P = 0 ↔ P = 0 := by simp [d,archD_eq_zero]
  let v := (World.inf g).v
  let q (P : Pt) := Real.log (v (E.T.sigma P.up) / d P)
  have q0 : q 0 = 0 := by simp [q]
  have eq (z) : v (E.T.sigma z) = d (pr z) * Real.exp (q (pr z)) := by
    unfold q v; rw [E.v_sigma_congr _ (pr_up _)]
    by_cases h : pr z = 0
    · rw [(E.T.sigma_eq_zero z).mpr h,(nz _).mpr h,map_zero,zero_mul]
    · have dn : 0 < d (pr z) :=
        lt_of_le_of_ne (E.archD_nonneg (E.auto g (pr z))) (Ne.symm ((nz _).not.mpr h))
      have vn : 0 < (World.inf g).v (E.T.sigma z) :=
        (World.inf g).v.pos ((E.T.sigma_eq_zero z).not.mpr h)
      rw [Real.exp_log (div_pos vn dn),mul_div_cancel₀ _ dn.ne']

  have matchQ (x : E.Match g) :
      Real.exp (q (E.point x)) = ‖E.ratio x‖ * Real.exp (E.archQ (E.auto g (E.point x))) := by
    by_cases h : E.point x = 0
    · rw [h,q0,map_zero,E.archQuad.zero]
      have a := congrArg (fun z ↦ ‖z‖) (E.ratio_sq h)
      simp only [norm_pow,norm_one] at a
      have h1 : ‖E.ratio x‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 2 ≠ 0)).mp a
      rw [h1,Real.exp_zero,one_mul]
    · have a := eq (E.first x)
      unfold v at a
      rw [World.v_inf,E.sigma_ratio,norm_mul,E.archMetric,E.pr_second,E.pr_first] at a
      apply mul_left_cancel₀ ((nz _).not.mpr h)
      calc
        _ = ‖E.ratio x‖ * (E.archD (E.auto g (E.point x)) *
            Real.exp (E.archQ (E.auto g (E.point x)))) := a.symm
        _ = _ := by dsimp [d]; ring
  have quad (x y : E.Match g) :
      q (E.point x + E.point y) + q (E.point x - E.point y) =
        2*(q (E.point x) + q (E.point y)) := by
    have a := congrArg (fun z ↦ ‖z‖) (E.ratio_parallelogram x y)
    simp only [norm_mul,norm_pow] at a
    have plus := matchQ (x+y)
    rw [map_add,map_add] at plus
    have minus := matchQ (x-y)
    rw [map_sub,map_sub] at minus
    have he : Real.exp (E.archQ (E.auto g (E.point x)+E.auto g (E.point y))) *
        Real.exp (E.archQ (E.auto g (E.point x)-E.auto g (E.point y))) =
        Real.exp (E.archQ (E.auto g (E.point x)))^2 *
          Real.exp (E.archQ (E.auto g (E.point y)))^2 := by
      rw [←Real.exp_add,E.archQuad (E.auto g (E.point x)) (E.auto g (E.point y)),
        two_mul,Real.exp_add,Real.exp_add]
      ring
    apply Real.exp_injective
    rw [Real.exp_add,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,
      plus,minus,matchQ x,matchQ y]
    calc
      _ = (‖E.ratio (x+y)‖ * ‖E.ratio (x-y)‖) *
          (Real.exp (E.archQ (E.auto g (E.point x)+E.auto g (E.point y))) *
           Real.exp (E.archQ (E.auto g (E.point x)-E.auto g (E.point y)))) := by ring
      _ = _ := by rw [a,he]; ring

  refine ⟨q,fun P Q ↦ ?_,eq⟩
  simpa only [←pr_first,first_transport,pr_up] using
    quad (E.transport g P.up) (E.transport g Q.up)
lemma arch_metric : ∃ C : ℝ, ∀ g, ∃ q d, E.MetricAt (.inf g) C q d := by
  obtain ⟨A,a,c⟩ := E.arch_compare
  obtain ⟨B,b,x⟩ := E.arch_x
  refine ⟨max A B, fun g ↦ ?_⟩
  obtain ⟨q,quad,m⟩ := E.arch_transport g
  refine ⟨q,fun P ↦ E.archD (E.auto g P), a.trans (le_max_left ..),quad,m,?_,?_,?_,
    fun _ h ↦ h.elim⟩
  · exact fun P ↦ (c _).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (E.archD_nonneg _))
  · exact fun P ↦ (c _).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · intro P np
    obtain ⟨l,r⟩ := x (E.auto g P) (by simpa)
    rw [World.v_inf,←E.auto_x,Set.mem_Icc]
    exact ⟨(one_div_le_one_div_of_le (zero_lt_one.trans_le b) (le_max_right _ _)).trans l,
      r.trans (le_max_right _ _)⟩
end OAI.NumberTheory.RankCircuits.EC.Model
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
namespace OAI.NumberTheory.RankCircuits.EC.Model
theorem exists_geo (E : Model) : ∃ G : Geo, G.toModel = E := by
  obtain ⟨A,a⟩ := E.arch_metric
  let B := |(discriminant E.a E.b : ℝ)|^2
  obtain ⟨N,n⟩ := exists_nat_gt (max A B)
  let C := N + E.a.natAbs + E.b.natAbs + 1
  have large : max A B ≤ C := n.le.trans (by exact_mod_cast show N ≤ C by unfold C; omega)
  have ex (w) : ∃ q d, E.MetricAt w C q d := by
    cases w with
    | inf g =>
      obtain ⟨q,d,m⟩ := a g
      exact ⟨q,d,m.mono ((le_max_left ..).trans large)⟩
    | fin e =>
      obtain ⟨q,d,m⟩ := E.finite_metric (.fin e)
      exact ⟨q,d,m.mono ((le_max_right ..).trans large)⟩
  choose q d met using ex
  exact ⟨{
    toModel := E
    delta := d
    logN := q
    metric w := (met w).metric
    quadratic w := (met w).quadratic
    Cgeo := C
    Cgeo_pos := Nat.succ_pos _
    coeff := by unfold C; omega
    x_metric w := (met w).x
    arch_upper g := (met (.inf g)).upper
    arch_lower g := (met (.inf g)).lower

    x_exact e P hp h := by
      rw [← World.v_fin] at h ⊢
      have x := E.rho_x (.fin e) hp
      have small (h : 1 < (World.fin e).v (E.T.x P)) : E.rho (.fin e) P < 1 := by
        by_contra! hn
        have hp2 : 1 ≤ E.rho (.fin e) P ^2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (zero_le_one.trans hn) zero_le_one)]
        rw [max_eq_right h.le] at x
        have hh : 1 < E.rho (.fin e) P ^2 * (World.fin e).v (E.T.x P) := by
          calc
            1 < (World.fin e).v (E.T.x P) := h
            _ ≤ _ := le_mul_of_one_le_left ((World.fin e).v.nonneg _) hp2
        exact (ne_of_lt hh x.symm).elim
      rw [(met (.fin e)).exact P (h.imp_right small)]
      exact x
  }, rfl⟩
end OAI.NumberTheory.RankCircuits.EC.Model
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Model
def cutoff (E : Model) (rad : ℤ) :=
  11 + rad.natAbs + (4*E.a^3 + 27*E.b^2).natAbs
variable {E : Model} {rad : ℤ} {p : Nat.Primes}
lemma clean_cutoff (hne : rad ≠ 0) (hp : E.cutoff rad ≤ p.val) :
    E.Good p ∧ 11 ≤ p.val ∧ ¬ (p.val : ℤ) ∣ rad := by
  unfold cutoff at hp
  refine ⟨⟨by omega, fun d => ?_⟩, by omega, fun d => ?_⟩
  · have := Int.natAbs_le_of_dvd_ne_zero d E.disc; omega
  · have := Int.natAbs_le_of_dvd_ne_zero d hne; omega
def through (n : ℕ) : Finset Nat.Primes :=
  (Finset.range (n+1)).subtype Nat.Prime
lemma mem_through {n} : p ∈ through n ↔ p.val ≤ n := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)
end Model
open Model
variable {r : ℕ} {rad : ℤ}
namespace Geo
variable {E : Geo} {S : Shoots r} {ell : Nat.Primes}
lemma tors_sep (E : Geo) (p : Nat.Primes) (e : ℂ ≃+* Cp p) (P)
    (ne : P ≠ 0) (ht : IsOfFinAddOrder P) {C : ℕ}
    (hc : E.Cgeo ≤ C) (hp : p.val ≤ C) :
    1 / (C : ℝ) ≤ E.delta (.fin e) P := by
  have large := p.prop.two_le
  have big : 2 ≤ C := large.trans hp
  have cpos : (0:ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have ppos : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hc' : (E.Cgeo:ℝ) ≤ C := by exact_mod_cast hc
  have hp' : (p.val:ℝ) ≤ C := by exact_mod_cast hp
  have two : (2:ℝ) ≤ C := by exact_mod_cast big
  rcases (E.rho_le_one (.fin e) P).eq_or_lt with eq|lt
  · have sl : E.slack (.fin e) ≤ C := (E.slack_max (.fin e)).trans (max_le two hc')
    have h := (E.delta_compare (.fin e) P).2
    rw [eq] at h
    have hh : 1 ≤ (C:ℝ) * E.delta (.fin e) P :=
      h.trans (mul_le_mul_of_nonneg_right sl (E.delta_nonneg (.fin e) P))
    exact (div_le_iff₀ cpos).mpr (by simpa only [mul_comm] using hh)
  · have rnon := E.rho_nonneg (.fin e) P
    have hpow : E.rho (.fin e) P ^4 ≤ E.rho (.fin e) P := by
      calc
        _ = E.rho (.fin e) P ^3 * E.rho (.fin e) P := by ring
        _ ≤ 1 * E.rho (.fin e) P :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ rnon lt.le) rnon
        _ = _ := one_mul _
    rw [E.delta_small _ lt,one_div]
    exact (inv_anti₀ ppos hp').trans ((E.rho_tors e ne ht).trans hpow)
lemma build_env_tuned (hr : 0 < r) (hne : rad ≠ 0)
    (hell : E.cutoff rad ≤ ell.val)
    (h : E.Primed S (through ell.val)) :
    ∃ F : Env, F.a = E.a ∧ F.b = E.b ∧ F.r = r ∧ F.rad = rad ∧
      ∃ gen : Fin r ⊕ Bool → Z, AddSubgroup.closure (Set.range gen) = F.seed.comap pr ∧
        ∀ z, pr z ∈ F.seed → pr (bar z) = 0 := by
  let bad := through ell.val
  have ell_bad : ell ∈ bad := mem_through.mpr le_rfl
  obtain ⟨eg,el,er⟩ := clean_cutoff hne hell
  have clean p (hp : p ∉ bad) :=
    clean_cutoff hne (hell.trans (not_le.mp (mt mem_through.mpr hp)).le)
  have H : E.Planted S bad := ⟨h,fun p hp => (clean p hp).1⟩
  obtain ⟨v,D,hv,hd⟩ := H.vector
  obtain ⟨d,dD⟩ := exists_nat_gt D
  let C := 100 + r + E.Cgeo + bad.card + rad.natAbs + ell.val + d
  have bound (p) (hp : p ∈ bad) : p.val ≤ C :=
    (mem_through.mp hp).trans (by dsimp [C]; omega)
  obtain ⟨root,root_sq⟩ := IsAlgClosed.exists_pow_nat_eq (rad:ℂ) (by decide : 0 < 2)
  let B : Base := {
    toGeo := E
    r := r
    r_pos := hr
    seed := S.point.range
    seed_torsion := by
      rintro _ ⟨x,rfl⟩ ht
      have hzero : addOrderOf (S.point x) • x = 0 := by
        apply H.inj
        rw [map_nsmul,map_zero,addOrderOf_nsmul_eq_zero]
      have hx := nsmul_right_injective ht.addOrderOf_pos.ne'
        (hzero.trans (smul_zero _).symm)
      rw [hx,map_zero]
    seed_fixed := by rintro g _ ⟨x,rfl⟩; exact H.rat x g
    vec := v
    arch_seed := by rintro g _ ⟨x,rfl⟩; exact hv g x
    fin_seed := by rintro p e _ ⟨x,rfl⟩; exact H.log_fin p e x
    ell := ell
    ell_large := el
    ell_good := eg
    ell_seed := by
      rintro e _ ⟨x,rfl⟩; rw [H.delta_fin]; exact H.small ell ell_bad e x
    rad := rad
    rad_ne := hne
    ell_rad := er
    root := root
    root_sq := root_sq
    bad := bad
    ell_bad := ell_bad
    clean_good := H.good
    clean_large := fun p hp => (clean p hp).2.1
    clean_rad := fun p hp => (clean p hp).2.2
    C := C
    C_large := by dsimp [C]; omega
    C_dom := by dsimp [C]; omega
    bad_le := bound
    dense := by
      intro t
      obtain ⟨x,hx⟩ := hd t
      have le : d ≤ C := Nat.le_add_left ..
      exact ⟨_,⟨x,rfl⟩,(hx.trans dD.le).trans (by exact_mod_cast le)⟩
    sep := fun p hp e P ne ht =>
      E.tors_sep p e P ne ht (by dsimp [C]; omega) (bound p hp) }
  let T : B.Tune (Fin r ⊕ Bool) :=
    ⟨S.gen,S.generates,h.bar_ok,h.all_fixed⟩
  exact T.exists_env_tuned
end Geo
lemma Model.env_tuned {E : Model} (hr : 0 < r) (hne : rad ≠ 0)
    {a : Steps r →+ Pt} (ha : Function.Injective a)
    (rat : ∀ x, E.Rational (a x)) :
    ∃ F : Env, F.a = E.a ∧ F.b = E.b ∧ F.r = r ∧ F.rad = rad ∧
      ∃ gen : Fin r ⊕ Bool → Z, AddSubgroup.closure (Set.range gen) = F.seed.comap pr ∧
        ∀ z, pr z ∈ F.seed → pr (bar z) = 0 := by
  obtain ⟨ell,hell⟩ : ∃ p : Nat.Primes, E.cutoff rad ≤ p.val := by
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (E.cutoff rad)
    exact ⟨⟨p,prime⟩,hp⟩
  obtain ⟨S,hS⟩ := prepare ha rat (through ell.val)
  obtain ⟨M,a,b,h⟩ := hS.prime
  obtain ⟨G,rfl⟩ := M.exists_geo
  have hcut : G.cutoff rad ≤ ell.val := by rw [cutoff,a,b]; exact hell
  rw [← a,← b]
  exact Geo.build_env_tuned hr hne hcut h
end OAI.NumberTheory.RankCircuits.EC
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Model.Good
theorem hasse_cos {E : Model} {p : Nat.Primes} (h : E.Good p) :
    2 * Real.sqrt p.val * Real.cos (E.θ p) = E.tr p := by
  have pos : 0 < 2 * Real.sqrt p.val :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast p.prop.pos))
  have sq : (E.tr p : ℝ) ^ 2 ≤ (2 * Real.sqrt p.val) ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),show (2:ℝ)^2 = 4 by norm_num]
    exact_mod_cast h.hasse
  have ab : |(E.tr p : ℝ)| ≤ 2 * Real.sqrt p.val :=
    (sq_le_sq.mp sq).trans (abs_of_pos pos).le
  rw [θ,Real.cos_arccos, mul_div_cancel₀ _ pos.ne']
  · rw [le_div_iff₀ pos,neg_one_mul]; exact (abs_le.mp ab).1
  · rw [div_le_one pos]; exact (abs_le.mp ab).2
end OAI.NumberTheory.RankCircuits.EC.Model.Good
namespace OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.RankCircuits
lemma discr_twist (a b d : ℤ) :
    4*(d^2*a)^3 + 27*(d^3*b)^2 = d^6 * (4*a^3 + 27*b^2) := by ring
variable {a b d : ℤ}
namespace Twist
variable {F : Type*} [Field F]
def points (s : Smooth a b F) :
    Points a b F ≃ Option (Σ x : F, {y | y^2 = x^3 + a*x + b}) where
  toFun
    | .zero => none
    | .some x y h => some ⟨x,y,(standard.nonsingular s _ _).mp h⟩
  invFun
    | none => .zero
    | some ⟨x,y,hy⟩ => .some x y ((standard.nonsingular s _ _).mpr hy)
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|_) <;> rfl
variable {p : Nat.Primes}
lemma trace (s : Smooth a b (ZMod p.val)) :
    curveTrace (shortCurve a b) p = -∑ x : (ZMod p.val), quadraticChar (ZMod p.val) (x^3 + a*x + b) := by
  have two : ringChar (ZMod p.val) ≠ 2 := by
    intro h
    apply s.two
    exact_mod_cast ((ringChar.spec (ZMod p.val) 2).mpr (h ▸ dvd_rfl))
  change p.val + 1 - (Nat.card (Points a b (ZMod p.val)) : ℤ) = _
  rw [Nat.card_congr (points s),Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_sigma,Nat.cast_add,Nat.cast_sum]
  simp_rw [← Set.toFinset_card, quadraticChar_card_sqrts two]
  rw [Finset.sum_add_distrib]
  simp
lemma tr_twist (s : Smooth (d^2*a) (d^3*b) (ZMod p.val)) (hd : (d:(ZMod p.val)) ≠ 0) :
    curveTrace (shortCurve (d^2*a) (d^3*b)) p =
      quadraticChar (ZMod p.val) d * curveTrace (shortCurve a b) p := by
  have s' : Smooth a b (ZMod p.val) := by
    intro h
    apply s
    rw [discriminant,discr_twist,mul_left_comm,Int.cast_mul,
      ← discriminant,h,mul_zero]
  rw [trace s,trace s',mul_neg,Finset.mul_sum,neg_inj]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ _ hd)
  intro x
  change _ = quadraticChar (ZMod p.val) ((d*x)^3 + _*(d*x) + _)
  rw [show (d*x)^3 + ((d^2*a:ℤ):(ZMod p.val))*(d*x) + ((d^3*b:ℤ):(ZMod p.val))
    = d^3 * (x^3 + a*x + b) by push_cast; ring, map_mul,map_pow,pow_succ (quadraticChar (ZMod p.val) d) 2,
    quadraticChar_sq_one hd,one_mul]
end Twist
lemma Base.cos_twist {E : Base} (ha : E.a = E.rad^2*a) (hb : E.b = E.rad^3*b)
    (p : Nat.Primes) (hp : p ∉ E.bad) :
    2 * Real.sqrt p.val * Real.cos (E.angle p) = (curveTrace (shortCurve a b) p : ℝ) := by
  have good := E.clean_good p hp
  have hd : (E.rad : ZMod p.val) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff _ p.val _).mp (E.clean_rad _ hp)
  have tr : E.tr p = quadraticChar (ZMod p.val) E.rad * curveTrace (shortCurve a b) p := by
    have s := good.smooth (ZMod p.val)
    unfold Model.tr
    rw [ha,hb] at s ⊢
    exact Twist.tr_twist s hd
  unfold angle
  split
  · rename_i flip
    have neg := quadraticChar_neg_one_iff_not_isSquare (a:=(E.rad : ZMod p.val)) |>.mpr
      (by simpa [Base.flip] using flip)
    rw [Real.cos_add_pi,mul_neg,good.hasse_cos,tr,neg,neg_one_mul,Int.cast_neg,neg_neg]
  · rename_i flip
    have pos := (quadraticChar_one_iff_isSquare hd).mpr (by simpa [Base.flip] using flip)
    rw [good.hasse_cos,tr,pos,one_mul]
end OAI.NumberTheory.RankCircuits.EC
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Existence
variable {a b : ℤ}
private lemma quarterForRankZero {d : ℤ} (h : d = 1 + 16*a + 64*b) :
    On (d^2*a) (d^3*b) ((d:ℂ) / 4) ((d:ℂ)^2 / 8) := by
  unfold On
  have hc : (d:ℂ) = 1 + 16*a + 64*b := by exact_mod_cast h
  push_cast
  linear_combination (d:ℂ)^3 / 64 * hc
private lemma deepTwistPoint {M : Model} {d : ℤ} (odd : ¬2 ∣ d)
    {P : Pt} (ne : P ≠ 0) (hx : M.T.x P = (d:ℂ)/4) :
    ¬ IsOfFinAddOrder P := by
  intro ht
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨e⟩ := nonempty_ringEquiv_Cp p
  have unit := (World.v_int_unit e d).mpr (by exact_mod_cast odd)
  have hv : (World.fin e).v (M.T.x P) = (4:ℝ) := by
    rw [hx, show (4:ℂ) = (p.val:ℂ)^2 by norm_num [p],
      map_div₀,map_pow,unit,World.v_p]
    norm_num [p]
  have hsq := M.rho_x (.fin e) ne
  rw [hv,max_eq_right (by norm_num : (1:ℝ) ≤ 4)] at hsq
  have hsq' : M.rho (.fin e) P ^ 2 = (1:ℝ)/4 := by
    linarith only [hsq]
  have h4 : M.rho (.fin e) P ^ 4 = (1:ℝ)/16 := by
    calc
      _ = (M.rho (.fin e) P ^ 2)^2 := by ring
      _ = _ := by rw [hsq']; norm_num
  have ht' := M.rho_tors e ne ht
  rw [h4] at ht'
  norm_num [p] at ht'
theorem rank_zero_frozen (hd : 4*a^3 + 27*b^2 ≠ 0) :
    ∃ E : Conjectures.Bsd.SeedEc.Env, E.Matches (shortCurve a b) 0 := by
  let d := 1 + 16*a + 64*b
  have odd : ¬2 ∣ d := by unfold d; omega
  have dn : d ≠ 0 := by
    intro h0
    exact odd (by rw [h0]; exact dvd_zero _)
  have smooth : 4*(d^2*a)^3 + 27*(d^3*b)^2 ≠ 0 := by
    rw [discr_twist]
    exact mul_ne_zero (pow_ne_zero _ dn) hd
  obtain ⟨T,h⟩ := exists_fits smooth
  let M := h.model
  obtain ⟨P,ne,hx,hy⟩ := M.curve.exists_pt (quarterForRankZero (a:=a) (b:=b) (d:=d) rfl)
  rw [Model.curve_x] at hx
  rw [Model.curve_y] at hy
  have rp : M.Rational P := by
    intro g
    apply M.curve.ext (by simp)
    · rw [Model.curve_x,M.auto_x,hx,map_div₀,map_intCast,map_ofNat]
    · rw [Model.curve_y,M.auto_y,hy,map_div₀,map_pow,map_intCast,map_ofNat]
  let s : Steps 1 →+ Pt :=
    { toFun := fun x => x 0 • P
      map_zero' := zero_smul _ _
      map_add' := fun _ _ => add_smul .. }
  have inj : Function.Injective s := by
    intro x y eq
    ext i
    rw [Subsingleton.elim i 0]
    exact (injective_zsmul_iff_not_isOfFinAddOrder.mpr (deepTwistPoint odd ne hx)) eq
  have rat x : M.Rational (s x) := by
    intro g
    change M.auto g (x 0 • P) = _
    rw [map_zsmul,rp g]
    rfl
  obtain ⟨E,ha,hb,_,rad,gen,hgen,ho⟩ :=
    Model.env_tuned (E:=M) (r:=1) (rad:=d) (a:=s) (by decide) dn inj rat
  have hm : E.Matches (shortCurve a b) 0 := by
    refine ⟨.inl rfl, E.cos_twist ?_ ?_⟩
    · rw [rad]; exact ha
    · rw [rad]; exact hb
  obtain ⟨F,_,_,_,_,hF⟩ :=
    Conjectures.Bsd.SeedEc.Transfer.exists_frozenEnv (E:=E) gen hgen ho
  exact ⟨F,hF _ _ hm⟩
end OAI.NumberTheory.RankCircuits.EC.Existence
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Existence
variable {a b : ℤ}
theorem frozen_positive (hd : 4*a^3 + 27*b^2 ≠ 0) {r : ℕ} (hr : 0 < r)
    (P : Fin r → Points a b ℚ) (hP : LinearIndependent ℤ P) :
    ∃ F : Conjectures.Bsd.SeedEc.Env, F.Matches (shortCurve a b) r := by
  obtain ⟨T,h⟩ := exists_fits hd
  let M := h.model
  let D := standard.curve (F:=ℚ) (smooth_char_zero hd)
  let i := algebraMap ℚ ℂ
  let s := (D.map M.curve i).comp (Steps.combine P)
  have inj : Function.Injective s :=
    (D.map_injective ..).comp (Steps.injective hP)
  have rat x : M.Rational (s x) := by
    intro g
    unfold s
    rw [AddMonoidHom.comp_apply]
    apply M.curve.ext (by simp)
    · rw [Model.curve_x,M.auto_x,← M.curve_x,D.x_map M.curve]
      exact map_ratCast ..
    · rw [Model.curve_y,M.auto_y,← M.curve_y,D.y_map M.curve]
      exact map_ratCast ..
  obtain ⟨E,ha,hb,rank,rad,gen,hgen,ho⟩ :=
    Model.env_tuned (rad := 1) hr one_ne_zero inj rat
  have hmatch : E.Matches (shortCurve a b) r := by
    refine ⟨.inr ⟨rank.symm,rad⟩, E.cos_twist ?_ ?_⟩
    · rw [rad,one_pow,one_mul]; exact ha
    · rw [rad,one_pow,one_mul]; exact hb
  obtain ⟨F,_,_,_,_,hF⟩ :=
    Conjectures.Bsd.SeedEc.Transfer.exists_frozenEnv (E := E) gen hgen ho
  exact ⟨F,hF _ _ hmatch⟩
end OAI.NumberTheory.RankCircuits.EC.Existence
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
noncomputable section
theorem Conjectures.Bsd.ClosureEcExistence : Conjectures.Bsd.SeedEc.Existence := by
  intro W hw
  obtain ⟨a, b, rfl⟩ : ∃ a b, W = Conjectures.Bsd.SeedEc.shortCurve a b :=
    ⟨W.a₄, W.a₆, by ext <;> simp [Conjectures.Bsd.SeedEc.shortCurve, hw.1, hw.2.1, hw.2.2.1]⟩
  have hd := hw.2.2.2
  change (OAI.NumberTheory.RankCircuits.EC.shortCurve a b).Δ ≠ 0 at hd
  rw [OAI.NumberTheory.RankCircuits.EC.shortCurve_delta] at hd
  change (-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) ≠ 0 at hd
  have nd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := right_ne_zero_of_mul hd
  intro r P h
  rcases r.eq_zero_or_pos with rfl | hp
  · exact OAI.NumberTheory.RankCircuits.EC.Existence.rank_zero_frozen nd
  · exact OAI.NumberTheory.RankCircuits.EC.Existence.frozen_positive nd hp P h
end
end Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal
end
theorem Conjectures.Bsd.ClosureErArithmeticRoot.ecExistence :
    Conjectures.Bsd.SeedEc.Existence :=
  Conjectures.Bsd.ClosureErArithmeticRoot.EcExistLocal.Conjectures.Bsd.ClosureEcExistence
