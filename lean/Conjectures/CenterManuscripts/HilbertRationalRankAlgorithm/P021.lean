import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2APlace.Frames_Basis
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_XL_North_Prime
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Particle_Pin
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_DeskTheory_InverseSum
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_FQ_ShelfSpace
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_DeskTheory_Sweep
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P016
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P019
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P020
import Mathlib
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.ZMod
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Model
variable (E:Model)
def fiber (g:ℂ ≃+* ℂ):AddSubgroup (Z×Z):={
  carrier:={x | E.auto g (pr x.1)=pr x.2}
  , add_mem':=by simp;intros;simp_all
  neg_mem':=by simp
  zero_mem':=by simp
}
abbrev Match (g:ℂ ≃+* ℂ) := ↥(E.fiber g)
variable {g:ℂ ≃+* ℂ}
def first:E.Match g →+ Z :=
  (AddMonoidHom.fst _ _).comp (E.fiber g).subtype
def second:E.Match g →+ Z :=
  (AddMonoidHom.snd _ _).comp (E.fiber g).subtype
def point:E.Match g →+ Pt:=pr.comp E.first
lemma match_eq (x:E.Match g):E.auto g (pr (E.first x))=pr (E.second x):=x.property
lemma pr_first (x:E.Match g):pr (E.first x)=E.point x:=rfl
lemma pr_second (x:E.Match g):pr (E.second x)=E.auto g (E.point x):=(E.match_eq x).symm
def ratio (x:E.Match g):ℂ :=
  g (E.T.lead (E.first x))/E.T.lead (E.second x)
@[simp] lemma ratio_ne (x:E.Match g):E.ratio x≠0:=by simp [ratio]
@[simp] lemma ratio_zero:E.ratio (0:E.Match g)=1:=by simp [ratio]
lemma eps_ratio {x:E.Match g} (h:E.point x=0) :
    E.ratio x=g (eps (E.first x))/eps (E.second x):=by
  rw [ratio,E.T.lead_of_period h,E.T.lead_of_period (by simp [pr_second,h])]
lemma ratio_sq {x:E.Match g} (h:E.point x=0):E.ratio x^2=1:=by
  rw [E.eps_ratio h,div_pow,←map_pow,eps_sq h,eps_sq (by simp [pr_second,h]),map_one,div_one]
lemma lead_ratio (x:E.Match g) :
    g (E.T.lead (E.first x))=E.ratio x*E.T.lead (E.second x):=by simp [ratio]
lemma sigma_ratio (x:E.Match g) :
    g (E.T.sigma (E.first x))=E.ratio x*E.T.sigma (E.second x):=by
  by_cases h:E.point x=0
  · rw [(E.T.sigma_eq_zero _).mpr h,
      (E.T.sigma_eq_zero _).mpr (by simp [pr_second,h]),map_zero,mul_zero]
  rw [←E.T.lead_of_ne h,←E.T.lead_of_ne (by simp [pr_second,h]),lead_ratio]
lemma X_ratio (x:E.Match g) :
    g (E.T.X (E.first x))=E.ratio x^2*E.T.X (E.second x):=by
  by_cases h:E.point x=0
  · rw [E.T.X_period h,E.T.X_period (by simp [pr_second,h]),E.ratio_sq h,map_one,mul_one]
  rw [E.T.X_of_ne h,E.T.X_of_ne (by simp [pr_second,h]),map_mul,map_pow,
    sigma_ratio,←match_eq,auto_x]
  ring
lemma Y_ratio (x:E.Match g) :
    g (E.T.Y (E.first x))=E.ratio x^3*E.T.Y (E.second x):=by
  by_cases h:E.point x=0
  · rw [E.T.Y_period h,E.T.Y_period (by simp [pr_second,h]),pow_succ,E.ratio_sq h,
      E.eps_ratio h,map_neg,mul_neg,one_mul,div_mul_cancel₀ _ (eps_ne _)]
  rw [E.T.Y_of_ne h,E.T.Y_of_ne (by simp [pr_second,h]),map_mul,map_pow,
    sigma_ratio,←match_eq,auto_y]
  ring
@[simp] lemma ratio_neg (x:E.Match g):E.ratio (-x)=E.ratio x:=by
  by_cases h:E.point x=0
  · rw [E.eps_ratio (by simp [h]),E.eps_ratio h,map_neg,map_neg,eps_neg,eps_neg]
  apply mul_right_cancel₀ (show E.T.sigma (E.second (-x))≠0 by
    rw [Ne,Theta.sigma_eq_zero,pr_second];simp [h])
  rw [←sigma_ratio,map_neg,Theta.sigma_neg,map_neg,sigma_ratio,map_neg,Theta.sigma_neg,mul_neg]
lemma ratio_period {l:E.Match g} (hl:E.point l=0) (x:E.Match g) :
    E.ratio (x+l)=E.ratio x*E.ratio l *
      (g (phase (E.first l) (E.first x))/phase (E.second l) (E.second x)):=by
  rw [add_comm,E.eps_ratio hl,ratio,map_add,map_add,E.T.lead_period hl,
    E.T.lead_period (by simp [pr_second,hl])]
  simp only [mult,map_mul,ratio]
  ring
lemma ratio_double (x:E.Match g):E.ratio (x+x)=E.ratio x^4:=by
  by_cases h:E.point (x+x)=0
  · by_cases hx:E.point x=0
    · rw [E.ratio_period hx,phase_self,phase_self,map_one,div_one,mul_one,←sq,
        show 4=2*2 from rfl,pow_mul,E.ratio_sq hx,one_pow]
    have h2:pr (E.second x)≠0:=by simp [pr_second,hx]
    rw [E.eps_ratio h,div_eq_iff (eps_ne _),map_add,map_add]
    have e:pr (E.first x)+pr (E.first x)=0:=(E.point.map_add ..).symm.trans h
    rw [E.T.eps_double hx e,E.T.eps_double h2 (by rw [←match_eq,←map_add,e,map_zero])]
    simp only [map_mul,map_neg,map_add,map_pow,map_ofNat,sigma_ratio,E.fits.A,map_intCast]
    rw [←match_eq,auto_x]
    ring
  · apply mul_right_cancel₀ (show E.T.sigma (E.second (x+x))≠0 by
      rw [Ne,Theta.sigma_eq_zero,pr_second];simpa only [map_eq_zero_iff _ (E.auto g).injective])
    rw [←sigma_ratio,map_add,map_add,Theta.sigma_double,Theta.sigma_double,
      map_mul,map_mul,map_pow,map_neg,map_ofNat,sigma_ratio,←match_eq,auto_y]
    ring
lemma ratio_parallelogram (x y:E.Match g) :
    E.ratio (x+y)*E.ratio (x-y)=E.ratio x^2*E.ratio y^2:=by
  have eqcase (u v:E.Match g) (he:E.point (u-v)=0) :
      E.ratio (u+v)*E.ratio (u-v)=E.ratio u^2*E.ratio v^2:=by
    generalize hv:u-v=l at he
    obtain rfl:u=v+l:=by rw [←hv];abel
    rw [add_right_comm,E.ratio_period he (v+v),E.ratio_period he v,ratio_double,
      map_add,map_add,phase.add_right,phase.add_right,map_mul]
    ring
  by_cases h:E.point (x-y)=0
  · exact eqcase _ _ h
  by_cases h':E.point (x+y)=0
  · rw [mul_comm]
    simpa [←sub_eq_add_neg] using eqcase x (-y) (by rwa [sub_neg_eq_add])
  have ne {z:E.Match g} (h:E.point z≠0):E.T.sigma (E.second z)≠0:=by
    rw [Ne,Theta.sigma_eq_zero,pr_second,map_eq_zero_iff _ (E.auto g).injective];exact h
  apply mul_right_cancel₀ (mul_ne_zero (ne h') (ne h))
  rw [mul_mul_mul_comm,←sigma_ratio,←sigma_ratio,←map_mul,map_add,map_sub,map_add,map_sub,
    Theta.add_sigma,Theta.add_sigma,map_sub,map_mul,map_mul,map_pow,map_pow,
    sigma_ratio,sigma_ratio,X_ratio,X_ratio]
  ring
def cross (x y:E.Match g):ℂ:=E.ratio (x+y)/(E.ratio x*E.ratio y)
lemma cross_symm (x y:E.Match g):E.cross x y=E.cross y x:=by
  rw [cross,cross,add_comm,mul_comm]
@[simp] lemma cross_ne (x y:E.Match g):E.cross x y≠0:=by simp [cross]
@[simp] lemma cross_zero (x:E.Match g):E.cross x 0=1:=by simp [cross]
private lemma cross_mid (x y z:E.Match g) :
    E.cross x (y+z)*E.cross x (y-z)=E.cross x y^2:=by
  unfold cross
  rw [div_mul_div_comm,←add_assoc,←add_sub_assoc,E.ratio_parallelogram,
    mul_mul_mul_comm (E.ratio x) _ (E.ratio x) _,E.ratio_parallelogram y z]
  field_simp [ratio_ne] <;> ring
private lemma cross_twice (x y:E.Match g):E.cross x (y+y)=E.cross x y^2:=by
  rw [←E.cross_mid x y y,sub_self,cross_zero,mul_one]
private lemma cross_add_twice (x y z:E.Match g) :
    E.cross x (y+(z+z))=E.cross x y*E.cross x (z+z):=by
  apply mul_right_cancel₀ (E.cross_ne x y)
  rw [←add_assoc]
  conv=>lhs;rhs;rw [←add_sub_cancel_right y z]
  rw [cross_mid,←E.cross_mid _ _ (y-z),
    show y+z+(y-z)=y+y by abel,show y+z-(y-z)=z+z by abel,cross_twice]
  ring
lemma cross_period (x:E.Match g) {l} (hl:E.point l=0) :
    E.cross x l=g (phase (E.first l) (E.first x))/phase (E.second l) (E.second x):=by
  rw [cross,E.ratio_period hl]
  field_simp [ratio_ne] <;> ring
private lemma cross_add_period (x y:E.Match g) {l} (hl:E.point l=0) :
    E.cross x (y+l)=E.cross x y*E.cross x l:=by
  rw [E.cross_period x hl,cross,cross,←add_assoc,E.ratio_period hl,E.ratio_period hl y,
    map_add,map_add,phase.add_right,phase.add_right,map_mul]
  field_simp [ratio_ne] <;> ring
def transport (g:ℂ ≃+* ℂ) (x:Z):E.Match g :=
  ⟨(x,(E.auto g (pr x)).up),(pr_up _).symm⟩
@[simp] lemma first_transport (x):E.first (E.transport g x)=x:=rfl
lemma cross_add (x y z:E.Match g):E.cross x (y+z)=E.cross x y*E.cross x z:=by
  let u:=E.transport g (Z.frac 2 (E.first z))
  have hu:E.point (z-(u+u))=0:=by
    rw [←pr_first,map_sub,map_add]
    simp [u, ←two_nsmul]
  have e:z=(u+u)+(z-(u+u)):=by abel
  rw [e,←add_assoc,E.cross_add_period _ _ hu,E.cross_add_period _ _ hu,cross_add_twice,
    mul_assoc]
def polar (g:ℂ ≃+* ℂ):Bichar (E.Match g) ℂ where
  toFun:=E.cross
  nz:=E.cross_ne
  right:=E.cross_add
  left x y z:=by rw [cross_symm,cross_add,E.cross_symm x,E.cross_symm y]
lemma ratio_add (x y:E.Match g) :
    E.ratio (x+y)=E.ratio x*E.ratio y*E.polar g x y:=by
  change _=_*E.cross x y
  unfold cross;field_simp [ratio_ne] <;> ring
lemma polar_self (x:E.Match g):E.polar g x x=E.ratio x^2:=by
  change E.cross _ _=_
  rw [cross,ratio_double]
  field_simp [ratio_ne] <;> ring
lemma ratio_nsmul (n:ℕ) (x:E.Match g):E.ratio (n•x)=E.ratio x^(n^2):=by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [succ_nsmul,ratio_add,ih,Bichar.nsmul_left,polar_self]
    ring
lemma phase_natural {n:ℕ} (x y:E.Match g)
    (hx:E.point (n•x)=0) (hy:E.point (n•y)=0) :
    g (phase (E.first x) (E.first y)^(n*2))=phase (E.second x) (E.second y)^(n*2):=by
  have h:E.cross y (n•x)=E.cross x (n•y):=by
    rw [cross_symm]
    change E.polar g _ _=E.polar g _ _
    rw [Bichar.nsmul_left,Bichar.nsmul_right]
  rw [E.cross_period y hx,E.cross_period x hy] at h
  simp only [map_nsmul,phase.nsmul_left] at h
  rw [phase_swap (E.first y),phase_swap (E.second y),inv_pow,inv_pow,map_inv₀,inv_div_inv,
    div_eq_div_iff (by simp) (by simp)] at h
  rw [pow_mul,pow_mul,map_pow,sq,sq]
  exact h
lemma chi_natural {n:ℕ} {x y x' y':Grid n}
    (hx:E.auto g x=(x':Pt)) (hy:E.auto g y=(y':Pt)) :
    g (Grid.chi n x y)=Grid.chi n x' y':=by
  let a:E.Match g:=⟨(y.up,y'.up),by
    change E.auto g (pr y.up)=pr y'.up;simpa⟩
  let b:E.Match g:=⟨(x.up,x'.up),by
    change E.auto g (pr x.up)=pr x'.up;simpa⟩
  rw [Grid.chi_def,Grid.chi_def]
  refine E.phase_natural (n:=n) a b ?_ ?_
  · rw [map_nsmul]
    change n•pr y.up=0
    rw [Grid.pr_up,Grid.val_killed]
  · rw [map_nsmul]
    change n•pr x.up=0
    rw [Grid.pr_up,Grid.val_killed]
end Model
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Model
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
variable (E:Model)
def archQ (P):=Real.log ‖E.T.gauge P P‖
lemma exp_archQ (P):Real.exp (E.archQ P) = ‖E.T.gauge P P‖ :=
  Real.exp_log (norm_pos_iff.mpr (E.T.gauge.ne_zero _ _))
lemma archQuad:Quadratic E.archQ:=by
  intro P Q
  rw [←Real.exp_eq_exp,Real.exp_add,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_add]
  simp only [exp_archQ, ← norm_mul, ← norm_pow]
  congr 1
  simp only [Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right]
  field_simp [E.T.gauge.ne_zero] <;> ring
def archD (P:Pt) := ‖E.T.sigma P.up‖ / Real.exp (E.archQ P)
lemma archMetric (z) : ‖E.T.sigma z‖ = E.archD (pr z)*Real.exp (E.archQ (pr z)):=by
  rw [archD,div_mul_cancel₀ _ (Real.exp_pos _).ne']
  exact E.v_sigma_congr (.inf 1) (pr_up _).symm
lemma archD_nonneg (P):0≤E.archD P:=by unfold archD;positivity
lemma archD_eq_zero (P):E.archD P=0↔P=0:=by simp [archD,pr_up]
lemma archFactor:∃ f:Z→ℝ,Continuous f∧f 0=1∧(∀ z,0≤f z) ∧
    ∀ z,E.archD (pr z) = ‖E.T.chart z‖ * f z:=by
  have hs:Continuous (dslope (theta E.T.tau) 0):=by
    rw [←continuousOn_univ,continuousOn_dslope Filter.univ_mem]
    exact ⟨fun x _↦(joint_theta _ _).slice.continuousAt.continuousWithinAt,
      (deriv_theta_zero _).differentiableAt⟩
  refine ⟨fun z ↦ ‖dslope (theta E.T.tau) 0 (E.T.coord z)‖ *
    Real.exp (-(Z.v z*(E.T.coord z).im)*Real.pi), ?_,?_,fun z↦by positivity, ?_⟩
  · have hc:=E.T.coord.continuous_of_finiteDimensional
    exact ((hs.comp hc).norm).mul (by fun_prop)
  · simp [(deriv_theta_zero _).deriv]
  intro z
  apply mul_right_cancel₀ (Real.exp_pos _).ne'
  rw [←E.archMetric z,Theta.sigma,E.exp_archQ,Theta.chart_def]
  have e:E.T.coord z*dslope (theta E.T.tau) 0 (E.T.coord z)=theta E.T.tau (E.T.coord z):=by
    simpa [theta_zero] using sub_smul_dslope (theta E.T.tau) 0 (E.T.coord z)
  rw [←e]
  change ‖_*(Complex.exp _*E.T.gauge _ _)‖ = _
  simp [Complex.norm_exp]
  ring
lemma archContinuous:Continuous E.archD:=by
  obtain ⟨f,c,-,-,e⟩:=E.archFactor
  rw [isQuotientMap_pr.continuous_iff]
  exact (E.T.chart.continuous.norm.mul c).congr (fun z↦(e z).symm)
private lemma bound_pos {α:Type*} [TopologicalSpace α] {s:Set α}
    {f:α→ℝ} (c:IsCompact s) (hf:Continuous f) (pos:∀ x∈s,0<f x) :
    ∃ C:ℝ,1≤C ∧ ∀ x∈s,f x∈Set.Icc (1/C) C:=by
  obtain ⟨A,a⟩:=c.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,b⟩:=c.exists_bound_of_continuousOn
    (hf.continuousOn.inv₀ (fun x hx↦(pos x hx).ne'))
  simp only [Real.norm_eq_abs,Pi.inv_apply] at a b
  let C:=max 1 (max A B)
  have c1:1≤C:=le_max_left _ _
  have cp:0<C:=zero_lt_one.trans_le c1
  refine ⟨C,c1,fun x hx ↦ ?_⟩
  rw [Set.mem_Icc]
  have p:=pos x hx
  have ha:f x≤A:=by simpa only [abs_of_pos p] using a x hx
  have hb:(f x)⁻¹≤B:=by simpa only [abs_of_pos (inv_pos.mpr p)] using b x hx
  have aC:A≤C:=(le_max_left A B).trans (le_max_right 1 _)
  have bC:B≤C:=(le_max_right A B).trans (le_max_right 1 _)
  have hbf:1≤C*f x:=by
    have t:=(div_le_iff₀ p).mp (show 1/f x≤C from by
      simpa only [one_div] using hb.trans bC)
    simpa only [mul_comm] using t
  exact ⟨(div_le_iff₀ cp).mpr (by simpa only [mul_comm] using hbf),ha.trans aC⟩
lemma arch_compare:∃ A:ℝ,1≤A ∧ ∀ P,
    E.archD P≤A * ‖P‖ ∧ ‖P‖ ≤ A*E.archD P:=by
  obtain ⟨f,c,z0,nn,e⟩:=E.archFactor
  obtain ⟨C,one,h⟩:=bound_pos (isCompact_closedBall (0:Z) (1/2)) c (by
    intro z hz
    apply (nn z).lt_of_ne
    intro eq
    have p:=(E.archD_eq_zero _).mp (by rw [e z, ←eq,mul_zero])
    have n:=norm_pr (z:=z) (by simpa using hz)
    rw [p,norm_zero,eq_comm,norm_eq_zero] at n
    exact zero_ne_one (eq.trans (by simp [n,z0])))
  let A := ‖E.T.chart.toContinuousLinearMap‖
  let B := ‖E.T.chart.symm.toContinuousLinearMap‖
  let D:=max 1 (max A B)
  have d1:1≤D:=le_max_left _ _
  have d0:0≤D:=zero_le_one.trans d1
  have c0:0<C:=zero_lt_one.trans_le one
  have hCD:1≤C*D:=by
    simpa only [one_mul] using mul_le_mul one d1 zero_le_one c0.le
  refine ⟨C*D,hCD,fun P ↦ ?_⟩
  obtain ⟨l,r⟩:=h P.up (by simpa [Pt.norm_up] using P.norm_le)
  have s:=e P.up;rw [pr_up] at s
  have a : ‖E.T.chart P.up‖ ≤ A * ‖P.up‖ :=
    E.T.chart.toContinuousLinearMap.le_opNorm _
  have b : ‖E.T.chart.symm (E.T.chart P.up)‖ ≤ B * ‖E.T.chart P.up‖ :=
    E.T.chart.symm.toContinuousLinearMap.le_opNorm _
  rw [ContinuousLinearEquiv.symm_apply_apply] at b
  rw [P.norm_up] at a b
  have aD:A≤D:=(le_max_left A B).trans (le_max_right 1 _)
  have bD:B≤D:=(le_max_right A B).trans (le_max_right 1 _)
  have af : ‖E.T.chart P.up‖ ≤ D * ‖P‖ :=
    a.trans (mul_le_mul_of_nonneg_right aD (norm_nonneg _))
  have bf : ‖P‖ ≤ D * ‖E.T.chart P.up‖ :=
    b.trans (mul_le_mul_of_nonneg_right bD (norm_nonneg _))
  have hcf:1≤C*f P.up:=by
    simpa only [mul_comm] using (div_le_iff₀ c0).mp l
  constructor
  · calc
      _ = ‖E.T.chart P.up‖ * f P.up:=s
      _≤(D*‖P‖)*C:=mul_le_mul af r (nn _) (mul_nonneg d0 (norm_nonneg _))
      _=_:=by ring
  · have hc : ‖E.T.chart P.up‖ ≤ C*E.archD P:=by
      rw [s]
      calc
        _ = ‖E.T.chart P.up‖ * 1:=by ring
        _ ≤ ‖E.T.chart P.up‖ * (C*f P.up) :=
          mul_le_mul_of_nonneg_left hcf (norm_nonneg _)
        _=_:=by ring
    calc
      _≤D*‖E.T.chart P.up‖ := bf
      _≤D*(C*E.archD P):=mul_le_mul_of_nonneg_left hc d0
      _=_:=by ring
lemma arch_chord {P Q} (hp:P≠0) (hq:Q≠0) :
    E.archD (P+Q)*E.archD (P-Q) =
      E.archD P^2*E.archD Q^2 * ‖E.T.x Q - E.T.x P‖ := by
  have a:=congrArg (fun x ↦ ‖x‖) (E.T.add_sigma' (u:=P.up) (v:=Q.up)
    (by simpa) (by simpa))
  simp only [norm_mul,norm_pow,E.archMetric,map_add,map_sub,pr_up] at a
  have he:Real.exp (E.archQ (P+Q))*Real.exp (E.archQ (P-Q)) =
      Real.exp (E.archQ P)^2*Real.exp (E.archQ Q)^2:=by
    rw [←Real.exp_add,E.archQuad P Q,two_mul,Real.exp_add,Real.exp_add]
    ring
  apply mul_right_cancel₀ (show Real.exp (E.archQ P)^2 *
      Real.exp (E.archQ Q)^2≠0 by positivity)
  calc
    _=(E.archD (P+Q)*Real.exp (E.archQ (P+Q))) *
        (E.archD (P-Q)*Real.exp (E.archQ (P-Q))):=by rw [←he];ring
    _=(E.archD P*Real.exp (E.archQ P))^2 *
        (E.archD Q*Real.exp (E.archQ Q))^2 * ‖E.T.x Q - E.T.x P‖ := a
    _=_:=by ring
lemma arch_x:∃ C:ℝ,1≤C ∧ ∀ P,P≠0 →
    E.archD P^2*max 1 ‖E.T.x P‖ ∈ Set.Icc (1/C) C:=by
  obtain ⟨Q,nq,x⟩:=E.T.x_surj 0
  let f P:=max (E.archD P^2) (E.archD (P+Q)*E.archD (P-Q)/E.archD Q^2)
  have c:Continuous f:=(E.archContinuous.pow _).max
    (((E.archContinuous.comp' (by fun_prop)).mul
      (E.archContinuous.comp' (by fun_prop))).div_const _)
  have pos {P} (ne:P≠0):0<E.archD P :=
    lt_of_le_of_ne (E.archD_nonneg P) (Ne.symm ((E.archD_eq_zero _).not.mpr ne))
  obtain ⟨C,one,h⟩:=bound_pos isCompact_univ c (by
    intro P _
    rcases ne_or_eq P 0 with ne|rfl
    · exact (pow_pos (pos ne) 2).trans_le (le_max_left _ _)
    · unfold f;rw [zero_add,zero_sub]
      exact (div_pos (mul_pos (pos nq) (pos (neg_ne_zero.mpr nq))) (pow_pos (pos nq) 2)).trans_le
        (le_max_right _ _))
  refine ⟨C,one,fun P np ↦ ?_⟩
  have chord:=E.arch_chord np nq
  rw [x,zero_sub,norm_neg] at chord
  have hd:E.archD (P+Q)*E.archD (P-Q)/E.archD Q^2 =
      E.archD P^2*‖E.T.x P‖ := by
    rw [chord]
    field_simp [(pos nq).ne'] <;> ring
  have he:E.archD P^2*max 1 ‖E.T.x P‖ = f P:=by
    change _=max _ (E.archD (P+Q)*E.archD (P-Q)/E.archD Q^2)
    rw [hd]
    rcases le_total ‖E.T.x P‖ 1 with hx|hx
    · have hh:E.archD P^2 * ‖E.T.x P‖ ≤ E.archD P^2:=by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (E.archD P))
      rw [max_eq_left hx,max_eq_left hh,mul_one]
    · have hh:E.archD P^2≤E.archD P^2 * ‖E.T.x P‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (E.archD P))
      rw [max_eq_right hx,max_eq_right hh]
  rw [he]
  exact h P (Set.mem_univ _)
lemma arch_transport (g:ℂ ≃+* ℂ):∃ q:Pt→ℝ,Quadratic q ∧ ∀ z,
    (World.inf g).v (E.T.sigma z)=E.archD (E.auto g (pr z))*Real.exp (q (pr z)):=by
  let d P:=E.archD (E.auto g P)
  have nz P:d P=0↔P=0:=by simp [d,archD_eq_zero]
  let v:=(World.inf g).v
  let q (P:Pt):=Real.log (v (E.T.sigma P.up)/d P)
  have q0:q 0=0:=by simp [q]
  have eq (z):v (E.T.sigma z)=d (pr z)*Real.exp (q (pr z)):=by
    unfold q v;rw [E.v_sigma_congr _ (pr_up _)]
    by_cases h:pr z=0
    · rw [(E.T.sigma_eq_zero z).mpr h,(nz _).mpr h,map_zero,zero_mul]
    · have dn:0<d (pr z) :=
        lt_of_le_of_ne (E.archD_nonneg (E.auto g (pr z))) (Ne.symm ((nz _).not.mpr h))
      have vn:0<(World.inf g).v (E.T.sigma z) :=
        (World.inf g).v.pos ((E.T.sigma_eq_zero z).not.mpr h)
      rw [Real.exp_log (div_pos vn dn),mul_div_cancel₀ _ dn.ne']
  have matchQ (x:E.Match g) :
      Real.exp (q (E.point x)) = ‖E.ratio x‖ * Real.exp (E.archQ (E.auto g (E.point x))):=by
    by_cases h:E.point x=0
    · rw [h,q0,map_zero,E.archQuad.zero]
      have a:=congrArg (fun z ↦ ‖z‖) (E.ratio_sq h)
      simp only [norm_pow,norm_one] at a
      have h1 : ‖E.ratio x‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide:2≠0)).mp a
      rw [h1,Real.exp_zero,one_mul]
    · have a:=eq (E.first x)
      unfold v at a
      rw [World.v_inf,E.sigma_ratio,norm_mul,E.archMetric,E.pr_second,E.pr_first] at a
      apply mul_left_cancel₀ ((nz _).not.mpr h)
      calc
        _ = ‖E.ratio x‖ * (E.archD (E.auto g (E.point x)) *
            Real.exp (E.archQ (E.auto g (E.point x)))):=a.symm
        _=_:=by dsimp [d];ring
  have quad (x y:E.Match g) :
      q (E.point x+E.point y)+q (E.point x - E.point y) =
        2*(q (E.point x)+q (E.point y)):=by
    have a:=congrArg (fun z ↦ ‖z‖) (E.ratio_parallelogram x y)
    simp only [norm_mul,norm_pow] at a
    have plus:=matchQ (x+y)
    rw [map_add,map_add] at plus
    have minus:=matchQ (x-y)
    rw [map_sub,map_sub] at minus
    have he:Real.exp (E.archQ (E.auto g (E.point x)+E.auto g (E.point y))) *
        Real.exp (E.archQ (E.auto g (E.point x)-E.auto g (E.point y))) =
        Real.exp (E.archQ (E.auto g (E.point x)))^2 *
          Real.exp (E.archQ (E.auto g (E.point y)))^2:=by
      rw [←Real.exp_add,E.archQuad (E.auto g (E.point x)) (E.auto g (E.point y)),
        two_mul,Real.exp_add,Real.exp_add]
      ring
    apply Real.exp_injective
    rw [Real.exp_add,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,
      plus,minus,matchQ x,matchQ y]
    calc
      _=(‖E.ratio (x+y)‖ * ‖E.ratio (x-y)‖) *
          (Real.exp (E.archQ (E.auto g (E.point x)+E.auto g (E.point y))) *
           Real.exp (E.archQ (E.auto g (E.point x)-E.auto g (E.point y)))):=by ring
      _=_:=by rw [a,he];ring
  refine ⟨q,fun P Q ↦ ?_,eq⟩
  simpa only [←pr_first,first_transport,pr_up] using
    quad (E.transport g P.up) (E.transport g Q.up)
lemma arch_metric:∃ C:ℝ, ∀ g, ∃ q d,E.MetricAt (.inf g) C q d:=by
  obtain ⟨A,a,c⟩:=E.arch_compare
  obtain ⟨B,b,x⟩:=E.arch_x
  refine ⟨max A B,fun g ↦ ?_⟩
  obtain ⟨q,quad,m⟩:=E.arch_transport g
  refine ⟨q,fun P↦E.archD (E.auto g P),a.trans (le_max_left ..),quad,m,?_,?_,?_,
    fun _ h↦h.elim⟩
  · exact fun P↦(c _).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (E.archD_nonneg _))
  · exact fun P↦(c _).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · intro P np
    obtain ⟨l,r⟩:=x (E.auto g P) (by simpa)
    rw [World.v_inf,←E.auto_x,Set.mem_Icc]
    exact ⟨(one_div_le_one_div_of_le (zero_lt_one.trans_le b) (le_max_right _ _)).trans l,
      r.trans (le_max_right _ _)⟩
end OAI.NumberTheory.RankCircuits.EC.Model
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
lemma Model.mon_ratio (E:Model) {g:ℂ ≃+* ℂ} {d:ℕ} (i:Weight d) (x:E.Match g) :
    g (E.T.mon d i (E.first x)) =
      E.ratio x^d*E.T.mon d i (E.second x):=by
  obtain ⟨h,k⟩:=mem_weights.mp i.property
  simp only [Theta.mon,map_mul,map_pow,sigma_ratio,X_ratio,Y_ratio,mul_pow]
  rw [mul_mul_mul_comm ((E.ratio x)^_) _ ((_^_)^_),
    mul_mul_mul_comm (_*_) _ ((_^_)^_), ←pow_mul, ←pow_mul,
    ←pow_add, ←pow_add,add_assoc,weight_eq k,Nat.sub_add_cancel h]
namespace Job.Detector
variable {E:Env} (J:Job E)
end Job.Detector
end OAI.NumberTheory.RankCircuits.EC
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.EC.Model
lemma exists_geo (E:Model):∃ G:Geo,G.toModel=E:=by
  obtain ⟨A,a⟩:=E.arch_metric
  let B := |(discriminant E.a E.b:ℝ)|^2
  obtain ⟨N,n⟩:=exists_nat_gt (max A B)
  let C:=N+E.a.natAbs+E.b.natAbs+1
  have large:max A B≤C:=n.le.trans (by exact_mod_cast show N≤C by unfold C;omega)
  have ex (w):∃ q d,E.MetricAt w C q d:=by
    cases w with
    | inf g =>
      obtain ⟨q,d,m⟩:=a g
      exact ⟨q,d,m.mono ((le_max_left ..).trans large)⟩
    | fin e =>
      obtain ⟨q,d,m⟩:=E.finite_metric (.fin e)
      exact ⟨q,d,m.mono ((le_max_right ..).trans large)⟩
  choose q d met using ex
  exact ⟨{
    toModel:=E
    delta:=d
    logN:=q
    metric w:=(met w).metric
    quadratic w:=(met w).quadratic
    Cgeo:=C
    Cgeo_pos:=Nat.succ_pos _
    coeff:=by unfold C;omega
    x_metric w:=(met w).x
    arch_upper g:=(met (.inf g)).upper
    arch_lower g:=(met (.inf g)).lower
    x_exact e P hp h:=by
      rw [← World.v_fin] at h ⊢
      have x:=E.rho_x (.fin e) hp
      have small (h:1<(World.fin e).v (E.T.x P)):E.rho (.fin e) P<1:=by
        by_contra! hn
        have hp2:1≤E.rho (.fin e) P ^2:=by
          nlinarith [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (zero_le_one.trans hn) zero_le_one)]
        rw [max_eq_right h.le] at x
        have hh:1<E.rho (.fin e) P ^2*(World.fin e).v (E.T.x P):=by
          calc
            1<(World.fin e).v (E.T.x P):=h
            _≤_:=le_mul_of_one_le_left ((World.fin e).v.nonneg _) hp2
        exact (ne_of_lt hh x.symm).elim
      rw [(met (.fin e)).exact P (h.imp_right small)]
      exact x
  },rfl⟩
end OAI.NumberTheory.RankCircuits.EC.Model
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter Real
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
namespace AdFrame
def lat (a:Divisor K):Submodule ℤ K:={
  carrier:={x | ∀ v:FinPlace K,v.av x≤exp (a (.fin v))}
  zero_mem':=fun v=>by rw [map_zero];positivity
  , add_mem' hx hy v:=(v.ultra ..).trans (max_le (hx v) (hy v))
  smul_mem' z x hx v:=by
    rw [zsmul_eq_mul,map_mul]
    exact (mul_le_of_le_one_left (v.av.nonneg _) (v.int_le _)).trans (hx v)
}
lemma mem_zero {x:K}:x∈lat 0↔IsIntegral ℤ x:=by
  constructor
  · intro hx
    exact integral_of_fin fun p v=>by simpa [FinPlace.av] using hx ⟨p,v⟩
  · intro hx v
    have h : ‖v.2 x‖ ≤ 1:=finEmb_norm_le_one v.2 ⟨x,hx⟩
    simpa [FinPlace.av] using h
omit [NumberField K] in
lemma mul_mem_lat {a b:Divisor K} {x y:K} (hx:x∈lat a) (hy:y∈lat b) :
    x*y∈lat (a+b):=by
  intro v
  rw [map_mul,Divisor.add_apply,exp_add]
  exact mul_le_mul (hx v) (hy v) (v.av.nonneg _) (exp_pos _).le
def zeroEquiv:lat (0:Divisor K) ≃ₗ[ℤ] 𝓞 K where
  toFun x:=⟨_,mem_zero.mp x.prop⟩
  invFun x:=⟨_,mem_zero.mpr x.prop⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
  left_inv _:=rfl
  right_inv _:=rfl
omit [NumberField K] in
lemma av_eq_of_lt {v:FinPlace K} {x y:K} (h:v.av (x - y)<v.av y) :
    v.av x=v.av y:=by
  apply le_antisymm
  · exact (sub_add_cancel x y) ▸ (v.ultra ..).trans (max_le h.le le_rfl)
  · have t:=v.ultra (y - x) x
    rw [sub_add_cancel, ← neg_sub x y,AbsoluteValue.map_neg] at t
    exact (le_max_iff.mp t).resolve_left h.not_ge
lemma realizes (a:Divisor K) (p:Nat.Primes) :
    ∃ x∈lat a,x≠0 ∧ ∀ v:FinEmb K p, ‖v x‖ = exp (a (.fin ⟨p,v⟩)):=by
  classical
  obtain ⟨s,hs⟩:=out_finset ((cofinite_finPlace _).mp ((cofinite_place _).mp a.cofinite))
  let r (v:FinPlace K):=exp (a (.fin v))
  let b (v:FinPlace K):=Classical.epsilon fun x=>v.av x=r v
  obtain ⟨x,hx,hx'⟩:=weak_finite (insert p s) b (by
    intro v w _ _ h;unfold b r;rw [h,a.consistent h]) r (fun _=>exp_pos _)
  have he (v:FinPlace K) (hv:v.1∈insert p s):v.av x=r v:=by
    have hb:v.av (b v)=r v:=Classical.epsilon_spec (a.realized v)
    exact (av_eq_of_lt ((hx v hv).trans_eq hb.symm)).trans hb
  refine ⟨x,fun v => ?_,?_,fun v=>he ⟨p,v⟩ (by simp)⟩
  · by_cases hv:v.1∈insert p s
    · exact (he v hv).le
    · have:a (.fin v)=0:=hs _ (fun h=>hv (Finset.mem_insert_of_mem h)) _
      rw [this,exp_zero]
      exact hx' v hv
  · rintro rfl
    obtain ⟨v⟩:=(inferInstance:Nonempty (FinEmb K p))
    exact (exp_pos _).ne ((map_zero _).symm.trans (he ⟨p,v⟩ (by simp)))
lemma inject (a b:Divisor K) :
    ∃ f:lat a →ₗ[ℤ] lat b,Function.Injective f:=by
  obtain ⟨x,hx,hne,_⟩:=realizes (b - a) ⟨2,Nat.prime_two⟩
  let f:lat a →ₗ[ℤ] K:=(LinearMap.mulLeft ℤ x).comp (lat a).subtype
  refine ⟨f.codRestrict _ (fun y => ?_),fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val h))⟩
  change x * ↑y∈lat b
  simpa using mul_mem_lat hx y.prop
abbrev Chart (a:Divisor K):=Basis (Arch K) ℤ (lat a)
lemma card_arch:Fintype.card (Arch K)=finrank ℚ K:=Embeddings.card ..
lemma chart_exists (a:Divisor K):Nonempty (Chart a):=by
  obtain ⟨f,hf⟩:=inject a 0
  obtain ⟨g,hg⟩:=inject 0 a
  have:Module.Finite ℤ (lat (0:Divisor K)) :=
    Module.Finite.of_injective zeroEquiv.toLinearMap zeroEquiv.injective
  have:=Module.Finite.of_injective _ hf
  have e:=le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
    (LinearMap.finrank_le_finrank_of_injective hg)
  rw [zeroEquiv.finrank_eq,RingOfIntegers.rank] at e
  let b:=Free.chooseBasis ℤ (lat a)
  exact ⟨b.reindex (Fintype.equivOfCardEq (by rw [card_arch, ← finrank_eq_card_basis b,e]))⟩
def Polar (a:Divisor K) (y:K):Prop :=
  ∀ x:lat a, ∃ z:ℤ,Algebra.traceForm ℚ K x y=z
lemma polar_vector {a:Divisor K} (b:Chart a) (v:Arch K→ℤ) :
    ∃ y,Polar a y ∧ ∀ i,Algebra.traceForm ℚ K (b i) y=v i:=by
  classical
  have h:LinearIndependent ℚ (fun i=>(b i:K)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' (lat a).subtype (by simp))
  let c:=basisOfLinearIndependentOfCardEqFinrank h card_arch
  have hc (i):c i=b i:=by simp [c,basisOfLinearIndependentOfCardEqFinrank]
  let y := ∑ j,(v j:ℚ)•c.traceDual j
  have e (i):Algebra.traceForm ℚ K (b i) y=v i:=by
    rw [← hc]
    simp only [y,map_sum,map_smul,Algebra.traceForm_apply,Basis.trace_mul_traceDual]
    simp
  refine ⟨y,fun x=>⟨∑ i,b.repr x i*v i, ?_⟩,e⟩
  let f:=(((Algebra.traceForm ℚ K).flip y).restrictScalars ℤ).comp (lat a).subtype
  change f x=_
  conv=>lhs;rw [← b.sum_repr x,map_sum]
  have ef (i):f (b i)=v i:=e i
  simp only [map_smul,ef,zsmul_eq_mul,Int.cast_sum,Int.cast_mul]
def Healthy (a:Divisor K) (x:K):Prop :=
  ∀ p:Nat.Primes, - (finrank ℚ K:ℝ)*diffLog K p ≤
    ∑ v:FinEmb K p,(a - Divisor.prin x) (.fin ⟨p,v⟩)
lemma healthy_of_mem {a:Divisor K} {x:K} (hx:x≠0) (h:x∈lat a):Healthy a x:=by
  intro p
  calc
    _≤0:=mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (deg_cast_pos K).le) (diffLog_nonneg ..)
    _≤_:=Finset.sum_nonneg fun v _=>sub_nonneg.mpr
      ((log_le_iff_le_exp ((Place.fin _).abs.pos hx)).mpr (h ⟨p,v⟩))
lemma healthy_of_polar {a:Divisor K} {y:K} (hy:y≠0) (h:Polar a y) :
    Healthy (-a) y:=by
  intro p
  obtain ⟨x,hx,hne,he⟩:=realizes a p
  have hd:PadTrace.IsDual p (x*y):=by
    intro t
    have hm:t*x∈lat a:=by simpa using mul_mem_lat (x:=(t:K)) (mem_zero.mpr t.prop) hx
    obtain ⟨z,hz⟩:=h ⟨_,hm⟩
    change Algebra.trace ℚ K (t*x*y)=z at hz
    rw [← mul_assoc,hz,Rat.cast_intCast]
    exact cp_norm_int_le_one ..
  have hdet:=PadTrace.dual_norm hd
  have h₁:0 < ‖(discr K:Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast discr_ne_zero K)
  have h₂:0 < ‖(Algebra.norm ℚ (x*y):Cp p)‖ := norm_pos_iff.mpr (Rat.cast_ne_zero.mpr
    (Algebra.norm_ne_zero_iff.mpr (mul_ne_zero hne hy)))
  have hlog:=log_nonpos (mul_pos h₁ h₂).le hdet
  rw [log_mul h₁.ne' h₂.ne'] at hlog
  rw [neg_mul,diffLog,mul_div_cancel₀ _ (deg_cast_pos K).ne',neg_neg]
  apply le_trans (le_neg_iff_add_nonpos_right.mpr hlog)
  rw [← sum_log_norm_embeddings, ← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl (fun v _ => ?_)).le
  rw [map_mul,norm_mul,he,log_mul (exp_pos _).ne'
      (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hy)),log_exp]
  rw [Divisor.sub_apply,Divisor.neg_apply,Divisor.prin_apply,Place.fin_abs]
  ring
lemma arch_min {a:Divisor K} {x:K} (hx:x≠0) (h:Healthy a x) :
    ∃ σ:Arch K,exp (-a.deg - rdLog K)≤exp (-a (.arch σ)) * ‖σ x‖ := by
  let d:=a - Divisor.prin x
  obtain ⟨s,hs⟩:=out_finset ((cofinite_unram K).and
    ((cofinite_finPlace _).mp ((cofinite_place _).mp d.cofinite)))
  have hsum:=Finset.sum_le_sum (s:=s) fun p _=>h p
  rw [← Finset.mul_sum, ← rdLog_sum s (fun p hp=>(hs p hp).1)] at hsum
  have hdeg:=psum_finite (f:=d.val) s (fun p hp=>(hs p hp).2)
  unfold d at hdeg
  rw [← Divisor.deg_def,Divisor.deg_sub,Divisor.deg_prin,sub_zero,
    eq_div_iff (deg_cast_pos K).ne'] at hdeg
  have hav : ∑ σ,d (.arch σ) ≤ ∑ _σ:Arch K,(a.deg+rdLog K):=by
    rw [Finset.sum_const,Finset.card_univ,card_arch,nsmul_eq_mul]
    unfold d;linarith
  obtain ⟨σ,_,hσ⟩:=Finset.exists_le_of_sum_le Finset.univ_nonempty hav
  rw [show d=a - Divisor.prin x from rfl,Divisor.sub_apply,Divisor.prin_apply,Place.arch_abs] at hσ
  use σ
  rw [← exp_log (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)), ← exp_add,exp_le_exp]
  linarith
end AdFrame
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter Real
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
namespace AdFrame
open Frames Matrix Classical
variable {a:Divisor K}
def coord (a:Divisor K) (σ:Arch K):K →+ ℝ where
  toFun x:=exp (-a (.arch σ))*hart σ x
  map_zero':=by simp
  map_add' _ _:=by simp [mul_add]
omit [NumberField K] in
lemma coord_def (a:Divisor K) (σ:Arch K) (x:K) :
    coord a σ x=exp (-a (.arch σ))*hart σ x:=rfl
def mat (b:Chart a):Matrix (Arch K) (Arch K) ℝ := .of fun σ i=>coord a σ (b i)
lemma mat_vec (b:Chart a) (v:Arch K→ℤ) :
    mat b *ᵥ zv v=fun σ=>coord a σ (b.equivFun.symm v):=by
  ext σ
  simp [mulVec,dotProduct,mat,zv,Basis.equivFun_symm_apply,mul_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← zsmul_eq_mul, ← zsmul_eq_mul,map_zsmul]
omit [NumberField K] in
lemma arch_abs_star (σ:Arch K) :
    (Place.arch (star σ)).abs=(Place.arch σ).abs:=by ext;simp
omit [NumberField K] in
lemma star_apply (a:Divisor K) (σ:Arch K):a (.arch (star σ))=a (.arch σ) :=
  a.consistent (arch_abs_star _)
lemma coord_pair (a:Divisor K) (x y:K) :
    ∑ σ,coord a σ x*coord (-a) (star σ) y=(Algebra.traceForm ℚ K x y:ℝ):=by
  rw [Algebra.traceForm_apply, ← hart_pairing]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coord_def,coord_def,Divisor.neg_apply,neg_neg,star_apply,mul_mul_mul_comm,
    ← exp_add,neg_add_cancel,exp_zero,one_mul]
lemma mat_polar (b:Chart a) (v:Arch K→ℤ) :
    ∃ y,Polar a y∧(mat b)ᵀ *ᵥ (fun σ=>coord (-a) (star σ) y)=zv v:=by
  obtain ⟨y,h,e⟩:=polar_vector b v
  refine ⟨y,h,funext fun i => ?_⟩
  simpa [e,mulVec,dotProduct,mat] using coord_pair a (b i) y
lemma mat_unit (b:Chart a):IsUnit (mat b):=by
  choose y _ h using fun j:Arch K=>mat_polar b (fun i=>if i=j then 1 else 0)
  rw [isUnit_iff_isUnit_det, ← det_transpose, ← isUnit_iff_isUnit_det,isUnit_iff_exists_inv]
  refine ⟨.of (fun σ j=>coord (-a) (star σ) (y j)), ?_⟩
  ext i j
  simpa [mulVec,dotProduct,Matrix.mul_apply,Matrix.one_apply] using congrFun (h j) i
def gl (b:Chart a):GL (Arch K) ℝ:=(mat_unit b).unit
lemma change_chart (b:Chart a) (k:GL (Arch K) ℤ) :
    ∃ c:Chart a,gl c=gl b*Frames.zg k:=by
  let e:=(GeneralLinearGroup.toLin k).toLinearEquiv
  let c:Chart a:=(Pi.basisFun ℤ _).map (e.trans b.equivFun.symm)
  refine ⟨c,Units.ext ?_⟩
  ext σ j
  have he:e (Pi.basisFun ℤ _ j)=fun i=>k.val i j:=by
    change k.val *ᵥ _=_
    ext;simp
  have hc:c j=b.equivFun.symm (fun i=>k.val i j):=by
    rw [← he];exact Basis.map_apply ..
  change coord a σ (c j)=_
  rw [hc]
  exact congrFun (mat_vec b _).symm σ
omit [NumberField K] in
lemma norm_scaled (a:Divisor K) (σ:Arch K) (x:K) (B:ℝ)
    (h : |coord a σ x| ≤ B) (h' : |coord a (star σ) x| ≤ B) :
    exp (-a (.arch σ)) * ‖σ x‖ ≤ B:=by
  rw [coord_def,abs_mul,abs_of_pos (exp_pos _)] at h h'
  rw [star_apply] at h'
  rw [← le_div_iff₀' (exp_pos _)] at h h' ⊢
  exact norm_le_hart h h'
lemma dot_lower {x:K} (hx:x≠0) (h:Healthy a x) (w:Arch K→ℝ)
    (hw:∀ σ, ∃ i,coord a σ x=w i) :
    exp (-a.deg - rdLog K)^2≤w ⬝ᵥ w:=by
  obtain ⟨σ,hσ⟩:=arch_min hx h
  have hb (τ:Arch K) : |coord a τ x| ≤ ‖w‖ := by
    obtain ⟨i,hi⟩:=hw τ
    rw [hi]
    exact norm_le_pi_norm w i
  apply le_trans _ (sup_sq_le_dot w)
  exact pow_le_pow_left₀ (exp_pos _).le (hσ.trans (norm_scaled a σ x _ (hb _) (hb _))) _
lemma primal (b:Chart a) :
    exp (-a.deg - rdLog K)^2 ≤ minSq (gram (gl b)):=by
  apply le_minSq
  intro v hv
  rw [eval_gram,show (gl b).val=mat b from rfl,mat_vec]
  let x:=b.equivFun.symm v
  have hx:(x:K)≠0:=fun h=>(map_ne_zero_iff _ b.equivFun.symm.injective |>.mpr hv)
    (Subtype.ext h)
  exact dot_lower hx (healthy_of_mem hx x.prop) _ fun σ=>⟨σ,rfl⟩
lemma dual (b:Chart a) :
    exp (a.deg - rdLog K)^2 ≤ minSq (gram (star (gl b)⁻¹)):=by
  apply le_minSq
  intro v hv
  obtain ⟨y,hy,e⟩:=mat_polar b v
  have hn:y≠0:=by
    rintro rfl
    apply hv
    apply zv_injective
    rw [← e];ext;simp [mulVec,dotProduct]
  have hinv:(star (gl b)⁻¹).val*(mat b)ᵀ=1:=by
    change star ((gl b)⁻¹).val*((gl b).val)ᵀ=_
    simp [star_eq_conjTranspose, ← transpose_mul]
  rw [eval_gram, ← e,mulVec_mulVec,hinv,one_mulVec,
    show a.deg = -(-a).deg by simp]
  exact dot_lower hn (healthy_of_polar hn hy) _ fun σ=>⟨star σ,by simp⟩
open scoped Matrix.Norms.Frobenius
lemma factor_bound (n:ℕ) (hn:0<n) :
    basisFactor n≤exp (20*(1+log n)^2):=by
  have hp:0<(n:ℝ):=by exact_mod_cast hn
  have hl:=Divisor.log_nat_nonneg n
  have hc:(Nat.clog 2 n:ℝ)≤2*(1+log n):=by
    cases e:Nat.clog 2 n with
    | zero=>simp only [Nat.cast_zero];linarith
    | succ k =>
      have hk:(2:ℝ)^k≤n:=by exact_mod_cast
        (Nat.pow_lt_of_lt_clog (show k<Nat.clog 2 n by omega)).le
      have h:=log_le_log (by positivity) hk
      rw [log_pow] at h
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2))
        (Nat.cast_nonneg (α:=ℝ) k)]
  unfold basisFactor
  rw [← log_le_iff_le_exp (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_pow]
  calc
    _≤(2*(1+log n))*(10*(1+log n)):=by
      apply mul_le_mul hc
      · norm_num;linarith [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<8)]
      · have:0≤log 8:=log_nonneg (by norm_num)
        positivity
      · positivity
    _=_:=by ring
def flatCost (K:Type*) [Field K] [NumberField K] :=
  10*(1+log (finrank ℚ K))^2+rdLog K
lemma entry_bound (g:Matrix (Arch K) (Arch K) ℝ) (r:ℝ)
    (h:exp (r - rdLog K)^2 * ‖g‖^2≤basisFactor (Fintype.card (Arch K)))
    (i j:Arch K) : |g i j| ≤ exp (flatCost K - r):=by
  have e:(g i j)^2 ≤ ‖g‖^2:=by
    rw [SPD.frob_sq]
    exact le_trans (Finset.single_le_sum (f:=fun j=>(g i j)^2) (fun _ _=>sq_nonneg _)
      (Finset.mem_univ j)) (Finset.single_le_sum (f:=fun i => ∑ j,g i j^2)
         (fun _ _=>by positivity) (Finset.mem_univ i))
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_abs]
  apply e.trans
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (exp_pos (r - rdLog K)))
  refine h.trans ?_
  rw [card_arch, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  apply (factor_bound _ finrank_pos).trans
  apply le_of_eq;congr 1;unfold flatCost;push_cast;ring
lemma reduced (a:Divisor K) :
    ∃ b:Chart a,(∀ i j, |mat b i j| ≤ exp (flatCost K - a.deg)) ∧
      ∀ i j, |(gl b)⁻¹.val i j| ≤ exp (flatCost K - -a.deg):=by
  obtain ⟨b⟩:=chart_exists a
  obtain ⟨k,h,h'⟩:=Frames.basis (gl b)
  obtain ⟨c,hc⟩:=change_chart b k
  rw [← hc] at h h'
  exact ⟨c,entry_bound (gl c).val _
      ((mul_le_mul_of_nonneg_right (dual b) (sq_nonneg _)).trans h),
    entry_bound _ _ ((mul_le_mul_of_nonneg_right (primal b) (sq_nonneg _)).trans h')⟩
end AdFrame
end OAI.NumberTheory.RankCircuits
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.AdFrame
open NumberField Module Square Real Classical
lemma kit (K:Type) [Field K] [NumberField K] :
    ∃ k:Kit K,k.cost=flatCost K:=by
  obtain ⟨b,h,h'⟩:=reduced (0:Divisor K)
  simp only [Divisor.deg_zero,neg_zero,sub_zero] at h h'
  have e:harMat (b.map zeroEquiv)=mat b:=by
    ext i j
    simp [harMat,mat,coord_def,har_def,zeroEquiv] ; rfl
  refine ⟨⟨b.map zeroEquiv,(gl b)⁻¹.val, ?_,flatCost K, ?_, ?_,h'⟩,rfl⟩
  · rw [e];exact (gl b).inv_mul
  · unfold flatCost;have:=rdLog_nonneg K;positivity
  · rwa [e]
end OAI.NumberTheory.RankCircuits.AdFrame
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
variable {K:Type} [Field K]
variable {α I J:Type}
open Sharp
namespace Sharp.Batch
structure On (P:Setup F S) (K:Type) [Field K] (I:Type) where
  α:Type
  desk:Desk P α
  signal:α→I→𝓞 K
  inj:Function.Injective signal
abbrev On.batch [Fintype I] [Nonempty I] (x:On P K I):Batch P K :=
  ⟨x.α,x.desk,I,x.signal,x.inj⟩
abbrev unpack (x:Batch P K):On P K x.I:=⟨x.α,x.desk,x.signal,x.inj⟩
structure Out (x:Desk P α) (f:α→I→𝓞 K) (entropy height:ℝ) (y:Batch P K):Prop where
  carries (j:y.I):∃ i:I,x.Carries (fun a=>f a i) y.desk (fun a=>y.signal a j)
  support (a j):∃ a' i,y.signal a j=f a' i
  e:y.e=entropy
  h:y.h≤height
abbrev Copy (x:Batch P K) (y:Batch P K):=Out x.desk x.signal x.e x.h y
variable {x:Desk P α} {f:α→I→𝓞 K}
variable {y:Batch P K} {entropy height:ℝ}
lemma Out.tagged [Spectrum.WAPI] [NumberField K] [IsGalois ℚ K]
    (h:Out x f entropy height y)
    {ι:K →+* F} {b:Band} {m:ℕ}
    (htag:∀ i,PowerTag ι b m x (fun a=>f a i)):y.Tagged ι b m:=by
  intro j
  obtain ⟨i,hi⟩:=h.carries j
  exact (htag i).carry hi
lemma Out.cube [NumberField K] (h:Out x f entropy height y) {w:ℝ}
    (hc:∀ a i (σ:Arch K), |har σ (f a i)| ≤ Real.exp w/2):y.Cube w:=by
  intro a j σ
  obtain ⟨a',i,eq⟩:=h.support a j
  rw [eq]
  exact hc a' i σ
variable [Grading P]
def spread [Fintype J] (x:Batch P K) (e:I ≃ x.I×J):On P K I where
  α:=J→x.α
  desk:=Desk.pi (fun _=>x.desk)
  signal a i:=x.signal (a (e i).2) (e i).1
  inj a b h:=by
    funext j
    apply x.inj
    funext k
    simpa using congrFun h (e.symm (k,j))
lemma copy_spread [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (x:Batch P K) (e:I ≃ x.I×J) :
    x.Copy (x.spread e).batch:=by
  have hj:(0:ℝ)<Fintype.card J:=by positivity
  have hn:(x.spread e).batch.N=(Fintype.card J:ℝ)*x.N:=by
    change (Fintype.card I:ℝ)=_
    rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,mul_comm]
    rfl
  constructor
  · intro i
    exact ⟨_,(Desk.carry_pi (fun _=>x.desk) (e i).2).comp (fun a=>x.signal a (e i).1)⟩
  · intro a i
    exact ⟨a (e i).2,(e i).1,rfl⟩
  · rw [Batch.e,Batch.e,hn]
    change (Desk.pi (fun _:J=>x.desk)).e/_=_
    rw [Desk.e_pi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_mul_left _ _ hj.ne']
  · rw [Batch.h,Batch.h,hn]
    apply (div_le_div_of_nonneg_right (Desk.ht_pi (fun _:J=>x.desk))
      (mul_pos hj x.N_pos).le).trans_eq
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_mul_left _ _ hj.ne']
lemma Tagged.harvest [Harvest P] [NumberField K] [IsGalois ℚ K] {x:Batch P K}
    {ι:K →+* F} {b:Band} {m:ℕ}
    (h:x.Tagged ι b m):0≤x.excess b m:=by
  let r:Unit→Entry K:=fun _=>⟨1,b,m⟩
  have sep:Separate r:=fun _ _ ne=>False.elim (ne (Subsingleton.elim _ _))
  have hhar:=Harvest.highSub x.desk ι r sep x.signal (fun _ j=>h j)
  rw [x.desk.H_inj x.inj] at hhar
  simp [DeskTheory.mu,r] at hhar
  unfold excess Batch.e Batch.h
  rw [div_eq_mul_inv (↑m*b.mu),mul_comm (↑m*b.mu), ← mul_div_assoc]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right hhar x.N_pos.le)
end Sharp.Batch
namespace DeskTheory
variable {x:Desk P α} {f:α→I→𝓞 K}
variable [Fintype I] [Nonempty I]
lemma Desk.image_batch [Grading P] (x:Desk P α) (f:α→I→𝓞 K) :
    ∃ y:Batch.On P K I,
      Batch.Out x f (x.H f/Fintype.card I) (x.ht/Fintype.card I) y.batch ∧
      x.Carries f y.desk y.signal ∧ ∀ b, ∃ a,y.signal b=f a:=by
  obtain ⟨y,hy⟩:=Grading.image x f
  refine ⟨⟨_,y,Subtype.val,Subtype.val_injective⟩, ?_,hy.carry,
    fun ⟨_,a,h⟩=>⟨a,h.symm⟩⟩
  constructor
  · intro i
    exact ⟨i,hy.carry.comp (fun s=>s i)⟩
  · rintro ⟨_,a,h⟩ i
    exact ⟨a,i,congrFun h.symm i⟩
  · rw [← hy.e]
    rfl
  · exact div_le_div_of_nonneg_right hy.ht (show (0:ℝ)≤Fintype.card I from by positivity)
lemma Reveal.out (s:Reveal x f) (ε:ℝ) (hε:0<ε) :
    ∃ y:Batch P K,Batch.Out x f (x.H f/Fintype.card I)
      (s.r/Fintype.card I+ε) y:=by
  have hi:(0:ℝ)<Fintype.card I:=by positivity
  let b:=s.block (ε*Fintype.card I) (mul_pos hε hi)
  have hj:(0:ℝ)<Fintype.card b.I:=by positivity
  let y:Batch P K:={
    α:=_
    desk:=b.y
    I:=b.I×I
    signal:=fun a i=>(a i.1).val i.2
    inj:=fun _ _ h=>funext fun j =>
      Subtype.ext (funext fun i=>congrFun h (j,i))
  }
  have hn:y.N=Fintype.card b.I*(Fintype.card I:ℝ):=by simp [Batch.N,y]
  refine ⟨y, ?_⟩
  constructor
  · intro i
    exact ⟨i.2,(b.carry i.1).comp (fun s=>s i.2)⟩
  · intro a i
    obtain ⟨a',h⟩:=(a i.1).property
    exact ⟨a',i.2,congrFun h.symm i.2⟩
  · rw [Batch.e,hn]
    change b.y.e/_=_
    rw [b.e,mul_div_mul_left _ _ hj.ne']
  · rw [Batch.h,hn]
    apply (div_le_div_of_nonneg_right b.ht (mul_pos hj hi).le).trans_eq
    rw [mul_div_mul_left _ _ hj.ne',add_div,mul_div_cancel_right₀ _ hi.ne']
end DeskTheory
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
structure Holds (x:Desk P α) (y:Desk P β) (p:β→α):Prop where
  carry:x.Carries id y p
  bound {A:Type} (f:α→A):y.H (f ∘ p)≤x.H f
namespace Holds
variable {x:Desk P α} {y:Desk P β} {z:Desk P γ} {p:β→α} {q:γ→β}
lemma refl (x:Desk P α):Holds x x id:=⟨.refl x id,fun _=>le_rfl⟩
lemma comp (h:Holds x y p) (k:Holds y z q):Holds x z (p ∘ q) :=
  ⟨h.carry.trans (k.carry.comp p),fun f=>(k.bound _).trans (h.bound f)⟩
lemma signal (h:Holds x y p) (f:α→A):x.Carries f y (f ∘ p):=h.carry.comp f
lemma gone (h:Holds x y p) {f:α→A} (a:x.Vanish f) :
    y.Vanish (f ∘ p):=a.carry (h.signal f)
variable [Laws P]
lemma of_dom (c:x.Carries id y p) (d:y.Dom p x id):Holds x y p :=
  ⟨c,fun f=>(d.comp f).le_ent⟩
lemma fst (x:Desk P α) (y:Desk P β) :
    Holds x (x.pair y) Prod.fst :=
  ⟨x.carry_fst y,fun f=>(x.H_fst y f).le⟩
lemma snd (x:Desk P α) (y:Desk P β) :
    Holds y (x.pair y) Prod.snd :=
  ⟨x.carry_snd y,fun f=>(x.H_snd y f).le⟩
end Holds
end Sharp.Protocols
namespace DeskTheory.Reveal
open Sharp.Protocols
variable {α A:Type}
lemma holds [Laws P] {x:Desk P α} {f:α→A} (r:Reveal x f) :
    Holds x r.k id := .of_dom r.kernel.carry r.kernel.dom
end DeskTheory.Reveal
namespace DeskTheory.Desk.Vanish
variable {α A B:Type} {x:Desk P α}
lemma entails {f:α→A} {g:α→B} (h:x.Vanish f)
    (e:∀ a b,f a=f b → g a=g b) :
    x.Vanish g:=by
  have:=x.nonempty
  have k:g=(g ∘ Function.invFun f) ∘ f:=by
    funext a
    exact e _ _ (Function.invFun_eq ⟨a,rfl⟩).symm
  rw [k]
  exact h.comp _
lemma e_zero [Laws P] (h:x.Vanish id):x.e=0:=h.H_zero
end DeskTheory.Desk.Vanish
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
def join [Add A] (X:α→A) (Y:β→A) (p:α×β) :=
  X p.1+Y p.2
variable [Laws P] [AddCommGroup A]
def combine (x:Desk P α) (X:α→A) (y:Desk P β) (Y:β→A) :=
  (x.pair y).H (join X Y)
namespace combine
open Flow (Deck)
variable (x:Desk P α) (X:α→A) (y:Desk P β) (Y:β→A)
lemma deck :
    combine x X y Y=(Deck.mk x.ctx 0 X+Deck.mk y.ctx 0 Y).ent:=by
  rw [Flow.Deck.add_mk,Flow.Deck.ent_mk]
  exact (x.merge_pair y).H _
lemma comm:combine x X y Y=combine y Y x X:=by rw [deck,deck,add_comm]
lemma left:x.H X≤combine x X y Y:=by
  rw [deck]
  exact ((Flow.Deck.ent_mk ..).ge.trans (Flow.Deck.ent_le_add ..))
lemma right:y.H Y≤combine x X y Y:=comm y Y x X ▸ left ..
lemma ruzsa (z:Desk P γ) (Z:γ→A) :
    y.H Y+combine x X z Z≤combine x X y Y+combine y (-Y) z Z:=by
  rw [deck,comm x X y Y,deck,deck]
  change y.ctx.ent Y+_≤_
  rw [←Flow.Deck.ent_mk y.ctx 0]
  exact Flow.Deck.ruzsa ..
variable {x y X Y}
lemma dom_left (h:x.Dom X y Y) (z:Desk P γ) (Z:γ→A) :
    combine x X z Z≤combine y Y z Z:=by
  rw [combine,combine,(x.merge_pair z).H,(y.merge_pair z).H]
  exact h.2 z.ctx (fun a b=>a+Z b)
lemma dom_right (h:x.Dom X y Y) (z:Desk P γ) (Z:γ→A) :
    combine z Z x X≤combine z Z y Y:=by
  rw [comm,comm z Z]
  exact dom_left h z Z
lemma via_add {z:Desk P γ} {U V:γ→A} (h:z.Vanish (V-U)) :
    z.H U≤z.H V:=by
  have e:z.H U≤z.H (fun c=>(V c,(V-U) c)):=by
    apply z.ctx.ent_mono
    intro a b i
    obtain ⟨p,q⟩:=Prod.mk.inj i
    rw [Pi.sub_apply,Pi.sub_apply,p] at q
    simpa using q
  apply (e.trans (z.ctx.ent_pair_le ..)).trans_eq
  change z.H V+z.H (V-U)=_
  rw [h.H_zero,add_zero]
lemma via_right {U:β→A} (h:y.Vanish (Y-U)) :
    combine x X y U≤combine x X y Y:=by
  apply via_add
  rw [show join X Y - join X U=(Y-U) ∘ Prod.snd by
    funext p;simp [join]]
  exact (Holds.snd x y).gone h
end combine
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
def cold (x:Desk P α) (t:Exact α):=x.ctx.Q none 0 t
variable [Laws P]
lemma cold_zero (x:Desk P α):cold x 0=0 :=
  x.ctx.Q_zero ..
lemma cold_mono (x:Desk P α):Monotone (cold x) :=
  fun _ _=>x.ctx.Q_mono none 0
lemma cold_add (x:Desk P α) (t:Exact α) {d:ℝ} (h:0≤d) (f:α→A) :
    cold x (t+Test.exact d f)≤cold x t+d*x.H f:=by
  apply x.ctx.Q_add_le none 0 t le_rfl h
  rw [Test.exact_shift,add_neg_cancel]
  apply le_trans _ Test.snd_le
  exact x.ctx.le_reveals (d:=0) (fun _=>le_rfl) (by simp)
lemma cold_sum (x:Desk P α) (t:Exact α)
    {I:Type} {W:I→Type} {d:I→ℝ} (s:Finset I) (h:∀ i,0≤d i)
    (f:∀ i,α→W i) :
    cold x (t + ∑ i∈s,Test.exact (d i) (f i)) ≤
    cold x t + ∑ i∈s,d i*x.H (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (Test.exact ..),←add_assoc]
    refine (cold_add x _ (h i) _).trans ?_
    linarith
lemma cold_merge {c:Flow.Ctx P.flow} {x:Desk P c.Ω}
    (m:Merge c x) (t:Exact c.Ω) :
    cold x t=c.Q none 0 t:=by
  have h:=m.joint c none 0 0 (t.pull Prod.fst)
  rw [Flow.Ctx.Q_prod_fst,Flow.Ctx.Q_prod_fst] at h
  exact h
lemma cold_snd (x:Desk P α) (y:Desk P β) (t:Exact β) :
    cold (x.pair y) (t.pull Prod.snd)=cold y t:=by
  rw [cold_merge (x.merge_pair y)]
  rw [x.ctx.zero_prod,Flow.Ctx.Q_prod_snd]
  rfl
def postage (d:Arch F→ℝ):=wt F * ∑ σ,d σ
def stamp (d:Arch F→ℝ) (f:α→A):Ticket F α :=
  fun σ=>Test.exact (d σ) f
omit [Laws P] in
lemma stamp_budget {x:Desk P α} {f:α→A} (r:Reveal x f)
    (t:Ticket F α) {d:Arch F→ℝ} (h:∀ σ,0≤d σ) :
    r.k.liquid t+r.r+postage d*x.H f ≤
      x.liquid (t+stamp d f):=by
  rw [postage,mul_assoc,Finset.sum_mul]
  simpa [Flow.Request.rebate] using! r.kernel.budget t d h ⟨∅,0,by simp⟩
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
structure Shot (P:Setup F S) (f:α→A) where
  pre:Desk P α
  reveal:Reveal pre f
def Shot.e {f:α→A} (u:Shot P f):=u.pre.H f
def Shot.r {f:α→A} (u:Shot P f):=u.reveal.r
variable {I:Type} {W:I→Type}
structure Tape (x:Desk P α) (s:Finset I) (f:∀ i,α→W i) where
  atIndex:∀ i,Shot P (f i)
  k:Desk P α
  holds:Holds x k id
  step (i):Holds x (atIndex i).pre id
  gone:∀ i∈s,k.Vanish (f i)
  income:k.e + ∑ i∈s,(atIndex i).e=x.e
  cost:k.ht + ∑ i∈s,(atIndex i).r≤x.ht
  stamps (t:Ticket F α) (d:I→Arch F→ℝ) (hd:∀ i σ,0≤d i σ) :
    k.liquid t + ∑ i∈s,postage (d i)*(atIndex i).e ≤
      x.liquid (t + ∑ i∈s,stamp (d i) (f i))
  paid (t:Exact α) (d:I→ℝ) (hd:∀ i,0≤d i) :
    cold k t + ∑ i∈s,d i*(atIndex i).e ≤
      cold x (t + ∑ i∈s,Test.exact (d i) (f i))
namespace Tape
variable [Laws P]
lemma make (x:Desk P α) (s:Finset I) (f:∀ i,α→W i) :
    Nonempty (Tape x s f):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun i=>⟨x,x.reveal _⟩,x,.refl _,fun _ => .refl _,by simp,
      by simp,by simp,by simp,by simp⟩⟩
  | @insert i s hi ih =>
    obtain ⟨b⟩:=ih
    let r:=b.k.reveal (f i)
    let v:=Function.update b.atIndex i ⟨b.k,r⟩
    have here:v i=⟨b.k,r⟩:=Function.update_self ..
    have there (j) (e:j≠i):v j=b.atIndex j:=Function.update_of_ne e ..
    have sum (g:∀ j,Shot P (f j)→ℝ) :
        ∑ j∈insert i s,g j (v j) =
          g i ⟨b.k,r⟩ + ∑ j∈s,g j (b.atIndex j):=by
      rw [Finset.sum_insert hi,here]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj =>
        congrArg _ (there j (by rintro rfl;contradiction)))
    refine ⟨⟨v,r.k,b.holds.comp r.holds,?_,?_,?_,?_,?_,?_⟩⟩
    · intro j
      by_cases h:j=i
      · rw [h,here];exact b.holds
      rw [there j h];exact b.step j
    · intro j hj
      rcases Finset.mem_insert.mp hj with h|m
      · rw [h];exact r.kernel.vanish
      exact r.holds.gone (b.gone j m)
    · rw [sum (fun _ w=>w.e), ←add_assoc]
      change r.k.e+b.k.H (f i)+_=_
      rw [r.kernel.e,sub_add_cancel,b.income]
    · rw [sum (fun _ w=>w.r),←add_assoc]
      exact (add_le_add_left r.kernel.ht' _).trans b.cost
    · intro t d hd
      rw [sum (fun j w=>postage (d j)*w.e),Finset.sum_insert hi,←add_assoc t,←add_assoc]
      apply le_trans _ (b.stamps _ d hd)
      apply add_le_add_left
      exact (add_le_add_left (le_add_of_nonneg_right r.kernel.nonneg) _).trans
        (stamp_budget r t (hd i))
    · intro t d hd
      rw [sum (fun j w=>d j*w.e),Finset.sum_insert hi,←add_assoc t,←add_assoc]
      apply le_trans _ (b.paid _ d hd)
      apply add_le_add_left
      rw [add_comm]
      exact r.kernel.subgradient _ (hd i) t
end Tape
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
structure Receipt (x:Desk P α) (mail:α→A) (ticket:Ticket F α) (ρ:ℝ) where
  k:Desk P α
  income:ℝ
  holds:Holds x k id
  gone:k.Vanish mail
  balance:k.e+income=x.e
  refund:k.ht+ρ*income≤x.liquid ticket
  paid (t:Exact α) (d:ℝ) (hd:0≤d) :
    cold k t+d*income≤cold x (t+Test.exact d mail)
lemma Receipt.cap {x:Desk P α} [Laws P] {mail:α→A} {ticket ρ}
    (r:Receipt x mail ticket ρ):r.income≤x.H mail:=by
  have h:=r.paid 0 1 zero_le_one
  rw [cold_zero,zero_add,zero_add,one_mul] at h
  exact h
def prior (ticket:Ticket F α) (p:β→α):Ticket F β :=
  fun σ=>(ticket σ).pull p
def Refundable (P:Setup F S) (mail:α→A) (ticket:Ticket F α) (ρ:ℝ) :=
  ∀ {β} (y:Desk P β) (p:β→α),Nonempty (Receipt y (mail ∘ p) (prior ticket p) ρ)
omit [NumberField F] in
lemma prior_zero (p:β→α):prior (0:Ticket F α) p=0:=by
  funext σ
  exact Test.zero_pull _
namespace Refundable
variable {mail:α→A} {ticket:Ticket F α} {ρ:ℝ}
lemma comp (h:Refundable P mail ticket ρ) (p:β→α) :
    Refundable P (mail ∘ p) (prior ticket p) ρ:=by
  intro γ y q
  have e:prior (prior ticket p) q=prior ticket (p ∘ q):=by
    funext σ;simp [prior]
  rw [e]
  exact h y (p ∘ q)
variable [Laws P]
lemma zero (mail:α→A):Refundable P mail 0 0:=by
  intro β y p
  rw [prior_zero]
  let r:=y.reveal (mail ∘ p)
  refine ⟨⟨r.k,y.H (mail ∘ p),r.holds,r.kernel.vanish,?_,?_,?_⟩⟩
  · rw [r.kernel.e,sub_add_cancel]
  · rw [zero_mul,add_zero]
    exact (le_add_of_nonneg_right r.kernel.nonneg).trans r.kernel.ht'
  · intro t d hd
    rw [add_comm]
    exact r.kernel.subgradient d hd t
lemma assemble {J:Type} [Fintype J] {W:J→Type} (post:∀ j,A→W j)
    (inj:Function.Injective fun a j=>post j a)
    (d:J→Arch F→ℝ)
    (nn:∀ j σ,0≤d j σ)
    (rate:∀ j,postage (d j)=ρ)
    (reads:∀ j σ,d j σ=0∨Test.exact (d j σ) (post j ∘ mail)≤ticket σ) :
    Refundable P mail ticket ρ:=by
  intro β y p
  let msgs (j):=post j ∘ mail ∘ p
  obtain ⟨v⟩:=Tape.make y Finset.univ msgs
  refine ⟨⟨_,_,v.holds,?_,v.income,?_,?_⟩⟩
  · have h:v.k.Vanish (fun a j=>msgs j a):=Desk.vanish_pi (fun j=>v.gone j (Finset.mem_univ _))
    exact h.entails (fun _ _ e=>inj e)
  · have h:=v.stamps 0 d nn
    simp_rw [rate, ←Finset.mul_sum,zero_add] at h
    refine h.trans (Grading.liquid y fun σ => ?_)
    rw [Finset.sum_apply]
    apply Test.sum_le.mpr
    intro j _
    unfold stamp
    rcases reads j σ with h|h
    · rw [h]
      exact Test.exact_le.mpr fun _ _ a=>congrArg _ (a.eq Test.snd_le)
    · have i:=Test.pull_mono h p
      rw [Test.exact_pull] at i
      exact i.trans Test.fst_le
  · intro t b hb
    rw [Finset.mul_sum]
    refine (v.paid t (fun _=>b) (fun _=>hb)).trans (cold_mono y (add_le_add le_rfl ?_))
    exact Test.sum_le.mpr fun j _=>Test.exact_le.mpr fun _ _ a =>
      congrArg (post j) (a.eq le_rfl)
end Refundable
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
structure Rig (P:Setup F S) (A I V:Type) where
  β:Type
  y:Desk P β
  Y:β→A
  M:Type
  mail:β→M
  ticket:Ticket F β
  postage:ℝ
  sensor:I→β→V
  refundable:Refundable P mail ticket postage
  clears {γ:Type} (z:Desk P γ) (p:γ→β) :
    y.Carries id z p→z.Vanish (mail ∘ p) →
    (∀ i,z.Vanish (sensor i ∘ p))→z.Vanish p
variable {I V:Type} [Fintype I]
def Rig.test (g:Rig P A I V) (D:ℝ) (d:I→ℝ):Exact g.β :=
  Test.exact D g.mail + ∑ i,Test.exact (d i) (g.sensor i)
structure Rig.Standby (g:Rig P A I V) (z:Desk P γ) (p:γ → g.β):Prop where
  holds:Holds g.y z p
  gone:z.Vanish (g.mail ∘ p)
variable [Laws P] [AddCommGroup A]
structure Swap (x:Desk P α) (X:α→A) (g:Rig P A I V) where
  sum:Reveal (x.pair g.y) (join X g.Y)
  note:Receipt sum.k (g.mail ∘ Prod.snd) (prior g.ticket Prod.snd) g.postage
  tape:Tape note.k Finset.univ (fun i=>g.sensor i ∘ Prod.snd)
  inj:Function.Injective X
namespace Swap
variable {x:Desk P α} {X:α→A} {g:Rig P A I V}
variable (s:Swap x X g)
abbrev shot:=s.tape.atIndex
lemma make (x:Desk P α) (j:Function.Injective X) (g:Rig P A I V) :
    Nonempty (Swap x X g):=by
  let r:=(x.pair g.y).reveal (join X g.Y)
  obtain ⟨t⟩:=g.refundable r.k Prod.snd
  obtain ⟨u⟩:=Tape.make t.k Finset.univ (fun i=>g.sensor i ∘ Prod.snd)
  exact ⟨r,t,u,j⟩
lemma receipt:Holds g.y s.sum.k Prod.snd :=
  (Holds.snd x g.y).comp s.sum.holds
lemma standby (i):g.Standby (s.shot i).pre Prod.snd :=
  ⟨s.receipt.comp (s.note.holds.comp (s.tape.step i)),(s.tape.step i).gone s.note.gone⟩
lemma stopped:s.tape.k.e=0:=by
  have q:=s.note.holds.comp s.tape.holds
  have e:s.tape.k.Vanish Prod.snd :=
    g.clears _ _ (s.receipt.comp q).carry (s.tape.holds.gone s.note.gone)
      (fun i=>s.tape.gone i (Finset.mem_univ _))
  have j:s.tape.k.Vanish (join X g.Y):=q.gone s.sum.kernel.vanish
  apply Desk.Vanish.e_zero
  apply (e.prod j).entails
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [join,Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩:=h
  obtain rfl:=s.inj (add_right_cancel h)
  rfl
lemma mail_cap:s.note.income≤g.y.H g.mail :=
  s.note.cap.trans (s.receipt.bound _)
lemma total :
    combine x X g.y g.Y+s.note.income + ∑ i,(s.shot i).e=x.e+g.y.e:=by
  rw [←Desk.e_pair,add_assoc,add_comm s.note.income]
  have h:=s.tape.income
  rw [s.stopped,zero_add] at h
  rw [show ∑ i,(s.shot i).e=s.note.k.e from h,s.note.balance,s.sum.kernel.e]
  unfold combine
  ring
lemma expense :
    s.sum.r+g.postage*s.note.income + ∑ i,(s.shot i).r ≤
      x.ht+g.y.liquid g.ticket:=by
  let t:=prior g.ticket (Prod.snd (α:=α))
  have cap:(x.pair g.y).liquid t≤x.ht+g.y.liquid g.ticket:=by
    simpa using! x.liquid_pair g.y 0 g.ticket
  have h:s.note.k.ht+g.postage*s.note.income ≤ s.sum.k.liquid t :=
    s.note.refund
  unfold shot
  linarith [cap,s.sum.kernel.liquid' t,h,s.tape.cost,s.tape.k.ht_nonneg]
lemma paid {D h:ℝ} {d:I→ℝ} (m:0≤h) (p:0≤D) (u:∀ i,0≤d i) :
    h*combine x X g.y g.Y+D*s.note.income + ∑ i,d i*(s.shot i).e ≤
    cold (x.pair g.y) ((g.test D d).pull Prod.snd+Test.exact h (join X g.Y)):=by
  rw [add_assoc]
  apply le_trans _ (s.sum.kernel.subgradient _ m _)
  apply add_le_add le_rfl
  rw [Rig.test,Test.add_pull,Test.sum_pull]
  simp_rw [Test.exact_pull]
  rw [add_comm (Test.exact ..),add_comm (D*_)]
  apply le_trans _ (s.note.paid _ _ p)
  apply add_le_add_left
  simpa only [cold_zero,zero_add] using s.tape.paid 0 d u
lemma warm {D h:ℝ} {d:I→ℝ} (m:0≤h) (p:0≤D) (u:∀ i,0≤d i)
    (free:Encoder.Free g.y (g.test D d) g.Y h) :
    h*combine x X g.y g.Y+D*s.note.income + ∑ i,d i*(s.shot i).e ≤
    cold g.y (g.test D d)+h*x.e:=by
  let b:=((g.test D d).pull Prod.snd:Exact (α×g.β))
  let t:=b+Test.exact h (X ∘ Prod.fst)
  have ub:cold (x.pair g.y) t≤cold g.y (g.test D d)+h*x.e:=by
    rw [←cold_snd x g.y,←x.H_inj s.inj,←x.H_fst g.y X]
    exact cold_add _ _ m _
  apply (s.paid m p u).trans
  apply le_trans _ ub
  apply le_trans _ (free _ _ (x.carry_snd _) t Test.fst_le)
  refine cold_mono _ (Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le,Test.exact_le.mpr ?_⟩)
  intro a b agree
  exact congrArg₂ (· + ·) (agree.eq (Test.snd_le.trans Test.fst_le)) (agree.eq Test.snd_le)
end Swap
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {I V:Type} [Fintype I]
structure Bid (g:Rig P A I V) (u w q D L E C:ℝ) where
  M:ℝ
  v:I→ℝ
  θ:ℝ
  p:I→ℝ
  r:I→ℝ
  units:0<u∧0<w∧0≤D∧0≤L
  postage:w*g.postage=u*θ
  spread:θ≤L
  prices (i):p i≤D
  mail:u*g.y.H g.mail≤M
  sensors (i:I) {γ:Type} {z:Desk P γ} {f:γ → g.β} :
    g.Standby z f→u*z.H (g.sensor i ∘ f)≤v i
  entropy:M + ∑ i,v i≤u*g.y.e+E
  liquid:w*g.y.liquid g.ticket≤θ*M + ∑ i,(r i+p i*v i)+C
  free:q=D ∨
    let t:=g.test D (fun i=>D - p i)
    q≤D∧Encoder.Free g.y t g.Y (D-q) ∧
    u*cold g.y t≤D*M + ∑ i,(D - p i)*v i
namespace Bid
variable {g:Rig P A I V} {u w q D L E C:ℝ} (b:Bid g u w q D L E C)
def credit (i:I) {f:γ → g.β} (t:Shot P (g.sensor i ∘ f)) :=
  w*t.r - b.p i*(u*t.e) - b.r i+L*(b.v i - u*t.e)
def Settled :=
  ∀ (i:I) {γ:Type} (f:γ → g.β) (t:Shot P (g.sensor i ∘ f)),
    g.Standby t.pre f→0≤b.credit i t
variable [Laws P] [AddCommGroup A] {x:Desk P α} {X:α→A}
         (s:Swap x X g)
def mailLoss:=b.M - u*s.note.income
def loss (i):=b.v i - u*(s.shot i).e
lemma mm:0≤b.mailLoss s :=
  sub_nonneg.mpr ((mul_le_mul_of_nonneg_left s.mail_cap b.units.1.le).trans b.mail)
lemma nn (i):0≤b.loss s i :=
  sub_nonneg.mpr (b.sensors i (s.standby i))
variable {Δ:ℝ} (h:u*combine x X g.y g.Y=u*x.e+Δ)
include h
lemma total:b.mailLoss s + ∑ i,b.loss s i≤Δ+E:=by
  unfold mailLoss loss
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith [h,b.entropy,congrArg (u * ·) s.total]
lemma cap (i):b.loss s i≤Δ+E :=
  (Finset.single_le_sum (f:=b.loss s) (fun j _=>b.nn s j) (Finset.mem_univ i)).trans
    ((le_add_of_nonneg_left (b.mm s)).trans (b.total s h))
lemma recovered :
    (D-q)*Δ≤D*b.mailLoss s + ∑ i,(D-b.p i)*b.loss s i:=by
  have d:0≤D:=b.units.2.2.1
  have cheap (i):=sub_nonneg.mpr (b.prices i)
  rcases b.free with e | ⟨le,free,price⟩
  · rw [show D-q=0 from sub_eq_zero.mpr e.symm,zero_mul]
    exact add_nonneg (mul_nonneg d (b.mm s))
      (Finset.sum_nonneg fun i _=>mul_nonneg (cheap i) (b.nn s i))
  have paid:=mul_le_mul_of_nonneg_left (s.warm (sub_nonneg.mpr le) d cheap free) b.units.1.le
  have eq (i):(D-b.p i)*b.loss s i =
      (D-b.p i)*b.v i - u*((D-b.p i)*(s.shot i).e):=by
    unfold loss;ring
  unfold mailLoss
  simp_rw [eq,Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith [price,paid,congrArg ((D-q) * ·) h]
lemma recovery :
    ∑ i,b.p i*b.loss s i≤q*Δ+D*E:=by
  have r:=b.recovered s h
  simp_rw [sub_mul,Finset.sum_sub_distrib, ← Finset.mul_sum] at r
  linarith [r,mul_le_mul_of_nonneg_left (b.total s h) b.units.2.2.1]
lemma payout :
    w*s.sum.r + ∑ i,b.credit i (s.shot i) ≤
      w*x.ht+C+q*Δ+D*E+L*(Δ+E):=by
  have eq (i):b.credit i (s.shot i) =
      w*(s.shot i).r - (b.r i+b.p i*b.v i)
        + b.p i*b.loss s i+L*b.loss s i:=by
    unfold credit loss;ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum]
  have sr:b.θ*b.mailLoss s+L * ∑ i,b.loss s i≤L*(Δ+E):=by
    linarith [mul_le_mul_of_nonneg_right b.spread (b.mm s),mul_le_mul_of_nonneg_left (b.total s h) b.units.2.2.2]
  unfold mailLoss at sr
  linarith [sr,b.recovery s h,b.liquid,mul_le_mul_of_nonneg_left s.expense b.units.2.1.le,congrArg (· * s.note.income) b.postage]
end Bid
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable [Laws P]
variable {x:Desk P α} {y:Desk P β} {p:β→α} {loss:ℝ}
lemma full_signal {X:α→A}
    (test:∀ z:Desk P α,x.Carries id z id→z.Vanish X→z.e=0) :
    x.H X=x.e:=by
  let r:=x.reveal X
  linarith [test _ r.kernel.carry r.kernel.vanish,r.kernel.e]
lemma upgrade_holds (h:Encoder.Upgrade x y p loss):Holds x y p :=
  .of_dom h.carry h.dom
variable {I V:Type}
abbrev equip (h:Encoder.Upgrade x y p loss) (Y:β→A)
    {mail:α→B} {ticket:Ticket F α} {postage:ℝ}
    (r:Refundable P mail ticket postage)
    (sensor:I→α→V)
    (inj:Function.Injective fun a=>(mail a,fun i=>sensor i a)) :
    Rig P A I V where
  β:=β
  y:=y
  Y:=Y
  M:=B
  mail:=mail ∘ p
  ticket:=prior ticket p
  postage:=postage
  sensor i:=sensor i ∘ p
  refundable:=r.comp p
  clears z f carry m s:=by
    apply h.clear z f carry
    have k:z.Vanish (fun b i=>sensor i (p (f b))):=Desk.vanish_pi s
    exact (m.prod k).entails (fun _ _ e=>inj e)
lemma cold_cap [Fintype I] {D:ℝ} (hd:0≤D) {d:I→ℝ} (h:∀ i,0≤d i)
    {u M:ℝ} (pos:0≤u)
    {mail:α→B} (m:u*x.H mail≤M)
    {v:I→ℝ} {X:I→α→V} (c:∀ i,u*x.H (X i)≤v i)
    {t:Exact α}
    (e:t≤Test.exact D mail + ∑ i,Test.exact (d i) (X i)) :
    u*cold x t≤D*M + ∑ i,d i*v i:=by
  have i:=cold_add x 0 hd mail
  rw [zero_add,cold_zero,zero_add] at i
  refine (mul_le_mul_of_nonneg_left ((cold_mono x e).trans
    ((cold_sum _ _ _ h _).trans (add_le_add i le_rfl))) pos).trans ?_
  rw [mul_add,mul_left_comm,Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left m hd) (Finset.sum_le_sum fun i _=>by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (c i) (h i))
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
variable {I J:Type}
lemma eval_mul_right (μ:FMeasure I) (f:I→ℝ) (a:ℝ) :
    μ.eval (fun i=>f i*a)=μ.eval f*a:=by
  rw [mul_comm, ← μ.eval_mul]
  exact μ.congr fun _ _=>mul_comm ..
lemma eval_le (P:FProb I) {f:I→ℝ} {a:ℝ} (h:∀ i,f i≤a):P.eval f≤a :=
  (P.mono h).trans_eq (P.eval_const a)
lemma on_supp (μ:FMeasure I) {p:I→Prop}
    (h:∀ f:I→ℝ,(∀ i,p i→f i=0)→μ.eval f=0) :
    ∀ i∈μ.supp,p i:=by
  intro i hi
  by_contra a
  exact μ.mem_supp_iff.mp hi (h (fun j=>if i=j then 1 else 0) fun j hj=>ite_eq_right fun (e:i=j)=>a (e ▸ hj))
lemma card_bind {μ:FMeasure I} {ν:I→FMeasure J} {n}
    (hν:∀ i,(ν i).supp.card≤n) :
    (μ.bind ν).supp.card≤μ.supp.card*n:=by
  let s:=μ.supp.biUnion fun i=>(ν i).supp
  have h:∀ i∈(μ.bind ν).supp,i∈s :=
    on_supp _ fun _ hf =>
      (μ.congr fun i hi =>
        ((ν i).congr fun j hj=>hf j (mem_biUnion.mpr ⟨i,hi,hj⟩)).trans
        (ν i).eval_zero).trans μ.eval_zero
  exact (card_le_card (fun i=>h i)).trans (card_biUnion_le_card_mul _ _ _ (fun i _=>hν i))
variable (I) [Fintype I] [Nonempty I]
def fair:=FProb.uniform (univ:Finset I) univ_nonempty
lemma eval_fair (f):(fair I).eval f=(∑ i,f i)/Fintype.card I :=
  (FProb.eval_uniform ..)
lemma fair_perm (e:Equiv.Perm I) (f:I→ℝ) :
    (fair I).eval f=(fair I).eval (fun i=>f (e i)):=by
  rw [eval_fair,eval_fair,Equiv.sum_comp]
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
open Function
variable {I C:Type} [Nonempty C]
lemma partial_joint (s:Finset I) :
    ∃ p:(I→FProb C)→FProb (I→C),
    (∀ x y,(∀ i∈s,x i=y i)→p x=p y) ∧
    ∀ i∈s, ∀ x y,(∀ j,j≠i→x j=y j) → ∀ f,
      (p x).eval f=(x i).eval (fun c=>(p y).eval (fun a=>f (update a i c))):=by
  induction s using Finset.induction_on with
  | empty=>exact ⟨fun _ => .dirac (Classical.ofNonempty),fun _ _ _=>rfl,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨p,ep,hp⟩:=ih
    refine ⟨fun x=>(x k).bind (fun c=>(p x).map (fun a=>update a k c)), ?_, ?_⟩
    · intro x y h
      dsimp only
      rw [ep x y (fun i hi=>h i (mem_insert_of_mem hi)),h k (mem_insert_self ..)]
    intro i hi x y h f
    change (x k).eval (fun c=>(p x).eval (fun a=>f (update a k c))) =
      (x i).eval (fun c=>(y k).eval (fun d =>
        (p y).eval (fun a=>f (update (update a k d) i c))))
    obtain rfl|hi:=mem_insert.mp hi
    · rw [ep x y (fun j hj=>h j (by rintro rfl;contradiction))]
      simp
    have hne:k≠i:=by rintro rfl;contradiction
    rw [h k hne]
    rw [(x i).eval_comm]
    refine (y k).congr fun d _ => ?_
    rw [hp i hi x y h]
    simp only [update_comm hne]
variable [Fintype I]
def joint:(I→FProb C)→FProb (I→C):=(partial_joint univ).choose
lemma resample (x y:I→FProb C) (i) (h:∀ j,j≠i→x j=y j) (f) :
    (joint x).eval f=(x i).eval (fun c=>(joint y).eval (fun a=>f (update a i c))) :=
  (partial_joint univ).choose_spec.2 _ (mem_univ _) _ _ h _
lemma supported (x:I→FProb C) (i):∀ a∈(joint x).supp,a i∈(x i).supp:=by
  refine on_supp _ fun f h => ?_
  rw [resample x x i (fun _ _=>rfl), ← (x i).eval_zero]
  refine (x i).congr fun c hc => ?_
  rw [← (joint x).eval_zero]
  exact (joint x).congr fun _ _=>h _ (by simpa)
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
structure Budget (e M:ℝ) (n R:ℕ):Prop where
  pos:0<e
  small:e≤1
  one:1≤M
  two:2≤R
  many:n≤R
  detail:16*n*M≤e*R
structure Game where
  I:Type
  C:Type
  [finite:Fintype I]
  [species:Nonempty I]
  [choices:Nonempty C]
  R:ℕ
  e:ℝ
  M:ℝ
  ok:Budget e M (Fintype.card I) R
  challenge:(I→C)→I→FMeasure C
  sparse a i:(challenge a i).supp.card≤R
  one a : ∑ i,(challenge a i).mass=1
instance rinstd1a4e5ec:rankInstanceType (@Game.finite) := @Game.finite
instance rinst2ee9f2ad:rankInstanceType (@Game.species) := @Game.species
instance rinst695acf32:rankInstanceType (@Game.choices) := @Game.choices
namespace Game
variable (g:Game)
abbrev n:=Fintype.card g.I
abbrev Row:=g.I → g.C
abbrev Cost:=g.I → g.C→ℝ
abbrev Plan:=FProb g.Row
abbrev Lots:=g.I→FProb g.C
abbrev Tape:=ℕ → g.Lots
lemma Mpos:0<g.M:=lt_of_lt_of_le zero_lt_one g.ok.one
instance:NeZero g.R:=⟨(show 0<g.R from lt_of_lt_of_le (by decide) g.ok.two).ne'⟩
def Box (w:g.Cost):=∀ i c,w i c∈Set.Icc 1 g.M
def hit (i:g.I) (a:g.Row):=(g.challenge a i).mass
lemma hit_nonneg i a:0≤g.hit i a:=(g.challenge ..).mass_nonneg
lemma hit_le i a:g.hit i a≤1 :=
  (single_le_sum (fun j _=>g.hit_nonneg j a) (mem_univ i)).trans_eq (g.one a)
def incur (w:g.Cost) (a:g.Row) := ∑ i,g.hit i a*w i (a i)
def rival (w:g.Cost) (a:g.Row) := ∑ i,(g.challenge a i).eval (w i)
def Claim (w:g.Cost) (a:g.Row) :=
  (1+g.e)*g.rival w a≤g.incur w a
def Q (y:g.Lots) (i:g.I) (c:g.C) :=
  (joint y).eval fun a=>g.hit i (Function.update a i c)
lemma Q_nonneg y i c:0≤g.Q y i c :=
  (joint y).nonneg (fun _=>g.hit_nonneg _ _)
lemma Q_le y i c:g.Q y i c≤1:=eval_le _ fun _=>g.hit_le _ _
lemma eval_Q (y:g.Lots) i:(y i).eval (g.Q y i)=(joint y).eval (g.hit i) :=
  (resample y y i (fun _ _=>rfl) _).symm
lemma eq_Q (x y:g.Lots) (i) (h:∀ j,j≠i→x j=y j):g.Q x i=g.Q y i:=by
  funext c
  unfold Q
  rw [resample x y i h]
  simp
lemma incur_joint (y:g.Lots) (w:g.Cost) :
    (joint y).eval (g.incur w) = ∑ i,(y i).eval (fun c=>g.Q y i c*w i c):=by
  unfold incur
  rw [FMeasure.eval_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [resample y y i (fun _ _=>rfl)]
  simp only [Function.update_self,eval_mul_right]
  rfl
end Game
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Game
variable (g:Game)
def arrivals (D:g.Plan) i:=D.toFMeasure.bind fun a=>g.challenge a i
def rise (x:g.Lots) (D:g.Plan) (i:g.I) (μ:FMeasure g.C):FMeasure g.C :=
  let keep:=μ.density (fun c=>1 - g.Q x i c) (fun _ _=>sub_nonneg.mpr (g.Q_le ..))
  (FMeasure.count univ).bind fun b:Bool=>if b then keep else g.arrivals D i
lemma eval_rise x D i μ f :
    (g.rise x D i μ).eval f =
      μ.eval (fun c=>(1-g.Q x i c)*f c)+(g.arrivals D i).eval f:=by
  simp [rise]
def advance (x:g.Lots):g.Lots:=fun i =>
  ⟨g.rise x (joint x) i (x i).toFMeasure,by
    rw [FMeasure.mass,g.eval_rise]
    simp only [mul_one,FMeasure.eval_sub,FProb.eval_const,g.eval_Q]
    exact sub_add_cancel _ _⟩
def seed:FProb g.C := .dirac Classical.ofNonempty
def x:g.Tape
  | 0=>fun _=>g.seed
  | t+1=>g.advance (x t)
abbrev q t:=g.Q (g.x t)
abbrev dense t:=joint (g.x t)
def float (D:ℕ → g.Plan):ℕ → g.I→FMeasure g.C
  | 0=>fun _=>g.seed.toFMeasure
  | t+1=>fun i=>g.rise (g.x t) (D t) i (float D t i)
lemma card_rise x D i μ :
    (g.rise x D i μ).supp.card≤μ.supp.card+D.supp.card*g.R:=by
  have h:∀ c∈(g.rise x D i μ).supp,c∈μ.supp ∪ (g.arrivals D i).supp:=by
    refine on_supp _ fun f hf => ?_
    rw [eval_rise]
    exact add_eq_zero_iff_eq_neg.mpr (by
      rw [show (g.arrivals D i).eval f=0 from ((g.arrivals D i).congr
        (fun _ h=>hf _ (mem_union_right _ h))).trans (FMeasure.eval_zero _),neg_zero]
      refine (μ.congr ?_).trans μ.eval_zero
      intro c hc;rw [hf c (mem_union_left _ hc),mul_zero])
  exact (card_le_card (fun c=>h c)).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_bind (fun a=>g.sparse a i)) _))
lemma card_float (D:ℕ → g.Plan) (d:ℕ)
    (h:∀ t,t<g.R→(D t).supp.card≤d)
    (t) (ht:t≤g.R) (i) :
    (g.float D t i).supp.card≤1+t*(d*g.R):=by
  induction t with
  | zero =>
    have:g.seed.supp = {Classical.ofNonempty}:=by
      ext;simp [FMeasure.mem_supp_iff,seed,FProb.dirac,FMeasure.weight]
    rw [float,this];simp
  | succ t ih =>
    rw [float,Nat.succ_mul,← add_assoc]
    exact (g.card_rise ..).trans (Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_right _ (h t ht)))
lemma due (t:ℕ) (i) (f:g.C→ℝ) :
    ∃ F:ℕ → g.Row→ℝ, ∀ D:ℕ → g.Plan,
      (∀ s,s<t→(D s).eval (F s)=(g.dense s).eval (F s)) →
      (g.float D t i).eval f=(g.x t i).eval f:=by
  induction t generalizing f with
  | zero=>exact ⟨0,fun _ _=>by rw [float,x]⟩
  | succ t ih =>
    obtain ⟨F,h⟩:=ih (fun c=>(1-g.q t i c)*f c)
    refine ⟨fun s=>if s=t then (fun a=>(g.challenge a i).eval f) else F s,fun D hD => ?_⟩
    rw [float,x]
    change _=(g.rise _ _ _ _).eval f
    rw [eval_rise,eval_rise]
    refine congrArg₂ (·+·) (h D (fun s hs => ?_)) ?_
    · simpa only [ite_eq_right hs.ne] using hD s (by omega)
    · have:=hD t (by omega)
      simp at this;exact this
end Game
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Game
variable (g:Game)
def bill (y:g.Tape) (w:g.Cost) :=
  ∑ t∈range g.R, ∑ i,(y t i).eval (fun c=>g.q t i c*w i c)
lemma bill_mono (y) {w z:g.Cost} (h:∀ i c,w i c≤z i c) :
    g.bill y w≤g.bill y z :=
  sum_le_sum fun t _=>sum_le_sum fun i _=>(y t i).mono fun c =>
    mul_le_mul_of_nonneg_left (h i c) (g.Q_nonneg ..)
lemma bill_flat {y:g.Tape}
    (h:∀ t,t<g.R → ∀ i,(y t i).eval (g.q t i)=(g.x t i).eval (g.q t i)) (z:ℝ) :
    g.bill y (fun _ _=>z)=g.R*z:=by
  rw [show (g.R:ℝ)*z = ∑ _t∈range g.R,z by simp]
  refine sum_congr rfl fun t ht => ?_
  simp only [eval_mul_right,h t (mem_range.mp ht),q,g.eval_Q, ← sum_mul]
  rw [← FMeasure.eval_sum _ univ (fun a i=>g.hit i a)]
  simp [hit,g.one,FProb.mass_eq_one]
private def wealth (D:ℕ → g.Plan) (w:g.Cost) t :=
  ∑ i,(g.float D t i).eval (w i)
private lemma telescope {y:g.Tape} {D:ℕ → g.Plan}
    (h:∀ t,t<g.R → ∀ i,(y t i).toFMeasure=g.float D t i) (w:g.Cost) :
    g.bill y w =
      ∑ t∈range g.R,(D t).eval (g.rival w) -
        (g.wealth D w g.R - g.wealth D w 0):=by
  rw [← sum_range_sub (g.wealth D w), ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  unfold rival wealth
  rw [FMeasure.eval_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h t (mem_range.mp ht),float,eval_rise]
  simp only [sub_mul,one_mul,FMeasure.eval_sub,q,arrivals,FMeasure.eval_bind]
  ring
lemma bill_float {y:g.Tape} {D:ℕ → g.Plan}
    (h:∀ t,t<g.R → ∀ i,(y t i).toFMeasure=g.float D t i) {w:g.Cost}
    (hw:g.Box w) :
    g.bill y w ≤ ∑ t∈range g.R,(D t).eval (g.rival w)+g.n*g.M:=by
  have endpt:0≤g.wealth D w g.R :=
    sum_nonneg fun i _=>(g.float D _ i).nonneg fun c=>zero_le_one.trans (hw i c).1
  have start:g.wealth D w 0≤g.n*g.M:=by
    rw [show (g.n:ℝ)*g.M = ∑ _i:g.I,g.M by simp [n]]
    refine sum_le_sum fun i _ => ?_
    rw [float];exact eval_le _ fun c=>(hw i c).2
  rw [g.telescope h]
  linarith
end Game
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
lemma thin {I K:Type} [Fintype K] (P:FProb I) (tests:K→I→ℝ) :
    ∃ Q:FProb I,Q.supp ⊆ P.supp∧Q.supp.card≤Fintype.card K+1 ∧
      ∀ k,Q.eval (tests k)=P.eval (tests k):=by
  let x (i:I) (k:K):=tests k i
  have hx:(∑ i∈P.supp,P.weight i•x i)∈convexHull ℝ (x '' ↑P.supp):=by
    refine (convex_convexHull ..).sum_mem (fun _ _=>P.weight_nonneg _) ?_
      (fun _ h=>subset_convexHull ℝ _ ⟨_,h,rfl⟩)
    simpa [FProb.mass_eq_one] using (P.eval_eq (fun _=>1)).symm
  obtain ⟨J,_,z,w,hz,hind,hpos,hone,e⟩:=eq_pos_convex_span_of_mem_convexHull hx
  choose i hi he using fun j=>hz (Set.mem_range_self j)
  let μ:=(FMeasure.count univ).density w (fun j _=>(hpos j).le)
  let Q:FProb I:=⟨μ.map i,by simpa [μ]⟩
  have hs:∀ n∈Q.supp,n∈univ.image i :=
    on_supp _ fun _ h =>
      (μ.congr fun _ _=>h _ (mem_image_of_mem _ (mem_univ _))).trans μ.eval_zero
  refine ⟨Q,?_,?_,?_⟩
  · intro n hn
    obtain ⟨_,_,rfl⟩:=mem_image.mp (hs n hn)
    exact hi _
  · refine (card_le_card fun n=>hs n).trans (card_image_le.trans ?_)
    simpa using hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  · intro k
    rw [P.eval_eq]
    rw [← funext he] at e
    simpa [Q,μ,x,sum_apply] using congrFun e k
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Game
variable (g:Game)
def Cert (B:ℝ) (N:ℕ) (y:g.Tape) :=
  (∀ t,t<g.R → ∀ i,(y t i).supp.card≤N) ∧
  ∃ docket:Finset g.Row,docket.card≤N ∧
    ∀ w,g.Box w→(∀ a∈docket,g.Claim w a) → g.bill y w≤g.R*B
def Can (B:ℝ) (H:ℕ) :=
  ∀ {K:Type} [Fintype K] (f:K→ℕ → g.I → g.C→ℝ),
    ∃ y:g.Tape,
      g.Cert B ((Fintype.card K+1)*H) y ∧
      ∀ t,t<g.R → ∀ i k,(y t i).eval (f k t i)=(g.x t i).eval (f k t i)
lemma can_zero:g.Can (g.M+1/2) g.R:=by
  intro K _ f
  choose y _ h e using fun t i=>thin (g.x t i)
    (fun k:Option K=>k.elim (g.q t i) (fun j=>f j t i))
  refine ⟨y,⟨?_,∅,by simp,fun w hw _ => ?_⟩,fun t _ i k=>e _ _ (some k)⟩
  · intro t _ i
    refine (h t i).trans ?_
    rw [Fintype.card_option]
    nlinarith [g.ok.two]
  · rw [← g.bill_flat (fun t _ i=>e t i none)]
    exact g.bill_mono _ fun i c=>(hw i c).2.trans (le_add_of_nonneg_right (by norm_num))
lemma finish {B H} (can:g.Can B H) (lt:B<1) :
    ∃ docket:Finset g.Row,docket.card≤2*H ∧
      ∀ w,g.Box w→(∀ a∈docket,g.Claim w a)→False:=by
  obtain ⟨y,⟨-,d,h,c⟩,e⟩:=can (fun _:Unit=>g.q)
  refine ⟨d,h,fun w hw hd => ?_⟩
  have h₁:=g.bill_mono y (w:=fun _ _=>1) fun i u=>(hw i u).1
  rw [g.bill_flat (fun t ht i=>e _ ht _ ())] at h₁
  exact lt.not_ge ((le_of_mul_le_mul_left (h₁.trans (c w hw hd)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))))
end Game
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Game
variable (g:Game)
abbrev S:=Fin (g.R^2)
abbrev Torus:=ZMod (g.R^3)
abbrev V:=g.Torus×g.Torus
lemma card_S:Fintype.card g.S=g.R^2:=Fintype.card_fin _
lemma card_V:Fintype.card g.V=g.R^6:=by
  rw [Fintype.card_prod,ZMod.card]
  ring
private lemma inject {z:ℤ} (h:(z:g.Torus)=0) (hz : |z| < (g.R:ℤ)^3) :
    z=0:=by
  have d:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  by_contra e
  exact hz.not_ge (by simpa using Int.le_of_dvd (abs_pos.mpr e) (show ((g.R^3:ℕ):ℤ) ∣ |z| by simpa using d))
def slot (i:g.I):ℤ:=((Fintype.equivFin g.I) i).val
private lemma slot_inj:Function.Injective g.slot :=
  fun _ _ h=>(Fintype.equivFin g.I).injective (Fin.ext (Int.ofNat_inj.mp h))
private lemma slot_bound i j : |g.slot i - g.slot j| < (g.R:ℤ):=by
  have:=g.ok.many
  unfold slot;rw [abs_lt];omega
private lemma torus_inj:Function.Injective (fun i=>(g.slot i:g.Torus)):=by
  intro i j h
  refine g.slot_inj (sub_eq_zero.mp (g.inject ?_ ?_))
  · rw [Int.cast_sub,sub_eq_zero]
    exact h
  · exact (g.slot_bound ..).trans_le (le_self_pow₀ (by have:=g.ok.two;omega) (by decide))
def visit (b:g.S) (i:g.I):Equiv.Perm g.V :=
  Equiv.addRight ((g.slot i:g.Torus),(b.val:g.Torus)*(g.slot i:g.Torus))
def line (b:g.S) (u:g.V) (i:g.I):g.V:=g.visit b i u
lemma line_inj b u:Function.Injective (g.line b u) :=
  fun _ _ h=>g.torus_inj (add_left_cancel (congrArg Prod.fst h))
def ray (v:g.V) (i) (b):=g.line b ((g.visit b i).symm v)
lemma ray_inj v i b:Function.Injective (g.ray v i b):=g.line_inj ..
@[simp] theorem ray_at v i b:g.ray v i b i=v:=Equiv.apply_symm_apply ..
private lemma ray_eq (v:g.V) (i b j) :
    g.ray v i b j =
      (v.1+(g.slot j - g.slot i),
       v.2+(b.val:g.Torus)*(g.slot j - g.slot i)):=by
  simp [ray,line,visit,Prod.ext_iff]
  constructor <;> ring
lemma incident (v:g.V) (i) {b b'} (hne:b≠b') {j k}
    (h:g.ray v i b j=g.ray v i b' k) :
    g.ray v i b j=v:=by
  simp only [ray_eq,Prod.mk.injEq,add_right_inj] at h
  have:j=k:=g.torus_inj (sub_left_inj.mp h.1)
  subst k
  have e:((b.val:ℤ)-b'.val)*(g.slot j - g.slot i)=0:=by
    apply g.inject
    · push_cast
      rw [sub_mul,sub_eq_zero]
      exact h.2
    · have : |(b.val:ℤ) - b'.val| < ((g.R^2:ℕ):ℤ):=by rw [abs_lt];omega
      rw [abs_mul,pow_succ (g.R:ℤ) 2]
      exact mul_lt_mul'' (by simpa using this) (g.slot_bound ..) (abs_nonneg _) (abs_nonneg _)
  have d:=(mul_eq_zero.mp e).resolve_left (by intro hz;apply hne;exact Fin.ext (by omega))
  rw [g.slot_inj (sub_eq_zero.mp d),ray_at]
end Game
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Game
variable (g:Game)
abbrev Panel:=g.V → g.Tape
def sight (y:g.Panel) (t:ℕ) (b:g.S) (u:g.V):g.Lots :=
  fun i=>y (g.line b u i) t i
def exhibit (y:g.Panel) (t:ℕ) (b:g.S) (u:g.V):g.Plan :=
  joint (g.sight y t b u)
abbrev through (v:g.V) (i) (b):=(g.visit b i).symm v
@[simp] theorem line_through v i b :
    g.line b (g.through v i b) i=v:=g.ray_at ..
lemma install {H B} (can:g.Can B H)
    {K:Type} [Fintype K] (F:ℕ → g.S → g.V→K → g.Row→ℝ)
    (y:g.Panel) (v:g.V) (hv:y v=g.x) :
    ∃ z:g.Panel,(∀ u,u≠v→z u=y u) ∧
      g.Cert B ((Fintype.card g.S*Fintype.card K+1)*H) (z v) ∧
      ∀ t,t<g.R → ∀ b u k,
        (g.exhibit z t b u).eval (F t b u k) =
        (g.exhibit y t b u).eval (F t b u k):=by
  obtain ⟨x,c,e⟩:=can (fun bk:g.S×K=>fun t i c =>
    let u:=g.through v i bk.1
    (g.exhibit y t bk.1 u).eval
      (fun a=>(F t bk.1 u bk.2) (Function.update a i c)))
  let z:=Function.update y v x
  have zv:z v=x:=Function.update_self ..
  have off u (h:u≠v):z u=y u:=Function.update_of_ne h ..
  refine ⟨z,off,by rw [zv, ← Fintype.card_prod];exact c,?_⟩
  intro t ht b u k
  unfold exhibit
  by_cases h:∀ i,g.line b u i≠v
  · have:g.sight z t b u=g.sight y t b u:=by
      funext i;unfold sight;rw [off _ (h i)]
    rw [this]
  push Not at h
  obtain ⟨i,h⟩:=h
  have huo:u=g.through v i b :=
    (g.visit b i).injective (h.trans (g.line_through ..).symm)
  have hxy j (hne:j≠i):g.sight z t b u j=g.sight y t b u j:=by
    unfold sight
    rw [off _ (fun hh=>hne (g.line_inj b u (hh.trans h.symm)))]
  rw [resample _ _ i hxy]
  conv=>rhs;rw [resample _ (g.sight y t b u) i (fun _ _=>rfl)]
  have hzx:g.sight z t b u i=x t i:=by rw [sight,h,zv]
  have hyx:g.sight y t b u i=g.x t i:=by rw [sight,h,hv]
  rw [hzx,hyx,huo]
  exact e t ht i (b,k)
def err (y:g.Panel) t v i b c :=
  g.Q (g.sight y t b (g.through v i b)) i c - g.q t i c
def cross (y:g.Panel) t v i b d :=
  (y v t i).eval (fun c=>g.err y t v i b c*g.err y t v i d c)
lemma cross_comm (y:g.Panel) t v i b d :
    g.cross y t v i b d=g.cross y t v i d b :=
  (y v t i).congr (fun _ _=>mul_comm ..)
def polar (y:g.Panel) t (b:g.S) (u:g.V) (i:g.I) (d:g.S) (a:g.Row) :=
  (g.hit i a - g.q t i (a i))*g.err y t (g.line b u i) i d (a i)
lemma eval_polar (y:g.Panel) t v i b d :
    (g.exhibit y t b (g.through v i b)).eval (g.polar y t b (g.through v i b) i d) =
      g.cross y t v i b d:=by
  unfold exhibit polar
  rw [resample _ (g.sight y _ _ _) i (fun _ _=>rfl)]
  have:g.sight y t b (g.through v i b) i=y v t i:=by rw [sight,line_through]
  simp only [this,Function.update_self,line_through,eval_mul_right,
    FMeasure.eval_sub,FProb.eval_const]
  rfl
def Diagonal (y:g.Panel) :=
  ∀ t,t<g.R → ∀ v i b d,b≠d → g.cross y t v i b d=0
lemma polar_step (y z:g.Panel) (p:g.V)
    (off:∀ v,v≠p→z v=y v)
    (diag:g.Diagonal y)
    (keep:∀ t,t<g.R → ∀ b u i d,
      (g.exhibit z t b u).eval (g.polar y t b u i d) =
        (g.exhibit y t b u).eval (g.polar y t b u i d)) :
    g.Diagonal z:=by
  intro t ht v i
  have one (b d) (ne:b≠d) (h:∀ j,j≠i → g.ray v i d j≠p) :
      g.cross z t v i b d=0:=by
    have e:g.err z t v i d=g.err y t v i d:=by
      unfold err
      rw [g.eq_Q _ (g.sight y t d (g.through v i d)) i]
      intro j hj
      unfold sight
      rw [off (g.line d (g.through v i d) j) (h j hj)]
    have e':g.polar z t b (g.through v i b) i d=g.polar y t b (g.through v i b) i d:=by
      unfold polar;rw [line_through,e]
    rw [← eval_polar,e',keep _ ht,eval_polar]
    exact diag t ht v i b d ne
  intro b d ne
  by_cases h:∀ j,j≠i → g.ray v i d j≠p
  · exact one b d ne h
  push Not at h
  obtain ⟨j,_,h⟩:=h
  rw [cross_comm]
  refine one d b ne.symm (fun k kn hk=>kn (g.ray_inj v i b ?_))
  rw [g.incident v i ne (hk.trans h.symm),ray_at]
def vertexWidth (d H:ℕ):=(g.R^2*(d+g.n*g.R^2)+1)*H
def Tested {K:Type} (F:ℕ→K → g.Row→ℝ) (y:g.Panel) :=
  ∀ t,t<g.R → ∀ b u k,
    (g.exhibit y t b u).eval (F t k)=(g.dense t).eval (F t k)
lemma panel {H B} (can:g.Can B H)
    {K:Type} [Fintype K] (F:ℕ→K → g.Row→ℝ) :
    ∃ y:g.Panel,
      g.Diagonal y∧g.Tested F y ∧
      ∀ v,g.Cert B (g.vertexWidth (Fintype.card K) H) (y v):=by
  let cert:=g.Cert B (g.vertexWidth (Fintype.card K) H)
  suffices ∀ s:Finset g.V, ∃ y:g.Panel,
      g.Diagonal y∧g.Tested F y ∧
      (∀ v∈s,cert (y v))∧(∀ v∉s,y v=g.x) from
    let ⟨_,d,t,c,_⟩:=this univ
    ⟨_,d,t,fun v=>c v (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _=>g.x, ?_,fun _ _ _ _ _=>rfl,by simp,fun _ _=>rfl⟩
    intro t ht v i b d ne
    unfold cross
    unfold err sight q;simp
  | @insert p s hp ih =>
    obtain ⟨y,diag,test,c,pre⟩:=ih
    obtain ⟨z,off,a,k⟩:=g.install can (fun t b u (j:K ⊕ g.I×g.S) =>
      j.elim (F t) (fun id=>g.polar y t b u id.1 id.2)) y p (pre p hp)
    rw [Fintype.card_sum,Fintype.card_prod,card_S] at a
    refine ⟨z,g.polar_step y z p off diag
      (fun t ht b u i d=>k t ht b u (.inr (i,d))),
      fun t ht b u j=>(k t ht b u (.inl j)).trans (test t ht b u j), ?_,?_⟩
    · intro v hv
      obtain rfl|h:=mem_insert.mp hv
      · exact a
      · rw [off _ (by rintro rfl;contradiction)]
        exact c v h
    · intro v hv
      simp only [mem_insert,not_or] at hv
      rw [off v hv.1,pre v hv.2]
end Game
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Game
variable (g:Game)
lemma Rpos:0<(g.R:ℝ):=by exact_mod_cast (show 0<g.R by have:=g.ok.two;omega)
variable (y:g.Panel)
lemma err_bound (t v i b c):(g.err y t v i b c)^2≤1:=by
  rw [← sq_abs,← one_pow 2]
  apply pow_le_pow_left₀ (abs_nonneg _)
  unfold err
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (g.Q_nonneg ..)).trans (g.Q_le ..),
    (sub_le_self _ (g.Q_nonneg ..)).trans (g.Q_le ..)⟩
def offset (t v i c):=(fair g.S).eval (fun b=>g.err y t v i b c)
lemma variance (h:g.Diagonal y) {t} (ht:t<g.R) (v i) :
    (y v t i).eval (fun c=>g.offset y t v i c^2)≤1/(g.R:ℝ)^2:=by
  have eq c:g.offset y t v i c^2 =
      (fair g.S).eval (fun b=>(fair g.S).eval
        (fun d=>g.err y t v i b c*g.err y t v i d c)):=by
    simp only [FMeasure.eval_mul,eval_mul_right,offset,pow_two]
  simp_rw [eq]
  rw [FMeasure.eval_comm]
  refine eval_le _ (fun b => ?_)
  rw [FMeasure.eval_comm,eval_fair]
  change (∑ d,g.cross y t v i b d)/_≤_
  rw [card_S,Nat.cast_pow,sum_eq_single b]
  · exact div_le_div_of_nonneg_right (eval_le _ (fun c=>by
      simpa only [pow_two] using g.err_bound y t v i b c)) (sq_nonneg _)
  · exact fun _ _ hd=>h t ht v i _ _ hd.symm
  · simp
variable {w:g.Cost}
lemma error (h:g.Diagonal y) {t} (ht:t<g.R) (v i)
    (hw:g.Box w) :
    (y v t i).eval (fun c=>g.offset y t v i c*w i c)≤g.M/g.R:=by
  apply le_of_sq_le_sq _ (div_nonneg g.Mpos.le g.Rpos.le)
  refine ((y v t i).cs _ _).trans ?_
  rw [div_pow,div_eq_inv_mul,← one_div]
  exact mul_le_mul (g.variance y h ht v i)
    (eval_le _ (fun c=>pow_le_pow_left₀ (zero_le_one.trans (hw i c).1) (hw i c).2 _))
    ((y v t i).nonneg (fun _=>sq_nonneg _)) (by positivity)
def pool (t:ℕ):g.Plan :=
  (fair g.S).bind (fun b=>(fair g.V).bind (g.exhibit y t b))
lemma eval_pool t f:(g.pool y t).eval f =
    (fair g.S).eval (fun b=>(fair g.V).eval (fun u=>(g.exhibit y t b u).eval f)):=rfl
private def cell (w:g.Cost) t i v b :=
  (y v t i).eval fun c=>g.Q (g.sight y t b (g.through v i b)) i c*w i c
private lemma incur_pool t (w:g.Cost) :
    (g.pool y t).eval (g.incur w) =
      (fair g.V).eval (fun v => ∑ i,(fair g.S).eval (g.cell y w t i v)):=by
  rw [eval_pool]
  simp only [exhibit,incur_joint,FMeasure.eval_sum]
  refine sum_congr rfl fun i _ => ?_
  conv=>rhs;rw [FMeasure.eval_comm]
  refine (fair g.S).congr fun b _ => ?_
  rw [fair_perm _ (g.visit b i).symm]
  refine (fair g.V).congr fun v _ => ?_
  have:g.sight y t b ((g.visit b i).symm v) i=y v t i:=by
    unfold sight line;rw [Equiv.apply_symm_apply]
  rw [this];rfl
private lemma cell_le (h:g.Diagonal y) {t} (ht:t<g.R) (i v)
    (hw:g.Box w) :
    (fair g.S).eval (g.cell y w t i v) ≤
      (y v t i).eval (fun c=>g.q t i c*w i c)+g.M/g.R:=by
  have:=g.error y h ht v i hw
  simp only [offset,err,FMeasure.eval_sub,FProb.eval_const,sub_mul] at this
  unfold cell
  rw [FMeasure.eval_comm]
  simp only [eval_mul_right]
  exact (sub_le_iff_le_add'.mp this)
lemma exposure (h:g.Diagonal y)
    (hw:g.Box w) {B} (hb:∀ v,g.bill (y v) w≤g.R*B) :
    ∑ t∈range g.R,(g.pool y t).eval (g.incur w)≤g.R*B+g.n*g.M:=by
  simp_rw [incur_pool]
  rw [← (fair g.V).eval_sum _ (fun v t => ∑ i,(fair g.S).eval (g.cell y w t i v))]
  refine eval_le _ (fun v => ?_)
  refine (sum_le_sum (fun t ht=>sum_le_sum (fun i _ =>
    g.cell_le y h (mem_range.mp ht) i v hw))).trans ?_
  simp only [sum_add_distrib,sum_const,card_range,card_univ,nsmul_eq_mul]
  apply add_le_add (hb v)
  rw [mul_left_comm,mul_div_cancel₀ _ g.Rpos.ne']
end Game
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Game
variable (g:Game)
private def entry (i:g.I) (c:g.C) (a:g.Row) :=
  if a i=c then g.hit i a else 0
private lemma formula (s:Finset g.C) (P:g.Plan)
    (h:∀ a∈P.supp, ∀ i,a i∈s)
    (w:g.Cost) :
    P.eval (g.incur w) =
      ∑ i, ∑ c∈s,P.eval (g.entry i c)*w i c:=by
  have e:P.eval (g.incur w) =
      P.eval (fun a => ∑ i, ∑ c∈s,g.entry i c a*w i c):=by
    refine P.congr fun a ha=>sum_congr rfl (fun i _ => ?_)
    simp [entry,h a ha]
  rw [e]
  simp only [FMeasure.eval_sum,eval_mul_right]
variable {K:Type} [Fintype K]
lemma scatter (F:K → g.Row→ℝ)
    (P:g.Plan) (s:Finset g.C)
    (h:∀ a∈P.supp, ∀ i,a i∈s) :
    ∃ D:g.Plan,
      D.supp.card≤Fintype.card K+g.n*s.card+1 ∧
      (∀ k,D.eval (F k)=P.eval (F k)) ∧
      ∀ w,D.eval (g.incur w)=P.eval (g.incur w):=by
  obtain ⟨D,sub,num,e⟩:=thin P (fun k:K ⊕ (g.I×s) =>
    k.elim F (fun p=>g.entry p.1 p.2))
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe] at num
  refine ⟨D,num,fun k=>e (.inl k),fun w => ?_⟩
  rw [g.formula s D (fun a ha=>h a (sub ha)),g.formula s P h]
  exact sum_congr rfl fun i _=>sum_congr rfl fun c hc =>
    congrArg (· * w i c) (e (.inr (i,⟨c,hc⟩)))
def keys (y:g.Panel) (t:ℕ):Finset g.C :=
  univ.biUnion fun vi:g.V×g.I=>(y vi.1 t vi.2).supp
lemma keys_pool (y:g.Panel) t :
    ∀ a∈(g.pool y t).supp, ∀ i,a i∈g.keys y t:=by
  refine on_supp _ fun f hf => ?_
  rw [eval_pool, ← (fair g.S).eval_zero]
  refine (fair g.S).congr fun b _ => ?_
  rw [← (fair g.V).eval_zero]
  refine (fair g.V).congr fun u _ => ?_
  rw [← (g.exhibit y t b u).eval_zero]
  exact (g.exhibit y t b u).congr fun a ha=>hf a fun i=>mem_biUnion.mpr
    ⟨(g.line b u i,i),mem_univ _,supported (g.sight y t b u) i a ha⟩
lemma card_keys {B N} {y:g.Panel} (h:∀ v,g.Cert B N (y v))
    {t} (ht:t<g.R) :
    (g.keys y t).card≤(g.R^6*g.n)*N:=by
  unfold n
  rw [← card_V, ← Fintype.card_prod, ← card_univ]
  exact card_biUnion_le_card_mul _ _ _ (fun vi _=>(h vi.1).1 _ ht vi.2)
omit [Fintype K] in
lemma tested_pool {F:ℕ→K → g.Row→ℝ} {y:g.Panel} (h:g.Tested F y)
    {t} (ht:t<g.R) (k) :
    (g.pool y t).eval (F t k)=(g.dense t).eval (F t k):=by
  rw [eval_pool]
  simp [h t ht]
def rowWidth (d H:ℕ) :=
  d+g.n*(g.R^6*g.n*g.vertexWidth d H)+1
def docketWidth (d H:ℕ) :=
  g.R^6*g.vertexWidth d H+g.R*g.rowWidth d H
lemma present {B H} (can:g.Can B H) (F:ℕ→K → g.Row→ℝ) :
    ∃ D:ℕ → g.Plan,
      (∀ t,t<g.R→(D t).supp.card≤g.rowWidth (Fintype.card K) H) ∧
      (∀ t,t<g.R → ∀ k,(D t).eval (F t k)=(g.dense t).eval (F t k)) ∧
      ∃ d:Finset g.Row,
        d.card≤g.docketWidth (Fintype.card K) H ∧
        ∀ w,g.Box w→(∀ a∈d,g.Claim w a) →
          (1+g.e) * ∑ t∈range g.R,(D t).eval (g.rival w)≤g.R*B+g.n*g.M:=by
  obtain ⟨y,diag,test,c⟩:=g.panel can F
  choose d sd low using fun v=>(c v).2
  choose D size f e using fun t=>g.scatter (F t) _ _ (g.keys_pool y t)
  have width t (ht:t<g.R) :
      (D t).supp.card≤g.rowWidth (Fintype.card K) H:=by
    refine (size t).trans ?_
    unfold rowWidth
    gcongr
    exact g.card_keys c ht
  refine ⟨D,width,fun t ht k=>(f t k).trans (g.tested_pool test ht k),
    univ.biUnion d ∪ (range g.R).biUnion (fun t=>(D t).supp),?_,?_⟩
  · refine (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
    · rw [← card_V, ← card_univ]
      exact card_biUnion_le_card_mul _ _ _ (fun v _=>sd v)
    · simpa using card_biUnion_le_card_mul _ _ _ (fun t ht=>width t (mem_range.mp ht))
  intro w hw hd
  refine le_trans ?_ (g.exposure y diag hw (fun v =>
    low v w hw fun a ha=>hd a
      (mem_union_left _ (mem_biUnion.mpr ⟨v,mem_univ _,ha⟩))))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [← e, ← FMeasure.eval_mul]
  exact (D t).mono_on fun a ha=>hd a
    (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,ha⟩))
end Game
end Particle
end EllipticRank
end NumberTheory
end OAI
end
section
section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth HMeasure Transfer Lift Filter
variable {G:Scale} {f:(fixed ℕ)→G.R}
private lemma step_bound {n:Hy ℕ} (i:HFin n):hval i<n∧hval i+1≤n:=by
  obtain ⟨j,N,a⟩:=exists_rep_hy n
  obtain ⟨r,Y,h⟩:=(rep_hfin a).exists_rep i
  have b:=a.reidx r
  have m:=rep_hval b h
  exact ⟨(plt m b).mpr (Eventually.of_forall fun k=>(Y k).isLt),
    (ple (pa m (po _)) b).mpr (Eventually.of_forall fun k=>(Y k).isLt)⟩
private lemma step_sum {n:Hy ℕ} (g:Arr (fixed ℕ) (fixed ℝ)) :
    hsum (fun i:HFin n=>g (hval i+1) - g (hval i))=g n - g 0:=by
  obtain ⟨j,N,a⟩:=exists_rep_hy n
  obtain ⟨v,F,b⟩:=(rep_arr (tr_std (j:=j) _ ℕ) (tr_std _ ℝ)).exists_rep g
  replace a:=a.reidx v
  have z:=rep_hfin a
  have h:=HFinset.rep_allS z (inferInstance:HFinite (HFin n)).out (fun _=>inferInstance)
  have r:=rep_heval z (rep_count z h) (fun i:HFin n=>g (hval i+1) - g (hval i))
    (fun t (i:Fin (N (v t)))=>F t (i.val+1) - F t i.val) (by
      intro i u y k
      have w:=rep_hval (a.reidx u) k
      exact ps (rep_ieval (tr_std _ ℕ) (tr_std _ ℝ) (b.reidx u) (pa w (po _)))
        (rep_ieval (tr_std _ ℕ) (tr_std _ ℝ) (b.reidx u) w))
  refine (r.eq_iff (ps (rep_ieval (tr_std _ ℕ) (tr_std _ ℝ) b a)
    (rep_ieval (tr_std _ ℕ) (tr_std _ ℝ) b (pz _)))).mpr (Eventually.of_forall fun t => ?_)
  rw [FMeasure.eval_count, ← Finset.sum_range_sub]
  convert! Fin.sum_univ_eq_sum_range (fun i=>F t (i+1) - F t i) (N (v t))
lemma Legal.sum_step (hf:Legal f) (n:(fixed ℕ)) [G.Small (HFin n)] :
    Scale.sum (fun i:HFin n=>f (hval i+1) - f (hval i))=f n - f 0:=by
  have hn:=(testable_iff_card _).mp (Scale.Small.testable G (HFin n))
  rw [hcard_hFin] at hn
  obtain ⟨g,h,e⟩:=hf.liftNat hn
  have u (i:Hy ℕ) (l:i≤n):G.res (g i)=f i:=by rw [e,min_eq_left l]
  have z:0≤n:=by
    obtain ⟨j,N,a⟩:=exists_rep_hy n
    exact (ple (pz _) a).mpr (Eventually.of_forall fun _=>Nat.zero_le _)
  let D:=fun i:HFin n=>g (hval i+1) - g (hval i)
  have d:Legal D:=by
    refine legal_fun fun I x hx => ?_
    have q:=legal_hval.map hx
    exact plot_map₂ (· - ·)
      ((legal_ieval_const g).map (plot_map₂ (· + ·) q (legal_auto (1:Hy ℕ) I))) ((legal_ieval_const g).map q)
  have c:(fun i:HFin n=>f (hval i+1) - f (hval i))=fun i=>G.res (D i):=by
    funext i
    unfold D
    rw [Scale.res_sub (h _) (h _),u _ (step_bound i).2,u _ (step_bound i).1.le]
  rw [c,Scale.sum_res d (fun _=>(h _).sub (h _))]
  unfold D
  rw [step_sum,Scale.res_sub (h _) (h _),u _ le_rfl,u _ z]
lemma Legal.ascend (hf:Legal f) {n:(fixed ℕ)} (hn:G.Mod n)
    (h:∀ i<n,f i≤f (i+1)) :
    f 0≤f n:=by
  have:=Scale.small_hFin hn
  rw [← sub_nonneg, ← hf.sum_step]
  refine Scale.sum_nonneg (I:=HFin n) (legal_fun fun I _ hi => ?_) ?_
  · have a:=legal_hval.map hi
    exact (Scale.legal_sub.map (hf.map (plot_map₂ (· + ·) a (legal_auto (1:Hy ℕ) I)))).app (hf.map a)
  intro i
  exact sub_nonneg.mpr (h (hval i) (step_bound i).1)
lemma Legal.descend (hf:Legal f) {n:(fixed ℕ)} (hn:G.Mod n)
    (h:∀ i<n,f (i+1)≤f i) :
    f n≤f 0 :=
  neg_le_neg_iff.mp (Legal.ascend (f:=fun i => -f i)
    (legal_fun fun _ _ hi=>Scale.legal_neg.map (hf.map hi)) hn (fun i hi=>neg_le_neg (h i hi)))
end OAI.NumberTheory.RankCircuits.NSA
end
end
section
section
namespace OAI.NumberTheory.RankCircuits.NSA.Tiny
universe u v w
open ShelfModel Transfer Transfer.Prog
lemma zc {b:Stage} {p:Prop} (h:∀ j,Need j b p):p:=doneClose b p h
lemma zb {j:Stage} {p:Prop} (h:p):Need j .first p:=doneBase j p h
lemma zf {j:Stage} {p:Prop} {q:Sample→Prop} (t:Tr j p q) (h:∀ i,q i):p:=finish (j:=j) p q t h
lemma zd {j:Stage} {b:Stage} {p:Prop} {I:Obj.{u}} (x:I) {a:Sample→Type u} (t:Rep j I a) (f:∀ (r:Reidx j) (y:∀ i,a (r i)),Rep r.stage x y→Need r.stage b p):Need j b p:=discharge (j:=j) b p I x a t f
lemma zx {j:Stage} {b:Stage} {p:Prop} {I:Obj.{u}} (x:I) {a:Type u} (t:Rep j I (fun _=>a)) (f:∀ (y:Sample→a),Rep j x y→Need j b p):Need j (charge b I x) p:=dischargeFixed (j:=j) b p I x a t f
lemma zp {j:Stage} {b:Stage} {p q:Prop} (h:q) {a:Sample→Prop} (t:Tr j q a) (f:∀ (r:Reidx j),(∀ i,a (r i))→Need r.stage b p):Need j b p:=dischargeProof (j:=j) b p q h a t f
lemma ze {j:Stage} {I:Obj.{u}} {a:Sample→Type u} {x y:I} {x' y':∀ i,a i} (h:Rep j x x') (g:Rep j y y'):Tr j (x=y) (fun i=>x' i=y' i):=tr_eq (j:=j) I a x y x' y' h g
lemma zl {j:Stage} {I:Obj.{u}} {a:Sample→Type u} {p:I→Prop} {q:∀ i,a i→Prop} (h:Rep j I a) (f:∀ (x:I) (r:Reidx j) (y:∀ i,a (r i)),Rep r.stage x y→Tr r.stage (p x) (fun i=>q (r i) (y i))):Tr j (∀ x,p x) (fun i=>∀ y,q i y):=tr_all (j:=j) I a p q h f
lemma zw {j:Stage} {I:Obj.{u}} {a:Sample→Type u} {p:I→Prop} {q:∀ i,a i→Prop} (h:Rep j I a) (f:∀ (x:I) (r:Reidx j) (y:∀ i,a (r i)),Rep r.stage x y→Tr r.stage (p x) (fun i=>q (r i) (y i))):Tr j (∃ x,p x) (fun i=>∃ y,q i y):=tr_ex (j:=j) I a p q h f
lemma zy {j:Stage} {p:Prop} {q:Sample→Prop} (h:Tr j p q):Tr j (Fact p) q:=tr_fact (j:=j) p q h
lemma zi {j:Stage} {p q:Prop} {p' q':Sample→Prop} (h:Tr j p p') (g:Tr j q q'):Tr j (p↔q) (fun i=>p' i↔q' i):=tr_iff (j:=j) p q p' q' h g
lemma zh {j:Stage} {p q:Prop} {p' q':Sample→Prop} (h:Tr j p p') (g:Tr j q q'):Tr j (p→q) (fun i=>p' i→q' i):=tr_arrow (j:=j) p q p' q' h g
lemma zu {j:Stage} {p:Prop} {q:Sample→Prop} {b:p→Prop} {c:∀ i,q i→Prop} (h:Tr j p q) (f:∀ (x:p) (r:Reidx j) (y:∀ i,q (r i)),Tr r.stage (b x) (fun i=>c (r i) (y i))):Tr j (∀ x,b x) (fun i=>∀ y,c i y):=tr_imp (j:=j) p q b c h f
lemma za {j:Stage} {p q:Prop} {p' q':Sample→Prop} (h:Tr j p p') (g:Tr j q q'):Tr j (p∧q) (fun i=>p' i∧q' i):=tr_and (j:=j) p q p' q' h g
lemma zo {j:Stage} {p q:Prop} {p' q':Sample→Prop} (h:Tr j p p') (g:Tr j q q'):Tr j (p∨q) (fun i=>p' i∨q' i):=tr_or (j:=j) p q p' q' h g
lemma zn {j:Stage} {p:Prop} {p':Sample→Prop} (h:Tr j p p'):Tr j (¬ p) (fun i=>¬ p' i):=tr_not (j:=j) p p' h
lemma zj {j:Stage} {I:Obj.{u}} {a:Sample→Type u} (h:Rep j I a):Tr j (Nonempty I) (fun i=>Nonempty (a i)):=tr_nonempty (j:=j) I a h
lemma zs {j:Stage} {α:Type u} (x:α):Rep j (std x) (fun _=>x):=tr_std (j:=j) α x
lemma zr {j:Stage} {Γ:Type u} {α:Γ→Type v} {f:∀ s,α s} {e:Env Γ} {I:Obj.{v}} {h:Fits Γ α f e I} {s:Sample→Γ} (t:Models j e s):Rep j (read Γ α f e I h) (fun i=>f (s i)):=rep_read (j:=j) Γ α f e I h s t
lemma zt {j:Stage} {Γ:Type u} {F:Γ→Type v} {e:Env Γ} {s:Sample→Γ} (t:Models j e s):Rep j (readType Γ F e) (fun i=>F (s i)):=rep_readType (j:=j) Γ F e s t
lemma zq {j:Stage} {Γ:Type u} {F:Γ→Prop} {e:Env Γ} {s:Sample→Γ} (t:Models j e s):Tr j (readProp Γ F e) (fun i=>F (s i)):=tr_readProp (j:=j) Γ F e s t
lemma zm {j:Stage} {Γ:Type u} {α:Γ→Type v} {I:Obj.{v}} {e:Env Γ} {x:I} {s:Sample→Γ} {y:∀ i,α (s i)} (t:Models j e s) (h:Rep j x y):Models j (push Γ α I e x) (fun i=>⟨s i,y i⟩):=models_push (j:=j) Γ α I e x s y t h
lemma zv {j:Stage} {Γ:Type u} {P:Γ→Prop} {p:Prop} {e:Env Γ} {x:p} {s:Sample→Γ} {y:∀ i,P (s i)} (t:Models j e s):Models j (assumeProof Γ P p e x) (fun i=>⟨s i,y i⟩):=models_assumeProof (j:=j) Γ P p e x s y t
lemma zk {j:Stage}:Models j empty (fun _=>()):=models_empty (j:=j)
lemma zg {j:Stage} {Γ:Type u} {α:Γ→Type v} {f:∀ s,α s} {e:Env Γ} {I:Obj.{v}} {s:Sample→Γ} (t:Models j e s) (ti:Rep j I (fun i=>α (s i))):Fits Γ α f e I:=fits (j:=j) Γ α f e I s t ti
end OAI.NumberTheory.RankCircuits.NSA.Tiny
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
namespace FiniteEnum
section
variable {A:Type*} (s:Finset A)
abbrev Seq:=Fin s.card
def equiv:Seq s ≃ s:=s.equivFin.symm
def emb:Seq s ↪ A:=⟨fun i=>equiv s i,Subtype.val_injective.comp (equiv s).injective⟩
lemma emb_mem (i):emb s i∈s:=(equiv s i).2
lemma hits {a} (h:a∈s):∃ i,emb s i=a :=
  ⟨(equiv s).symm ⟨a,h⟩,by simp [emb]⟩
end
variable {I:Obj} (s:HFinset I)
def idx:Obj.{0}:=(readType ((ρ:(_:PUnit.{1})×Type _)×Finset ρ.2) (fun ρ=>Seq ρ.2) (push _ (fun ρ=>Finset ρ.2) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (s)))
def atIdx:(Arr (idx s) I):=(Prog.read ((ρ:(_:PUnit.{1})×Type _)×Finset ρ.2) (fun ρ=>Seq ρ.2→ρ.1.2) (fun ρ i=>(emb ρ.2) i) (push _ (fun ρ=>Finset ρ.2) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (s)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (s) (rep_hFinset w2) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (rep_arr (zt (zm (zm zk (w2.reidx w3)) w5)) (w2.reidx w3)))))))))))
instance:HFinite (idx s):=by (suffices q7:∀ {I:Type _} (s:Finset I),Finite (Seq s) by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (s) (rep_hFinset w2) (fun w3 w4 w5=>(zb (zf (zy (rep_finite (zt (zm (zm zk (w2.reidx w3)) w5)))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I s;infer_instance
instance (G:Scale) [G.Light s]:G.Small (idx s):=by
  have e:hcard (idx s)=HFinset.card s:=by (suffices q7:∀ {I:Type _} (s:Finset I),Nat.card (Seq s)=s.card by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (s) (rep_hFinset w2) (fun w3 w4 w5=>(zb (zf (ze (rep_hcard (zt (zm (zm zk (w2.reidx w3)) w5))) (by exact zr (zm (zm zk (w2.reidx w3)) w5))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro I s;simp [Seq]
  exact ⟨inferInstance,e.symm ▸ G.light_mod s⟩
lemma inj:Function.Injective (atIdx s):=by
  intro i j;(suffices q7:∀ {I:Type _} (s:Finset I) ⦃i j:Seq s⦄, (fun i=>(emb s) i) i=(fun i=>(emb s) i) j→i=j by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (s) (rep_hFinset w2) (fun w3 w4 w5=>(zd (i) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zd (j) (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (fun w9 w10 w11=>(zb (zf (zh (ze (rep_ieval (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))) (((w2.reidx w3).reidx w6).reidx w9) (by exact zr (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))) (w8.reidx w9)) (rep_ieval (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))) (((w2.reidx w3).reidx w6).reidx w9) (by exact zr (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))) w11)) (ze (w8.reidx w9) w11)) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w12)) ((fun i=>w4 (w6.run i)) (w9.run w12)) (w7 (w9.run w12)) (w10 w12))))))))))))))));intro I s i j;exact fun h=>(emb s).injective h
lemma mem (i):atIdx s i∈s:=by (suffices q7:∀ {I:Type _} (s:Finset I) (i:Seq s),(fun i=>(emb s) i) i∈s by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (s) (rep_hFinset w2) (fun w3 w4 w5=>(zd (i) (zt (zm (zm zk (w2.reidx w3)) w5)) (fun w6 w7 w8=>(zb (zf (zq (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) (rep_ieval (zt (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) ((w2.reidx w3).reidx w6) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) w8))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro I s i;exact emb_mem ..
lemma cover {a} (h:a∈s):∃ i,atIdx s i=a:=by (suffices q7:∀ {I:Type _} (s:Finset I) {a:I},a∈s → ∃ i,(fun i=>(emb s) i) i=a by exact (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (s) (rep_hFinset w2) (fun w3 w4 w5=>(zd (a) (w2.reidx w3) (fun w6 w7 w8=>(zp (h) (zq (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10=>(zb (zf (zw (zt (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9))) (fun w11 w12 w13 w14=>(ze (rep_ieval (zt (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12))) ((((w2.reidx w3).reidx w6).reidx w9).reidx w12) (by exact zr (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12))) w14) ((w8.reidx w9).reidx w12)))) (fun w11=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w11)) ((fun i=>w4 (w6.run i)) (w9.run w11)) (w7 (w9.run w11)) (w10 w11))))))))))))))));intro I s a h;exact hits s h
end FiniteEnum
end Engine
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.NSA.Dense
open Growth
private def trajectory {X S:Type} (next:X→S→X) (x:X)
    {n:ℕ} (s:Fin n→S):ℕ→X
  | 0=>x
  | i+1 =>
    if h:i<n then next (trajectory next x s i) (s ⟨i,h⟩) else x
private lemma change {X S:Type} (next:X→S→X) (x:X)
    {n:ℕ} (s:Fin n→S) (i:ℕ) (hi:i<n) (a:S) :
    ∃ s':Fin n→S,
      trajectory next x s' (i+1)=next (trajectory next x s i) a:=by
  let s':=Function.update s ⟨i,hi⟩ a
  have agree {j} (hj:j ≤ i):trajectory next x s' j=trajectory next x s j:=by
    induction j with
    | zero=>rfl
    | succ j ih =>
      have h:j<n:=by omega
      have e:s' ⟨j,h⟩=s ⟨j,h⟩:=Function.update_of_ne (by simp;omega) ..
      rw [trajectory,dite_eq_left h,ih (by omega),e]
      symm;rw [trajectory,dite_eq_left h]
  exact ⟨s',by rw [trajectory,dite_eq_left hi,agree];simp [s'];rfl⟩
variable {G:Scale} {X S:Obj.{0}}
private def walk (next:Arr X (Arr S X)) (x:X)
    {n:(fixed ℕ)} (s:(Arr (HFin n) S)) (j:(fixed ℕ)):X :=
  (Prog.read ((_:(ρ:(_:(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2→ρ.2→ρ.1.2))×ρ.1.1.2)×ℕ)×(Fin ρ.2→ρ.1.1.1.2))×ℕ) (fun ρ=>ρ.1.1.1.1.1.1.2) (fun ρ=>trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Fin ρ.2→ρ.1.1.1.2) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ρ.1.1.2) _ (push _ (fun ρ=>ρ.1.2→ρ.2→ρ.1.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Type) _ Prog.empty (X)) (S)) (next)) (x)) (n)) (s)) (j)) _ (zc (fun w0=>(zx (X) (zs (Type)) (fun w1 w2=>(zx (S) (zs (Type)) (fun w3 w4=>(zd (next) (rep_arr w2 (rep_arr w4 w2)) (fun w5 w6 w7=>(zd (x) (w2.reidx w5) (fun w8 w9 w10=>(zx (n) (zs (ℕ)) (fun w11 w12=>(zd (s) (rep_arr (rep_hfin w12) ((w4.reidx w5).reidx w8)) (fun w13 w14 w15=>(zx (j) (zs (ℕ)) (fun w16 w17=>(zb (zg (zm (zm (zm (zm (zm (zm (zm zk (((w2.reidx w5).reidx w8).reidx w13)) (((w4.reidx w5).reidx w8).reidx w13)) ((w7.reidx w8).reidx w13)) (w10.reidx w13)) (w12.reidx w13)) w15) w17) (((w2.reidx w5).reidx w8).reidx w13))))))))))))))))))))
lemma descend (n:(fixed ℕ)) [Testable (HFin (n+1))] [Testable ((Arr (HFin n) S))] [e:Nonempty S]
    (next:Arr X (Arr S X)) (grade:X→(fixed ℕ)) (ok:X→Prop)
    (merit:∀ x:X,ok x→G.R)
    (step:∀ y hy,0 < merit y hy →
      ∃ s, ∃ hy',grade (next y s)<grade y∧merit y hy < merit (next y s) hy')
    (x:X) (hx:ok x) (gn:grade x≤n)
    (lg:Legal grade:=by assumption) (lo:Legal ok:=by assumption) (lm:Legal merit:=by assumption) :
    merit x hx≤0:=by
  classical
  by_contra! mx
  let I:=(ProdObj (HFin (n+1)) (((Arr (HFin n) S))))
  let w (p:I):=walk next x (isnd p) (hval (ifst p))
  let f (p:I) :=
    if h:ok (w p)∧grade (w p)+hval (ifst p)≤n then merit (w p) h.1 else 0
  obtain ⟨r,rz,wr⟩:∃ p:I,hval (ifst p)=0∧w p=x:=by
    unfold w
    (suffices q7:∀ {S:Type} [e:Nonempty S] (n:ℕ) {X:Type} (next:X→S→X) (x:X), ∃ (p:Fin (n+1)×(Fin n→S)),(p.1.val)=0∧trajectory next x p.2 (p.1.val)=x by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zp (e) (zj w2) (fun w3 w4=>(zx (n) (zs (ℕ)) (fun w5 w6=>(zx (X) (zs (Type)) (fun w7 w8=>(zd (next) (rep_arr w8 (rep_arr (w2.reidx w3) w8)) (fun w9 w10 w11=>(zd (x) (w8.reidx w9) (fun w12 w13 w14=>(zb (zf (zw (rep_prod (rep_hfin (pa ((w6.reidx w9).reidx w12) (zs (1)))) (rep_arr (rep_hfin ((w6.reidx w9).reidx w12)) (((w2.reidx w3).reidx w9).reidx w12))) (fun w15 w16 w17 w18=>(za (ze (rep_hval (pa (((w6.reidx w9).reidx w12).reidx w16) (zs (1))) (rep_ifst (rep_hfin (pa (((w6.reidx w9).reidx w12).reidx w16) (zs (1)))) (rep_arr (rep_hfin (((w6.reidx w9).reidx w12).reidx w16)) ((((w2.reidx w3).reidx w9).reidx w12).reidx w16)) w18)) (zs (0))) (ze (by exact rep_read ((_:(ρ:(_:(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2→ρ.2→ρ.1.2))×ρ.1.1.2)×ℕ)×(Fin ρ.2→ρ.1.1.1.2))×ℕ) (fun ρ=>ρ.1.1.1.1.1.1.2) (fun ρ=>trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ _ _ _ (zm (zm (zm (zm (zm (zm (zm zk (((w8.reidx w9).reidx w12).reidx w16)) ((((w2.reidx w3).reidx w9).reidx w12).reidx w16)) ((w11.reidx w12).reidx w16)) (w14.reidx w16)) (((w6.reidx w9).reidx w12).reidx w16)) (rep_isnd (rep_hfin (pa (((w6.reidx w9).reidx w12).reidx w16) (zs (1)))) (rep_arr (rep_hfin (((w6.reidx w9).reidx w12).reidx w16)) ((((w2.reidx w3).reidx w9).reidx w12).reidx w16)) w18)) (rep_hval (pa (((w6.reidx w9).reidx w12).reidx w16) (zs (1))) (rep_ifst (rep_hfin (pa (((w6.reidx w9).reidx w12).reidx w16) (zs (1)))) (rep_arr (rep_hfin (((w6.reidx w9).reidx w12).reidx w16)) ((((w2.reidx w3).reidx w9).reidx w12).reidx w16)) w18)))) (w14.reidx w16))))) (fun w15=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w9.run i)) (w12.run w15)) ((fun i=>w4 (w9.run i)) (w12.run w15)) ((fun i=>w5 (w9.run i)) (w12.run w15)) ((fun i=>w7 (w9.run i)) (w12.run w15)) (w10 (w12.run w15)) (w13 w15))))))))))))))))))));intro S e n X next x
    exact ⟨(0,fun _=>e.some),rfl,rfl⟩
  have:Nonempty I:=⟨r⟩
  obtain ⟨p,hp⟩:=Legal.exists_max (f:=f) (by unfold f w;exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_dite (Plot.app (Plot.app (legal_and w1) (Plot.app (lo w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4)))))))) (Plot.app (legal_truth _) (Lift.plot_map₂ (· ≤ ·) (Lift.plot_map₂ (· + ·) (Plot.app (lg w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))) (legal_auto n w1)))) (plot_fun (fun w5 w6 w7 _=>(Plot.app (Plot.app (lm w5) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Plot.app (Plot.asLegal w4 w5) (Plot.app (legal_ieval_const w6 w5) (plot_id w5)))))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Plot.app (Plot.asLegal w4 w5) (Plot.app (legal_ieval_const w6 w5) (plot_id w5)))))))))) (plot_proof _)))) (plot_fun (fun w5 w6 w7 _=>(legal_auto _ w5))))))))
  have pf:0<f p:=lt_of_lt_of_le (by simpa [f,wr,rz,hx,gn] using mx) (hp r)
  unfold f at pf
  split at pf
  · rename_i okp
    obtain ⟨s,oky,lt,gt⟩:=step _ _ pf
    have hy:=okp.2
    have ht:hval (ifst p)<n ∧
        grade (next (w p) s)+(hval (ifst p)+1)≤n:=by
      (suffices q7:∀ (capture n:ℕ) {S:Type} (p:Fin (n+1)×(Fin n→S)),capture+(p.1.val)≤n → ∀ capture_1<capture,(p.1.val)<n∧capture_1+((p.1.val)+1)≤n by exact (zc (fun w0=>(dischargeFixed _ _ _ (grade (w p)) _ (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zx (S) (zs (Type)) (fun w5 w6=>(zd (p) (rep_prod (rep_hfin (pa w4 (zs (1)))) (rep_arr (rep_hfin w4) w6)) (fun w7 w8 w9=>(zp (hy) (ple (pa (w2.reidx w7) (rep_hval (pa (w4.reidx w7) (zs (1))) (rep_ifst (rep_hfin (pa (w4.reidx w7) (zs (1)))) (rep_arr (rep_hfin (w4.reidx w7)) (w6.reidx w7)) w9))) (w4.reidx w7)) (fun w10 w11=>(dischargeFixed _ _ _ (grade (ieval (ieval next (w p)) s)) _ (zs (ℕ)) (fun w12 w13=>(zp (lt) (plt w13 ((w2.reidx w7).reidx w10)) (fun w14 w15=>(zb (zf (za (plt (rep_hval (pa (((w4.reidx w7).reidx w10).reidx w14) (zs (1))) (rep_ifst (rep_hfin (pa (((w4.reidx w7).reidx w10).reidx w14) (zs (1)))) (rep_arr (rep_hfin (((w4.reidx w7).reidx w10).reidx w14)) (((w6.reidx w7).reidx w10).reidx w14)) ((w9.reidx w10).reidx w14))) (((w4.reidx w7).reidx w10).reidx w14)) (ple (pa (w13.reidx w14) (pa (rep_hval (pa (((w4.reidx w7).reidx w10).reidx w14) (zs (1))) (rep_ifst (rep_hfin (pa (((w4.reidx w7).reidx w10).reidx w14) (zs (1)))) (rep_arr (rep_hfin (((w4.reidx w7).reidx w10).reidx w14)) (((w6.reidx w7).reidx w10).reidx w14)) ((w9.reidx w10).reidx w14))) (zs (1)))) (((w4.reidx w7).reidx w10).reidx w14))) (fun w16=>(@q7 ((fun i=>(fun i=>w1 (w7.run i)) (w10.run i)) (w14.run w16)) ((fun i=>(fun i=>w3 (w7.run i)) (w10.run i)) (w14.run w16)) ((fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w14.run w16)) ((fun i=>w8 (w10.run i)) (w14.run w16)) (w11 (w14.run w16)) (w12 (w14.run w16)) (w15 w16))))))))))))))))))))));intro capture n S p hy capture lt
      omega
    obtain ⟨q,qt,wq⟩:∃ q:I,hval (ifst q)=hval (ifst p)+1∧w q=next (w p) s:=by
      unfold w
      have lt:=ht.1
      (suffices q7:∀ (n:ℕ) {S:Type} (p:Fin (n+1)×(Fin n→S)),(p.1.val)<n → ∀ {X:Type} (next:X→S→X) (x:X) (s:S), ∃ (q:Fin (n+1)×(Fin n→S)),(q.1.val)=(p.1.val)+1∧trajectory next x q.2 (q.1.val)=next (trajectory next x p.2 (p.1.val)) s by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (S) (zs (Type)) (fun w3 w4=>(zd (p) (rep_prod (rep_hfin (pa w2 (zs (1)))) (rep_arr (rep_hfin w2) w4)) (fun w5 w6 w7=>(zp (lt) (plt (rep_hval (pa (w2.reidx w5) (zs (1))) (rep_ifst (rep_hfin (pa (w2.reidx w5) (zs (1)))) (rep_arr (rep_hfin (w2.reidx w5)) (w4.reidx w5)) w7)) (w2.reidx w5)) (fun w8 w9=>(zx (X) (zs (Type)) (fun w10 w11=>(zd (next) (rep_arr w11 (rep_arr ((w4.reidx w5).reidx w8) w11)) (fun w12 w13 w14=>(zd (x) (w11.reidx w12) (fun w15 w16 w17=>(zd (s) ((((w4.reidx w5).reidx w8).reidx w12).reidx w15) (fun w18 w19 w20=>(zb (zf (zw (rep_prod (rep_hfin (pa (((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18) (zs (1)))) (rep_arr (rep_hfin (((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18)) (((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18))) (fun w21 w22 w23 w24=>(za (ze (rep_hval (pa ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) (zs (1))) (rep_ifst (rep_hfin (pa ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) (zs (1)))) (rep_arr (rep_hfin ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) ((((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) w24)) (pa (rep_hval (pa ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) (zs (1))) (rep_ifst (rep_hfin (pa ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) (zs (1)))) (rep_arr (rep_hfin ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) ((((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) (((((w7.reidx w8).reidx w12).reidx w15).reidx w18).reidx w22))) (zs (1)))) (ze (by exact rep_read ((_:(ρ:(_:(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2→ρ.2→ρ.1.2))×ρ.1.1.2)×ℕ)×(Fin ρ.2→ρ.1.1.1.2))×ℕ) (fun ρ=>ρ.1.1.1.1.1.1.2) (fun ρ=>trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ _ _ _ (zm (zm (zm (zm (zm (zm (zm zk ((((w11.reidx w12).reidx w15).reidx w18).reidx w22)) ((((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) (((w14.reidx w15).reidx w18).reidx w22)) ((w17.reidx w18).reidx w22)) ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) (rep_isnd (rep_hfin (pa ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) (zs (1)))) (rep_arr (rep_hfin ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) ((((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) w24)) (rep_hval (pa ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) (zs (1))) (rep_ifst (rep_hfin (pa ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) (zs (1)))) (rep_arr (rep_hfin ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) ((((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) w24)))) (rep_ieval ((((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) ((((w11.reidx w12).reidx w15).reidx w18).reidx w22) (rep_ieval ((((w11.reidx w12).reidx w15).reidx w18).reidx w22) (rep_arr ((((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) ((((w11.reidx w12).reidx w15).reidx w18).reidx w22)) (((w14.reidx w15).reidx w18).reidx w22) (by exact rep_read ((_:(ρ:(_:(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Type)×(ρ.1.2→ρ.2→ρ.1.2))×ρ.1.1.2)×ℕ)×(Fin ρ.2→ρ.1.1.1.2))×ℕ) (fun ρ=>ρ.1.1.1.1.1.1.2) (fun ρ=>trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ _ _ _ (zm (zm (zm (zm (zm (zm (zm zk ((((w11.reidx w12).reidx w15).reidx w18).reidx w22)) ((((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) (((w14.reidx w15).reidx w18).reidx w22)) ((w17.reidx w18).reidx w22)) ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) (rep_isnd (rep_hfin (pa ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) (zs (1)))) (rep_arr (rep_hfin ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) ((((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) (((((w7.reidx w8).reidx w12).reidx w15).reidx w18).reidx w22))) (rep_hval (pa ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) (zs (1))) (rep_ifst (rep_hfin (pa ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22) (zs (1)))) (rep_arr (rep_hfin ((((((w2.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) ((((((w4.reidx w5).reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)) (((((w7.reidx w8).reidx w12).reidx w15).reidx w18).reidx w22)))))) (w20.reidx w22)))))) (fun w21=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w12.run i)) (w15.run i)) (w18.run w21)) ((fun i=>(fun i=>(fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w12.run i)) (w15.run i)) (w18.run w21)) ((fun i=>(fun i=>(fun i=>w6 (w8.run i)) (w12.run i)) (w15.run i)) (w18.run w21)) ((fun i=>(fun i=>w9 (w12.run i)) (w15.run i)) (w18.run w21)) ((fun i=>(fun i=>w10 (w12.run i)) (w15.run i)) (w18.run w21)) ((fun i=>w13 (w15.run i)) (w18.run w21)) (w16 (w18.run w21)) (w19 w21))))))))))))))))))))))));intro n S p lt X next x s
      obtain ⟨u,hu⟩:=change next x p.2 _ lt s
      exact ⟨(⟨_,by omega⟩,u),rfl,hu⟩
    apply gt.not_ge
    simpa [f,wq,qt,oky,ht.2,okp.1,okp.2] using hp q
  · exact lt_irrefl _ pf
end OAI.NumberTheory.RankCircuits.NSA.Dense
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Game
variable (g:Game)
lemma widths (k H:ℕ) (hk:1≤k) (hH:1≤H) :
    let d:=g.R*(g.n*k)
    g.docketWidth d H≤k*(H*g.R^20) ∧
    1+g.R*(g.rowWidth d H*g.R)≤k*(H*g.R^20):=by
  intro d
  have two:=g.ok.two
  have nr:g.n≤g.R:=g.ok.many
  have r:1≤g.R:=by omega
  have add {a b c:ℕ} (h:a≤c) (h':b≤c):a+b≤g.R*c :=
    (Nat.add_le_add h h').trans (by rw [← two_mul];gcongr)
  have hd:d≤g.R^3*k:=by
    unfold d
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    rw [show g.R^3=g.R*g.R^2 by ring]
    gcongr
    exact nr.trans (le_self_pow₀ r (by decide))
  have hc:g.n*g.R^2≤g.R^3*k :=
    calc
      _≤g.R*g.R^2:=by gcongr
      _=g.R^3:=by ring
      _≤_:=Nat.le_mul_of_pos_right _ hk
  have v:g.vertexWidth d H≤g.R^7*(k*H) :=
    calc
      _≤(g.R*(g.R^2*(g.R*(g.R^3*k))))*H :=
        Nat.mul_le_mul_right _ (add (Nat.mul_le_mul_left _ (add hd hc)) (by apply Nat.succ_le_of_lt;positivity))
      _=_:=by ring
  have row:g.rowWidth d H≤g.R^17*(k*H):=by
    unfold rowWidth
    rw [show g.R^17*(k*H)=g.R*(g.R*(g.R^15*(k*H))) by ring]
    refine add (add (hd.trans ?_) ?_) (by apply Nat.succ_le_of_lt;positivity)
    · gcongr
      · decide
      · exact Nat.le_mul_of_pos_right _ hH
    · rw [show g.R^15*(k*H)=g.R*(g.R^6*g.R*(g.R^7*(k*H))) by ring]
      gcongr
  rw [show k*(H*g.R^20)=g.R*(g.R^19*(k*H)) by ring]
  constructor
  · unfold docketWidth
    apply add
    · rw [show g.R^19*(k*H)=g.R^12*(g.R^7*(k*H)) by ring]
      gcongr
      decide
    · rw [show g.R^19*(k*H)=g.R^2*(g.R^17*(k*H)) by ring]
      exact Nat.mul_le_mul (le_self_pow₀ r (by decide)) row
  · refine add (by apply Nat.succ_le_of_lt;positivity) ?_
    rw [show g.R^19*(k*H)=g.R*(g.R^17*(k*H)*g.R) by ring]
    gcongr
end Game
end Particle
end EllipticRank
end NumberTheory
end OAI
end
section
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon
def box {H:Type} [Field H] [NumberField H] (β:H) (s:List A) (x:H) :=
    ∃ u∈s,val β u=x
def ResidueSpec:Prop :=
    ∃ test:A×ℕ×List A→Prop,REPred test ∧
      ∀ {H:Type} [Field H] [NumberField H] (β:H) {l:A},valid β l →
        ∀ n:ℕ,(∃ s,test (l,n,s)) ∧
        ∀ s,test (l,n,s) →
          (∀ x,box β s x→IsIntegral ℤ x) ∧
          (∀ x:H,IsIntegral ℤ x → ∃ y,box β s y∧Close (modulus n:H) y x)
end Witness
end
end PRank
end
end
