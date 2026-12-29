import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Setup
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SpinConj

/-! The inducing character and the change of Levi across the selected cell. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

theorem s_ne : D.s ≠ 0 := by
  rcases D.sign with h|h <;> simp [h]

theorem val_mul {a b} (ha : a ∈ D.parG) (hb : b ∈ D.parG) :
    D.val (a*b) = D.val a * D.val b := by
  obtain ⟨A,hA,heA,hrA⟩ := D.spin_spec (D.spin_par a ha).exists
  obtain ⟨B,hB,heB,hrB⟩ := D.spin_spec (D.spin_par b hb).exists
  apply D.spin_val
  refine ⟨A*B,by rw [Matrix.det_mul];exact mul_ne_zero hA hB,?_,?_⟩
  · rw [heA,heB,Matrix.det_mul,D.sc.ord_mul hA hB,zpow_add₀ D.s_ne]
  intro x
  rw [Spin.block_mul D.hn ha hb,← Matrix.mulVec_mulVec,Matrix.mul_assoc,hrB,
    ← Matrix.mul_assoc,hrA,Matrix.mul_assoc]

theorem weight_mul {a b} (ha : a ∈ D.parG) (hb : b ∈ D.parG) :
    D.weight (a*b) = D.weight a * D.weight b := by
  have h : (0:ℝ) < Real.sqrt D.q := Real.sqrt_pos.mpr D.sc.ds.pos
  have hz : D.z₀ / (Real.sqrt D.q : ℂ)^3 ≠ 0 := div_ne_zero D.zne
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.ne'))
  have ht (i : Fin (n-1)) : (D.α i / (D.q:ℂ)^(2*n-2*i.val-1)) ^ D.ord (blockDet D.g (a*b) i) =
      (D.α i / (D.q:ℂ)^(2*n-2*i.val-1)) ^ D.ord (blockDet D.g a i) *
      (D.α i / (D.q:ℂ)^(2*n-2*i.val-1)) ^ D.ord (blockDet D.g b i) := by
    rw [blockDet_mul ha hb,D.sc.ord_mul (blockDet_ne D.hg ha i) (blockDet_ne D.hg hb i),
      zpow_add₀ (div_ne_zero (D.αne i) (pow_ne_zero _ D.sc.qnz))]
  unfold weight
  simp_rw [ht]
  rw [Finset.prod_mul_distrib,lone_mul D.hn ha hb,
    D.sc.ord_mul (lone_ne D.hg D.hn ha) (lone_ne D.hg D.hn hb),zpow_add₀ hz,mul_mul_mul_comm]

theorem chi_mul (a) (ha : a ∈ D.parG) (b) (hb : b ∈ D.parG) :
    D.chi (a*b) = D.chi a * D.chi b := by
  rw [chi,D.val_mul ha hb,D.weight_mul ha hb,mul_mul_mul_comm]
  rfl

theorem spin_upper {a} (ha : a ∈ D.H) (hb : Flag.upper D.g a) : ∃! c, D.spin a c := by
  obtain ⟨hd,hq⟩ := Spin.block_so_tau D.hn D.hg D.hr (D.tau a ha hb)
  exact Spin.unique 1 _ one_ne_zero hd hq D.ord D.ord_mul D.s D.sign

theorem val_conj {a} (ha : a ∈ D.H) (hb : Flag.upper D.g a) :
    D.val (D.r*a*D.r⁻¹) = D.val a :=
  D.spin_val ((Spin.value_conj D.hn D.hg D.hr a D.ord D.s _).mpr
    (D.spin_spec (D.spin_upper ha hb).exists))

theorem mono_weight {w : Equiv.Perm (I n)} {r u : G} (hr : MonoRep D.g w r) (hu : U D.g u) :
    D.weight (r*u*r⁻¹) = 1 := by
  have hd (i) : D.g (r*u*r⁻¹) i i = 1 := by
    obtain ⟨j,rfl⟩ := w.surjective i
    rw [hr.fdiag,hu j j le_rfl,ite_eq_left rfl]
  have ho (i j) (hij : i ≠ j) :
      D.g (r*u*r⁻¹) i j = 0 ∨ D.g (r*u*r⁻¹) j i = 0 := by
    obtain ⟨l,rfl⟩ := w.surjective i
    obtain ⟨m,rfl⟩ := w.surjective j
    have h : l ≠ m := fun he => hij (congrArg _ he)
    rw [hr.forward,hr.forward]
    rcases le_total (lev n m) (lev n l) with he|he
    · exact .inl ((hu l m he).trans (ite_eq_right h))
    exact .inr ((hu m l he).trans (ite_eq_right h.symm))
  have h (i : Fin (n-1)) : blockDet D.g (r*u*r⁻¹) i = 1 := by
    rw [blockDet,hd,hd,one_mul,mul_eq_zero.mpr (ho _ _ (ul_ne i)),sub_zero]
  simp [weight,hd,h,D.sc.ord_one]

theorem mono_chi {w : Equiv.Perm (I n)} {r u : G} (hr : MonoRep D.g w r) (hu : U D.g u)
    (hp : Par D.g (r*u*r⁻¹)) : D.chi (r*u*r⁻¹) = 1 := by
  have hv : D.spin (r*u*r⁻¹) 1 := Spin.unip_value D.hn D.hg hr hu hp D.ord D.sc.ord_one D.s
  rw [chi,D.spin_val hv,D.mono_weight hr hu,one_mul]

theorem mono_invariant {w : Equiv.Perm (I n)} {r u : G} (hr : MonoRep D.g w r)
    (x : ↥D.S) (hu : U D.g u) (hp : (D.g u).BlockTriangular (level n ∘ w)) (a : G) :
    x.val (r*u*a) = x.val (r*a) := by
  have h := (hr.ftri _ _).mpr hp
  have he := D.cov x _ h (r*a)
  rwa [D.mono_chi hr hu h,one_mul,mul_assoc (r*u),inv_mul_cancel_left] at he

def delta (a : G) : ℂ :=
  ∏ j : Fin (n-1), (D.q : ℂ)^(-((n-j.val:ℕ):ℤ)*D.ord (D.diag a j))

theorem transfer {a} (ha : a ∈ D.H) (hb : Flag.upper D.g a) :
    D.chi (D.r*a*D.r⁻¹) * (1/D.delta a) = D.out a := by
  have hm := IW.middle_of_H D.hg D.hs ha
  have he := IW.first_diag D.hn D.hr hm (lastP D.hn)
  rw [first_last] at he
  rw [chi,D.val_conj ha hb,weight,he,D.sc.ord_one,zpow_zero,one_mul,out,mul_assoc]
  simp_rw [IW.block_weight D.hn D.hr hm]
  congr 1
  unfold delta destWeight diag
  rw [one_div,← Finset.prod_inv_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [neg_mul,zpow_neg,inv_inv,zpow_mul,zpow_natCast,← mul_zpow,
    show 2*n-2*j.val-1 = n-1-j.val + (n-j.val) by omega,pow_add,← div_div,
    div_mul_cancel₀ _ (pow_ne_zero _ D.sc.qnz)]

end Setup
end TJ
