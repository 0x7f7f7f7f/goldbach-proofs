import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Jet

noncomputable section
open scoped Classical
namespace ATQ.Geometry

variable {K ι V : Type} [Field K] [LieRing V] [LieAlgebra K V]

/-- Exponentiating the inner derivation with value ⁅y,w⁆ on y. -/
theorem flow [CharZero K] (w : V)
    (hw : ∀ y : V, ∃ a : K, ⁅w,⁅w,y⁆⁆ = a • w) :
    ∃ q : Module.End K V, ∀ t : K, ∃ g : V ≃ₗ⁅K⁆ V,
      ∀ y, g y = y + t • ⁅y,w⁆ + t • (t • q y) := by
  let _ : Module ℚ V := Module.restrictScalars ℚ K V
  let d := LieDerivation.inner K V V w
  let D := d.toLinearMap
  have hd (v : V) : D v = ⁅v,w⁆ := rfl
  have h3 : D ^ 3 = 0 := by
    ext v
    obtain ⟨a,ha⟩ := hw v
    change D (D (D v)) = 0
    simp only [hd]
    rw [← lie_skew v w,neg_lie,lie_skew w ⁅w,v⁆,ha,smul_lie,lie_self,smul_zero]
  refine ⟨(2 : K)⁻¹ • D^2,fun t => ?_⟩
  have he : (t • d).toLinearMap = t • D := rfl
  have ht : (t • d).toLinearMap ^ 3 = 0 := by rw [he,smul_pow,h3,smul_zero]
  refine ⟨LieDerivation.exp _ ⟨3,ht⟩,fun y => ?_⟩
  change IsNilpotent.exp (t • d).toLinearMap y = _
  rw [IsNilpotent.exp_eq_sum ht,he]
  norm_num [Finset.sum_range_succ,Nat.factorial,smul_pow,← Rat.cast_smul_eq_qsmul K]
  simp only [hd,smul_smul]
  congr 2
  ring

def Related (F G : (ι → K) → V) : Prop := ∀ t, ∃ g : V ≃ₗ⁅K⁆ V, g (F t) = G t

theorem Related.trans {F G H : (ι → K) → V} (h : Related F G) (k : Related G H) :
    Related F H := by
  intro t
  obtain ⟨a,ha⟩ := h t
  obtain ⟨b,hb⟩ := k t
  exact ⟨a.trans b, (congrArg b ha).trans hb⟩

theorem Related.refl (F : (ι → K) → V) : Related F F :=
  fun _ => ⟨LieEquiv.refl,rfl⟩

variable [CharZero K] {S : Set V}

def NilLetters (K : Type) [Field K] (V : Type) [LieRing V] [LieAlgebra K V] :=
  {w : V | ∀ y : V, ∃ a : K, ⁅w,⁅w,y⁆⁆ = a • w}

theorem shift (j : ι) (x : V) {w : V} (hw : w ∈ Submodule.span K (NilLetters K V)) :
    ∀ (c : K) (F : (ι → K) → V) (u : ι → V), Jet F x u →
    ∃ G, Related F G ∧ Jet G x (fun i => u i + if i = j then c • ⁅x,w⁆ else 0) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    intro c F u h
    obtain ⟨q,hq⟩ := flow w (K := K) hw
    let L := c • (LieDerivation.inner K V V w).toLinearMap
    let Q := (c * c) • q
    let G := fun t => F t + t j • L (F t) + t j • (t j • Q (F t))
    refine ⟨G,fun t => ?_,?_⟩
    · obtain ⟨g,hg⟩ := hq (t j * c)
      refine ⟨g,?_⟩
      rw [hg]
      change _ = F t + t j • (c • ⁅F t,w⁆) + t j • (t j • ((c*c) • q (F t)))
      simp only [smul_smul]
      rw [show t j * c * (t j * c) = t j * (t j * (c*c)) by ring]
    · have H := (h.add ((h.map L).coord j)).add ((h.map Q).quadratic j)
      simp only [add_zero] at H
      exact H
  | zero =>
    intro c F u h
    refine ⟨F,Related.refl _,?_⟩
    simpa using h
  | add w y _ _ hw hy =>
    intro c F u h
    obtain ⟨G,hG,hg⟩ := hw c F u h
    obtain ⟨H,hH,hh⟩ := hy c G _ hg
    refine ⟨H,hG.trans hH,?_⟩
    convert hh using 1
    funext i
    by_cases he : i = j <;> simp [he,lie_add,smul_add,add_assoc]
  | smul d w _ hw =>
    intro c F u h
    simpa only [lie_smul,smul_smul] using hw (c*d) F u h


variable [Fintype ι]

def slice (x : V) (z : ι → V) (t : ι → K) := x + ∑ j, t j • z j

/-- The parameters in the slice cover the missing tangent directions. -/
def Full (Z : Submodule K V) (x : V) :=
  ∀ y : V, ∃ z ∈ Z, ∃ w : V, y = z + ⁅x,w⁆

theorem full_orbit (B : Module.Basis ι K V)
    (hn : ⊤ ≤ Submodule.span K (NilLetters K V))
    {Z : Submodule K V} {x : V} (h : Full Z x) :
    ∃ (z : ι → V) (F : (ι → K) → V), (∀ i, z i ∈ Z) ∧ Related (slice x z) F ∧ Jet F x B := by
  choose z hz w hw using fun i => h (B i)
  have aux (s : Finset ι) : ∃ F : (ι → K) → V, Related (slice x z) F ∧
      Jet F x (fun i => z i + if i ∈ s then ⁅x,w i⁆ else 0) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨_,Related.refl _,?_⟩
      simp only [Finset.notMem_empty,ite_false,add_zero]
      exact Jet.linear z x
    | @insert j s hj ih =>
      obtain ⟨F,hF,hf⟩ := ih
      obtain ⟨G,hG,hg⟩ := shift j x (w := w j) (hn Submodule.mem_top) 1 F _ hf
      refine ⟨G,hF.trans hG,?_⟩
      convert hg using 1
      funext i
      by_cases hi : i = j
      · subst i; simp [hj]
      · simp [hi]
  obtain ⟨F,hF,hf⟩ := aux Finset.univ
  refine ⟨z,F,hz,hF,?_⟩
  convert hf using 1
  funext i
  simp only [Finset.mem_univ,ite_true]
  exact hw i

omit [CharZero K] in
theorem slice_mem {Z : Submodule K V} {x : V} {z : ι → V} (hx : x ∈ Z)
    (hz : ∀ i, z i ∈ Z) (t : ι → K) : slice x z t ∈ Z :=
  Z.add_mem hx (Z.sum_mem fun i _ => Z.smul_mem _ (hz i))

theorem common [IsAlgClosed K] (B : Module.Basis ι K V)
    (hn : ⊤ ≤ Submodule.span K (NilLetters K V))
    {H Z : Submodule K V} {x y : V}
    (hx : x ∈ H) (hy : y ∈ Z) (hu : Full H x) (hv : Full Z y)
    (p : V → Prop)
    (hp : ∀ z : ι → V, (∀ i, z i ∈ H) → ∃ P : MvPolynomial ι K, P ≠ 0 ∧
      ∀ t, MvPolynomial.eval t P ≠ 0 → p (slice x z t)) :
    ∃ u ∈ H, p u ∧ ∃ g : V ≃ₗ⁅K⁆ V, g u ∈ Z := by
  obtain ⟨v,F,hv',hF,hf⟩ := full_orbit B hn hu
  obtain ⟨w,G,hw',hG,hg⟩ := full_orbit B hn hv
  obtain ⟨P,hP,hp'⟩ := hp v hv'
  obtain ⟨s,t,hs,ht⟩ := Jet.meeting B hf hg hP
  obtain ⟨a,ha⟩ := hF s
  obtain ⟨b,hb⟩ := hG t
  refine ⟨slice x v s,slice_mem hx hv' _,hp' s hs,a.trans b.symm,?_⟩
  change b.symm (a (slice x v s)) ∈ Z
  rw [ha,ht,← hb,b.symm_apply_apply]
  exact slice_mem hy hw' _

end ATQ.Geometry
