import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Averages
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Frames

/- 积分像的子商、扭曲拉回、紧平均及特征多项式。 -/

namespace LiuInert

namespace IT

variable {k I D J V : Type} [NontriviallyNormedField k] [Fintype I] [DecidableEq I]
    [Group D] [Group J] [AddCommGroup V] [Module ℂ V]

theorem finite_orbit (g : D →* Matrix I I k) (p : J →* D)
    (hc : IsCompact (Set.range fun j => g (p j)))
    (M : Submodule ℂ (D → ℂ)) (x : M)
    (hx : ∃ ε : ℝ, 0 < ε ∧ ∀ h : D, (∀ i j, ‖(g h - 1) i j‖ < ε) →
      ∀ a, x.val (a*h) = x.val a)
    (u : J → M) (hu : ∀ j a, (u j).val a = x.val (a*p j)) :
    (Set.range u).Finite := by
  classical
  obtain ⟨ε,hε,hx⟩ := hx
  let U (j : J) := {y : Matrix I I k | ∀ i l, ‖(g ((p j)⁻¹) * y - 1) i l‖ < ε}
  have ho (j : J) : IsOpen (U j) := by
    have h : Continuous (fun y : Matrix I I k => g ((p j)⁻¹) * y - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
      isOpen_lt (h.matrix_elem i l).norm continuous_const
  have hc' : Set.range (fun j => g (p j)) ⊆ ⋃ j, U j := by
    rintro _ ⟨j,rfl⟩
    refine Set.mem_iUnion.mpr ⟨j,fun i l => ?_⟩
    rw [← map_mul,inv_mul_cancel,map_one,sub_self,Matrix.zero_apply,norm_zero]
    exact hε
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho hc'
  refine (s.finite_toSet.image u).subset ?_
  rintro _ ⟨j,rfl⟩
  obtain ⟨b,hb,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_range_self j))
  refine ⟨b,hb,Subtype.ext (funext fun a => ?_)⟩
  have hh := hx ((p b)⁻¹*p j) (by rw [map_mul]; exact hy) (a*p b)
  rw [hu,hu]
  simpa only [mul_inv_cancel_left,mul_assoc] using hh.symm

theorem sum_shift (p : J →* D) (M : Submodule ℂ (D → ℂ)) (x : M)
    (u : J → M) (hu : ∀ j a, (u j).val a = x.val (a*p j))
    [Fintype ↥(Set.range u)] (b : J) (a : D) :
    (∑ s : ↥(Set.range u), s.val : M).val (a*p b) =
      (∑ s : ↥(Set.range u), s.val : M).val a := by
  let T := ↥(Set.range u)
  let L (j : J) (s : T) : T := ⟨u (j*s.property.choose),Set.mem_range_self _⟩
  have he (j : J) (s : T) (y : D) : (L j s).val.val y = s.val.val (y*p j) := by
    change (u (j*s.property.choose)).val y = _
    have hs := congrArg (fun z : M => z.val (y*p j)) s.property.choose_spec
    exact (by rw [hu,map_mul,← mul_assoc,← hu];exact hs)
  have hinv (j l : J) (h : j*l = 1) (s : T) : L j (L l s) = s := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    rw [he,he,mul_assoc,← map_mul,h,map_one,mul_one]
  let e : Equiv.Perm T := ⟨L b,L b⁻¹,hinv _ _ (inv_mul_cancel b),hinv _ _ (mul_inv_cancel b)⟩
  rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_apply]
  exact (Finset.sum_congr rfl (fun s _ => (he b s a).symm)).trans
    (Equiv.sum_comp e (fun s => s.val.val a))

theorem compact_average (g : D →* Matrix I I k) (p : J →* D)
    (hc : IsCompact (Set.range fun j => g (p j)))
    (M : Submodule ℂ (D → ℂ)) (F : M →ₗ[ℂ] V) (Y : Submodule ℂ V) (w : V) (x : M)
    (hx : ∃ ε : ℝ, 0 < ε ∧ ∀ h : D, (∀ i j, ‖(g h - 1) i j‖ < ε) →
      ∀ a, x.val (a*h) = x.val a)
    (hu : ∀ j, ∃ y : M, (∀ a, y.val a = x.val (a*p j)) ∧ F y - w ∈ Y) :
    ∃ y : M, (∀ j a, y.val (a*p j) = y.val a) ∧ F y - w ∈ Y := by
  classical
  choose u hv hw using hu
  let T := ↥(Set.range u)
  let _ : Fintype T := (finite_orbit g p hc M x hx u hv).fintype
  have : Nonempty T := ⟨u 1,Set.mem_range_self _⟩
  let z : M := ∑ s : T, s.val
  let c : ℂ := Fintype.card T
  have hn : c ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  refine ⟨c⁻¹ • z,fun j a => ?_,?_⟩
  · change c⁻¹ • z.val (a*p j) = c⁻¹ • z.val a
    exact congrArg (c⁻¹ • ·) (sum_shift p M x u hv j a)
  · have hs : F z - c • w ∈ Y := by
      have e : c • w = ∑ _s : T, w := by simp [c,Nat.cast_smul_eq_nsmul]
      rw [e,show F z = ∑ s : T, F s.val from map_sum F _ _,← Finset.sum_sub_distrib]
      apply Y.sum_mem
      rintro ⟨_,j,rfl⟩ _
      exact hw j
    rw [map_smul]
    simpa only [smul_sub,inv_smul_smul₀ hn] using Y.smul_mem c⁻¹ hs

end IT

noncomputable section
namespace IT

variable {k I G C V : Type} [NontriviallyNormedField k] [Fintype I] [DecidableEq I]
    [Group G] [Group C] [AddCommGroup V] [Module ℂ V]

def twist (ν : C →* kˣ) (β : kˣ →* ℂˣ) (b : C) : ℂ := β (ν b)

def act (ρ : G →* Module.End ℂ V) (p : C →* G) (τ : C → ℂ)
    (b : C) (w : V) : V := τ b • ρ (p b) w

def Model (g : G →* Matrix I I k) (ρ : G →* Module.End ℂ V)
    (H : Subgroup G) (R : Submodule ℂ V) (p : C →* G) (τ : C → ℂ)
    (bor : G → Prop) (wt : G → ℂ) : Prop :=
  ∃ (M : Submodule ℂ (↥H → ℂ)) (F : ↥M →ₗ[ℂ] V),
    (∀ w : V, ∃ x, w - F x ∈ R) ∧
    (∀ x : ↥M, ∀ a h : ↥H, bor a → x.val (a*h) = wt a * x.val h) ∧
    (∀ x : ↥M, ∃ ε : ℝ, 0 < ε ∧ ∀ h : ↥H,
      (∀ i j, ‖(g h - 1) i j‖ < ε) → ∀ a, x.val (a*h) = x.val a) ∧
    ∀ (b : C) (h : ↥H), p b = h → ∀ x : ↥M, ∃ y : ↥M,
      (∀ a, y.val a = τ b * x.val (a*h)) ∧ F y - act ρ p τ b (F x) ∈ R

def inside (p : C →* G) (H : Subgroup G) (J : Subgroup C)
    (hj : ∀ j ∈ J, p j ∈ H) : ↥J →* ↥H :=
  { toFun := fun j => ⟨p j.val,hj _ j.property⟩
    map_one' := Subtype.ext (map_one p)
    map_mul' := fun _ _ => Subtype.ext (map_mul p _ _) }

theorem projected (ρ : G →* Module.End ℂ V) (p : C →* G) (τ : C → ℂ)
    (Y R : Submodule ℂ V) (w : V) (a : C) (hRY : R ≤ Y)
    (hY : ∀ z ∈ Y, act ρ p τ a z ∈ Y) {z v : V}
    (hz : z-w ∈ Y) (hv : v-act ρ p τ a z ∈ R) : v-act ρ p τ a w ∈ Y := by
  have h := Y.add_mem (hRY hv) (hY _ hz)
  simpa only [act,map_sub,smul_sub,sub_add_sub_cancel] using h

theorem invariant_sum (H : Subgroup G) (p : C →* G) (τ : C → ℂ)
    (bor : G → Prop) (wt : G → ℂ) (hbor : ∀ h, bor h → h ∈ H)
    (J : Subgroup C) (hj : ∀ j ∈ J, p j ∈ H)
    (hτmul : ∀ x y, τ (x*y) = τ x * τ y) (hτone : ∀ j ∈ J, τ j = 1)
    (hd : ∀ h ∈ H, ∃ a, bor a ∧ ∃ j ∈ J, h = a * p j)
    (M : Submodule ℂ (↥H → ℂ))
    (hb : ∀ x : M, ∀ a h : ↥H, bor a → x.val (a*h) = wt a * x.val h)
    (x : M) (hx : ∀ j h, x.val (h * inside p H J hj j) = x.val h)
    (r : ℕ) (a : Fin r → C) (ha : ∀ i, bor (p (a i)))
    (hd' : ∀ j ∈ J, ∃ d : Equiv.Perm (Fin r), ∀ i, (a (d i))⁻¹ * j * a i ∈ J)
    (y : Fin r → M)
    (hy : ∀ i h, (y i).val h = τ (a i) *
      x.val (h * ⟨p (a i),hbor _ (ha i)⟩)) :
    ∑ i, y i = (∑ i, τ (a i) * wt (p (a i))) • x := by
  let A (i) : ↥H := ⟨p (a i),hbor _ (ha i)⟩
  let μ := inside p H J hj
  let u : M := ∑ i, y i
  let c : ℂ := ∑ i, τ (a i) * wt (p (a i))
  have shift (h : ↥H) (j : ↥J) : u.val (h * μ j) = u.val h := by
    obtain ⟨d,hd⟩ := hd' _ j.property
    unfold u
    rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_apply]
    refine (Finset.sum_congr rfl ?_).trans
      (Equiv.sum_comp d (fun i => (y i).val h))
    intro i _
    let z : ↥J := ⟨(a (d i))⁻¹ * j.val * a i,hd i⟩
    have he : μ j * A i = A (d i) * μ z := by
      apply Subtype.ext
      change p j.val * p (a i) = p (a (d i)) * p ((a (d i))⁻¹ * j.val * a i)
      rw [map_mul,map_mul,map_inv,← mul_assoc,mul_inv_cancel_left]
    have hτ : τ (a i) = τ (a (d i)) := by
      have hr : j.val * a i = a (d i) * z.val := by
        change j.val * a i = a (d i) * ((a (d i))⁻¹ * j.val * a i)
        rw [← mul_assoc,mul_inv_cancel_left]
      have ht := congrArg τ hr
      rwa [hτmul,hτmul,hτone _ j.property,hτone _ z.property,one_mul,mul_one] at ht
    rw [hy,hy,hτ]
    change _ * x.val (h * μ j * A i) = _ * x.val (h * A (d i))
    rw [mul_assoc,he,← mul_assoc]
    exact congrArg (_ * ·) (hx z _)
  have val1 : u.val 1 = c * x.val 1 := by
    unfold c u
    rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy,one_mul]
    have he := hb x (A i) 1 (ha i)
    rw [mul_one] at he
    change τ (a i) * x.val (A i) = _
    rw [he,mul_assoc]
  apply Subtype.ext
  funext h
  obtain ⟨b,hb',j,hj',he⟩ := hd _ h.property
  let t : ↥H := ⟨b,hbor _ hb'⟩
  let l : ↥J := ⟨j,hj'⟩
  have he' : h = t * μ l := Subtype.ext he
  have htop (v : M) : v.val t = wt t * v.val 1 := by
    simpa only [mul_one] using hb v t 1 hb'
  change u.val h = c * x.val h
  rw [he',shift,show x.val (t*μ l) = _ from hx l t,htop,htop,val1]
  ring

theorem compact_hecke
    (g : G →* Matrix I I k) (ρ : G →* Module.End ℂ V) (H : Subgroup G)
    (R : Submodule ℂ V) (p : C →* G) (ν : C →* kˣ) (β : kˣ →* ℂˣ)
    (bor : G → Prop) (wt : G → ℂ) (hbor : ∀ h, bor h → h ∈ H)
    (hM : Model g ρ H R p (twist ν β) bor wt) :
    ∀ (J : Subgroup C) (Y : Submodule ℂ V) (w : V),
      (∀ j ∈ J, p j ∈ H ∧ twist ν β j = 1) →
      IsCompact ((fun j => g (p j)) '' (J : Set C)) →
      (∀ h ∈ H, ∃ a, bor a ∧ ∃ j ∈ J, h = a * p j) →
      R ≤ Y → (∀ b, p b ∈ H → ∀ x ∈ Y, act ρ p (twist ν β) b x ∈ Y) →
      (∀ j ∈ J, act ρ p (twist ν β) j w - w ∈ Y) →
      ∀ (r : ℕ) (a : Fin r → C),
        (∀ i, bor (p (a i))) →
        (∀ j ∈ J, ∃ d : Equiv.Perm (Fin r), ∀ i, (a (d i))⁻¹ * j * a i ∈ J) →
        (∑ i, act ρ p (twist ν β) (a i) w) -
          (∑ i, twist ν β (a i) * wt (p (a i))) • w ∈ Y := by
  intro J Y w hj hc hd hRY hY hw r a ha hd'
  obtain ⟨M,F,hs,hb,hsmooth,he⟩ := hM
  let τ := twist ν β
  have hτmul (x y) : τ (x*y) = τ x * τ y := by simp [τ,twist]
  have hτone (j) (hj' : j ∈ J) : τ j = 1 := (hj j hj').2
  have hj' (j) (h : j ∈ J) : p j ∈ H := (hj j h).1
  let μ := inside p H J hj'
  have hc' : IsCompact (Set.range fun j => (g.comp H.subtype) (μ j)) := by
    have heq : Set.range (fun j => (g.comp H.subtype) (μ j)) =
        (fun j => g (p j)) '' (J : Set C) := by
      ext z
      exact ⟨fun ⟨j,h⟩ => ⟨j.val,j.property,h⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩
    rwa [heq]
  obtain ⟨x₀,hx₀⟩ := hs w
  have hxo : F x₀ - w ∈ Y := by simpa only [neg_sub] using Y.neg_mem (hRY hx₀)
  have hu (j : ↥J) : ∃ y : M, (∀ h, y.val h = x₀.val (h * μ j)) ∧ F y - w ∈ Y := by
    obtain ⟨y,hy,hy'⟩ := he _ (μ j) (show p j.val = (μ j).val from rfl) x₀
    refine ⟨y,fun h => by rw [hy,(hj _ j.property).2,one_mul],?_⟩
    have hm := projected ρ p τ Y R w j.val hRY (hY _ (hj' _ j.property)) hxo hy'
    simpa only [τ,sub_add_sub_cancel] using Y.add_mem hm (hw _ j.property)
  obtain ⟨x,hx,hx'⟩ := compact_average _ _ hc' M F Y w x₀ (hsmooth x₀) hu
  let B (i) : ↥H := ⟨p (a i),hbor _ (ha i)⟩
  choose y hy hy' using fun i => he (a i) (B i) rfl x
  have ht := invariant_sum H p τ bor wt hbor J hj' hτmul hτone hd M hb x hx r a ha hd' y hy
  have hsum : (∑ i, (F (y i) - act ρ p τ (a i) w)) ∈ Y :=
    Y.sum_mem fun i _ => projected ρ p τ Y R w (a i) hRY (hY _ (hbor _ (ha i))) hx' (hy' i)
  rw [Finset.sum_sub_distrib, ← map_sum, ht, map_smul] at hsum
  have hs' := Y.smul_mem (∑ i, τ (a i) * wt (p (a i))) hx'
  rw [smul_sub] at hs'
  have e := Y.sub_mem hs' hsum
  rwa [sub_sub_sub_cancel_left] at e

end IT
end

namespace IT

variable {k I G C V : Type} [NontriviallyNormedField k] [Fintype I] [DecidableEq I]
    [Group G] [Group C] [AddCommGroup V] [Module ℂ V] {X : Submodule ℂ (G → ℂ)}

theorem model_from_integral (g : G →* Matrix I I k) (ρ : G →* Module.End ℂ V)
    (H : Subgroup G) (R : Submodule ℂ V) (p : C →* G) (τ : C → ℂ)
    (bor : G → Prop) (wt : G → ℂ) (T : Set G) (F : ↥X →ₗ[ℂ] V) (Λ : ↥X →ₗ[ℂ] ℂ)
    (hx : ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, (∀ h, y.val h = x.val (h*a)) ∧ F y = ρ a (F x))
    (hsmooth : ∀ x : ↥X, ∃ ε : ℝ, 0 < ε ∧ ∀ h : G, (∀ i j, ‖(g h - 1) i j‖ < ε) →
      ∀ a, x.val (a*h) = x.val a)
    (hT : ∀ a ∈ T, ∀ h ∈ H, a*h ∈ T)
    (hsurj : ∀ v : V, ∃ x : ↥X, (∀ a ∈ T, x.val a = 0) ∧ v-F x ∈ R)
    (hker : ∀ x : ↥X, (∀ a ∈ T, x.val a = 0) →
      (∀ h ∈ H, ∀ y : ↥X, (∀ a, y.val a = x.val (a*h)) → Λ y = 0) → F x ∈ R)
    (hwt : ∀ x : ↥X, (∀ a ∈ T, x.val a = 0) → ∀ h ∈ H, bor h →
      ∀ y : ↥X, (∀ a, y.val a = x.val (a*h)) → Λ y = wt h * Λ x) :
    Model g ρ H R p τ bor wt := by
  choose t ht hρ using hx
  let tr (h : G) : Module.End ℂ ↥X := {
    toFun := fun x => t x h
    map_add' := by
      intro x y
      apply Subtype.ext
      funext a
      simp only [ht,Submodule.coe_add,Pi.add_apply]
    map_smul' := by
      intro c x
      apply Subtype.ext
      funext a
      simp only [ht,Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply] }
  have htr (x : ↥X) (h a : G) : (tr h x).val a = x.val (a*h) := ht x h a
  let Z : Submodule ℂ ↥X := Submodule.ofLinearComb (R := ℂ)
    {x | ∀ a ∈ T, x.val a = 0} ⟨0,fun _ _ => rfl⟩ (by
      intro x hx y hy c d a ha
      simp only [Submodule.coe_add,Submodule.coe_smul,Pi.add_apply,Pi.smul_apply,
        hx a ha,hy a ha,smul_zero,zero_add])
  have hz (x : ↥X) (hx : x ∈ Z) (h : ↥H) : tr h.val x ∈ Z := by
    intro a ha
    rw [htr]
    exact hx _ (hT a ha _ h.property)
  let D : ↥X →ₗ[ℂ] (↥H → ℂ) := LinearMap.pi (fun h => Λ.comp (tr h.val))
  have hD (x : ↥X) (a h : ↥H) : D (tr a.val x) h = D x (h*a) := by
    change Λ (tr h.val (tr a.val x)) = Λ (tr (h.val*a.val) x)
    apply congrArg Λ
    apply Subtype.ext
    funext k
    rw [htr,htr,htr,mul_assoc]
  have same {x y : ↥X} (hx : x ∈ Z) (hy : y ∈ Z) (he : D x = D y) :
      F x - F y ∈ R := by
    rw [← map_sub]
    apply hker _ (Z.sub_mem hx hy)
    intro h hh z h₁
    have hz' : z = tr h (x-y) := Subtype.ext (funext fun a => by rw [h₁,htr])
    rw [hz']
    change D (x-y) ⟨h,hh⟩ = 0
    rw [map_sub,he,sub_self,Pi.zero_apply]
  let d := D.comp Z.subtype
  let M := LinearMap.range d
  obtain ⟨s,hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  let r : ↥M →ₗ[ℂ] ↥X := Z.subtype.comp s
  have hr (x : ↥M) : r x ∈ Z := (s x).property
  have he (x : ↥M) : D (r x) = x.val :=
    congrArg (fun q : ↥M →ₗ[ℂ] ↥M => (q x).val) hs
  refine ⟨M,F.comp r,?_,?_,?_,?_⟩
  · intro v
    obtain ⟨x,hx,hv⟩ := hsurj v
    let y : ↥M := d.rangeRestrict ⟨x,hx⟩
    have hd : D x = D (r y) := (he y).symm
    refine ⟨y,?_⟩
    simpa only [LinearMap.comp_apply,sub_add_sub_cancel] using R.add_mem hv (same hx (hr y) hd)
  · intro x a h ha
    rw [← he x,← hD]
    exact hwt _ (hz _ (hr x) h) a.val a.property ha _ (htr _ _)
  · intro x
    obtain ⟨ε,hε,hh⟩ := hsmooth (r x)
    refine ⟨ε,hε,fun h hn a => ?_⟩
    have hx' : tr h.val (r x) = r x :=
      Subtype.ext (funext fun z => (htr _ _ _).trans (hh _ hn z))
    rw [← he x,← hD,hx']
  · intro b h hb x
    let z := τ b • tr h.val (r x)
    have hz' : z ∈ Z := Z.smul_mem _ (hz _ (hr x) h)
    let y : ↥M := d.rangeRestrict ⟨z,hz'⟩
    have hd : D (r y) = D z := he y
    refine ⟨y,fun a => ?_,?_⟩
    · change D z a = _
      rw [← he x]
      dsimp only [z]
      rw [map_smul,Pi.smul_apply,smul_eq_mul,hD]
    · have hF : F z = act ρ p τ b (F (r x)) := by
        dsimp only [z,act]
        rw [map_smul,hb]
        exact congrArg (τ b • ·) (hρ _ _)
      change F (r y) - act ρ p τ b (F (r x)) ∈ R
      rw [← hF]
      exact same (hr y) hz' hd

end IT

namespace IT

variable {k G C V : Type} [NontriviallyNormedField k] [Group G] [Group C]
    [AddCommGroup V] [Module ℂ V]

theorem pullback (ρ : G →* Module.End ℂ V) (U : Subgroup G) (ζ : G → ℂ)
    (p : C →* G) (ν : C →* kˣ) (β : kˣ →* ℂˣ) (N : Subgroup C)
    (hN : ∀ a : G, a ∈ U ↔ ∃ b ∈ N, p b = a) (hν : ∀ b ∈ N, ν b = 1) :
    Submodule.span ℂ {x : V | ∃ b ∈ N, ∃ w : V,
      x = act ρ p (twist ν β) b w - ζ (p b) • w} = relations ρ U ζ := by
  have he (b) (hb : b ∈ N) (w : V) : act ρ p (twist ν β) b w = ρ (p b) w := by
    rw [act,twist,hν b hb,map_one,Units.val_one,one_smul]
  unfold relations
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨b,hb,w,rfl⟩
    exact ⟨p b,(hN _).mpr ⟨b,hb,rfl⟩,w,by rw [he _ hb]⟩
  · rintro ⟨a,ha,w,rfl⟩
    obtain ⟨b,hb,rfl⟩ := (hN _).mp ha
    exact ⟨b,hb,w,by rw [he _ hb]⟩

theorem relations_stable (ρ : G →* Module.End ℂ V) (U H : Subgroup G) (ζ : G → ℂ)
    (h : ∀ a ∈ H, ∀ u ∈ U, a*u*a⁻¹ ∈ U ∧ ζ (a*u*a⁻¹) = ζ u)
    (a : G) (ha : a ∈ H) (w : V) (hw : w ∈ relations ρ U ζ) :
    ρ a w ∈ relations ρ U ζ := by
  unfold relations at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u,hu,x,rfl⟩ := hw
    obtain ⟨hm,he⟩ := h a ha u hu
    apply Submodule.subset_span
    refine ⟨_,hm,ρ a x,?_⟩
    rw [map_sub,map_smul,he,← mul_apply_eq_comp,← map_mul,
      ← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right]
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul];exact Submodule.smul_mem _ c hx

theorem act_stable (ρ : G →* Module.End ℂ V) (U H : Subgroup G) (ζ : G → ℂ)
    (h : ∀ a ∈ H, ∀ u ∈ U, a*u*a⁻¹ ∈ U ∧ ζ (a*u*a⁻¹) = ζ u)
    (p : C →* G) (τ : C → ℂ) (b : C) (hb : p b ∈ H) (w : V) (hw : w ∈ relations ρ U ζ) :
    act ρ p τ b w ∈ relations ρ U ζ :=
  Submodule.smul_mem _ _ (relations_stable ρ U H ζ h _ hb w hw)

end IT

noncomputable section
namespace IT

open Inert
open Polynomial

variable {n : ℕ}

def specMatrix (hn : 2 ≤ n) (α : J n → ℂ) (u : ℂ) : Matrix (J n) (J n) ℂ :=
  Matrix.of fun i j : J n =>
    if i = lo hn then (if j = hi hn then u else 0)
    else if i = hi hn then (if j = lo hn then u else 0)
    else if i = j then u * α i else 0

def specForm (hn : 2 ≤ n) (x : J n → ℂ) : ℂ :=
  (∑ i : Fin (n-1), x (lft i) * x (rgt i)) + x (lo hn) * x (hi hn)

theorem spec_form (hn : 2 ≤ n) (α : J n → ℂ) (ha : Parameters hn α) (u : ℂ)
    (x : J n → ℂ) : specForm hn ((specMatrix hn α u).mulVec x) = u^2 * specForm hn x := by
  let M := specMatrix hn α u
  have h (j : J n) (hl : j ≠ lo hn) (hh : j ≠ hi hn) :
      M.mulVec x j = u * α j * x j := by
    simp [M,specMatrix,Matrix.mulVec,dotProduct,hl,hh,ite_mul]
  have hne : hi hn ≠ lo hn := by
    rw [Fin.ne_iff_vne]
    simp only [hi,lo]
    omega
  have hl : M.mulVec x (lo hn) = u * x (hi hn) := by
    simp [M,specMatrix,Matrix.mulVec,dotProduct,ite_mul]
  have hh : M.mulVec x (hi hn) = u * x (lo hn) := by
    simp [M,specMatrix,Matrix.mulVec,dotProduct,hne,ite_mul]
  change specForm hn (M.mulVec x) = _
  rw [specForm,specForm,hl,hh,mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have h1 : lft i ≠ lo hn := by rw [Fin.ne_iff_vne];simp only [lft,lo];omega
    have h2 : lft i ≠ hi hn := by rw [Fin.ne_iff_vne];simp only [lft,hi];omega
    have h3 : rgt i ≠ lo hn := by rw [Fin.ne_iff_vne];simp only [rgt,lo];omega
    have h4 : rgt i ≠ hi hn := by rw [Fin.ne_iff_vne];simp only [rgt,hi];omega
    rw [h _ h1 h2,h _ h3 h4,mul_mul_mul_comm,mul_mul_mul_comm u,ha.pair,mul_one,sq]
  · ring

def endBlock (u : ℂ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  Matrix.of fun i j => if i = j then 0 else u

theorem endBlock_charpoly (u : ℂ) :
    (endBlock u).charpoly = (X-C u)*(X-C (-u)) := by
  let e : Unit ⊕ Unit ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  rw [← Matrix.charpoly_reindex e,Matrix.charpoly,Matrix.det_fin_two]
  simp [Matrix.reindex_apply,
    Matrix.submatrix_apply,endBlock]
  ring

theorem spec_charpoly (hn : 2 ≤ n) (α : J n → ℂ) (ha : Parameters hn α) (u : ℂ) :
    (specMatrix hn α u).charpoly = ∏ i, (X - C (u * α i)) := by
  let E := Equiv.ofBijective (pairIx hn) (pairBij hn)
  let d (i : Fin (n-1) ⊕ Fin (n-1)) := u * α (E (.inl i))
  have hL : E (.inr (.inl ())) = lo hn := rfl
  have hH : E (.inr (.inr ())) = hi hn := rfl
  have he : Matrix.reindex E.symm E.symm (specMatrix hn α u) =
      Matrix.fromBlocks (Matrix.diagonal d) 0 0 (endBlock u) := by
    ext i j : 1
    change specMatrix hn α u (E i) (E j) = _
    rw [specMatrix,Matrix.of_apply,← hL,← hH]
    simp only [E.injective.eq_iff]
    rcases i with i|⟨⟩|⟨⟩ <;> rcases j with j|⟨⟩|⟨⟩ <;>
      simp [d,endBlock,Matrix.diagonal_apply]
  rw [← Matrix.charpoly_reindex E.symm,he,Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_diagonal,endBlock_charpoly,split_prod hn]
  simp only [d,E,Equiv.ofBijective_apply,pairIx,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,Finset.prod_mul_distrib,ha.last,ha.sign,mul_one,mul_neg_one]

theorem spectrum (hn : 2 ≤ n) (α : J n → ℂ) (ha : Parameters hn α) (u : ℂ) :
    let form := fun x : J n → ℂ => (∑ i : Fin (n-1), x (lft i) * x (rgt i)) +
      x (lo hn) * x (hi hn)
    let S := Matrix.of fun i j : J n =>
      if i = lo hn then (if j = hi hn then u else 0)
      else if i = hi hn then (if j = lo hn then u else 0)
      else if i = j then u * α i else 0
    (∀ x, form (S.mulVec x) = u^2 * form x) ∧
      S.charpoly = ∏ i : J n, (Polynomial.X - Polynomial.C (u * α i)) :=
  ⟨spec_form hn α ha u,spec_charpoly hn α ha u⟩

end IT
end

end LiuInert
