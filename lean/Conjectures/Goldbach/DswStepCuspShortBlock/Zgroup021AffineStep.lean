import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup020LinearGroup
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup019HyperBound

section zAffineStep

/-! The interior transition on ordered pairs is a multiplicative
convolution with two exceptional parameters. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
open Arr
variable {K : Type} [Field K] {g : Lin K} {f : Lin K → ℂ}

def kernel (g : Lin K) (t : K) : K :=
  t * g.val.det / ((t*g.val.a+g.val.c) * (t*g.val.b+g.val.d))

def e₁ (g : Lin K) := -g.val.c/g.val.a
def e₂ (g : Lin K) := -g.val.d/g.val.b

lemma Full.left (hg : Full g) : e₁ g ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg.2.2.1) hg.1

lemma Full.right (hg : Full g) : e₂ g ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg.2.2.2) hg.2.1

lemma Full.diff (hg : Full g) : e₁ g ≠ e₂ g := by
  intro h
  have he := (div_eq_div_iff hg.1 hg.2.1).mp h
  apply det_ne g
  rw [det]
  linear_combination he

lemma Full.first_zero (hg : Full g) (t : K) : t*g.val.a+g.val.c=0 ↔ t=e₁ g :=
  by rw [e₁,eq_div_iff hg.1,eq_neg_iff_add_eq_zero]

lemma Full.second_zero (hg : Full g) (t : K) : t*g.val.b+g.val.d=0 ↔ t=e₂ g :=
  by rw [e₂,eq_div_iff hg.2.1,eq_neg_iff_add_eq_zero]

lemma Full.kernel_fact (hg : Full g) (t : K) :
    kernel g t = g.val.det / (g.val.a*g.val.b) * ((t-0)/((t-e₁ g)*(t-e₂ g))) := by
  have h₁ : (t-e₁ g)*g.val.a = t*g.val.a + g.val.c := by
    rw [e₁,sub_mul,div_mul_cancel₀ _ hg.1,sub_neg_eq_add]
  have h₂ : (t-e₂ g)*g.val.b = t*g.val.b + g.val.d := by
    rw [e₂,sub_mul,div_mul_cancel₀ _ hg.2.1,sub_neg_eq_add]
  rw [kernel,← h₁,← h₂,div_mul_div_comm,sub_zero,mul_comm t,mul_mul_mul_comm]
  congr 1
  ring

lemma Full.step (hg : Full g) (hf : Orbit f) (z t : Kˣ) :
    f (pair z * scale t * g) =
      affValue f ((z:K)*kernel g t) +
      (if (t:K)=e₁ g then f 1 else 0) +
      (if (t:K)=e₂ g then f (swap K) else 0) := by
  have he : dist (pair z * scale t * g) = (z:K)*kernel g t := by
    rw [dist,kernel,Units.val_mul,Units.val_mul,det_mul,det_mul,scale_val,det_dil,
      show (pair z).val.det=(z:K) by simp [Arr.det]]
    simp [dil,mul_assoc,mul_div_assoc]
  rw [hf.all,he]
  simp [dil,hg.first_zero,hg.second_zero]

variable [Fintype K] {χ : MulChar K ℂ} {μ : ℂ}

lemma Full.kernel_bound (hg : Full g) (hχ : χ ≠ 1) :
    ‖∑ t : Kˣ, χ (kernel g t)‖ ≤ 2 * Real.sqrt (Fintype.card K) := by
  have hz : χ (kernel g 0)=0 := by simp [kernel,MulChar.map_zero]
  have h := Hyper.sum_bound hχ hg.diff hg.left hg.right
  rw [← add_zero (∑ t : Kˣ, χ (kernel g t)),← hz,← units_sum (fun t => χ (kernel g t))]
  simp only [hg.kernel_fact,dswRoot_map_mul,← mul_sum,norm_mul,sub_zero]
  rw [Hyper.char_unit_norm _ (div_ne_zero (det_ne _) (mul_ne_zero hg.1 hg.2.1)),one_mul]
  simpa only [sub_zero] using h

def Equation (g : Lin K) (μ : ℂ) (f : Lin K → ℂ) :=
  ∀ h, (∑ t : Kˣ, f (h * scale t * g)) = μ * f h

lemma Equation.mode (he : Equation g μ f) (hg : Full g) (hf : Orbit f) (hχ : χ ≠ 1) :
    (∑ t : Kˣ, χ (kernel g t)) * mellin χ (fun z => f (pair z)) =
      μ * mellin χ (fun z => f (pair z)) := by
  have hx (t : Kˣ) :
      mellin χ (fun z => f (pair z * scale t * g)) =
        χ (kernel g t) * mellin χ (fun z => f (pair z)) := by
    simp only [hg.step hf,mellin_add,mellin_aff,mellin_scalar hχ,add_zero]
  rw [sum_mul,sum_congr rfl (fun t _ => (hx t).symm),
    ← mellin_sum χ (fun t z => f (pair z * scale t * g))]
  simp only [mellin]
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by rw [he (pair z),mul_left_comm]

lemma Equation.interior (he : Equation g μ f) (hg : Full g) (hf : Orbit f)
    (hl : 2 * Real.sqrt (Fintype.card K) < ‖μ‖) (z : Kˣ) :
    f (pair z)=f (pair 1) := by
  refine mellin_const (fun u => f (pair u)) (fun χ hχ => ?_) z 1
  by_contra h
  have hx := mul_right_cancel₀ h (he.mode hg hf hχ)
  exact hl.not_ge (hx ▸ hg.kernel_bound hχ)

end DSWBlock.Lin

end

end zAffineStep

section zPairBoundary

/-! Exclusion of large eigenvalues on the translation-invariant part. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
open Arr
variable {K : Type} [Field K] [Fintype K] {g : Lin K} {f : Lin K → ℂ} {μ : ℂ}

lemma large_ne (hl : 2 * Real.sqrt (Fintype.card K) < ‖μ‖) : μ ≠ 0 ∧ μ+2 ≠ 0 := by
  have hq : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α:=K)
  have hs := Real.sqrt_le_sqrt hq
  rw [Real.sqrt_one] at hs
  constructor
  · intro h
    rw [h,norm_zero] at hl
    linarith
  · intro h
    rw [eq_neg_of_add_eq_zero_left h,norm_neg,Complex.norm_ofNat] at hl
    linarith

lemma Equation.aff (he : Equation g μ f) (hg : Full g) (hf : Orbit f)
    (hl : 2 * Real.sqrt (Fintype.card K) < ‖μ‖) (h : Lin K)
    (hc : h.val.c ≠ 0) (hd : h.val.d ≠ 0) :
    f h = f (pair 1) := by
  rw [hf.aff hc hd,affValue,dite_eq_left (dist_ne hc hd)]
  exact he.interior hg hf hl _

lemma Equation.boundary (he : Equation g μ f) (hg : Full g) (hf : Orbit f)
    (hl : 2 * Real.sqrt (Fintype.card K) < ‖μ‖) :
    μ * f 1 = Fintype.card Kˣ * f (pair 1) ∧ f (swap K) = f 1 := by
  have h₁ : μ * f 1 = Fintype.card Kˣ * f (pair 1) := by
    rw [← he 1]
    convert sum_congr (s₂ := univ) (g := fun _ : Kˣ => f (pair 1)) rfl
      (fun t _ => he.aff hg hf hl (1 * scale t * g)
        (by simp [dil,hg.2.2.1]) (by simp [dil,hg.2.2.2])) using 1
    simp
  refine ⟨h₁,mul_left_cancel₀ (large_ne hl).1 ?_⟩
  rw [h₁,← he (swap K)]
  convert sum_congr (s₂ := univ) (g := fun _ : Kˣ => f (pair 1)) rfl
    (fun t _ => he.aff hg hf hl (swap K * scale t * g)
      (by simp [turn,dil,hg.1]) (by simp [turn,dil,hg.2.1])) using 1
  simp

lemma Equation.constant (he : Equation g μ f) (hg : Full g) (hf : Orbit f)
    (hl : 2 * Real.sqrt (Fintype.card K) < ‖μ‖) (h : Lin K) : f h=f 1 := by
  obtain ⟨h₁,h₂⟩ := he.boundary hg hf hl
  by_cases hc : h.val.c=0
  · exact hf.first hc
  by_cases hd : h.val.d=0
  · exact (hf.second hd).trans h₂
  rw [he.aff hg hf hl h hc hd]
  let u := Units.mk0 _ hg.left
  let v := Units.mk0 _ hg.right
  have huv : u ≠ v := fun e => hg.diff (congrArg Units.val e)
  have hstep (t : Kˣ) :
      f (pair 1 * scale t * g) = f (pair 1) +
        (if t=u then f 1 - f (pair 1) else 0) + (if t=v then f 1 - f (pair 1) else 0) := by
    have h₃ : (pair 1 * scale t * g).val.c = 0 ↔ t=u := by
      simp [dil,hg.first_zero,Units.ext_iff,u]
    have h₄ : (pair 1 * scale t * g).val.d = 0 ↔ t=v := by
      simp [dil,hg.second_zero,Units.ext_iff,v]
    by_cases ht : t=u
    · rw [hf.first (h₃.mpr ht),ite_eq_left ht,ite_eq_right (ht ▸ huv : t ≠ v)]
      ring
    by_cases hs : t=v
    · rw [hf.second (h₄.mpr hs),h₂,ite_eq_right ht,ite_eq_left hs]
      ring
    rw [he.aff hg hf hl _ (mt h₃.mp ht) (mt h₄.mp hs),ite_eq_right ht,ite_eq_right hs,add_zero,add_zero]
  have hx := he (pair 1)
  simp only [hstep,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul] at hx
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (μ+2) * (f (pair 1)-f 1) = 0 by linear_combination -hx - h₁)).resolve_left
  exact (large_ne hl).2

lemma Equation.vanish (he : Equation g μ f) (hg : Full g) (hf : Orbit f)
    (hl : 2 * Real.sqrt (Fintype.card K) < ‖μ‖) (hz : ∑ h, f h=0) (h : Lin K) : f h=0 := by
  rw [he.constant hg hf hl h]
  have hr : ∑ h, f h=∑ _ : Lin K, f 1 := sum_congr rfl fun x _ => he.constant hg hf hl x
  rw [hr,sum_const,card_univ,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end DSWBlock.Lin

end

end zPairBoundary

section zPairEigen

/-! A vector fixed by the diagonal torus that violates the spectral bound
would generate a representation on which the sum of all translations vanishes. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {K : Type} [Field K] [Fintype K] {g : Lin K} {μ : ℂ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Lin K) V} {v : V}

structure Eig (g : Lin K) (μ : ℂ) (ρ : Representation ℂ (Lin K) V) (v : V) : Prop where
  ne : v ≠ 0
  central : ∀ z, ρ (center z) v=v
  diagonal : ∀ t, ρ (scale t) v=v
  average : ∑ h, ρ h v=0
  eig : ∑ t, ρ (scale t*g) v=μ • v

def unip (ρ : Representation ℂ (Lin K) V) : Module.End ℂ V := ∑ x : K, ρ (shift x)

lemma unip_shift (ρ : Representation ℂ (Lin K) V) (x : K) : unip ρ * ρ (shift x)=unip ρ := by
  simp only [unip,sum_mul,← map_mul,shift_add]
  exact Equiv.sum_comp (Equiv.addRight x) (fun y => ρ (shift y))

lemma Eig.orbit (h : Eig g μ ρ v) (ℓ : Module.Dual ℂ V) :
    Orbit (fun a => ℓ (unip ρ (ρ a v))) where
  underShift x a := by
    rw [map_mul,mul_apply_eq_comp,← mul_apply_eq_comp,unip_shift]
  underCenter z a := by
    rw [center_comm,map_mul,mul_apply_eq_comp,h.central]
  underScale z a := by rw [map_mul,mul_apply_eq_comp,h.diagonal]

lemma Eig.eqn (h : Eig g μ ρ v) (ℓ : Module.Dual ℂ V) :
    Equation g μ (fun a => ℓ (unip ρ (ρ a v))) := by
  intro a
  have aux (t : Kˣ) : ρ (a * scale t * g) v = ρ a (ρ (scale t*g) v) := by
    rw [mul_assoc,map_mul,mul_apply_eq_comp]
  simp only [aux,← map_sum,h.eig,map_smul,smul_eq_mul]

lemma Eig.kill (h : Eig g μ ρ v) (hg : Full g)
    (hl : 2 * Real.sqrt (Fintype.card K) < ‖μ‖) (a : Lin K) : unip ρ (ρ a v)=0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ =>
    (h.eqn ℓ).vanish hg (h.orbit ℓ) hl ?_ a
  rw [← map_sum,← map_sum,h.average,map_zero,map_zero]

lemma Eig.cyclic (h : Eig g μ ρ v) [ρ.IsIrreducible]
    {L : Module.End ℂ V} (ha : ∀ a, L (ρ a v)=0) : L=0 := by
  let S : Subrepresentation ρ :=
    { toSubmodule :=
        { carrier := {w | ∀ a, L (ρ a w)=0}
          zero_mem' := fun a => by simp
          , add_mem' := fun hx hy a => by rw [map_add,map_add,hx a,hy a,add_zero]
          smul_mem' := fun c _ hx a => by rw [map_smul,map_smul,hx a,smul_zero] }
      apply_mem_toSubmodule := fun b _ hx a => by
        rw [← mul_apply_eq_comp (ρ a),← map_mul]
        exact hx (a*b) }
  have hv : v ∈ S := ha
  rcases eq_bot_or_eq_top S with hS|hS
  · rw [hS] at hv
    exact (h.ne hv).elim
  ext w
  have hw : w ∈ S := by rw [hS]; exact Submodule.mem_top
  change ∀ a, L (ρ a w)=0 at hw
  simpa using hw 1

structure Cusp (ρ : Representation ℂ (Lin K) V) : Prop where
  center_triv : ∀ z, ρ (center z) = 1
  vanish : unip ρ=0

lemma Eig.cusp (h : Eig g μ ρ v) [ρ.IsIrreducible] (hg : Full g)
    (hl : 2 * Real.sqrt (Fintype.card K) < ‖μ‖) : Cusp ρ := by
  refine ⟨fun z => sub_eq_zero.mp (h.cyclic ?_),h.cyclic (h.kill hg hl)⟩
  intro a
  rw [LinearMap.sub_apply,one_apply_eq_self,← mul_apply_eq_comp,← map_mul,
    center_comm,map_mul,mul_apply_eq_comp,h.central,sub_self]

end DSWBlock.Lin

end

end zPairEigen

section zPairReduce

/-! Reduction of the spectral estimate to irreducible cuspidal representations. -/
noncomputable section
open Finset Module
open scoped Classical
namespace DSWBlock.Lin
variable {K : Type} [Field K] [Fintype K] {g : Lin K} {μ : ℂ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Lin K) V} {v : V}

lemma Eig.restrict (h : Eig g μ ρ v) (S : Subrepresentation ρ) (hv : v ∈ S) :
    Eig g μ S.toRepresentation (⟨v,hv⟩ : S.toSubmodule) where
  ne e := h.ne (congrArg Subtype.val e)
  central z := Subtype.ext (h.central z)
  diagonal z := Subtype.ext (h.diagonal z)
  average := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact h.average
  eig := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact h.eig

lemma Eig.quotient (h : Eig g μ ρ v) (S : Subrepresentation ρ) (hv : v ∉ S) :
    Eig g μ S.quotient (S.toSubmodule.mkQ v) where
  ne e := hv ((Submodule.Quotient.mk_eq_zero S.toSubmodule).mp e)
  central z := congrArg S.toSubmodule.mkQ (h.central z)
  diagonal z := congrArg S.toSubmodule.mkQ (h.diagonal z)
  average := by
    change ∑ t, S.toSubmodule.mkQ (ρ t v)=0
    rw [← map_sum,h.average,map_zero]
  eig := by
    change ∑ t, S.toSubmodule.mkQ (ρ (scale t*g) v)=μ • S.toSubmodule.mkQ v
    rw [← map_sum,h.eig,map_smul]

def CuspBound (g : Lin K) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {σ : Representation ℂ (Lin K) W} [σ.IsIrreducible] {w : W} {a : ℂ},
    Cusp σ → Eig g a σ w → ‖a‖ ≤ 2 * Real.sqrt (Fintype.card K)

theorem Eig.bound [FiniteDimensional ℂ V] (h : Eig g μ ρ v) (hg : Full g) (hb : CuspBound g) :
    ‖μ‖ ≤ 2 * Real.sqrt (Fintype.card K) := by
  by_contra! hl
  suffices aux : ∀ n : ℕ, ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      {σ : Representation ℂ (Lin K) W} {w : W}, finrank ℂ W=n → Eig g μ σ w → False from
    aux _ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ σ w hn he
    by_cases hs : ∀ S : Subrepresentation σ, S=⊥ ∨ S=⊤
    · let : Nontrivial (Subrepresentation σ) :=
        ⟨⊥,⊤,fun e => he.ne (show w ∈ (⊥ : Subrepresentation σ) by rw [e]; exact Submodule.mem_top)⟩
      let : σ.IsIrreducible := ⟨hs⟩
      exact hl.not_ge (hb (he.cusp hg hl) he)
    push Not at hs
    obtain ⟨S,h₀,h₁⟩ := hs
    subst n
    by_cases hw : w ∈ S
    · have hx : S.toSubmodule ≠ ⊤ := fun e => h₁ (Subrepresentation.toSubmodule_injective e)
      exact ih _ (Submodule.finrank_lt hx) rfl (he.restrict S hw)
    · have hx : S.toSubmodule ≠ ⊥ := fun e => h₀ (Subrepresentation.toSubmodule_injective e)
      have hp := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hx)
      have hlt : finrank ℂ (W ⧸ S.toSubmodule) < finrank ℂ W := by
        rw [← S.toSubmodule.finrank_quotient_add_finrank]
        exact Nat.lt_add_of_pos_right hp
      exact ih _ hlt rfl (he.quotient S hw)

end DSWBlock.Lin

end

end zPairReduce

section zPairTrace

/-! The eigenvalue is the sum of the character on the diagonal coset
when the space of diagonal invariants is one-dimensional. -/
noncomputable section
open Finset Module
open scoped Classical
namespace DSWBlock.Lin

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma char_sum {A : Type} [Group A] [Fintype A] [FiniteDimensional ℂ V]
    (σ : Representation ℂ A V) :
    ∑ a, σ.character a = Fintype.card A * (finrank ℂ σ.invariants : ℂ) := by
  let := invertibleOfNonzero (show (Nat.card A : ℂ) ≠ 0 by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hx := σ.card_inv_mul_sum_char_eq_finrank
  rw [Nat.card_eq_fintype_card] at hx
  rw [← hx,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]

variable {K : Type} [Field K] [Fintype K] {g : Lin K} {μ : ℂ}
    {ρ : Representation ℂ (Lin K) V} {v : V}

def splitRep (ρ : Representation ℂ (Lin K) V) : Representation ℂ Kˣ V where
  toFun t := ρ (scale t)
  map_one' := by simp
  map_mul' t s := by rw [← scale_mul,map_mul]

def mult (ρ : Representation ℂ (Lin K) V) := finrank ℂ (splitRep ρ).invariants

def adjOp (ρ : Representation ℂ (Lin K) V) (g : Lin K) : Module.End ℂ V :=
  ∑ t : Kˣ, ρ (scale t*g)

lemma adj_mem (ρ : Representation ℂ (Lin K) V) (g : Lin K) (x : V) :
    adjOp ρ g x ∈ (splitRep ρ).invariants := by
  intro s
  change ρ (scale s) (adjOp ρ g x)=adjOp ρ g x
  rw [← mul_apply_eq_comp,adjOp,mul_sum]
  simp only [← map_mul,← mul_assoc,scale_mul]
  exact congrArg (fun L : Module.End ℂ V => L x) (Equiv.sum_comp (Equiv.mulLeft s) (fun t => ρ (scale t*g)))

variable [FiniteDimensional ℂ V]

lemma Eig.mult_pos (h : Eig g μ ρ v) : 0 < mult ρ := by
  refine Nat.pos_of_ne_zero fun e => h.ne ?_
  have hv : v ∈ (splitRep ρ).invariants := h.diagonal
  rw [Submodule.finrank_eq_zero.mp e] at hv
  exact hv

lemma Eig.trace (h : Eig g μ ρ v) (hm : mult ρ = 1) :
    ∑ t, ρ.character (scale t*g)=μ := by
  let σ := splitRep ρ
  let := invertibleOfNonzero (show (Fintype.card Kˣ : ℂ) ≠ 0 by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hs : ℂ ∙ v = σ.invariants :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h.diagonal))
      ((finrank_span_singleton h.ne).trans hm.symm)
  have hp : σ.averageMap * adjOp ρ g = adjOp ρ g := by
    ext x
    exact σ.averageMap_id _ (adj_mem ρ g x)
  have hq : adjOp ρ g * σ.averageMap = μ • σ.averageMap := by
    ext x
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hs.symm ▸ σ.averageMap_invariant x :
      σ.averageMap x ∈ ℂ ∙ v)
    have he : adjOp ρ g v=μ • v := by rw [adjOp,LinearMap.sum_apply,h.eig]
    rw [mul_apply_eq_comp,LinearMap.smul_apply,← hc,map_smul,he,smul_comm]
  change finrank ℂ σ.invariants=1 at hm
  change ∑ t, LinearMap.trace ℂ V (ρ (scale t * g))=μ
  rw [← map_sum,← show adjOp ρ g=∑ t, ρ (scale t*g) from rfl,← hp,
    LinearMap.trace_mul_comm,hq,map_smul,σ.isProj_averageMap.trace,hm,Nat.cast_one,smul_eq_mul,mul_one]

end DSWBlock.Lin

end

end zPairTrace

section zSplitCharacter

/-! Values of a cuspidal character on triangular matrices. -/
noncomputable section
open Finset Module
open scoped Classical
namespace DSWBlock.Lin
open Arr
variable {K : Type} [Field K] [Fintype K] {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Lin K) V}

omit [Fintype K] in
lemma char_eq (ρ : Representation ℂ (Lin K) V) {a b : Lin K}
    (s : Lin K) (hs : s*b=a*s) : ρ.character a=ρ.character b := by
  rw [← ρ.char_conj b s,hs,mul_inv_cancel_right]

lemma Cusp.scalar (h : Cusp ρ) (z : Kˣ) (a : Lin K) :
    ρ.character (center z*a)=ρ.character a := by
  rw [Representation.character,dswRoot_map_mul,h.center_triv,one_mul]
  rfl

lemma Cusp.translate (h : Cusp ρ) (g : Lin K) : ∑ b, ρ.character (shift b*g)=0 := by
  simp only [Representation.character,dswRoot_map_mul,← map_sum,← sum_mul]
  rw [← show unip ρ=∑ x, ρ (shift x) from rfl,h.vanish,zero_mul,map_zero]

lemma Cusp.split_reg (h : Cusp ρ) {x y : Kˣ} (hne : x ≠ y) (b : K) :
    ρ.character (small x y b)=0 := by
  have hxy : (y:K)-x ≠ 0 := sub_ne_zero.mpr fun e => hne (Units.ext e.symm)
  have he (t : K) : ρ.character (shift t*small x y b) = ρ.character (small x y b) := by
    apply char_eq ρ (shift (t*y/((y:K)-x)))
    apply Units.ext
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [upper]
    field_simp
    ring
  have hx := h.translate (small x y b)
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma Cusp.diag (h : Cusp ρ) [FiniteDimensional ℂ V] (x : Kˣ) :
    ρ.character (scale x)=if x=1 then (finrank ℂ V:ℂ) else 0 := by
  split
  · rename_i he
    rw [he,scale_one,ρ.char_one]
  rename_i he
  exact h.split_reg he 0

lemma Cusp.dimension (h : Cusp ρ) [FiniteDimensional ℂ V] :
    (finrank ℂ V:ℂ)=Fintype.card Kˣ * (mult ρ:ℂ) := by
  have hx := char_sum (splitRep ρ)
  change ∑ x, ρ.character (scale x) = _ at hx
  simpa [h.diag,mult] using hx

lemma Cusp.shift_nonzero (h : Cusp ρ) [FiniteDimensional ℂ V] {b : K} (hb : b ≠ 0) :
    ρ.character (shift b) = -(mult ρ:ℂ) := by
  have he (t : Kˣ) : ρ.character (shift t) = ρ.character (shift b) := by
    apply char_eq ρ (scale (t / Units.mk0 _ hb))
    rw [scale_shift]
    simp [hb]
  have hx := h.translate 1
  rw [units_sum] at hx
  simp only [mul_one,he,sum_const,card_univ,nsmul_eq_mul,shift_zero,ρ.char_one,h.dimension] at hx
  apply mul_left_cancel₀ (show (Fintype.card Kˣ : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_left hx

lemma Cusp.small_val (h : Cusp ρ) [FiniteDimensional ℂ V] (x y : Kˣ) (b : K) :
    ρ.character (small x y b) = if x=y then
      (if b=0 then (finrank ℂ V:ℂ) else -(mult ρ:ℂ)) else 0 := by
  by_cases e : x=y
  · subst y
    rw [ite_eq_left rfl]
    have he : small x x b=center x * shift (b/x) := by
      apply Units.ext
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.scalar,upper]
      field_simp
    rw [he,h.scalar]
    split
    · rename_i hb
      rw [hb,zero_div,shift_zero,ρ.char_one]
    · rename_i hb
      exact h.shift_nonzero (div_ne_zero hb x.ne_zero)
  rw [ite_eq_right e,h.split_reg e]

end DSWBlock.Lin

end

end zSplitCharacter

section zBigCharacter

/-! In the big cell the trace and determinant determine the conjugacy class. -/
noncomputable section
open Finset Module
open scoped Classical
namespace DSWBlock.Lin
open Arr
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module ℂ V]

def detU (g : Lin K) : Kˣ := Units.mk0 _ (det_ne g)
@[simp] lemma detU_coe (g : Lin K) : (detU g : K)=g.val.det := rfl

def cls (ρ : Representation ℂ (Lin K) V) (u : Kˣ) (t : K) : ℂ :=
  ρ.character (big 1 u 0 t)

lemma char_big (ρ : Representation ℂ (Lin K) V) {g : Lin K} (hc : g.val.c ≠ 0) :
    ρ.character g=cls ρ (detU g) (tr g) := by
  apply char_eq ρ (small 1 (Units.mk0 _ hc) g.val.a)
  apply Units.ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [tr,Arr.det] <;> ring

lemma char_big_cell (ρ : Representation ℂ (Lin K) V) (c h : Kˣ) (a t : K) :
    ρ.character (big c h a t)=cls ρ h t := by
  rw [char_big ρ (by simp),big_tr]
  exact congrArg (fun x => cls ρ x t) (Units.ext (big_det c h a t))

lemma cls_pair (ρ : Representation ℂ (Lin K) V) (x y : Kˣ) :
    cls ρ (x*y) ((x:K)+y)=ρ.character (small y x (-1)) := by
  have he : cls ρ (x*y) ((x:K)+y) = ρ.character (big 1 (x*y) x ((x:K)+y)) :=
    (char_big_cell ρ ..).symm
  rw [he]
  apply char_eq ρ (swap K)
  apply Units.ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [turn]

lemma val_adj (g : Lin K) : (center (detU g)*g⁻¹).val=g.val.adj := by
  rw [Units.val_mul,center_val,detU_coe,← adj_mul, mul_assoc,Units.mul_inv,mul_one]

variable [Fintype K] [FiniteDimensional ℂ V] {ρ : Representation ℂ (Lin K) V}

lemma Cusp.cls_pair (h : Cusp ρ) (x y : Kˣ) :
    cls ρ (x*y) ((x:K)+y)=if x=y then -(mult ρ:ℂ) else 0 := by
  rw [Lin.cls_pair,h.small_val]
  simp [eq_comm]

lemma Cusp.inverse (h : Cusp ρ) (g : Lin K) : ρ.character g⁻¹=ρ.character g := by
  rw [← h.scalar (detU g)]
  by_cases hc : g.val.c=0
  · obtain ⟨x,y,b,rfl⟩ := of_small hc
    have he : center (detU (small x y b))*(small x y b)⁻¹=small y x (-b) := by
      apply Units.ext
      rw [val_adj]
      simp [adj]
    rw [he,h.small_val,h.small_val]
    simp [eq_comm]
  have hn : (center (detU g)*g⁻¹).val.c ≠ 0 := by rw [val_adj]; exact neg_ne_zero.mpr hc
  rw [char_big ρ hn,char_big ρ hc]
  have he : detU (center (detU g)*g⁻¹)=detU g := Units.ext (by rw [detU_coe,detU_coe,val_adj,det_adj])
  rw [he,tr,tr,val_adj]
  simp [adj,add_comm]

end DSWBlock.Lin

end

end zBigCharacter

section zNormOne

/-! Parametrize the norm-one group by the projective line, using a
single nonrational point. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {x v : E}

def normOne (K : Type) [Field K] [Fintype K] [Algebra K E] [Module.Finite K E]
    (x : E) := project K (bar K E x) x

omit [Fintype E] in
lemma off_scalar (hx : bar K E x ≠ x) (a : K) : algebraMap K E a - x ≠ 0 := by
  exact sub_ne_zero.mpr fun e => hx (e ▸ bar_scalar a)

lemma normOne_mul (h : DegreeTwo K E) (hx : bar K E x ≠ x) (t : Option K) :
    normOne K x t * bar K E (normOne K x t) = 1 := by
  cases t with
  | none => simp [normOne,project]
  | some a =>
    have h₁ := off_scalar hx a
    have h₂ := off_scalar (show bar K E (bar K E x) ≠ bar K E x by
      rw [h.invol]; exact hx.symm) a
    simp only [normOne,project,map_div₀,map_sub,bar_scalar,h.invol]
    rw [div_mul_div_cancel₀ h₁,div_self h₂]

omit [Fintype E] in
lemma normOne_ne (hx : bar K E x ≠ x) (a : K) : normOne K x (some a) ≠ 1 := by
  rw [normOne,project,Ne,div_eq_one_iff_eq (off_scalar hx a)]
  exact fun he => hx (sub_right_injective he)

omit [Fintype E] in
lemma normOne_inj (hx : bar K E x ≠ x) : Function.Injective (normOne K x) := by
  rintro (_|a) (_|b) he
  · rfl
  · exact (normOne_ne hx b he.symm).elim
  · exact (normOne_ne hx a he).elim
  simp only [normOne,project] at he
  have ht := (div_eq_div_iff (off_scalar hx a) (off_scalar hx b)).mp he
  have e : (algebraMap K E a - algebraMap K E b) * (bar K E x - x)=0 := by
    linear_combination ht
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hx))
  exact congrArg some ((algebraMap K E).injective hu)

lemma normOne_onto (h : DegreeTwo K E) (hx : bar K E x ≠ x)
    (hv : v * bar K E v = 1) : ∃ t : Option K, normOne K x t = v := by
  by_cases he : v=1
  · exact ⟨none,he.symm⟩
  let b := (v*x-bar K E x)/(v-1)
  have h₁ := sub_ne_zero.mpr he
  have h₂ : bar K E v - 1 ≠ 0 := sub_ne_zero.mpr
    (fun e => he ((bar K E).injective (e.trans (map_one _).symm)))
  have hb : bar K E b = b := by
    unfold b
    rw [map_div₀,map_sub,map_mul,h.invol,map_sub,map_one,div_eq_div_iff h₂ h₁]
    linear_combination (bar K E x - x) * hv
  obtain ⟨a,ha⟩ := (fixed_iff b).mp hb
  refine ⟨some a,?_⟩
  rw [normOne,project,div_eq_iff (off_scalar hx a)]
  have ht : algebraMap K E a * (v-1)=v*x-bar K E x := (eq_div_iff h₁).mp ha
  linear_combination -ht

end DSWBlock.Hyper

end

end zNormOne
