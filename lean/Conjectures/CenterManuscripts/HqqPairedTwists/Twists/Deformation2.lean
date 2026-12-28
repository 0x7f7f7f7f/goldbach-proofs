import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Deformation1

-- Twists.Pic.Pair
section

/-! Complementary families have product given by complete fibres.
This prevents any loss of zeros under specialization. -/
namespace HqqPT.Pic
open Modular Modular.HqqCM UpperHalfPlane Curve Filter Topology Finset
open scoped Manifold Classical

noncomputable section
variable {ι β : Type} [Fintype ι] [Fintype β] {N L : ℕ} [NeZero N] [NeZero L]
variable {M : Motion N L ι β} {m m' : ι × β → ℕ} {w x : ℍ} {d : ℕ}

abbrev Space (N : ℕ) (ι : Type) [Fintype ι] (d : ℕ) :=
  Window N (poleBound N ι d)

def leading {a : ℤ} (s : ℍ → Window N a) (x : ℍ) := lead N a (s x)

structure Matched (M : Motion N L ι β) (m m' : ι × β → ℕ) (d : ℕ) (w : ℍ)
    (s t : ℍ → Space N ι d) : Prop where
  chart : Chart N (M.p w) (M.v w)
  balanced : ∀ r, m r + m' r = d
  left : Interpolates M d m m' w s
  right : Interpolates M d m' m w t

variable {s t : ℍ → Space N ι d}

theorem matched_moving (hm : ∀ r, m r + m' r = d)
    (h : M.ObstructionFree m) (h' : M.ObstructionFree m') :
    ∀ᶠ w in codiscrete ℍ, ∃ s t, Matched M m m' d w s t := by
  have hm' : ∀ r, m' r + m r = d := fun r => (add_comm _ _).trans (hm r)
  filter_upwards [M.regular,interpolate_motion hm h,interpolate_motion hm' h'] with w hw ha hb
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  exact ⟨s,t,hw,hm,hs,ht⟩

theorem Matched.symm (h : Matched M m m' d w s t) : Matched M m' m d w t s :=
  ⟨h.chart,fun r => (add_comm _ _).trans (h.balanced r),h.right,h.left⟩

theorem Matched.orders (h : Matched M m m' d w s t)
    (hx : Chart N (M.p x) (M.v x)) (hu : unrelated (M.v x) (M.v w)) (y : ℍ) :
    orderAt (initialPower M x d * initialPower M w d) y ≤
      orderAt ((s x).val * (t x).val) y := by
  have hs := h.left.conditions h.chart hx
  have ht := h.right.conditions h.chart hx
  have fs := (mem_functions.mp (s x).prop.1).mdifferentiable
  have ft := (mem_functions.mp (t x).prop.1).mdifferentiable
  have hf := (window_mul (s x).prop (t x).prop).1
  rw [order_mul (mem_functions.mp (initial_monic M x d).weak).mdifferentiable
    (mem_functions.mp (initial_monic M w d).weak).mdifferentiable]
  by_cases hp : polynomial (M.v x) univ y = 0
  · have hn : initialPower M w d y ≠ 0 := by
      apply pow_ne_zero
      obtain ⟨i,-,e⟩ := polynomial_zero.mp hp
      rw [ne_eq,polynomial_zero]
      rintro ⟨j,-,ej⟩
      exact hu i j (e.symm.trans ej)
    rw [orderAt_of_ne_zero hn,add_zero]
    exact hx.check hf (fun r => ((hs.1 r).mul (ht.1 r) fs ft).weaken (h.balanced r).ge) y
  have hn : initialPower M x d y ≠ 0 := pow_ne_zero _ hp
  rw [orderAt_of_ne_zero hn,zero_add]
  exact h.chart.check hf (fun r => ((hs.2 r).mul (ht.2 r) fs ft).weaken (h.symm.balanced r).ge) y

theorem Matched.product (h : Matched M m m' d w s t) (x : ℍ) :
    (s x).val * (t x).val =
      (leading s x * leading t x) • (initialPower M x d * initialPower M w d) := by
  have e : ∀ᶠ x in codiscrete ℍ, (s x).val * (t x).val =
      (leading s x * leading t x) • (initialPower M x d * initialPower M w d) := by
    filter_upwards [M.away w] with x hx
    exact product_from_orders (s x) (t x)
      ((initial_monic M x d).mul (initial_monic M w d)) (h.orders hx.1 hx.2)
  funext y
  have a : (fun x => ((s x).val * (t x).val) y) ∈ functions L :=
    (functions L).mul_mem (values_mem h.left.1.1 y) (values_mem h.right.1.1 y)
  have b : (fun x => ((leading s x * leading t x) •
      (initialPower M x d * initialPower M w d)) y) ∈ functions L :=
    (functions L).mul_mem ((functions L).mul_mem (h.left.1.1 (lead _ _)) (h.right.1.1 (lead _ _)))
      ((functions L).mul_mem (pow_mem (M.polynomial_mem univ y) d)
        ((functions L).algebraMap_mem (initialPower M w d y)))
  exact congrFun (typical_eq (mem_functions.mp a).mdifferentiable (mem_functions.mp b).mdifferentiable
    (e.mono fun _ eq => congrFun eq y)) x

theorem Matched.lead_ne (h : Matched M m m' d w s t) : leading s ≠ 0 := by
  obtain ⟨x,h₁,h₂⟩ := typical_exists (h.left.nonzero.and h.right.nonzero)
  intro hn
  apply functions_no_zero (s x).prop.1 (t x).prop.1 h₁ h₂
  rw [h.product,hn,Pi.zero_apply,zero_mul,zero_smul]

end
end HqqPT.Pic

end

-- Twists.Pic.Normalize
section

/-! The leading cusp coefficient has the least vanishing order among all
coordinates of a section. Otherwise, at a generic w the complementary
product would have too small an order in the parameter. -/
namespace HqqPT.Pic
open Modular Modular.HqqCM UpperHalfPlane Curve Filter Topology Finset Module
open scoped Manifold Classical

noncomputable section
variable {ι β : Type} [Fintype ι] [Fintype β] {N L : ℕ} [NeZero N] [NeZero L]
variable {a : ℤ} {z : ℍ} {n : ℕ}

def deep {s : ℍ → Window N a} (hs : SectionOver (functions L) s) (z : ℍ) (n : ℕ) :
    Submodule ℂ (Module.Dual ℂ (Window N a)) :=
  { carrier := {l | Vanishes z n (fun x => l (s x))}
    zero_mem' := vanishes_zero _ _, add_mem' := fun hf hg => Vanishes.add hf hg
    smul_mem' := fun c l h => Vanishes.scale h (mem_functions.mp (hs l)).mdifferentiable
      (mdifferentiable_const (c := c)) }

theorem typical_order {s : ℍ → Window N a} (hs : SectionOver (functions L) s)
    (l : Module.Dual ℂ (Window N a))
    (hn : ¬Vanishes z n (fun x => l (s x))) :
    ∀ᶠ y in codiscrete ℍ, orderAt (fun x => (s x).val y) z < n := by
  obtain ⟨φ,hφ,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show l ∉ deep hs z n from hn) inferInstance
  let v := (Module.evalEquiv ℂ (Window N a)).symm φ
  have he : l v ≠ 0 := by
    unfold v
    rw [Module.apply_evalEquiv_symm_apply]
    exact hφ
  have hv : v.val ≠ 0 := by
    intro h
    exact he (by rw [show v=0 from Subtype.ext h,map_zero])
  have hk : deep hs z n ≤ LinearMap.ker φ := Submodule.map_le_iff_le_comap.mp hp.le
  filter_upwards [typical_ne (mem_functions.mp v.prop.1).mdifferentiable hv] with y hy
  apply lt_of_not_ge
  intro h
  have hz : φ (atPoint _ y) = 0 :=
    hk (show atPoint _ y ∈ deep hs z n from h)
  exact hy ((Module.apply_evalEquiv_symm_apply ℂ (Window N a) (atPoint _ y) φ).trans hz)

variable {M : Motion N L ι β} {m m' : ι × β → ℕ} {w : ℍ} {d : ℕ}
variable {s t : ℍ → Space N ι d}

theorem Matched.lead_mem (h : Matched M m m' d w s t) : leading s ∈ functions L :=
  h.left.1.1 (lead _ _)

theorem Matched.lead_order (h : Matched M m m' d w s t) (x : ℍ) :
    (ord (leading s) x : ℕ∞) = orderAt (leading s) x :=
  ENat.natCast_toNat (order_finite (mem_functions.mp h.lead_mem).mdifferentiable h.lead_ne x)

theorem Matched.minimal (h : Matched M m m' d w s t) (z : ℍ)
    (l : Module.Dual ℂ (Space N ι d)) :
    orderAt (leading s) z ≤ orderAt (fun x => l (s x)) z := by
  let r := ord (leading s) z
  let u := ord (leading t) z
  rw [← h.lead_order]
  by_contra hn
  have hs : ¬Vanishes z r (fun x => l (s x)) := hn
  have ht : ¬Vanishes z (u+1) (leading t) := by
    rw [Vanishes,← h.symm.lead_order]
    exact fun e => Nat.not_succ_le_self u (Nat.cast_le.mp e)
  obtain ⟨y,hy,hy'⟩ := typical_exists ((typical_order h.left.1.1 l hs).and
    (typical_order h.right.1.1 (lead _ _) ht))
  have ht' : orderAt (fun x => (t x).val y) z ≤ u := by
    generalize orderAt (fun x => (t x).val y) z = v at hy' ⊢
    induction v using ENat.recTopCoe with
    | top => exact False.elim (not_lt_of_ge le_top hy')
    | coe n => exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.cast_lt.mp hy'))
  have hlt : orderAt (fun x => (s x).val y) z + orderAt (fun x => (t x).val y) z <
      (r:ℕ∞) + u := lt_of_le_of_lt (add_le_add le_rfl ht')
        ((ENat.add_lt_add_iff_right (ENat.natCast_ne_top u)).mpr hy)
  have he : (fun x => (s x).val y) * (fun x => (t x).val y) =
      (leading s * leading t) * fun x => initialPower M x d y * initialPower M w d y :=
    funext fun x => congrFun (h.product x) y
  have hF : (fun x => initialPower M x d y * initialPower M w d y) ∈ functions L :=
    (functions L).mul_mem (pow_mem (M.polynomial_mem univ y) d)
      ((functions L).algebraMap_mem (initialPower M w d y))
  rw [← order_mul (mem_functions.mp (values_mem h.left.1.1 y)).mdifferentiable
    (mem_functions.mp (values_mem h.right.1.1 y)).mdifferentiable,he,
    order_mul (mem_functions.mp (mul_mem h.lead_mem h.symm.lead_mem)).mdifferentiable
      (mem_functions.mp hF).mdifferentiable,
    order_mul (mem_functions.mp h.lead_mem).mdifferentiable
      (mem_functions.mp h.symm.lead_mem).mdifferentiable,← h.lead_order,← h.symm.lead_order] at hlt
  exact (not_lt_of_ge (le_add_of_nonneg_right zero_le)) hlt

end
end HqqPT.Pic

end

-- Twists.Pic.Primitive
section

/-! Normalize both sections globally at a cusp. The coefficients have
no interior poles, even at parameters where the constraints coalesce. -/
namespace HqqPT.Pic
open Modular Modular.HqqCM UpperHalfPlane Curve Filter Topology Finset Module
open scoped Manifold MatrixGroups Classical

noncomputable section
variable {N L : ℕ} [NeZero N] [NeZero L]

theorem functions_divide {f g : ℍ → ℂ} (hf : f ∈ functions N) (hg : g ∈ functions N)
    (hne : f ≠ 0) (h : ∀ z, orderAt f z ≤ orderAt g z) :
    ∃ k ∈ functions N, g = f*k := by
  have mf := (mem_functions.mp hf).mdifferentiable
  obtain ⟨k,hk,e⟩ := exists_eq_mul_of_orderAt_le
    (mem_functions.mp hg).mdifferentiable mf h
  refine ⟨k,weak_zero ?_ ?_,e⟩
  · intro γ hγ
    have he : (fun z : ℍ => k (γ • z)) * f = k * f := by
      rw [mul_comm k,← e]
      funext z
      rw [Pi.mul_apply,← periodic_functions hg γ hγ z,e,Pi.mul_apply,
        periodic_functions hf γ hγ z,mul_comm]
    have he' : ((fun z : ℍ => k (γ • z)) - k) * f = 0 := by rw [sub_mul,he,sub_self]
    exact congrFun (sub_eq_zero.mp (((UpperHalfPlane.mul_eq_zero_iff
      ((hk.comp_smul γ).sub hk) mf).mp he').resolve_right hne))
  intro γ
  obtain ⟨F,hF⟩ := (mem_functions.mp hf).expansion γ
  obtain ⟨G,hG⟩ := (mem_functions.mp hg).expansion γ
  simp only [zpow_zero,one_mul] at hF hG
  have hn : F.series ≠ 0 := by
    intro eq
    apply hne
    funext z
    simpa [QSeriesFunction.series_eq_zero.mp eq] using hF (γ⁻¹ • z)
  let k' := fun z : ℍ => k (γ • z)
  have eq : G.toFun = k' * F.toFun := by
    funext z
    rw [← hG,e,Pi.mul_apply,Pi.mul_apply,← hF,mul_comm]
  obtain ⟨K,eK⟩ := QSeriesFunction.dvd_of_coe_eq_mul (hk.comp_smul γ) hn eq
  have hK : k' = K.toFun := by
    apply F.hasQExpansion.mul_right_cancel hn (hk.comp_smul γ) K.mdifferentiable
    rw [← eq,eK,map_mul,mul_comm]
  exact ⟨K,congrFun hK⟩

theorem section_divide {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {s : ℍ → V} {c : ℍ → ℂ} (hs : SectionOver (functions L) s)
    (hc : c ∈ functions L) (hn : c ≠ 0)
    (h : ∀ z, ∀ l : Module.Dual ℂ V, orderAt c z ≤ orderAt (fun x => l (s x)) z) :
    ∃ t : ℍ → V, SectionOver (functions L) t ∧ ∀ x, s x = c x • t x := by
  let b := finBasis ℂ V
  choose f hf e using fun i => functions_divide hc (hs (b.coord i)) hn (fun z => h z _)
  let t := fun x => ∑ i, f i x • b i
  refine ⟨t,section_sum univ (s := fun i x => f i x • b i)
    (fun i _ => (section_const _).smul (hf i)),fun x => ?_⟩
  have he (i) : b.coord i (s x) = c x * f i x := congrFun (e i) x
  dsimp only [t]
  rw [Finset.smul_sum]
  simp only [smul_smul,← he,Basis.coord_apply]
  exact (b.sum_repr (s x)).symm

variable {ι β : Type} [Fintype ι] [Fintype β] {M : Motion N L ι β}
variable {m m' : ι × β → ℕ} {w : ℍ} {d : ℕ} {s t : ℍ → Space N ι d}

def Normal (M : Motion N L ι β) (m m' : ι × β → ℕ) (d : ℕ) (w : ℍ)
    (s : ℍ → Space N ι d) : Prop :=
  Interpolates M d m m' w s ∧ ∀ x, leading s x = 1

theorem Matched.normalize (h : Matched M m m' d w s t) : ∃ u, Normal M m m' d w u := by
  obtain ⟨u,hu,he⟩ := section_divide h.left.1.1 h.lead_mem h.lead_ne h.minimal
  have hn := typical_ne (mem_functions.mp h.lead_mem).mdifferentiable h.lead_ne
  have hlead : leading u = fun _ => 1 := by
    apply typical_eq (mem_functions.mp (hu (lead _ _))).mdifferentiable mdifferentiable_const
    filter_upwards [hn] with x hx
    have e : leading s x = leading s x * leading u x := congrArg
      (lead N (poleBound N ι d)) (he x) |>.trans (map_smul _ _ _)
    exact mul_left_cancel₀ hx (e.symm.trans (mul_one _).symm)
  refine ⟨u,⟨admissible_typical (M.constraints_operate (poleBound N ι d) m m' w) hu ?_,?_⟩,congrFun hlead⟩
  · filter_upwards [hn] with x hx
    have e := h.left.1.2 x
    rw [he,map_smul] at e
    exact (smul_eq_zero.mp e).resolve_left hx
  intro hu₀
  exact h.left.2 (funext fun x => by rw [he,hu₀,Pi.zero_apply,smul_zero])

structure Partners (M : Motion N L ι β) (m m' : ι × β → ℕ) (d : ℕ) (w : ℍ)
    (s t : ℍ → Space N ι d) : Prop extends Matched M m m' d w s t where
  normalized : ∀ x, leading s x = 1
  normalized' : ∀ x, leading t x = 1

theorem Partners.swap (h : Partners M m m' d w s t) : Partners M m' m d w t s :=
  ⟨h.toMatched.symm,h.normalized',h.normalized⟩

theorem Partners.factor (h : Partners M m m' d w s t) (x : ℍ) :
    (s x).val * (t x).val = initialPower M x d * initialPower M w d := by
  rw [h.toMatched.product,h.normalized,h.normalized',one_mul,one_smul]

theorem partners_exist (hm : ∀ r, m r + m' r = d)
    (h : M.ObstructionFree m) (h' : M.ObstructionFree m') :
    ∀ᶠ w in codiscrete ℍ, ∃ s t, Partners M m m' d w s t := by
  filter_upwards [matched_moving hm h h'] with w hw
  obtain ⟨s,t,hst⟩ := hw
  obtain ⟨u,h₁,h₂⟩ := hst.normalize
  obtain ⟨v,h₃,h₄⟩ := hst.symm.normalize
  exact ⟨u,v,⟨hst.chart,hm,h₁,h₃⟩,h₂,h₄⟩

end
end HqqPT.Pic

end
