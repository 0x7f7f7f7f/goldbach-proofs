import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Alphabet
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.EicConjugate

noncomputable section
open scoped Classical
open EIC
namespace ACG

/-- The Cartan part is the lattice pairing. Opposite root vectors have pairing minus one. -/
def form (K : Type) [Field K] : Space K →ₗ[K] Space K →ₗ[K] K :=
  LinearMap.mk₂ K (fun u v : Space K =>
    (∑ i : I, charge (e i) v.1 * u.1 i) - ∑ b : Root, coord u (-b.val) * v.2 b)
    (by intros; simp [mul_add, add_mul, Finset.sum_add_distrib]; ring)
    (by intros; simp [mul_sub, Finset.mul_sum, mul_assoc, mul_left_comm])
    (by intros; simp [mul_add, add_mul, Finset.sum_add_distrib]; ring)
    (by intros; simp [mul_sub, Finset.mul_sum, mul_assoc, mul_left_comm])

theorem form_cart (K : Type) [Field K] (x : Space K) (h : I → K) :
    form K x (cart h) = ∑ i : I, charge (e i) h * x.1 i := by
  simp [form, cart]

theorem form_rv (K : Type) [Field K] (x : Space K) {a : L} (ha : Rt a) :
    form K x (rv K a) = -coord x (-a) := by
  rw [form, LinearMap.mk₂_apply, Finset.sum_eq_single (⟨a,ha⟩ : Root)]
  · simp [rv]
  · intro b _ h
    have hn : b.val ≠ a := fun he => h (Subtype.ext he)
    simp [rv, hn]
  · simp

theorem form_cor_cor (K : Type) [Field K] (a b : L) :
    form K (cor K a) (cor K b) = (ip a b : K) := by
  change form K (cor K a) (cart (cor K b).1) = _
  rw [form_cart, ip_comm a b, ← charge_cor K b a]
  conv_rhs => unfold charge
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [charge_cor, ip_comm]

theorem form_rv_rv (K : Type) [Field K] (a : L) {b : L} (hb : Rt b) :
    form K (rv K a) (rv K b) = -(if b = -a then 1 else 0) := by
  have h : -b = a ↔ b = -a := neg_eq_iff_eq_neg
  simp only [form_rv K _ hb, coord_rv K a (rt_neg hb), h]

variable {K : Type} [Field K]

private theorem rv_nonzero {a : L} (ha : Rt a) : rv K a ≠ 0 := by
  intro h
  have he := coord_rv K a ha
  rw [h, coord_zero, ite_eq_left rfl] at he
  exact zero_ne_one he

private theorem rv_square (v : Space K) {a : L} (ha : Rt a) :
    ad (rv K a) (ad (rv K a) v) = (2 * coord v (-a)) • rv K a := by
  rw [ad_rv K ha, ← mul_apply_eq_comp, rootOp_sq K ha, mul_smul]
  rfl

variable [CharZero K]

private theorem form_ad_self (v : Space K) : ad v v = 0 := by
  have h : (2 : K) • ad v v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (ad_skew v v)
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

-- Jacobi equates the two extremal coefficients by applying the commutator to itself.
private theorem reciprocal {u v : Space K} (hu : u ∈ Cone K) (hv : v ≠ 0)
    {s : K} (hs : ad v (ad v u) = s • v) : ad u (ad u v) = s • u := by
  by_cases hz : ad u v = 0
  · rw [ad_skew v u, hz, neg_zero, map_zero] at hs
    have h0 := (smul_eq_zero.mp hs.symm).resolve_right hv
    rw [hz, map_zero, h0, zero_smul]
  obtain ⟨t, ht⟩ := hu.2 v
  have h := form_ad_self (ad u v)
  have hs' : ad v (ad u v) = -(s • v) := by rw [ad_skew u v, map_neg, hs]
  rw [ad_bracket_ring, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    ht, hs', map_neg, map_smul, map_smul, ad_skew v u, smul_neg, neg_sub_neg] at h
  have he : t = s := smul_left_injective K hz (sub_eq_zero.mp h)
  rw [ht, he]

private theorem extremal_root {v : Space K} (hv : v ∈ Cone K) {a : L} (ha : Rt a) :
    ad v (ad v (rv K a)) = (2 * coord v (-a)) • v :=
  reciprocal hv (rv_nonzero ha) (rv_square v ha)

theorem extremal_rv_neg (x : ↥(Cone K)) (b : Root) :
    ad x.val (ad x.val (rv K (-b.val))) = ((2:K) * x.val.2 b) • x.val := by
  rw [extremal_root x.property (rt_neg b.property), neg_neg, coord_rt x.val b.property]

private theorem step_action {a : L} (ha : Rt a) (s : K) (u v : Space K) :
    x a s (ad u v) = ad (x a s u) (x a s v) :=
  LinearMap.congr_fun (x_ad_of_unit (IsUnit.mk0 2 two_ne_zero) ha s u) v

-- The image of the opposite root vector under an elementary transformation
-- differs from its two root terms by exactly the coroot.
private theorem extremal_cor {v : Space K} (hv : v ∈ Cone K) {a : L} (ha : Rt a) :
    ad v (ad v (cor K a)) = (-2 * charge a v.1) • v := by
  have hinv (u : Space K) : x a (-1 : K) (x a 1 u) = u := by
    rw [← mul_apply_eq_comp, x_add a ha, neg_add_cancel, x_zero, one_apply_eq_self]
  have hne : x a (-1 : K) (rv K (-a)) ≠ 0 := by
    intro h
    have he := congrArg (x a (1 : K)) h
    rw [← mul_apply_eq_comp, x_add a ha, add_neg_cancel, x_zero, one_apply_eq_self, map_zero] at he
    exact rv_nonzero (rt_neg ha) he
  have h := rv_square (x a 1 v) (rt_neg ha)
  apply_fun x a (-1 : K) at h
  rw [step_action ha, step_action ha, hinv, map_smul, neg_neg] at h
  have hm := reciprocal hv hne h
  have hy : x a (-1 : K) (rv K (-a)) = rv K (-a) + cor K a + rv K a := by
    rw [x_apply, rootOp_rv K ha (rt_neg ha), ite_eq_left rfl, coord_rv K _ (rt_neg ha),
      ite_eq_left rfl]
    simp
  have hz : coord (x a 1 v) a = coord v a - charge a v.1 + coord v (-a) := by
    have h0 : ¬ Rt 0 := by simp [Rt, D_zero_left]
    rw [x_apply, coord_add, coord_add, coord_smul, coord_smul, coord_smul,
      coord_rootOp a v ha, ite_eq_left rfl, sub_self, coord_not _ h0, coord_rv K a ha,
      ite_eq_left rfl]
    ring
  have hc : (2 : K) * (coord v a - charge a v.1 + coord v (-a)) =
      2 * coord v a + -2 * charge a v.1 + 2 * coord v (-a) := by ring
  rw [hy, hz, hc, add_smul, add_smul, map_add, map_add, map_add, map_add,
    extremal_root hv ha, extremal_root hv (rt_neg ha), neg_neg] at hm
  exact add_left_cancel (add_right_cancel hm)

omit [CharZero K] in
private theorem charge_swap (g h : I → K) :
    (∑ i : I, charge (e i) g * h i) = ∑ i : I, charge (e i) h * g i := by
  simp only [charge, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ip_comm]
  ring

theorem extremal_cart (x : ↥(Cone K)) (h : I → K) :
    ad x.val (ad x.val (cart h)) = (-(2:K) * (∑ i : I, charge (e i) h * x.val.1 i)) • x.val := by
  have hs : cart h = ∑ i : I, h i • cor K (e i) := by
    apply space_ext
    · intro j
      simp [Prod.fst_sum, cor, cart, e]
    · intro a _
      simp [coord_sum, cor]
  rw [hs, map_sum, map_sum, charge_swap, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, extremal_cor x.property (rt_e i), smul_smul]
  congr 1
  ring

theorem form_extremal {x : Space K} (hx : x ∈ Cone K) (y : Space K) :
    ad x (ad x y) = (-2 * form K x y) • x := by
  rw [space_decomp y, map_add, map_add, map_add, mul_add, add_smul, form_cart]
  refine congrArg₂ (· + ·) (extremal_cart ⟨x,hx⟩ y.1) ?_
  rw [map_sum, map_sum, map_sum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, map_smul, map_smul, extremal_root hx b.property, form_rv K _ b.property,
    smul_eq_mul, smul_smul]
  congr 1
  ring

end ACG
