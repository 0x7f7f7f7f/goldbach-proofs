import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWCocharacter

/-! Unit diagonal norms for a triangular Frobenius.

We use `WE.geom_blocks` and the infinite-range argument of `WE.weights_zero`
from van-zxc's `Conjectures.LanglandsBridges.E7WeilExtensionAlgebraicCoefficients`
(commit 0e6b1662c8da103d6a352bf4f45089dd45c87493). Applying the parabolic
hypothesis to a cocharacter and its inverse promotes the block decomposition
from the Weil subgroup to the entire group. -/

noncomputable section
namespace PW

variable {G k : Type} [Group G] [NontriviallyNormedField k] {n : ℕ}

private theorem comm_iff_blocks (B : G →* Matrix (Fin n) (Fin n) k)
    (hB : Function.Injective B) (x : G) (w : Fin n → ℤ) (a : kˣ)
    (ha : Function.Injective fun r : ℤ => (a ^ r : kˣ).val)
    (hx : B x = Matrix.diagonal (fun j => (a ^ w j : kˣ).val)) (g : G) :
    Commute x g ↔ ∀ i j, w i ≠ w j → B g i j = 0 := by
  change x * g = g * x ↔ _
  rw [← hB.eq_iff, map_mul, map_mul, hx]
  constructor
  · intro h i j hij
    have he := Matrix.ext_iff.mpr h i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (B g i j)] at he
    by_contra hn
    exact hij (ha (mul_right_cancel₀ hn he))
  · intro h
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : w i = w j
    · rw [hij,mul_comm]
    rw [h i j hij, mul_zero, zero_mul]

private theorem co_neg (A : G →* Matrix (Fin n) (Fin n) k) (K : Subgroup G)
    (P : Matrix (Fin n) (Fin n) k) (w : Fin n → ℤ) (h : co A K P w) :
    co A K P (-w) := by
  refine ⟨h.1,?_⟩
  intro a
  simpa only [Pi.neg_apply, inv_zpow, zpow_neg] using h.2 a⁻¹

theorem frob_norm_one {Γ C : Type} [Group Γ] [TopologicalSpace G] [Group C] [Finite C]
    (W N : Subgroup Γ) (z : W) (pr : G →* C) (σ : W →* G)
    (A : G →* Matrix (Fin n) (Fin n) k) (v : k → ℚ)
    (P : Matrix (Fin n) (Fin n) k) (hP : IsUnit P)
    (hv : ∀ x y : k, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y ∧ (v x = v y ↔ ‖x‖ = ‖y‖))
    (hle : N ≤ W) (hn : N.Normal)
    (hdec : ∀ w : W, ∃ s : N, ∃ t : ℤ, (w : Γ) = (s : Γ) * (z : Γ) ^ t)
    (hc : IsCompact (σ '' {w : W | (w : Γ) ∈ N}))
    (hA : Topology.IsClosedEmbedding A)
    (halg : ∀ x : Matrix (Fin n) (Fin n) k,
      (∀ f, van A (pr.ker : Set G) f → ev f x = 0) → ∃ g ∈ pr.ker, A g = x)
    (hfin : Set.Finite {x : G | x ∈ pr.ker ∧ ∀ g ∈ pr.ker, Commute x g})
    (hpar : ∀ Q w, co A pr.ker Q w → (∀ g : W, par A Q w (σ g)) → ∀ g : G, par A Q w g)
    (ht : ∀ i j, (j < i ∨ (P⁻¹ * A (σ z) * P) i i ≠ (P⁻¹ * A (σ z) * P) j j) →
      (P⁻¹ * A (σ z) * P) i j = 0) :
    ∀ i, ‖(P⁻¹ * A (σ z) * P) i i‖ = 1 := by
  let B := conj A P hP
  have hB : Topology.IsClosedEmbedding B := conj_embedding A P hP hA
  obtain ⟨w,hco,hw,hw0⟩ := valuation_co pr (σ z) A v P hP hv halg ht
  have htn : ∀ i j, (j < i ∨ ‖B (σ z) i i‖ ≠ ‖B (σ z) j j‖) → B (σ z) i j = 0 := by
    intro i j h
    exact ht i j (h.imp_right fun hne he => hne (congrArg norm he))
  have hgeom := WE.geom_blocks W N z σ B hn hc hB.continuous htn
  obtain ⟨c,hc'⟩ := NormedField.exists_one_lt_norm k
  have hc0 : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc')
  let a := Units.mk0 c hc0
  have ha : Function.Injective (fun r : ℤ => (a ^ r : kˣ).val) := by
    intro r s he
    have he' := congrArg norm he
    simp only [Units.val_zpow_eq_zpow_val, norm_zpow] at he'
    exact (zpow_right_strictMono₀ hc').injective he'
  obtain ⟨x,hx,hxp⟩ := hco.2 a
  have hxB : B x = Matrix.diagonal (fun j => (a ^ w j : kˣ).val) := by
    change P⁻¹ * A x * P = _
    rw [mul_assoc,hxp,P.nonsing_inv_mul_cancel_left _ (P.isUnit_iff_isUnit_det.mp hP)]
  have hcomm := comm_iff_blocks B hB.injective x w a ha hxB
  have hxz : Commute x (σ z) :=
    (hcomm _).mpr fun i j hij => htn i j (.inr ((hw i j).not.mp hij))
  have hxW (y : W) : Commute x (σ y) := by
    obtain ⟨s,t,hy⟩ := hdec y
    let u : W := ⟨s.val,hle s.property⟩
    have hy' : y = u * z^t := Subtype.ext (by simpa [u] using hy)
    have hxu : Commute x (σ u) :=
      (hcomm _).mpr fun i j hij => hgeom u s.property i j ((hw i j).not.mp hij)
    rw [hy',map_mul,map_zpow]
    exact hxu.mul_right (hxz.zpow_right t)
  have hp : ∀ g : G, par A P w g :=
    hpar P w hco fun y i j h => (hcomm _).mp (hxW y) i j h.ne
  have hm : ∀ g : G, par A P (-w) g :=
    hpar P (-w) (co_neg A pr.ker P w hco) fun y i j h =>
      (hcomm _).mp (hxW y) i j (fun he => h.ne (congrArg Neg.neg he))
  have hxG (g : G) : Commute x g := by
    apply (hcomm _).mpr
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hp g i j h
    · exact hm g i j (neg_lt_neg h)
  intro i
  apply (hw0 i).mp
  by_contra hi
  have hr : (Set.range (fun m : ℕ => (a ^ w i : kˣ).val ^ m)).Finite := by
    apply (hfin.image (fun g => B g i i)).subset
    rintro _ ⟨m,rfl⟩
    refine ⟨x^m, ⟨pr.ker.pow_mem hx m, fun g _ => (hxG g).pow_left m⟩,?_⟩
    change B (x^m) i i = (a ^ w i : kˣ).val ^ m
    rw [map_pow,hxB,Matrix.diagonal_pow,Matrix.diagonal_apply_eq,Pi.pow_apply]
  apply Set.infinite_range_of_injective _ hr
  intro m l h
  have hh : (a ^ (w i * (m:ℤ)) : kˣ).val = (a ^ (w i * (l:ℤ)) : kˣ).val := by
    simpa only [zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val] using h
  exact_mod_cast (mul_left_cancel₀ hi (ha hh))

end PW
