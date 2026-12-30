import Mathlib

theorem Conjectures.LanglandsBridges.V216Part2CentralCechLiftFiber : (by
  classical
  exact
    ∀ (k Z G Q I E F : Type) [Field k] [Finite k] [AddCommGroup Z] [Module k Z]
      [FiniteDimensional k Z] [Group G] [Group Q] [Finite I] [Finite E] [Finite F]
      (π : G →* Q) (u : Z → G) (s t : E → I) (a b c : F → E)
      (g : E → G) (r : E → Z ≃ₗ[k] Z)
      (d₀ : (I → Z) →ₗ[k] (E → Z)) (d₁ : (E → Z) →ₗ[k] (F → Z)),
      Function.Injective u → (∀ x y, u (x+y) = u x * u y) →
      (∀ h, π h = 1 ↔ ∃ z, u z = h) →
      (∀ f, s (a f) = s (c f) ∧ t (a f) = s (b f) ∧ t (b f) = t (c f)) →
      (∀ e z, g e * u z * (g e)⁻¹ = u (r e z)) →
      (∀ f, π (g (a f)) * π (g (b f)) = π (g (c f))) →
      (∀ x e, d₀ x e = x (s e) - r e (x (t e))) →
      (∀ z f, d₁ z f = z (a f) + r (a f) (z (b f)) - z (c f)) →
      Function.Injective d₀ → Function.Surjective d₁ →
      let lift := fun h : E → G => (∀ e, π (h e) = π (g e)) ∧
        ∀ f, h (a f) * h (b f) = h (c f)
      ∃ (h : E → G) (B : Submodule k (E → Z)), lift h ∧
        LinearMap.ker d₁ = LinearMap.range d₀ ⊔ B ∧ Disjoint (LinearMap.range d₀) B ∧
        ∃ Ψ : (B × (I → Z)) ≃ {w : E → G // lift w},
          ∀ y e, (Ψ y).val e = u (y.2 (s e)) * u (y.1.val e) * h e * (u (y.2 (t e)))⁻¹) := by
  classical
  intro k Z G Q I E F _ _ _ _ _ _ _ _ _ _ π u s t a b c g r d₀ d₁
    hu hsum hker htri hact hface hd₀ hd₁ hinj hsurj lift
  have hπ (x : Z) : π (u x) = 1 := (hker _).2 ⟨x, rfl⟩
  have hmov (e : E) (x : Z) : g e * u x = u (r e x) * g e :=
    mul_inv_eq_iff_eq_mul.mp (hact e x)
  have hdiff (v w : G) (hv : π v = π w) : ∃ x, u x * w = v := by
    obtain ⟨x, hx⟩ := (hker (v * w⁻¹)).mp (by rw [map_mul, map_inv, hv, mul_inv_cancel])
    exact ⟨x, eq_mul_inv_iff_mul_eq.mp hx⟩
  choose δ hδ using fun f =>
    hdiff (g (c f)) (g (a f) * g (b f)) (by rw [map_mul, hface])
  have htest (z : E → Z) : lift (fun e => u (z e) * g e) ↔ d₁ z = δ := by
    have hproj (e : E) : π (u (z e) * g e) = π (g e) := by rw [map_mul, hπ, one_mul]
    dsimp only [lift]
    rw [and_iff_right hproj, funext_iff]
    apply forall_congr'
    intro f
    rw [hd₁, sub_eq_iff_eq_add', ← hδ f, mul_assoc (u (z (a f))),
      ← mul_assoc (g (a f)), hmov, mul_assoc (u (r (a f) (z (b f)))),
      ← mul_assoc, ← mul_assoc (u (z (c f))), mul_right_cancel_iff, ← hsum, ← hsum, hu.eq_iff]
  obtain ⟨z₀, hz₀⟩ := hsurj δ
  let h := fun e => u (z₀ e) * g e
  have hh : lift h := (htest z₀).2 hz₀
  let W := fun (z : E → Z) e => u (z e) * h e
  have hW (z : E → Z) : lift (W z) ↔ z ∈ LinearMap.ker d₁ := by
    have heq : W z = fun e => u ((z + z₀) e) * g e := by
      funext e
      dsimp only [W, h, Pi.add_apply]
      rw [hsum, mul_assoc]
    rw [heq, htest, map_add, hz₀, add_eq_right, LinearMap.mem_ker]
  have hgauge (x : I → Z) (z : E → Z) (e : E) :
      W (d₀ x + z) e = u (x (s e)) * u (z e) * h e * (u (x (t e)))⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    dsimp only [W, h, Pi.add_apply]
    rw [hd₀, mul_assoc, mul_assoc, hmov, ← mul_assoc, ← hsum, ← mul_assoc, ← hsum,
      ← hsum, ← mul_assoc, ← hsum]
    congr 2
    abel
  have hle : LinearMap.range d₀ ≤ LinearMap.ker d₁ := by
    rintro _ ⟨x, rfl⟩
    apply (hW _).mp
    constructor
    · intro e
      dsimp only [W]
      rw [map_mul, hπ, one_mul, hh.1]
    · intro f
      obtain ⟨hs, hm, ht⟩ := htri f
      have hg (e : E) : W (d₀ x) e = u (x (s e)) * h e * (u (x (t e)))⁻¹ := by
        have hz : u 0 = 1 := mul_left_cancel (a := u 0) (by rw [← hsum, zero_add, mul_one])
        simpa only [add_zero, Pi.zero_apply, hz, mul_one] using hgauge x 0 e
      rw [hg, hg, hg, hs, hm, ht, ← hh.2 f]
      simp only [mul_assoc, inv_mul_cancel_left]
  obtain ⟨C, hC⟩ := (LinearMap.range d₀).exists_isCompl
  let B := C ⊓ LinearMap.ker d₁
  have hsplit : LinearMap.ker d₁ = LinearMap.range d₀ ⊔ B := by
    dsimp only [B]
    rw [← sup_inf_assoc_of_le C hle, hC.sup_eq_top, top_inf_eq]
  have hdis : Disjoint (LinearMap.range d₀) B := hC.disjoint.mono_right inf_le_left
  refine ⟨h, B, hh, hsplit, hdis, ?_⟩
  let P : B × (I → Z) → {w : E → G // lift w} := fun y =>
    ⟨W (d₀ y.2 + y.1.val), (hW _).2 ((LinearMap.ker d₁).add_mem
      (hle ⟨y.2, rfl⟩) y.1.property.2)⟩
  have hbij : Function.Bijective P := by
    constructor
    · intro y y' he
      have heq : d₀ y.2 + y.1.val = d₀ y'.2 + y'.1.val := by
        funext e
        apply hu
        exact mul_right_cancel (congrFun (congrArg Subtype.val he) e)
      have hd : d₀ y.2 - d₀ y'.2 = y'.1.val - y.1.val :=
        sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm _ _))
      have hz := Submodule.disjoint_def.mp hdis (d₀ y.2 - d₀ y'.2)
        ((LinearMap.range d₀).sub_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
        (hd.symm ▸ B.sub_mem y'.1.property y.1.property)
      have hx := sub_eq_zero.mp hz
      rw [hx] at heq
      exact Prod.ext (Subtype.ext (add_left_cancel heq)) (hinj hx)
    · intro w
      choose z hz using fun e => hdiff (w.val e) (h e) ((w.property.1 e).trans (hh.1 e).symm)
      have heq : W z = w.val := funext hz
      have hmem : z ∈ LinearMap.ker d₁ := (hW z).1 (heq.symm ▸ w.property)
      rw [hsplit] at hmem
      obtain ⟨_, ⟨x, rfl⟩, v, hv, hsumz⟩ := Submodule.mem_sup.mp hmem
      refine ⟨(⟨v, hv⟩, x), Subtype.ext ?_⟩
      exact (congrArg W hsumz).trans heq
  exact ⟨Equiv.ofBijective P hbij, fun y e => hgauge y.2 y.1.val e⟩
