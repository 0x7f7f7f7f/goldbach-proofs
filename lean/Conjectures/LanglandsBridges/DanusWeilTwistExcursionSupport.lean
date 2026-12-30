import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusWeilTwistExcursionSupport : (by
  classical
  exact
    ∀ (W H Z P k : Type) [Group W] [Group H] [Group Z] [Group P] [Fintype P]
      [Field k] [CharZero k] (d : W →* Multiplicative ℤ) (F : W) (δ : W →* H)
      (ι : Z →* H) (α : MulAut Z) (q : Z →* P) (β : MulAut P),
      d F = Multiplicative.ofAdd 1 →
      (∀ z w, d w = 1 → Commute (ι z) (δ w)) →
      (∀ z, ι (α z) = (δ F)⁻¹ * ι z * δ F) →
      Function.Surjective q → (∀ h, q (α h) = β (q h)) →
      (∀ t ∈ q.ker, ∃ s ∈ q.ker, α s * s⁻¹ = t) →
      let a := fun z : Z => Matrix.trace (Matrix.of fun i j : P =>
        if i = q z * β.symm j then (1 : k) else 0)
      ∃ ρ : Z → W →* H,
        (∀ z, ρ z F = ι z * δ F ∧ ∀ w, d w = 1 → ρ z w = δ w) ∧
        (∀ z, ∀ r : W →* H, r F = ι z * δ F →
          (∀ w, d w = 1 → r w = δ w) → r = ρ z) ∧
        (∀ h w, ρ (α h * h⁻¹) w = ι (α h) * δ w * (ι (α h))⁻¹) ∧
        a 1 ≠ 0 ∧
        ∀ (I : Type) [Fintype I] (γ : I → W) (ν : (I → H) → k),
          (∀ (z : Z) (x : I → H), ν (fun i => ι z * x i * (ι z)⁻¹) = ν x) →
          ∀ z, a z * ν (fun i => ρ z (γ i)) = a z * ν (fun i => δ (γ i))) := by
  classical
  intro W H Z P k _ _ _ _ _ _ _ d F δ ι α q β hF hcom hα hq hab hker a
  let n := fun x => (d x).toAdd
  have hn (x y) : n (x*y) = n x + n y := by simp [n]
  have nf : n F = 1 := by simp [n,hF]
  let A (z : Z) := ι z * δ F
  have hk (x) : d (x * (F ^ n x)⁻¹) = 1 := by
    apply Multiplicative.toAdd.injective
    simp [n,hF]
  have hc (z : Z) (m : ℤ) (x) (hx : d x = 1) :
      A z ^ m * δ x * (A z ^ m)⁻¹ = δ (F ^ m * x * (F ^ m)⁻¹) := by
    induction m using Int.induction_on generalizing x with
    | zero => simp
    | succ i ih =>
      have e : A z * δ x * (A z)⁻¹ = δ (F * x * F⁻¹) := by
        have c := (hcom z (F * x * F⁻¹) (by simp [hx])).eq
        rw [← mul_inv_eq_iff_eq_mul] at c
        unfold A
        simp only [map_mul,map_inv] at c ⊢
        rw [← c]
        group
      rw [zpow_add,zpow_add,zpow_one,zpow_one]
      calc
        _ = A z ^ (i:ℤ) * (A z * δ x * (A z)⁻¹) * (A z ^ (i:ℤ))⁻¹ := by group
        _ = _ := by rw [e, ih _ (by simp [hx])]; congr 1; group
    | pred i ih =>
      have e : (A z)⁻¹ * δ x * A z = δ (F⁻¹ * x * F) := by
        unfold A
        rw [map_mul,map_mul,map_inv,mul_inv_rev]
        have c := (hcom z x hx).inv_left.eq
        calc
          _ = (δ F)⁻¹ * ((ι z)⁻¹ * δ x) * ι z * δ F := by group
          _ = _ := by rw [c]; group
      rw [zpow_sub,zpow_sub,zpow_one,zpow_one]
      calc
        _ = A z ^ (-(i:ℤ)) * ((A z)⁻¹ * δ x * A z) * (A z ^ (-(i:ℤ)))⁻¹ := by group
        _ = _ := by rw [e, ih _ (by simp [hx])]; congr 1; group
  let ρ (z : Z) : W →* H := {
    toFun := fun x => δ (x * (F ^ n x)⁻¹) * A z ^ n x
    map_one' := by simp [n]
    map_mul' := by
      intro x y
      rw [hn]
      let t := y * (F ^ n y)⁻¹
      symm
      calc
        _ = δ (x * (F ^ n x)⁻¹) * (A z ^ n x * δ t * (A z ^ n x)⁻¹) * A z ^ (n x + n y) := by
          unfold t; rw [zpow_add]; group
        _ = _ := by
          rw [hc z (n x) t (hk y),← map_mul, zpow_add F]
          unfold t
          congr 2
          group }
  have hp (z) : ρ z F = ι z * δ F ∧ ∀ w, d w = 1 → ρ z w = δ w := by
    constructor
    · change δ (F * (F ^ n F)⁻¹) * A z ^ n F = _
      simp [nf,A]
    · intro w hw
      simp [ρ,n,hw]
  have huniq (z) (r : W →* H) (hr : r F = ι z * δ F)
      (h : ∀ w, d w = 1 → r w = δ w) : r = ρ z := by
    ext x
    change r x = δ (x * (F ^ n x)⁻¹) * A z ^ n x
    rw [← h _ (hk x), map_mul, map_inv, map_zpow,hr]
    simp [A]
  have tr (h : Z) (w : W) :
      ρ (α h * h⁻¹) w = ι (α h) * δ w * (ι (α h))⁻¹ := by
    let r := (MulAut.conj (ι (α h))).toMonoidHom.comp δ
    have er (x) : r x = ι (α h) * δ x * (ι (α h))⁻¹ := rfl
    have eq : r = ρ (α h * h⁻¹) := by
      apply huniq
      · rw [er,map_mul,map_inv,hα]
        group
      · intro x hx
        rw [er,(hcom _ _ hx).eq]
        group
    exact (DFunLike.congr_fun eq w).symm
  refine ⟨ρ,hp,huniq,tr,?_,?_⟩
  · let S := univ.filter fun i : P => i = q 1 * β.symm i
    have ne : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
    have he : a 1 = (S.card : k) := by simp [a,S,Matrix.trace,Matrix.diag]
    rw [he]
    exact Nat.cast_ne_zero.mpr ne.card_pos.ne'
  intro I _ γ ν hν z
  by_cases he : a z = 0
  · simp [he]
  have hz : ∃ u : P, q z = β u * u⁻¹ := by
    by_contra! h
    apply he
    unfold a Matrix.trace
    apply sum_eq_zero
    intro i _
    have hne : i ≠ q z * β.symm i := by
      intro e
      apply h (β.symm i)
      rw [β.apply_symm_apply,eq_mul_inv_iff_mul_eq,e.symm]
    simp [Matrix.diag,hne]
  have hs : ∃ h, α h * h⁻¹ = z := by
    obtain ⟨u,hu⟩ := hz
    obtain ⟨h,rfl⟩ := hq u
    obtain ⟨s,_,hs⟩ := hker ((α h)⁻¹ * z * h) (by
      rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,hab,hu]
      group)
    refine ⟨h*s, ?_⟩
    change α (h*s) * (h*s)⁻¹ = z
    rw [map_mul,mul_inv_rev,← mul_assoc, mul_assoc (α h) (α s), hs]
    group
  obtain ⟨h,rfl⟩ := hs
  simp_rw [tr]
  rw [hν]
