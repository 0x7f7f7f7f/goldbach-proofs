import Mathlib

theorem cleanCorner {R : Type*} [Ring R] (a b f : R) (ha : a * a = a) (hb : b * b = b)
    (h : b * f * a = f) : b * f = f ∧ f * a = f := by
  constructor
  · calc b * f = b * (b * f * a) := by rw [h]
      _ = (b * b) * f * a := by simp only [mul_assoc]
      _ = f := by rw [hb, h]
  · calc f * a = (b * f * a) * a := by rw [h]
      _ = b * f * (a * a) := by simp only [mul_assoc]
      _ = f := by rw [ha, h]

theorem cleanStrataIso {R B : Type*} [Ring R] [Ring B] (P Q : R →+ B) (res : B)
    (hPm : ∀ a b, P (a * b) = P a * P b) (hQm : ∀ a b, Q (a * b) = Q a * Q b)
    (hres : ∀ a, res * P a = Q a * res)
    (H F e z : R) (hzz : z * z = z) (hzH : z * H = H * e) (hFz : F * z = e * F)
    (hz : H * e * F = z) (γ : B) (hγ1 : P e * γ * Q e = γ) (hγ2 : γ * (res * P e) = P e)
    (hγ3 : res * P e * γ = Q e) :
    Q z * (res * P z) * P z = res * P z ∧
      ∃ g : B, P z * g * Q z = g ∧ g * (res * P z) = P z ∧ res * P z * g = Q z := by
  refine ⟨?_, P H * γ * Q F, ?_, ?_, ?_⟩
  · calc Q z * (res * P z) * P z = (Q z * res) * (P z * P z) := by simp only [mul_assoc]
      _ = res * P z := by rw [← hres, ← hPm, hzz, mul_assoc, ← hPm, hzz]
  · calc P z * (P H * γ * Q F) * Q z = (P z * P H) * γ * (Q F * Q z) := by
          simp only [mul_assoc]
      _ = P (z * H) * γ * Q (F * z) := by rw [hPm, hQm]
      _ = P H * (P e * γ * Q e) * Q F := by
          rw [hzH, hFz, hPm, hQm]
          simp only [mul_assoc]
      _ = P H * γ * Q F := by rw [hγ1]
  · calc P H * γ * Q F * (res * P z) = P H * γ * (Q F * res) * P z := by simp only [mul_assoc]
      _ = P H * γ * (res * P (F * z)) := by
          rw [← hres, hPm]
          simp only [mul_assoc]
      _ = P H * (γ * (res * P e)) * P F := by
          rw [hFz, hPm]
          simp only [mul_assoc]
      _ = P (H * e * F) := by rw [hγ2, hPm, hPm]
      _ = P z := by rw [hz]
  · calc res * P z * (P H * γ * Q F) = res * P (z * H) * γ * Q F := by
          rw [hPm]
          simp only [mul_assoc]
      _ = res * P H * (P e * γ) * Q F := by
          rw [hzH, hPm]
          simp only [mul_assoc]
      _ = Q H * (res * P e * γ) * Q F := by
          rw [hres]
          simp only [mul_assoc]
      _ = Q (H * e * F) := by rw [hγ3, hQm, hQm]
      _ = Q z := by rw [hz]

theorem Conjectures.LanglandsBridges.AllLengthsCleanStrataAndPureRestriction : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (g r : ℕ) (G : Type)
      (M : G → Matrix (Fin 133) (Fin 133) k),
      1 < g → (∀ a, (M a).transpose * M a = 1 ∧ M a * (M a).transpose = 1) →
      let N := 81 * (g-1)
      let V := Matrix (Fin 133) (Fin 133) k
      let act := fun a (v : V) => M a * v * (M a).transpose
      let ins := fun f : k →ₗ[k] V => ∀ a c, act a (f c) = f c
      let ret := fun h : V →ₗ[k] k => ∀ a v, h (act a v) = h v
      N ≤ r+2*N ∧
      (∃ (f : k →ₗ[k] V) (h : V →ₗ[k] k),
        ins f ∧ ret h ∧ f 1 = 1 ∧ (∀ v, h v = Matrix.trace v / 133) ∧
        h.comp f = LinearMap.id) ∧
      ∀ (R : Type) [Ring R] [Algebra k R] (X : ℕ → R)
        (U : ℕ → (k →ₗ[k] V) → R) (W : ℕ → (V →ₗ[k] k) → R),
        let D := Finset (Fin r)
        let hom := fun a b f : R => b*f*a = f
        let x := X 0
        let y := X N
        (∀ i, (i ≤ N → X i * X i = X i)) →
        (∀ i, (i < N →
          (∀ f, (ins f → hom (X i) (X (i+1)) (U i f))) ∧
          (∀ h, (ret h → hom (X (i+1)) (X i) (W i h))) ∧
          (∀ f h, (ins f → ret h → W i h * U i f = h (f 1) • X i)))) →
        ∀ p : D → R,
          (∑ d, p d) = y → (∀ d, p d * p d = p d) →
          (∀ d e, (d ≠ e → ∀ a : R, p d * a * p e = 0)) →
          ∃ F H : R, hom x y F ∧ hom y x H ∧ H*F = x ∧
            let q := fun d => H * p d * F
            (∑ d, q d) = x ∧
            (∀ d, q d * q d = q d ∧ F * q d = p d * F ∧ q d * H = H * p d) ∧
            (∀ d e, (d ≠ e → ∀ a : R, q d * a * q e = 0)) ∧
            (∀ (A : Type) [AddCommGroup A] [Module k A]
               (T : R →ₐ[k] Module.End k A) (σ : A →ₗ[k] A) (χ : k),
              (∀ a v, σ (T a v) = T a (σ v)) →
              (∀ v, σ (T y v) = χ • T y v) →
              ∀ v, σ (T x v) = χ • T x v) ∧
            (∀ (B : Type) [Ring B] (P Q : R →+ B) (res : B) (J : D),
              let iso := fun a b f : B =>
                b * f * a = f ∧ ∃ g : B, a * g * b = g ∧ g * f = a ∧ f * g = b
              (∀ a b, P (a*b) = P a * P b ∧ Q (a*b) = Q a * Q b) →
              (∀ a, res * P a = Q a * res) →
              (∀ d, (¬ Disjoint d J → P (p d) = 0 ∧ Q (p d) = 0)) →
              (∀ d, (Disjoint d J → iso (P (p d)) (Q (p d)) (res * P (p d)))) →
              iso (P x) (Q x) (res * P x) ∧
              (∀ d, iso (P (q d)) (Q (q d)) (res * P (q d))))) := by
  intro k _ _ g r G M hg hM N V act ins ret
  let f₀ : k →ₗ[k] V := LinearMap.smulRight (LinearMap.id : k →ₗ[k] k) (1 : V)
  let h₀ : V →ₗ[k] k := (133 : k)⁻¹ • Matrix.traceLinearMap (Fin 133) k k
  have hins : ins f₀ := by
    intro a c
    show M a * (c • (1 : V)) * (M a).transpose = c • (1 : V)
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, (hM a).2]
  have hret : ret h₀ := by
    intro a v
    show (133 : k)⁻¹ • Matrix.trace (M a * v * (M a).transpose) = (133 : k)⁻¹ • Matrix.trace v
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hM a).1, Matrix.one_mul]
  have hf1 : f₀ 1 = 1 := by
    show (1 : k) • (1 : V) = 1
    exact one_smul _ _
  have hhf : ∀ v, h₀ v = Matrix.trace v / 133 := by
    intro v
    show (133 : k)⁻¹ • Matrix.trace v = Matrix.trace v / 133
    rw [smul_eq_mul, div_eq_inv_mul]
  have hcomp : h₀.comp f₀ = LinearMap.id := by
    apply LinearMap.ext
    intro c
    show (133 : k)⁻¹ • Matrix.trace (c • (1 : V)) = c
    have h133 : (133 : k) ≠ 0 := by norm_num
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat, mul_comm c, ← mul_assoc, inv_mul_cancel₀ h133, one_mul]
  have hhf₀ : h₀ (f₀ 1) = 1 := LinearMap.congr_fun hcomp 1
  refine ⟨by omega, ⟨f₀, h₀, hins, hret, hf1, hhf, hcomp⟩, ?_⟩
  intro R _ _ X U W D hom x y hX hUW p hpsum hpidem hporth
  have hx0 : X 0 * X 0 = X 0 := hX 0 (Nat.zero_le _)
  have hu : ∀ i, i < N → X (i+1) * U i f₀ * X i = U i f₀ := fun i hi => (hUW i hi).1 f₀ hins
  have hw : ∀ i, i < N → X i * W i h₀ * X (i+1) = W i h₀ := fun i hi => (hUW i hi).2.1 h₀ hret
  have hwu : ∀ i, i < N → W i h₀ * U i f₀ = X i := by
    intro i hi
    have h1 : W i h₀ * U i f₀ = h₀ (f₀ 1) • X i := (hUW i hi).2.2 f₀ h₀ hins hret
    rw [h1, hhf₀, one_smul]
  have tele : ∀ i, i ≤ N → ∃ F H : R, X i * F * X 0 = F ∧ X 0 * H * X i = H ∧ H * F = X 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨X 0, X 0, ?_, ?_, ?_⟩
      · rw [hx0, hx0]
      · rw [hx0, hx0]
      · exact hx0
    | succ i ih =>
      intro hi
      obtain ⟨F, H, h1, h2, h3⟩ := ih (by omega)
      have hiN : i < N := by omega
      have hXi : X i * X i = X i := hX i (by omega)
      have hXi1 : X (i+1) * X (i+1) = X (i+1) := hX (i+1) hi
      obtain ⟨uL, uR⟩ := cleanCorner (X i) (X (i+1)) (U i f₀) hXi hXi1 (hu i hiN)
      obtain ⟨wL, wR⟩ := cleanCorner (X (i+1)) (X i) (W i h₀) hXi1 hXi (hw i hiN)
      obtain ⟨FL, FR⟩ := cleanCorner (X 0) (X i) F hx0 hXi h1
      obtain ⟨HL, HR⟩ := cleanCorner (X i) (X 0) H hXi hx0 h2
      refine ⟨U i f₀ * F, H * W i h₀, ?_, ?_, ?_⟩
      · rw [← mul_assoc, uL, mul_assoc, FR]
      · rw [← mul_assoc, HL, mul_assoc, wR]
      · rw [mul_assoc, ← mul_assoc (W i h₀), hwu i hiN, ← mul_assoc, HR, h3]
  obtain ⟨F, H, hF1, hH1, hHF⟩ := tele N le_rfl
  have hx : x * x = x := hx0
  have hy : y * y = y := hX N le_rfl
  have hFhom : y * F * x = F := hF1
  have hHhom : x * H * y = H := hH1
  have hHF' : H * F = x := hHF
  obtain ⟨hyF, hFx⟩ := cleanCorner x y F hx hy hFhom
  obtain ⟨hxH, hHy⟩ := cleanCorner y x H hy hx hHhom
  refine ⟨F, H, hFhom, hHhom, hHF', ?_⟩
  intro q
  -- facts about the orthogonal idempotents
  have hpe : ∀ d e, d ≠ e → p d * p e = 0 := by
    intro d e h
    have h0 := hporth d e h 1
    rwa [mul_one] at h0
  have hyp : ∀ d, y * p d = p d := by
    intro d
    rw [← hpsum, Finset.sum_mul, Finset.sum_eq_single d (fun e _ he => hpe e d he)
      (fun h => absurd (Finset.mem_univ d) h), hpidem]
  have hpy : ∀ d, p d * y = p d := by
    intro d
    rw [← hpsum, Finset.mul_sum, Finset.sum_eq_single d (fun e _ he => hpe d e (Ne.symm he))
      (fun h => absurd (Finset.mem_univ d) h), hpidem]
  have hcent : ∀ d (z : R), y * z * y = z → p d * z = z * p d := by
    intro d z hz
    obtain ⟨hzL, hzR⟩ := cleanCorner y y z hy hy hz
    have e1 : p d * z = p d * z * p d := by
      calc p d * z = p d * z * y := by rw [mul_assoc, hzR]
        _ = ∑ e, p d * z * p e := by rw [← hpsum, Finset.mul_sum]
        _ = p d * z * p d := Finset.sum_eq_single d (fun e _ he => hporth d e (Ne.symm he) z)
            (fun h => absurd (Finset.mem_univ d) h)
    have e2 : z * p d = p d * z * p d := by
      calc z * p d = y * z * p d := by rw [hzL]
        _ = ∑ e, p e * z * p d := by rw [← hpsum, Finset.sum_mul, Finset.sum_mul]
        _ = p d * z * p d := Finset.sum_eq_single d (fun e _ he => hporth e d he z)
            (fun h => absurd (Finset.mem_univ d) h)
    rw [e1, ← e2]
  have hFH : ∀ d, p d * (F * H) = F * H * p d := by
    intro d
    apply hcent d (F * H)
    rw [← mul_assoc, hyF, mul_assoc, hHy]
  have hqq : ∀ d, q d * q d = q d := by
    intro d
    show (H * p d * F) * (H * p d * F) = H * p d * F
    calc (H * p d * F) * (H * p d * F) = H * (p d * (F * H)) * p d * F := by
          simp only [mul_assoc]
      _ = H * (F * H * p d) * p d * F := by rw [hFH d]
      _ = (H * F) * H * (p d * p d) * F := by simp only [mul_assoc]
      _ = H * p d * F := by rw [hHF', hpidem, hxH]
  have hFq : ∀ d, F * q d = p d * F := by
    intro d
    show F * (H * p d * F) = p d * F
    calc F * (H * p d * F) = F * H * p d * F := by simp only [mul_assoc]
      _ = p d * (F * H) * F := by rw [← hFH d]
      _ = p d * (F * (H * F)) := by simp only [mul_assoc]
      _ = p d * F := by rw [hHF', hFx]
  have hqH : ∀ d, q d * H = H * p d := by
    intro d
    show H * p d * F * H = H * p d
    calc H * p d * F * H = H * (p d * (F * H)) := by simp only [mul_assoc]
      _ = H * (F * H * p d) := by rw [hFH d]
      _ = H * F * H * p d := by simp only [mul_assoc]
      _ = H * p d := by rw [hHF', hxH]
  have hxHyF : x = H * y * F := by rw [hHy, hHF']
  refine ⟨?_, fun d => ⟨hqq d, hFq d, hqH d⟩, ?_, ?_, ?_⟩
  · show ∑ d, H * p d * F = x
    rw [← Finset.sum_mul, ← Finset.mul_sum, hpsum, hHy, hHF']
  · intro d e hde a
    show H * p d * F * a * (H * p e * F) = 0
    calc H * p d * F * a * (H * p e * F) = H * (p d * (F * a * H) * p e) * F := by
          simp only [mul_assoc]
      _ = 0 := by rw [hporth d e hde, mul_zero, zero_mul]
  · intro A _ _ T σ χ hσ hyσ v
    rw [hxHyF, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hσ, hyσ, map_smul]
  · intro B _ P Q res J iso hPQ hres hnd hdisj
    have hPm : ∀ a b, P (a * b) = P a * P b := fun a b => (hPQ a b).1
    have hQm : ∀ a b, Q (a * b) = Q a * Q b := fun a b => (hPQ a b).2
    let γsel : D → B := fun d =>
      if h : Disjoint d J then Classical.choose (hdisj d h).2 else 0
    have hγd : ∀ d, P (p d) * γsel d * Q (p d) = γsel d ∧ γsel d * (res * P (p d)) = P (p d) ∧
        res * P (p d) * γsel d = Q (p d) := by
      intro d
      by_cases h : Disjoint d J
      · have hs := Classical.choose_spec (hdisj d h).2
        simp only [γsel, dif_pos h]
        exact hs
      · obtain ⟨h1, h2⟩ := hnd d h
        simp [γsel, dif_neg h, h1, h2]
    have hγL : ∀ d, P (p d) * γsel d = γsel d := by
      intro d
      calc P (p d) * γsel d = P (p d) * (P (p d) * γsel d * Q (p d)) := by rw [(hγd d).1]
        _ = P (p d * p d) * γsel d * Q (p d) := by
            rw [hPm]
            simp only [mul_assoc]
        _ = γsel d := by rw [hpidem, (hγd d).1]
    have hγR : ∀ d, γsel d * Q (p d) = γsel d := by
      intro d
      calc γsel d * Q (p d) = (P (p d) * γsel d * Q (p d)) * Q (p d) := by rw [(hγd d).1]
        _ = P (p d) * γsel d * Q (p d * p d) := by
            rw [hQm]
            simp only [mul_assoc]
        _ = γsel d := by rw [hpidem, (hγd d).1]
    have hγy1 : ∀ d, P y * γsel d * Q y = γsel d := by
      intro d
      calc P y * γsel d * Q y = P y * (P (p d) * γsel d * Q (p d)) * Q y := by rw [(hγd d).1]
        _ = P (y * p d) * γsel d * Q (p d * y) := by
            rw [hPm, hQm]
            simp only [mul_assoc]
        _ = γsel d := by rw [hyp d, hpy d, (hγd d).1]
    have hγy2 : ∀ d, γsel d * (res * P y) = P (p d) := by
      intro d
      calc γsel d * (res * P y) = γsel d * Q (p d) * res * P y := by
            rw [hγR d]
            simp only [mul_assoc]
        _ = γsel d * (res * P (p d * y)) := by
            rw [mul_assoc (γsel d), ← hres, hPm]
            simp only [mul_assoc]
        _ = P (p d) := by rw [hpy d, (hγd d).2.1]
    have hγy3 : ∀ d, res * P y * γsel d = Q (p d) := by
      intro d
      calc res * P y * γsel d = res * P y * (P (p d) * γsel d) := by rw [hγL d]
        _ = res * P (y * p d) * γsel d := by
            rw [hPm]
            simp only [mul_assoc]
        _ = Q (p d) := by rw [hyp d, (hγd d).2.2]
    have hP_y : ∑ d, P (p d) = P y := by rw [← map_sum, hpsum]
    have hQ_y : ∑ d, Q (p d) = Q y := by rw [← map_sum, hpsum]
    have hΓ1 : P y * (∑ d, γsel d) * Q y = ∑ d, γsel d := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun d _ => hγy1 d)
    have hΓ2 : (∑ d, γsel d) * (res * P y) = P y := by
      rw [Finset.sum_mul, Finset.sum_congr rfl (fun d _ => hγy2 d), hP_y]
    have hΓ3 : res * P y * (∑ d, γsel d) = Q y := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun d _ => hγy3 d), hQ_y]
    refine ⟨cleanStrataIso P Q res hPm hQm hres H F y x hx (by rw [hxH, hHy])
      (by rw [hFx, hyF]) hxHyF.symm (∑ d, γsel d) hΓ1 hΓ2 hΓ3, fun d => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hγd d
    exact cleanStrataIso P Q res hPm hQm hres H F (p d) (q d) (hqq d) (hqH d) (hFq d) rfl
      (γsel d) h1 h2 h3
