import Mathlib

namespace F110

abbrev S := Fin 351 ⊕ (Fin 27 ⊕ Fin 27)

def deg : S → ℤ := fun z => match z with
  | Sum.inl _ => (0 : ℤ)
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

open Polynomial in
theorem count (n j : ℕ) :
    Fintype.card {x : Fin n → S // (∑ i, deg (x i)) = (j : ℤ)} =
      n.choose j * 378^(n-j) * 27^j := by
  let p (z : S) : Polynomial ℕ := X ^ (deg z).toNat
  have hsum : (∑ z : S, p z) = (X + C 14) * C 27 := by
    unfold S at *
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    norm_num [p, deg, nsmul_eq_mul]
    ring
  have hdeg (z : S) : ((deg z).toNat : ℤ) = deg z := by
    rcases z with i | (i | i) <;> rfl
  have coeff (x : Fin n → S) :
      (∏ i, p (x i)).coeff j = if (∑ i, deg (x i)) = (j : ℤ) then 1 else 0 := by
    simp only [p, Finset.prod_pow_eq_pow_sum, coeff_X_pow]
    have eq : j = (∑ i, (deg (x i)).toNat) ↔ (∑ i, deg (x i)) = (j : ℤ) := by
      rw [← Int.natCast_inj, Nat.cast_sum]
      simp only [hdeg, eq_comm]
    simp only [eq]
  calc
    _ = ((∑ z : S, p z)^n).coeff j := by
      rw [Fintype.card_subtype, Fintype.sum_pow, finsetSum_coeff]
      simp only [coeff, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ = _ := by
      rw [hsum, mul_pow, ← C_pow, coeff_mul_C, coeff_X_add_C_pow, Nat.cast_id]
      by_cases hj : j ≤ n
      · rw [show 378 = (14 : ℕ) * 27 by norm_num, mul_pow]
        have he : 27^n = 27^(n-j) * 27^j := by rw [← pow_add, Nat.sub_add_cancel hj]
        rw [he]
        ring
      · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

end F110

namespace F110

theorem group110 (E X L : Type) [Field E] [Fintype X] [Fintype L] (n : ℕ)
    (shift : X → ℤ) (t : ℤ → ℕ) (i : ℤ) (C : ℕ → ℕ)
    (hb : ∀ x, 0 ≤ shift x ∧ shift x ≤ n)
    (hc : ∀ j : ℕ, Fintype.card L * Fintype.card {x : X // shift x = (j : ℤ)} = C j) :
    ∃ φ : ((x : X) → L → Fin (t (i - shift x)) → E) ≃ₗ[E]
      ((j : Fin (n + 1)) → Fin (C j.val) → Fin (t (i - j.val)) → E),
      ∀ j b, ((∀ l, φ b j l = 0) ↔ (∀ x, (shift x = (j.val : ℤ) → b x = 0))) := by
  classical
  let Fib (j : Fin (n+1)) := {x : X // shift x = (j.val : ℤ)}
  let P (x : X) := L → Fin (t (i - shift x)) → E
  let Q (j : Fin (n+1)) := Fin (C j.val) → Fin (t (i - j.val)) → E
  let pr : (Σ j, Fib j) → X := fun a => a.2.val
  have hpr : Function.Bijective pr := by
    constructor
    · rintro ⟨j,x,hx⟩ ⟨k,y,hy⟩ h
      change x = y at h
      subst y
      have hjk : j = k := by
        apply Fin.ext
        exact Int.ofNat_injective (hx.symm.trans hy)
      subst k
      rfl
    · intro x
      obtain ⟨hl,hu⟩ := hb x
      let j : Fin (n+1) := ⟨(shift x).toNat, by omega⟩
      exact ⟨⟨j,x,(Int.toNat_of_nonneg hl).symm⟩,rfl⟩
  let eqv := Equiv.ofBijective pr hpr
  have hdim (j : Fin (n+1)) :
      Module.finrank E ((x : Fib j) → P x.val) = Module.finrank E (Q j) := by
    unfold P Q
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype E (M := fun _ : Fin (C j.val) =>
      Fin (t (i - j.val)) → E)]
    have hh (x : Fib j) : Module.finrank E (L → Fin (t (i - shift x.val)) → E) =
        Fintype.card L * t (i - j.val) := by
      rw [x.property, Module.finrank_pi_fintype]
      simp
    simp_rw [hh]
    simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    rw [← mul_assoc, mul_comm (Fintype.card (Fib j)), ← hc j.val]
  let ψ (j : Fin (n+1)) := LinearEquiv.ofFinrankEq _ _ (hdim j)
  let θ := (LinearEquiv.piCongrLeft E P eqv).symm.trans
    (LinearEquiv.piCurry E (fun (j : Fin (n+1)) (x : Fib j) => P x.val))
  refine ⟨θ.trans (LinearEquiv.piCongrRight ψ), ?_⟩
  intro j b
  change (∀ l, ψ j (fun x => b x.val) l = 0) ↔ _
  constructor
  · intro h x hx
    have hz : (fun y : Fib j => b y.val) = 0 := by
      apply (ψ j).injective
      rw [map_zero]
      exact funext h
    exact congrFun hz ⟨x,hx⟩
  · intro h l
    have hz : (fun y : Fib j => b y.val) = 0 := funext fun y => h _ y.property
    rw [hz, map_zero]
    rfl

end F110


namespace F110

theorem field_case (E B U N : Type) [Field E] [CharZero E]
    [AddCommGroup B] [Module E B] [FiniteDimensional E B]
    [AddCommGroup U] [Module E U] [FiniteDimensional E U]
    [AddCommGroup N] [Module E N] [FiniteDimensional E N]
    (hdim : Module.finrank E B = Module.finrank E U + Module.finrank E N) :
    ∀ (H L : Type) [AddCommGroup H] [Module E H] [AddCommGroup L] [Module E L]
      (swap : Module.End E H) (ret : Module.End E L)
      (a : B →ₗ[E] H) (p : H →ₗ[E] B)
      (field : H →ₗ[E] L) (constant : U →ₗ[E] L) (kummer : N →ₗ[E] L)
      (Ω : Module.End E N),
      Function.LeftInverse p a →
      (∀ x, (2 : E) • a (p x) = x + swap x) →
      (∀ x, field (swap x) = ret (field x)) →
      (∀ x, ret (constant x) = constant x) →
      (∀ x, ret (kummer x) = kummer x) →
      Function.Injective (fun x : U × N => constant x.1 + kummer x.2) →
      LinearMap.range constant ≤ LinearMap.range field →
      (∀ x : N, (52/3 : E) • x =
        (52/3 : E) • x + (52/3 : E) • x + (2 : E) • Ω x) →
      (∀ x : N, kummer ((4/3 : E) • x - Ω x) ∈ LinearMap.range field) →
      Function.Injective (field.comp a) ∧
      LinearMap.range (field.comp a) =
        LinearMap.range constant ⊔ LinearMap.range kummer := by
  intro H L _ _ _ _ swap ret a p field constant kummer Ω _ hswap hret hc hk hI hcf hΩ hkf
  have he (x : N) : (4/3 : E) • x - Ω x = (10 : E) • x := by
    linear_combination (norm := module) (1/2 : E) • hΩ x
  have kmem (x : N) : kummer x ∈ field.range := by
    have h := hkf ((10 : E)⁻¹ • x)
    rw [he, smul_inv_smul₀ (by norm_num : (10 : E) ≠ 0)] at h
    exact h
  have fixed (x : L) (hx : x ∈ field.range) (hr : ret x = x) :
      x ∈ (field.comp a).range := by
    obtain ⟨y,rfl⟩ := hx
    refine ⟨p y, ?_⟩
    apply smul_right_injective L (two_ne_zero : (2 : E) ≠ 0)
    change (2 : E) • field (a (p y)) = (2 : E) • field y
    rw [← map_smul, hswap, map_add, hret, hr, two_smul]
  have hle : constant.range ⊔ kummer.range ≤ (field.comp a).range := by
    apply sup_le
    · rintro _ ⟨u,rfl⟩
      exact fixed _ (hcf ⟨u,rfl⟩) (hc u)
    · rintro _ ⟨n,rfl⟩
      exact fixed _ (kmem n) (hk n)
  have hfin : Module.finrank E ↥(constant.range ⊔ kummer.range : Submodule E L) =
      Module.finrank E B := by
    rw [← LinearMap.range_coprod, LinearMap.finrank_range_of_inj
      (show Function.Injective (constant.coprod kummer) from hI), Module.finrank_prod, hdim]
  have heq := Submodule.eq_of_le_of_finrank_le hle
    ((field.comp a).finrank_range_le.trans_eq hfin.symm)
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_), heq.symm⟩
  have h := (field.comp a).finrank_range_add_finrank_ker
  rw [← heq, hfin] at h
  exact Nat.add_left_cancel (h.trans (Nat.add_zero _).symm)

end F110

namespace F110
theorem dimension (E : Type) [Field E] (n : ℕ) (t : ℤ → ℕ) (i : ℤ) (C : ℕ → ℕ) :
    Module.finrank E ((j : Fin (n+1)) → Fin (C j.val) → Fin (t (i-j.val)) → E) =
      ∑ j ∈ Finset.range (n+1), C j * t (i-j) := by
  rw [Module.finrank_pi_fintype]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [Module.finrank_pi_fintype]
  simp

theorem special (a b : ℕ) (t : ℤ → ℕ) (i : ℤ) :
    let C := fun j => 27^a * Nat.choose b j * 378^(b-j) * 27^j
    (b = 0 → (∑ j ∈ Finset.range (b+1), C j * t (i-j)) = 27^a * t i) ∧
    (a = 0 → b = 1 → (∑ j ∈ Finset.range (b+1), C j * t (i-j)) =
      t i * 378 + t (i-1) * 27) := by
  intro C
  constructor
  · intro hb
    simp [C,hb]
  · intro ha hb
    norm_num [C,ha,hb,Finset.sum_range_succ]
    ring
end F110

set_option maxHeartbeats 1800000 in
theorem Conjectures.LanglandsBridges.SymmetricComplementPairFieldImage : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (t : ℤ → ℕ)
      (m : Fin 3 → ℕ),
      let S := Fin 351 ⊕ (Fin 27 ⊕ Fin 27)
      let J := Fin (m 2)
      let single := Fin (m 1) → Fin 27
      let deg := fun z : S => match z with
        | Sum.inl _ => (0 : ℤ)
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr _) => 1
      let shift := fun x : J → S => ∑ i, deg (x i)
      let V := fun i : ℤ => (x : J → S) → single → Fin (t (i - shift x)) → E
      ∀ (A B : ℤ → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module E (A i)]
        [∀ i, FiniteDimensional E (A i)] [∀ i, AddCommGroup (B i)]
        [∀ i, Module E (B i)] [∀ i, FiniteDimensional E (B i)]
        (f : ∀ i, B i ≃ₗ[E] V i),
        (∀ i, Module.finrank E (A i) = Module.finrank E (B i)) →
        ∀ i : ℤ,
          let C := fun j : ℕ =>
            27^(m 1)*Nat.choose (m 2) j * 378^(m 2-j) * 27^j
          let O := (j : Fin (m 2 + 1)) → Fin (C j.val) → Fin (t (i - j.val)) → E
          (∃ φ : B i ≃ₗ[E] O, ∀ j b,
            ((∀ l, φ b j l = 0) ↔
             (∀ x : J → S, (shift x = (j.val : ℤ) → f i b x = 0)))) ∧
          Module.finrank E (A i) =
            (∑ j ∈ Finset.range (m 2+1), C j * t (i-j)) ∧
          (m 2 = 0 → Module.finrank E (A i) = 27^(m 1)*t i) ∧
          (m 0 = 0 → m 1 = 0 → m 2 = 1 →
           let U := Fin (t i) → Fin 378 → E
           let N := Fin (t (i-1)) → Fin 27 → E
           ∀ (H L : Type) [AddCommGroup H] [Module E H] [AddCommGroup L] [Module E L]
             (swap : Module.End E H) (ret : Module.End E L)
             (a : B i →ₗ[E] H) (p : H →ₗ[E] B i)
             (field : H →ₗ[E] L) (constant : U →ₗ[E] L) (kummer : N →ₗ[E] L)
             (Ω : Module.End E N),
             Function.LeftInverse p a →
             (∀ x, (2 : E) • a (p x) = x + swap x) →
             (∀ x, field (swap x) = ret (field x)) →
             (∀ x, ret (constant x) = constant x) →
             (∀ x, ret (kummer x) = kummer x) →
             Function.Injective (fun x : U × N => constant x.1 + kummer x.2) →
             LinearMap.range constant ≤ LinearMap.range field →
             (∀ x : N, (52/3 : E) • x =
               (52/3 : E) • x + (52/3 : E) • x + (2 : E) • Ω x) →
             (∀ x : N, kummer ((4/3 : E) • x - Ω x) ∈ LinearMap.range field) →
             Function.Injective (field.comp a) ∧
             LinearMap.range (field.comp a) =
               LinearMap.range constant ⊔ LinearMap.range kummer)) := by
  classical
  intro E _ _ t m S J single deg shift V A B _ _ _ _ _ _ f hAB i C O
  have hb (x : J → S) : 0 ≤ shift x ∧ shift x ≤ m 2 := by
    have hs (z : S) : 0 ≤ deg z ∧ deg z ≤ 1 := by
      rcases z with z | z | z <;> simp [deg]
    constructor
    · exact Finset.sum_nonneg fun j _ => (hs (x j)).1
    · calc
        shift x ≤ ∑ _j : J, (1 : ℤ) := Finset.sum_le_sum fun j _ => (hs (x j)).2
        _ = m 2 := by simp [J]
  have hc (j : ℕ) :
      Fintype.card single * Fintype.card {x : J → S // shift x = (j : ℤ)} = C j := by
    change Fintype.card (Fin (m 1) → Fin 27) *
      Fintype.card {x : Fin (m 2) → F110.S // (∑ l, F110.deg (x l)) = (j : ℤ)} = _
    rw [F110.count, Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    simp only [C,mul_assoc]
  obtain ⟨e,he⟩ := F110.group110 E (J → S) single (m 2) shift t i C hb hc
  let φ : B i ≃ₗ[E] O := (f i).trans e
  have hdim := φ.finrank_eq.trans (F110.dimension E (m 2) t i C)
  have sp := F110.special (m 1) (m 2) t i
  refine ⟨⟨φ,fun j b => he j (f i b)⟩,(hAB i).trans hdim,?_,?_⟩
  · intro hm
    exact (hAB i).trans (hdim.trans (sp.1 hm))
  · intro _h0 h1 h2 U N
    apply F110.field_case E (B i) U N
    rw [hdim,sp.2 h1 h2]
    unfold U N
    simp [Module.finrank_pi_fintype]
