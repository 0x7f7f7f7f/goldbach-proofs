import Mathlib

namespace FramedCubicJetAux

open PowerSeries

theorem nilp_unit {A k : Type} [CommRing A] [Field k] (p : A →+* k)
    (hp : Function.Surjective p) (n : ℕ) (hn : RingHom.ker p ^ n = ⊥) {a : A} (ha : p a ≠ 0) :
    IsUnit a := by
  obtain ⟨b, hb⟩ := hp (p a)⁻¹
  have hab : p (a * b - 1) = 0 := by
    rw [map_sub, map_mul, hb, map_one, mul_inv_cancel₀ ha, sub_self]
  have hnil : IsNilpotent (a * b - 1) := by
    refine ⟨n, ?_⟩
    have h1 : (a * b - 1) ^ n ∈ RingHom.ker p ^ n := Ideal.pow_mem_pow (RingHom.mem_ker.mpr hab) n
    rw [hn] at h1
    exact Ideal.mem_bot.mp h1
  have hu : IsUnit (a * b) := by
    have h2 := hnil.isUnit_add_one
    rwa [sub_add_cancel] at h2
  exact isUnit_of_mul_isUnit_left hu

theorem adic_complete_of_pow {A : Type} [CommRing A] (I : Ideal A) (n : ℕ) (hn : I ^ n = ⊥) :
    IsAdicComplete I A := by
  have key : I ^ n • (⊤ : Submodule A A) = ⊥ := by
    rw [hn]; exact Submodule.bot_smul _
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ⟨f n, fun m => ?_⟩ }
  · have h := hx n
    rw [key, SModEq.bot] at h
    exact h
  · rcases le_total m n with h | h
    · exact hf h
    · have h' := hf h
      rw [key, SModEq.bot] at h'
      rw [h']

theorem cubic_part {k : Type} [Field k] (A : Type) [CommRing A] (p : A →+* k)
    (hp : Function.Surjective p) (hn : ∃ n : ℕ, RingHom.ker p ^ n = ⊥)
    (r : ℕ) (y B C : PowerSeries A) (u : (PowerSeries k)ˣ) (hr : 0 < r)
    (hy : PowerSeries.map p y = (PowerSeries.X : PowerSeries k) ^ r * (u : PowerSeries k))
    (hB : PowerSeries.map p B = 0) (hC : PowerSeries.map p C = 0) :
    (∃! q : PowerSeries A, (PowerSeries.coeff (3*r) q = 1 ∧
            (∀ d, (3*r < d → PowerSeries.coeff d q = 0)) ∧
            PowerSeries.map p q = (PowerSeries.X : PowerSeries k)^(3*r) ∧ q ∣ y^3 + B*y + C)) ∧
    (∀ q : PowerSeries A, ((PowerSeries.coeff (3*r) q = 1 ∧
            (∀ d, (3*r < d → PowerSeries.coeff d q = 0)) ∧
            PowerSeries.map p q = (PowerSeries.X : PowerSeries k)^(3*r) ∧ q ∣ y^3 + B*y + C) →
      (∃ v : (PowerSeries A)ˣ, y^3 + B*y + C = q * (v : PowerSeries A)) ∧
      Function.Injective (fun a : PowerSeries A × PowerSeries A × PowerSeries A =>
            (-y*a.1 - C*a.2.2, a.1-y*a.2.1-B*a.2.2, a.2.1-y*a.2.2)) ∧
      ∀ a b c : PowerSeries A, ((a,b,c) ∈ Set.range (fun a : PowerSeries A × PowerSeries A × PowerSeries A =>
            (-y*a.1 - C*a.2.2, a.1-y*a.2.1-B*a.2.2, a.2.1-y*a.2.2)) ↔ q ∣ a+b*y+c*y^2))) := by
  obtain ⟨n, hn'⟩ := hn
  haveI : Nontrivial A := RingHom.domain_nontrivial p
  haveI hloc : IsLocalRing A := IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => by
    by_cases ha : p a = 0
    · right
      exact nilp_unit p hp n hn' (by rw [map_sub, map_one, ha, sub_zero]; exact one_ne_zero)
    · left
      exact nilp_unit p hp n hn' ha)
  have hmax : IsLocalRing.maximalIdeal A = RingHom.ker p :=
    (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective p hp)).symm
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal A) A := by
    rw [hmax]; exact adic_complete_of_pow _ n hn'
  have hF : PowerSeries.map p (y^3 + B*y + C) =
      (PowerSeries.X : PowerSeries k)^(3*r) * (u : PowerSeries k)^3 := by
    simp only [map_add, map_mul, map_pow, hy, hB, hC]; ring
  have hu3 : PowerSeries.constantCoeff ((u : PowerSeries k)^3) ≠ 0 :=
    (PowerSeries.isUnit_iff_constantCoeff.mp (u.isUnit.pow 3)).ne_zero
  have hlow : ∀ i, i < 3*r → p (PowerSeries.coeff i (y^3 + B*y + C)) = 0 := by
    intro i hi
    rw [← PowerSeries.coeff_map, hF, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have htop : p (PowerSeries.coeff (3*r) (y^3 + B*y + C)) ≠ 0 := by
    rw [← PowerSeries.coeff_map, hF, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hu3
  have hres : ∀ a : A, IsLocalRing.residue A a = 0 ↔ p a = 0 := by
    intro a; rw [IsLocalRing.residue_eq_zero_iff, hmax, RingHom.mem_ker]
  have hord : (PowerSeries.map (IsLocalRing.residue A) (y^3 + B*y + C)).order =
      ((3*r : ℕ) : ℕ∞) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [PowerSeries.coeff_map, Ne, hres]; exact htop
    · rw [PowerSeries.coeff_map, hres]; exact hlow i hi
  have hFne : PowerSeries.map (IsLocalRing.residue A) (y^3 + B*y + C) ≠ 0 := by
    intro h; rw [h, PowerSeries.order_zero] at hord; exact ENat.top_ne_coe _ hord
  have unit_of_map : ∀ g : PowerSeries A, IsUnit (PowerSeries.map p g) → IsUnit g := by
    intro g hg
    rw [PowerSeries.isUnit_iff_constantCoeff] at hg ⊢
    apply nilp_unit p hp n hn'
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hg.ne_zero
  have cof : ∀ q : PowerSeries A, PowerSeries.map p q = (PowerSeries.X : PowerSeries k)^(3*r) →
      q ∣ y^3 + B*y + C → ∃ v : (PowerSeries A)ˣ, y^3 + B*y + C = q * (v : PowerSeries A) := by
    rintro q h3 ⟨g, hg⟩
    have hmg : PowerSeries.map p g = (u : PowerSeries k)^3 := by
      have h := congrArg (PowerSeries.map p) hg
      rw [hF, map_mul, h3] at h
      exact (mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) h).symm
    obtain ⟨v, hv⟩ := unit_of_map g (by rw [hmg]; exact u.isUnit.pow 3)
    exact ⟨v, by rw [hv]; exact hg⟩
  have tr : ∀ q : PowerSeries A, (∀ d, 3*r < d → PowerSeries.coeff d q = 0) →
      ∀ d, (PowerSeries.trunc (3*r+1) q).coeff d = PowerSeries.coeff d q := by
    intro q h2 d
    rw [PowerSeries.coeff_trunc]
    split_ifs with hd
    · rfl
    · exact (h2 d (by omega)).symm
  have tr_eq : ∀ q : PowerSeries A, (∀ d, 3*r < d → PowerSeries.coeff d q = 0) →
      ((PowerSeries.trunc (3*r+1) q : Polynomial A) : PowerSeries A) = q := by
    intro q h2
    ext d
    rw [Polynomial.coeff_coe, tr q h2 d]
  have dist : ∀ q : PowerSeries A, PowerSeries.coeff (3*r) q = 1 →
      (∀ d, 3*r < d → PowerSeries.coeff d q = 0) →
      PowerSeries.map p q = (PowerSeries.X : PowerSeries k)^(3*r) →
      (PowerSeries.trunc (3*r+1) q).IsDistinguishedAt (IsLocalRing.maximalIdeal A) := by
    intro q h1 h2 h3
    have hdeg : (PowerSeries.trunc (3*r+1) q).natDegree = 3*r := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro d hd
        rw [tr q h2]
        exact h2 d hd
      · rw [tr q h2, h1]; exact one_ne_zero
    refine ⟨⟨fun {m} hm => ?_⟩, ?_⟩
    · rw [hdeg] at hm
      rw [tr q h2, hmax, RingHom.mem_ker, ← PowerSeries.coeff_map, h3, PowerSeries.coeff_X_pow,
        if_neg (by omega)]
    · rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, tr q h2, h1]
  obtain ⟨f, h, hfh⟩ := PowerSeries.exists_isWeierstrassFactorization hFne
  have hdeg : f.natDegree = 3*r := by
    rw [hfh.natDegree_eq_toNat_order_map, hord, ENat.toNat_coe]
  have hdiv_f : PowerSeries.coeff (3*r) (f : PowerSeries A) = 1 ∧
      (∀ d, 3*r < d → PowerSeries.coeff d (f : PowerSeries A) = 0) ∧
      PowerSeries.map p (f : PowerSeries A) = (PowerSeries.X : PowerSeries k)^(3*r) ∧
      (f : PowerSeries A) ∣ y^3 + B*y + C := by
    refine ⟨?_, fun d hd => ?_, ?_, ⟨h, hfh.eq_mul⟩⟩
    · rw [Polynomial.coeff_coe, ← hdeg]; exact hfh.isDistinguishedAt.monic.coeff_natDegree
    · rw [Polynomial.coeff_coe]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · ext d
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, PowerSeries.coeff_X_pow]
      rcases lt_trichotomy d (3*r) with hd | hd | hd
      · rw [if_neg (by omega)]
        have hm := hfh.isDistinguishedAt.mem (n := d) (by omega)
        rwa [hmax, RingHom.mem_ker] at hm
      · rw [if_pos hd, hd, ← hdeg, hfh.isDistinguishedAt.monic.coeff_natDegree, map_one]
      · rw [if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  refine ⟨⟨(f : PowerSeries A), hdiv_f, fun q hq => ?_⟩, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hq
    obtain ⟨v, hv⟩ := cof q h3 h4
    have hW : (y^3 + B*y + C).IsWeierstrassFactorization (PowerSeries.trunc (3*r+1) q)
        (v : PowerSeries A) :=
      ⟨dist q h1 h2 h3, v.isUnit, by rw [tr_eq q h2]; exact hv⟩
    exact (tr_eq q h2).symm.trans (congrArg _ (hW.elim hfh).1)
  · obtain ⟨h1, h2, h3, h4⟩ := hq
    obtain ⟨v, hv⟩ := cof q h3 h4
    have nzd : ∀ z : PowerSeries A, (y^3 + B*y + C) * z = 0 → z = 0 := by
      intro z hz
      have hd : (0 : PowerSeries A).IsWeierstrassDivision (y^3 + B*y + C) z 0 :=
        ⟨by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _, by rw [hz]; simp⟩
      exact (PowerSeries.IsWeierstrassDivision.eq_zero hFne hd).1
    refine ⟨⟨v, hv⟩, ?_, ?_⟩
    · rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨e1, e2, e3⟩ := hab
      have h3' : a3 = b3 := by
        have := nzd (a3 - b3) (by linear_combination (-1 : PowerSeries A) * e1 - y * e2 - y^2 * e3)
        exact sub_eq_zero.mp this
      subst h3'
      have h2' : a2 = b2 := by linear_combination e3
      subst h2'
      have h1' : a1 = b1 := by linear_combination e2
      subst h1'
      rfl
    · intro a b c
      constructor
      · rintro ⟨⟨x1, x2, x3⟩, hx⟩
        simp only [Prod.mk.injEq] at hx
        obtain ⟨ha, hb, hc⟩ := hx
        subst ha hb hc
        refine ⟨-((v : PowerSeries A) * x3), ?_⟩
        linear_combination (-x3) * hv
      · rintro ⟨z, hz⟩
        have hvv : (v : PowerSeries A) * (↑v⁻¹ : PowerSeries A) = 1 := Units.mul_inv v
        refine ⟨⟨b + y * (c + y * (-((↑v⁻¹ : PowerSeries A) * z))) + B * (-((↑v⁻¹ : PowerSeries A) * z)),
          c + y * (-((↑v⁻¹ : PowerSeries A) * z)), -((↑v⁻¹ : PowerSeries A) * z)⟩, ?_⟩
        simp only [Prod.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · linear_combination ((↑v⁻¹ : PowerSeries A) * z) * hv + (q * z) * hvv - hz
        · ring
        · ring

theorem jet_coeff_add {k : Type} [Field k] (d : ℕ) (P Q R a0 a1 a2 b0 b1 b2 : PowerSeries k) :
    PowerSeries.coeff d (P * (Q * (a0 + b0) + R * (a1 + b1) + (a2 + b2))) =
      PowerSeries.coeff d (P * (Q * a0 + R * a1 + a2)) +
        PowerSeries.coeff d (P * (Q * b0 + R * b1 + b2)) := by
  rw [← map_add]; congr 1; ring

theorem jet_coeff_smul {k : Type} [Field k] (d : ℕ) (c : k) (P Q R a0 a1 a2 : PowerSeries k) :
    PowerSeries.coeff d (P * (Q * (c • a0) + R * (c • a1) + c • a2)) =
      c * PowerSeries.coeff d (P * (Q * a0 + R * a1 + a2)) := by
  have h := PowerSeries.coeff_smul (R := k) d (P * (Q * a0 + R * a1 + a2)) c
  rw [smul_eq_mul] at h
  rw [← h]
  congr 1
  simp only [Algebra.smul_def]
  ring

theorem jet_cases {k : Type} [Field k] (r : ℕ) (u : (PowerSeries k)ˣ) (e0 e1 e2 : PowerSeries k)
    (h : (PowerSeries.X : PowerSeries k)^(3*r) ∣
      ((PowerSeries.X : PowerSeries k)^r * (u : PowerSeries k))^2 * e0 +
        ((PowerSeries.X : PowerSeries k)^r * (u : PowerSeries k)) * e1 + e2) :
    (PowerSeries.X : PowerSeries k)^r ∣ e2 ∧
      (e2 = 0 → (PowerSeries.X : PowerSeries k)^r ∣ e1 ∧
        (e1 = 0 → (PowerSeries.X : PowerSeries k)^r ∣ e0)) := by
  have hX : (PowerSeries.X : PowerSeries k) ≠ 0 := PowerSeries.X_ne_zero
  have hr3 : (PowerSeries.X : PowerSeries k)^r ∣ (PowerSeries.X : PowerSeries k)^(3*r) :=
    pow_dvd_pow _ (by omega)
  refine ⟨?_, fun h2 => ⟨?_, fun h1 => ?_⟩⟩
  · have : e2 = (((PowerSeries.X : PowerSeries k)^r * (u : PowerSeries k))^2 * e0 +
        ((PowerSeries.X : PowerSeries k)^r * (u : PowerSeries k)) * e1 + e2) -
        (PowerSeries.X : PowerSeries k)^r * ((PowerSeries.X : PowerSeries k)^r *
          (u : PowerSeries k)^2 * e0 + (u : PowerSeries k) * e1) := by ring
    rw [this]
    exact dvd_sub (hr3.trans h) (dvd_mul_right _ _)
  · rw [h2, add_zero] at h
    have h' : (PowerSeries.X : PowerSeries k)^r * (PowerSeries.X : PowerSeries k)^(2*r) ∣
        (PowerSeries.X : PowerSeries k)^r * ((PowerSeries.X : PowerSeries k)^r *
          (u : PowerSeries k)^2 * e0 + (u : PowerSeries k) * e1) := by
      rw [← pow_add, show r + 2*r = 3*r by ring]
      convert h using 1; ring
    have h'' := (mul_dvd_mul_iff_left (pow_ne_zero r hX)).mp h'
    have h3 : (PowerSeries.X : PowerSeries k)^r ∣ (u : PowerSeries k) * e1 := by
      have : (u : PowerSeries k) * e1 = ((PowerSeries.X : PowerSeries k)^r *
          (u : PowerSeries k)^2 * e0 + (u : PowerSeries k) * e1) -
          (PowerSeries.X : PowerSeries k)^r * ((u : PowerSeries k)^2 * e0) := by ring
      rw [this]
      exact dvd_sub ((pow_dvd_pow _ (by omega)).trans h'') (dvd_mul_right _ _)
    exact Units.dvd_mul_left.mp h3
  · rw [h2, h1, add_zero, mul_zero, add_zero] at h
    have h' : (PowerSeries.X : PowerSeries k)^(2*r) * (PowerSeries.X : PowerSeries k)^r ∣
        (PowerSeries.X : PowerSeries k)^(2*r) * ((u : PowerSeries k)^2 * e0) := by
      rw [← pow_add, show 2*r + r = 3*r by ring]
      convert h using 1; ring
    have h'' := (mul_dvd_mul_iff_left (pow_ne_zero (2*r) hX)).mp h'
    rw [← Units.val_pow_eq_pow_val] at h''
    exact Units.dvd_mul_left.mp h''

theorem jet_part (k : Type) [Field k] (I : Type) [Fintype I] (w : ℕ) (r : I → ℕ)
    (u : I → (PowerSeries k)ˣ)
    (hr : ∀ i, 0 < r i) (hsum : 9*w < ∑ i, r i)
    (W : Fin 3 → Type) [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (E : ∀ j, W j →ₗ[k] (I → PowerSeries k))
    (hE : ∀ j v, (v ≠ 0 → ∀ a : I → ℕ,
      ((∀ i, (PowerSeries.X : PowerSeries k)^(a i) ∣ E j v i) → (∑ i, a i) ≤ (4*j.val+1)*w)))
    (L : Module.Dual k (∀ j, W j)) :
    ∃ h : I → PowerSeries k, (∀ i d, (3*r i ≤ d → PowerSeries.coeff d (h i) = 0)) ∧
      ∀ v : (∀ j, W j), L v = ∑ i, PowerSeries.coeff (3*r i - 1)
        (h i * (↑((u i)⁻¹) : PowerSeries k)^3 *
          (((PowerSeries.X : PowerSeries k)^(r i) * (u i : PowerSeries k))^2 * E 0 (v 0) i +
            ((PowerSeries.X : PowerSeries k)^(r i) * (u i : PowerSeries k)) * E 1 (v 1) i +
              E 2 (v 2) i)) := by
  classical
  let T : (∀ j, W j) →ₗ[k] ((Σ i, Fin (3 * r i)) → k) :=
    { toFun := fun v σ => PowerSeries.coeff (σ.2 : ℕ)
          ((↑((u σ.1)⁻¹) : PowerSeries k)^3 *
            (((PowerSeries.X : PowerSeries k)^(r σ.1) * (u σ.1 : PowerSeries k))^2 * E 0 (v 0) σ.1 +
              ((PowerSeries.X : PowerSeries k)^(r σ.1) * (u σ.1 : PowerSeries k)) * E 1 (v 1) σ.1 +
                E 2 (v 2) σ.1))
      map_add' := by
        intro v v'
        funext σ
        simp only [Pi.add_apply, map_add]
        exact jet_coeff_add _ _ _ _ _ _ _ _ _ _
      map_smul' := by
        intro c v
        funext σ
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul]
        exact jet_coeff_smul _ _ _ _ _ _ _ _ }
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hS : ∀ i, (PowerSeries.X : PowerSeries k)^(3 * r i) ∣
        ((PowerSeries.X : PowerSeries k)^(r i) * (u i : PowerSeries k))^2 * E 0 (v 0) i +
          ((PowerSeries.X : PowerSeries k)^(r i) * (u i : PowerSeries k)) * E 1 (v 1) i +
            E 2 (v 2) i := by
      intro i
      have h1 : (PowerSeries.X : PowerSeries k)^(3 * r i) ∣
          ((((u i)⁻¹ ^ 3 : (PowerSeries k)ˣ)) : PowerSeries k) *
            (((PowerSeries.X : PowerSeries k)^(r i) * (u i : PowerSeries k))^2 * E 0 (v 0) i +
              ((PowerSeries.X : PowerSeries k)^(r i) * (u i : PowerSeries k)) * E 1 (v 1) i +
                E 2 (v 2) i) := by
        rw [Units.val_pow_eq_pow_val, PowerSeries.X_pow_dvd_iff]
        intro m hm
        exact congrFun hv ⟨i, ⟨m, hm⟩⟩
      exact Units.dvd_mul_left.mp h1
    have hv2 : v 2 = 0 := by
      by_contra hne
      have h9 := hE 2 (v 2) hne r (fun i => (jet_cases (r i) (u i) _ _ _ (hS i)).1)
      have h9' : (4 * (2 : Fin 3).val + 1) * w = 9 * w := rfl
      rw [h9'] at h9
      omega
    have h2z : ∀ i, E 2 (v 2) i = 0 := fun i => by rw [hv2, map_zero]; rfl
    have hv1 : v 1 = 0 := by
      by_contra hne
      have h5 := hE 1 (v 1) hne r (fun i => ((jet_cases (r i) (u i) _ _ _ (hS i)).2 (h2z i)).1)
      have h5' : (4 * (1 : Fin 3).val + 1) * w = 5 * w := rfl
      rw [h5'] at h5
      omega
    have h1z : ∀ i, E 1 (v 1) i = 0 := fun i => by rw [hv1, map_zero]; rfl
    have hv0 : v 0 = 0 := by
      by_contra hne
      have h1 := hE 0 (v 0) hne r
        (fun i => ((jet_cases (r i) (u i) _ _ _ (hS i)).2 (h2z i)).2 (h1z i))
      have h1' : (4 * (0 : Fin 3).val + 1) * w = 1 * w := rfl
      rw [h1'] at h1
      omega
    funext j
    fin_cases j
    · exact hv0
    · exact hv1
    · exact hv2
  obtain ⟨ℓ, hℓ⟩ := LinearMap.dualMap_surjective_of_injective hT L
  refine ⟨fun i => ∑ d : Fin (3 * r i),
      ℓ (fun τ => if (⟨i, d⟩ : Σ i, Fin (3 * r i)) = τ then 1 else 0) •
        (PowerSeries.X : PowerSeries k)^(3 * r i - 1 - d), ?_, ?_⟩
  · intro i d hd
    beta_reduce
    simp only [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro x _
    have := hr i
    have := x.2
    rw [if_neg (by omega), mul_zero]
  · intro v
    beta_reduce
    rw [← hℓ, LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ ℓ (T v), Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_assoc, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have := d.2
    rw [smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
      show 3 * r i - 1 - (3 * r i - 1 - (d : ℕ)) = d by omega]
    simp only [smul_eq_mul]
    exact mul_comm _ _

end FramedCubicJetAux

theorem Conjectures.LanglandsBridges.FramedCubicGraphJetSurjectivity : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2],
      let O := PowerSeries k
      let t : O := PowerSeries.X
      (∀ (A : Type) [CommRing A] (p : A →+* k),
        Function.Surjective p → (∃ n : ℕ, RingHom.ker p ^ n = ⊥) →
        let R := PowerSeries A
        let red := PowerSeries.map p
        ∀ (r : ℕ) (y B C : R) (u : Oˣ),
          0 < r → red y = t^r * (u : O) → red B = 0 → red C = 0 →
          let F := y^3 + B*y + C
          let M := fun a : R × R × R =>
            (-y*a.1 - C*a.2.2, a.1-y*a.2.1-B*a.2.2, a.2.1-y*a.2.2)
          let divisor := fun q : R =>
            PowerSeries.coeff (3*r) q = 1 ∧
            (∀ d, (3*r < d → PowerSeries.coeff d q = 0)) ∧
            red q = t^(3*r) ∧ q ∣ F
          (∃! q : R, divisor q) ∧
          (∀ q : R, (divisor q →
            (∃ v : Rˣ, F = q * (v : R)) ∧ Function.Injective M ∧
            ∀ a b c : R, ((a,b,c) ∈ Set.range M ↔ q ∣ a+b*y+c*y^2)))) ∧
      ∀ (I : Type) [Fintype I] (w : ℕ) (r : I → ℕ) (u : I → Oˣ),
        0 < w → (∀ i, 0 < r i) → 9*w < (∑ i, r i) →
        ∀ (W : Fin 3 → Type) [∀ j, AddCommGroup (W j)]
          [∀ j, Module k (W j)] [∀ j, FiniteDimensional k (W j)]
          (E : ∀ j, W j →ₗ[k] (I → O)),
          (∀ j v, (v ≠ 0 → ∀ a : I → ℕ,
            ((∀ i, t^(a i) ∣ E j v i) → (∑ i, a i) ≤ (4*j.val+1)*w))) →
          let Y := fun i : I => t^(r i) * (u i : O)
          let J := fun h : I → O => ∀ i d, (3*r i ≤ d → PowerSeries.coeff d (h i) = 0)
          ∀ L : Module.Dual k (∀ j, W j),
            ∃ h : I → O, J h ∧
              ∀ v : (∀ j, W j),
                L v = ∑ i, PowerSeries.coeff (3*r i - 1)
                  (h i * (↑((u i)⁻¹) : O)^3 *
                    ((Y i)^2 * E 0 (v 0) i + Y i * E 1 (v 1) i + E 2 (v 2) i))) := by
  intro k _ _
  exact ⟨fun A _ p hp hn => FramedCubicJetAux.cubic_part A p hp hn,
    fun I _ w r u _ hr hsum W _ _ _ E hE L => FramedCubicJetAux.jet_part k I w r u hr hsum W E hE L⟩
