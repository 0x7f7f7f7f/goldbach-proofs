import Conjectures.Bsd.PortErStripZeroFree.L001

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- ArtinReciprocity/Signs.lean
section
namespace GaussianFoundations.Artin
open NumberField Complex ComplexConjugate ComplexEmbedding

theorem near {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : AddSubgroup V} {w : V}
    (h : w ∈ Submodule.span ℝ (Λ : Set V)) : ∃ C, ∀ t : ℝ, ∃ e ∈ Λ, ‖e - t • w‖ ≤ C := by
  induction h using Submodule.span_induction with
  | mem w h =>
    refine ⟨‖w‖, fun t => ⟨⌊t⌋ • w, Λ.zsmul_mem h _, ?_⟩⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_sub_rev, ← sub_smul, norm_smul, Int.self_sub_floor, Real.norm_eq_abs, Int.abs_fract]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le
  | zero => exact ⟨0, fun t => ⟨0, Λ.zero_mem, by simp⟩⟩
  | add v w _ _ a b =>
    obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
    refine ⟨C + D, fun t => ?_⟩
    obtain ⟨e, he, a⟩ := a t; obtain ⟨f, hf, b⟩ := b t
    exact ⟨e + f, Λ.add_mem he hf, by rw [smul_add, add_sub_add_comm]; exact norm_add_le_of_le a b⟩
  | smul c w _ a => exact a.imp fun C a t => by simpa [mul_smul] using a (t * c)

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {r : ℕ}

def Pos (a : F) : Prop := ∀ φ : F →+* ℝ, 0 < φ a

theorem pos_sq {a : F} (h : a ≠ 0) : Pos (a ^ 2) := fun φ => by
  have := (map_ne_zero φ).2 h
  rw [map_pow]; positivity

theorem exists_signs (hr : 0 < r) (s : (F →+* ℝ) → ℝ) (h : ∀ φ, s φ ≠ 0) :
    ∃ t : 𝓞 F, (r : 𝓞 F) ∣ t - 1 ∧ ∀ φ : F →+* ℝ, 0 < φ t * s φ := by
  let f : 𝓞 F →+ ((F →+* ℝ) → ℝ) := .mk' (fun a φ => φ a) fun a b => by ext; simp
  have top : Submodule.span ℝ (f.range : Set ((F →+* ℝ) → ℝ)) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.2 ((linearIndependent_monoidHom (𝓞 F) ℝ).comp
      (fun φ : F →+* ℝ => (φ.comp (algebraMap (𝓞 F) F) : 𝓞 F →* ℝ))
      fun φ ψ e => IsFractionRing.ringHom_ext (A := 𝓞 F) (DFunLike.congr_fun e))
  obtain ⟨C, hC⟩ := near (w := fun φ => |s φ| / s φ) (top ▸ Submodule.mem_top)
  obtain ⟨_, ⟨a, rfl⟩, le⟩ := hC (C + 2)
  refine ⟨1 + r * a, by simp, fun φ => ?_⟩
  have le : |φ a - (C + 2) * (|s φ| / s φ)| ≤ C := (norm_le_pi_norm _ φ).trans le
  have : (1 : ℝ) ≤ r := mod_cast hr
  rw [show φ ((1 + r * a : 𝓞 F) : F) = 1 + r * φ a by simp]
  obtain n | p := (h φ).lt_or_gt
  · rw [abs_of_neg n, neg_div, div_self (h φ), abs_le] at le
    exact mul_pos_of_neg_of_neg (by nlinarith) n
  · rw [abs_of_pos p, div_self (h φ), abs_le] at le
    exact mul_pos (by nlinarith) p

def cx (v : (F →+* ℂ) → ℝ) (φ : F →+* ℂ) : ℂ := ⟨v φ + v (conjugate φ), v φ - v (conjugate φ)⟩

theorem exists_log (u : (F →+* ℂ) → ℂ) (hc : ∀ φ, u (conjugate φ) = conj (u φ)) (h0 : ∀ φ, u φ ≠ 0)
    (hp : ∀ φ : F →+* ℝ, 0 < (u (ofRealHom.comp φ)).re) : ∃ v, ∀ φ, exp (cx v φ) = u φ := by
  let : LinearOrder (F →+* ℂ) := IsWellOrder.linearOrder WellOrderingRel
  let z (φ) := if φ ≤ conjugate φ then log (u φ) else conj (log (u (conjugate φ)))
  have hz (φ) : z (conjugate φ) = conj (z φ) := by
    simp only [z, show conjugate (conjugate φ) = φ from star_star φ]
    obtain l | e | l := lt_trichotomy (conjugate φ) φ
    · simp [l.le, l.not_ge]
    · have p := hp (IsReal.embedding e)
      rw [show ofRealHom.comp (IsReal.embedding e) = φ from RingHom.ext (IsReal.coe_embedding_apply e)] at p
      rw [e, ite_eq_left le_rfl, ← log_conj _ fun h => (arg_eq_pi_iff.1 h).1.not_gt p, ← hc, e]
    · simp [l.le, l.not_ge]
  refine ⟨fun φ => ((z φ).re + (z φ).im) / 2, fun φ => .trans (b := exp (z φ)) (congrArg _ ?_) ?_⟩
  · apply Complex.ext <;> simp only [cx, hz, conj_re, conj_im] <;> ring
  simp only [z]; split_ifs
  · exact exp_log (h0 φ)
  · rw [exp_conj, exp_log (h0 _), hc, conj_conj]

theorem Pos.exists_log {a : F} (h : Pos a) (h0 : a ≠ 0) : ∃ v, ∀ φ : F →+* ℂ, exp (cx v φ) = φ a :=
  Artin.exists_log _ (fun _ => rfl) (by simpa) h

theorem Pos.norm {a : E} (h : Pos a) (h0 : a ≠ 0) : Pos (Algebra.norm F a) := fun φ => by
  obtain ⟨v, hv⟩ := h.exists_log h0
  let := (ofRealHom.comp φ).toAlgebra
  have e : (φ (Algebra.norm F a) : ℂ) = exp (∑ τ : E →ₐ[F] ℂ, cx v τ) :=
    (Algebra.norm_eq_prod_embeddings F ℂ a).trans (by simp [exp_sum, hv])
  let c (τ : E →ₐ[F] ℂ) : E →ₐ[F] ℂ := ⟨conjugate τ, fun x => (congrArg conj (τ.commutes x)).trans (conj_ofReal _)⟩
  have i : Function.Involutive c := fun τ => AlgHom.ext fun x => conj_conj _
  have z : (∑ τ : E →ₐ[F] ℂ, cx v τ).im = 0 := by
    simp only [im_sum, cx, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (i.bijective.sum_comp fun τ => v τ).symm
  have := congrArg re e
  rw [ofReal_re, exp_re, z, Real.cos_zero] at this
  rw [this]; positivity

theorem dvd_intNorm_sub_one (hr : 0 < r) {a : 𝓞 E} (h : (r : 𝓞 E) ∣ a - 1) :
    (r : 𝓞 F) ∣ Algebra.intNorm (𝓞 F) (𝓞 E) a - 1 := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨y, i, e⟩ : ∃ y, IsIntegral ℤ y ∧ algebraMap F (AlgebraicClosure F) (Algebra.norm F (a : E)) = 1 + r * y := by
    rw [Algebra.norm_eq_prod_embeddings]
    refine Finset.prod_induction _ (fun x : AlgebraicClosure F => ∃ y, IsIntegral ℤ y ∧ x = 1 + r * y) ?_ ⟨0, isIntegral_zero, by simp⟩
      fun τ _ => ⟨τ b, map_isIntegral_int τ b.2, by simp [eq_add_of_sub_eq' hb]⟩
    rintro _ _ ⟨x, i, rfl⟩ ⟨y, j, rfl⟩
    exact ⟨x + y + r • (x * y), (i.add j).add ((i.mul j).nsmul r), by ring⟩
  have : algebraMap F (AlgebraicClosure F) ((Algebra.norm F (a : E) - 1) / r) = y := by simp [e, hr.ne']
  rw [← this, isIntegral_algebraMap_iff] at i
  obtain ⟨c, hc⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 i
  refine ⟨c, RingOfIntegers.coe_injective ?_⟩
  simp [hc, Algebra.algebraMap_intNorm (L := E), mul_div_cancel₀, hr.ne']

theorem dvd_norm_sub_one {a : 𝓞 F} (h : (r : 𝓞 F) ∣ a - 1) : (r : ℤ) ∣ Algebra.norm ℤ a - 1 := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, e⟩ := Algebra.norm_one_add_smul (r : ℤ) b
  rw [show a = 1 + (r : ℤ) • b by simp [← hb], e]
  exact ⟨Algebra.trace ℤ _ b + c * r, by ring⟩

end GaussianFoundations.Artin
end

-- ArtinReciprocity/RayClassGroups.lean
section
namespace GaussianFoundations.Artin
open NumberField Ideal

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {r s : ℕ} {𝔞 𝔟 : Ideal (𝓞 F)} {a b : 𝓞 F}

def Away (r : ℕ) (𝔞 : Ideal (𝓞 F)) : Prop := 𝔞.absNorm.Coprime r

theorem away_iff : Away r 𝔞 ↔ ∃ a ∈ 𝔞, (r : 𝓞 F) ∣ a - 1 := by
  rw [Away, ← Nat.isCoprime_iff_coprime]
  refine ⟨fun h => ?_, fun ⟨a, m, d⟩ => ?_⟩
  · obtain ⟨x, y, e⟩ := h.intCast (R := 𝓞 F)
    exact ⟨_, 𝔞.mul_mem_left x 𝔞.absNorm_mem, -y, by push_cast at e; linear_combination e⟩
  obtain ⟨y, e⟩ := dvd_norm_sub_one d
  exact .of_isCoprime_of_dvd_left ⟨1, -y, by linarith⟩ (absNorm_dvd_norm_of_mem m)

theorem away_iff_isCoprime : Away r 𝔞 ↔ IsCoprime 𝔞 (span {(r : 𝓞 F)}) := by
  simp [away_iff, isCoprime_iff_exists, ← eq_sub_iff_add_eq', mem_span_singleton, dvd_sub_comm]

theorem away_span (h : (r : 𝓞 F) ∣ a - 1) : Away r (span {a}) := away_iff.2 ⟨a, mem_span_singleton_self a, h⟩
theorem away_top : Away r (⊤ : Ideal (𝓞 F)) := by simp [Away]
theorem away_mul : Away r (𝔞 * 𝔟) ↔ Away r 𝔞 ∧ Away r 𝔟 := by simp only [Away, map_mul, Nat.coprime_mul_iff_left]
theorem Away.mul (h : Away r 𝔞) (k : Away r 𝔟) : Away r (𝔞 * 𝔟) := away_mul.2 ⟨h, k⟩
theorem Away.pow (h : Away r 𝔞) (n : ℕ) : Away r (𝔞 ^ n) := by rw [Away, map_pow]; exact h.pow_left n
theorem Away.mono (h : Away r 𝔞) (le : 𝔞 ≤ 𝔟) : Away r 𝔟 := h.of_dvd_left (absNorm_dvd_absNorm_of_le le)
theorem Away.dvd (h : Away s 𝔞) (d : r ∣ s) : Away r 𝔞 := h.of_dvd_right d
theorem Away.ne_bot (h : Away r 𝔞) (hr : 1 < r) : 𝔞 ≠ ⊥ := by rintro rfl; simp [Away, hr.ne'] at h

theorem Away.ne_zero (h : Away r (span {a})) (hr : 1 < r) : (a : F) ≠ 0 := by simpa using h.ne_bot hr

theorem away_relNorm {𝔞 : Ideal (𝓞 E)} : Away r (relNorm (𝓞 F) 𝔞) ↔ Away r 𝔞 := by rw [Away, absNorm_relNorm, Away]

theorem Away.notMem (h : Away r 𝔞) (t : 𝔞 ≠ ⊤) : (r : 𝓞 F) ∉ 𝔞 := fun m => by
  obtain ⟨a, k, d⟩ := away_iff.1 h
  exact t (𝔞.eq_top_iff_one.2 ((𝔞.sub_mem_iff_right k).1 (𝔞.mem_of_dvd d m)))

theorem away_natCast (h : s.Coprime r) : Away r (span {(s : 𝓞 F)}) := by
  rw [Away, absNorm_span_natCast]; exact h.pow_left _

variable {B C : Type*} [CommMonoid B] [CommMonoid C] {ψ : Ideal (𝓞 F) → B}

structure Ray (r : ℕ) (ψ : Ideal (𝓞 F) → B) : Prop where
  one_lt : 1 < r
  mul {𝔞 𝔟 : Ideal (𝓞 F)} : Away r 𝔞 → Away r 𝔟 → ψ (𝔞 * 𝔟) = ψ 𝔞 * ψ 𝔟
  ray {a : 𝓞 F} : (r : 𝓞 F) ∣ a - 1 → Pos (a : F) → ψ (span {a}) = 1

theorem ray_absNorm (hr : 1 < r) : Ray r fun 𝔞 : Ideal (𝓞 F) => (𝔞.absNorm : ZMod r) where
  one_lt := hr
  mul _ _ := by simp
  ray {a} d p := by
    have : 0 < Algebra.norm ℤ a := by
      simpa [← Algebra.coe_norm_int] using p.norm (F := ℚ) ((away_span d).ne_zero hr) (Rat.castHom ℝ)
    rw [absNorm_span_singleton, Nat.cast_natAbs, abs_of_pos this, ← (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 (dvd_norm_sub_one d),
      Int.cast_one]

namespace Ray
variable (h : Ray r ψ)
include h

theorem top : ψ ⊤ = 1 := by simpa using h.ray (a := 1) (by simp) (by simp [Pos])

theorem pow (k : Away r 𝔞) (n : ℕ) : ψ (𝔞 ^ n) = ψ 𝔞 ^ n := by
  induction n with
  | zero => simpa using h.top
  | succ n ih => rw [pow_succ, h.mul (k.pow n) k, ih, pow_succ]

theorem mono (d : r ∣ s) (z : 0 < s) : Ray s ψ :=
  ⟨h.one_lt.trans_le (Nat.le_of_dvd z d), fun a b => h.mul (a.dvd d) (b.dvd d), fun e => h.ray ((Nat.cast_dvd_cast d).trans e)⟩

theorem comp (f : B →* C) : Ray r fun 𝔞 => f (ψ 𝔞) := ⟨h.one_lt, fun a b => by simp [h.mul a b], fun d p => by simp [h.ray d p]⟩

theorem prod {χ : Ideal (𝓞 F) → C} (k : Ray r χ) : Ray r fun 𝔞 => (ψ 𝔞, χ 𝔞) :=
  ⟨h.one_lt, fun a b => Prod.ext (h.mul a b) (k.mul a b), fun d p => Prod.ext (h.ray d p) (k.ray d p)⟩

variable (E) in
theorem relNorm : Ray r fun 𝔞 : Ideal (𝓞 E) => ψ (relNorm (𝓞 F) 𝔞) where
  one_lt := h.one_lt
  mul a b := by rw [map_mul, h.mul (away_relNorm.2 a) (away_relNorm.2 b)]
  ray {a} d p := by
    rw [relNorm_singleton]
    refine h.ray (dvd_intNorm_sub_one h.one_lt.le d) ?_
    rw [RingOfIntegers.coe_eq_algebraMap, Algebra.algebraMap_intNorm (L := E)]
    exact p.norm ((away_span d).ne_zero h.one_lt)

theorem congr (ha : Away r (span {a})) (d : (r : 𝓞 F) ∣ b - a) (p : Pos (a * b : F)) : ψ (span {a}) = ψ (span {b}) := by
  obtain ⟨_, m, x, hx⟩ := away_iff.1 ha
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 m
  obtain ⟨y, hy⟩ := d
  have k (b : 𝓞 F) (d : (r : 𝓞 F) ∣ b * (a * c ^ 2) - 1) (p : Pos (a * b : F)) : ψ (span {b}) * ψ (span {a * c ^ 2}) = 1 := by
    have w := away_span d
    have c0 : (c : F) ≠ 0 := fun e => w.ne_zero h.one_lt (by simp [e])
    rw [← span_singleton_mul_span_singleton, away_mul] at w
    rw [← h.mul w.1 w.2, span_singleton_mul_span_singleton]
    exact h.ray d fun φ => (mul_pos (p φ) (pos_sq c0 φ)).trans_eq (by simp; ring)
  exact left_inv_eq_right_inv (k a ⟨x * (a * c + 1), by grind⟩ (sq (a : F) ▸ pos_sq (ha.ne_zero h.one_lt)))
    ((mul_comm ..).trans (k b ⟨x * (a * c + 1) + y * a * c ^ 2, by grind⟩ p))

def range : Submonoid B where
  carrier := ψ '' {𝔞 | Away r 𝔞}
  one_mem' := ⟨⊤, away_top, h.top⟩
  mul_mem' := by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, Away.mul a b, h.mul a b⟩

theorem isUnit (x : h.range) : IsUnit x := by
  obtain ⟨_, 𝔞, k, rfl⟩ := x
  obtain ⟨a, m, d⟩ := away_iff.1 k
  obtain ⟨𝔟, e⟩ := dvd_span_singleton.2 (𝔞.pow_mem_of_mem m 2 two_pos)
  have d2 := d.trans (sub_one_dvd_pow_sub_one a 2)
  have w := (away_mul.1 (e ▸ away_span d2)).2
  exact .of_mul_eq_one ⟨_, 𝔟, w, rfl⟩ (Subtype.ext ((h.mul k w).symm.trans (e ▸ h.ray d2 (pos_sq ((away_span d).ne_zero h.one_lt)))))

theorem finite : (h.range : Set B).Finite := by
  have : Finite (𝓞 F ⧸ span {(r : 𝓞 F)}) := finiteQuotientOfFreeOfNeBot _ (by have := h.one_lt; simp; omega)
  have fib {α β : Type} [Finite β] (f : α → β) (g : α → B) (S : Set α) (k : ∀ x ∈ S, (g '' {y | y ∈ S ∧ f y = f x}).Finite) :
      (g '' S).Finite :=
    ((Set.toFinite (f '' S)).biUnion (t := fun c => g '' {y | y ∈ S ∧ f y = c}) (Set.forall_mem_image.2 k)).subset
      fun _ ⟨x, m, e⟩ => Set.mem_biUnion ⟨x, m, rfl⟩ ⟨x, ⟨m, rfl⟩, e⟩
  have fin := fib (fun a : 𝓞 F => (Ideal.Quotient.mk (span {(r : 𝓞 F)}) a, fun φ : F →+* ℝ => SignType.sign (φ a)))
    (fun a => ψ (span {a})) {a | Away r (span {a})} fun a k => (Set.finite_singleton (ψ (span {a}))).subset <| by
      rintro _ ⟨b, ⟨_, e⟩, rfl⟩
      refine (h.congr k (mem_span_singleton.1 (Ideal.Quotient.eq.1 congr($e.1))) fun φ => ?_).symm
      have e : SignType.sign (φ b) = SignType.sign (φ a) := congr($e.2 φ)
      rw [← sign_eq_one_iff, map_mul, sign_mul, e, ← sign_mul, sign_eq_one_iff]
      exact mul_self_pos.2 ((map_ne_zero φ).2 (Away.ne_zero k h.one_lt))
  classical
  let cl (𝔞 : Ideal (𝓞 F)) := if z : 𝔞 = ⊥ then 1 else ClassGroup.mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero z⟩
  refine fib cl ψ _ fun 𝔞 (k : Away r 𝔞) => ?_
  obtain ⟨n, e⟩ : ∃ n, cl 𝔞 ^ (n + 1) = 1 := ⟨Nat.card (ClassGroup (𝓞 F)) - 1, by rw [Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one']⟩
  refine (fin.preimage (((h.isUnit ⟨_, 𝔞, k, rfl⟩).map h.range.subtype).pow n).mul_right_injective.injOn).subset ?_
  rintro _ ⟨𝔟, ⟨l : Away r 𝔟, c⟩, rfl⟩
  rw [pow_succ] at e; nth_rw 2 [← c] at e
  simp only [cl, k.ne_bot h.one_lt, l.ne_bot h.one_lt, dite_false, ← map_pow, ← map_mul] at e
  obtain ⟨a, e : 𝔞 ^ n * 𝔟 = span {a}⟩ := ((ClassGroup.mk0_eq_one_iff _).1 e).principal
  exact ⟨a, show Away _ _ from e ▸ (k.pow n).mul l, by simp [← e, h.mul (k.pow n) l, h.pow k]⟩

end Ray
end GaussianFoundations.Artin
end

-- ArtinReciprocity/FrobeniusArtinMap.lean
section
namespace GaussianFoundations.Artin
open NumberField Ideal UniqueFactorizationMonoid
open scoped IsMulCommutative Pointwise

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {r : ℕ}

theorem isMaximal_of_prime {𝔮 : Ideal (𝓞 F)} (h : 𝔮.absNorm.Prime) : 𝔮.IsMaximal :=
  (isPrime_of_irreducible_absNorm h).isMaximal fun e => h.ne_zero (by simp [e])

theorem frob_iff [IsGalois F K] {g : Gal(K/F)} {P : Ideal (𝓞 K)} : IsArithFrobAt (𝓞 F) g P ↔ ∀ x, g • x - x ^ (P.under (𝓞 F)).absNorm ∈ P := by rw [Ideal.absNorm_eq_natCard]; rfl

theorem relNorm_eq_under {P : Ideal (𝓞 K)} [P.IsMaximal] (h : ∀ x, x - x ^ (P.under (𝓞 F)).absNorm ∈ P) :
    relNorm (𝓞 F) P = P.under (𝓞 F) := by
  let := Ideal.Quotient.field P
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  have l : 1 < (P.under (𝓞 F)).absNorm := HeightOneSpectrum.one_lt_absNorm ⟨P.under (𝓞 F), inferInstance, NeZero.ne _⟩
  have d : P.absNorm - 1 ∣ (P.under (𝓞 F)).absNorm - 1 := by
    rw [show P.absNorm = Fintype.card (𝓞 K ⧸ P) from (Ideal.absNorm_eq_natCard P).trans (Nat.card_eq_fintype_card (α := 𝓞 K ⧸ P)), ← FiniteField.forall_pow_eq_one_iff]
    intro x
    obtain ⟨y, e⟩ := Ideal.Quotient.mk_surjective x.1
    rw [← mul_eq_right (b := x), ← pow_succ, Nat.sub_add_cancel l.le, Units.ext_iff, Units.val_pow_eq_pow_val, ← e]
    exact (Ideal.Quotient.eq.2 (h y)).symm
  obtain ⟨c, e⟩ : P.under (𝓞 F) ∣ relNorm (𝓞 F) P := dvd_iff_le.2 (relNorm_le_comap _ P)
  have le := (tsub_le_tsub_iff_right l.le).1 (Nat.le_of_dvd (by omega) d)
  have z := mt absNorm_eq_zero_iff.1 (NeZero.ne P)
  rw [← absNorm_relNorm (𝓞 F) _ P, e, map_mul] at le z
  rw [e, absNorm_eq_one_iff.1 (le_antisymm (by nlinarith) (Nat.pos_of_ne_zero (right_ne_zero_of_mul z))), mul_top]

def IsFrob [IsGalois F K] (r : ℕ) (f : Ideal (𝓞 F) → Gal(K/F)) : Prop :=
  ∀ (P : Ideal (𝓞 K)) (g : Gal(K/F)), P.IsMaximal → Away r (P.under (𝓞 F)) → IsArithFrobAt (𝓞 F) g P → f (P.under (𝓞 F)) = g

variable [IsGalois F K]

variable (F) in
theorem exists_frob (P : Ideal (𝓞 K)) [P.IsMaximal] : ∃ g : Gal(K/F), IsArithFrobAt (𝓞 F) g P := IsArithFrobAt.exists_of_isInvariant ..

variable (F K) in
theorem exists_isFrob [IsMulCommutative Gal(K/F)] : ∃ r > 0, ∃ f : Ideal (𝓞 F) → Gal(K/F), IsFrob r f := by
  have (g : Gal(K/F)) : ∃ r : ℕ, 0 < r ∧ ∀ P : Ideal (𝓞 K), g ∈ P.inertia _ → g ≠ 1 → (r : 𝓞 K) ∈ P := by
    by_cases! h : ∀ x : 𝓞 K, g • x = x
    · exact ⟨1, one_pos, fun _ _ n => (n (IsGaloisGroup.faithful (𝓞 F) (B := 𝓞 K) |>.eq_of_smul_eq_smul (by simpa using h))).elim⟩
    obtain ⟨x, n⟩ := h
    exact ⟨(span {g • x - x}).absNorm, Nat.pos_of_ne_zero (by simpa [sub_eq_zero]),
      fun P m _ => P.span_singleton_le_iff_mem.2 (m x) (absNorm_mem _)⟩
  choose r pos mem using this
  let S (p) (g : Gal(K/F)) := ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ P.under (𝓞 F) = p ∧ IsArithFrobAt (𝓞 F) g P
  refine ⟨∏ g, r g, Finset.prod_pos fun g _ => pos g, fun p => Classical.epsilon (S p), fun P g m a h => ?_⟩
  obtain ⟨Q, _, e, k⟩ := Classical.epsilon_spec (p := S _) ⟨g, P, m, rfl, h⟩
  obtain ⟨τ, e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 K) Gal(K/F) Q P e
  have k := k.conj τ
  rw [← e, mul_inv_cancel_comm] at k
  by_contra n
  exact (a.dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ _))).notMem IsPrime.ne_top'
    (by simpa using mem _ P (k.mul_inv_mem_inertia h) (mt mul_inv_eq_one.1 n))

theorem exists_compositum (M : ℕ) [NeZero M] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
    (_ : IsScalarTower F K L) (_ : IsGalois F L) (ζ : L), IsPrimitiveRoot ζ M := by
  let C := CyclotomicField M K
  let L := IntermediateField.normalClosure F C (AlgebraicClosure C)
  let i : K →ₐ[F] L := (IsScalarTower.toAlgHom F C L).comp (IsScalarTower.toAlgHom F K C)
  let := i.toRingHom.toAlgebra
  exact ⟨L, inferInstance, .of_module_finite F _, inferInstance, this, @IsScalarTower.of_algebraMap_eq F K L _ _ _ _ this _ fun x => (i.commutes x).symm,
    {}, _, (IsCyclotomicExtension.zeta_spec M K C).map_of_injective (algebraMap C L).injective⟩

theorem IsFrob.exists_field {f : Ideal (𝓞 F) → Gal(K/F)} (hf : IsFrob r f) {M : ℕ} [NeZero M] (H : Submonoid (Gal(K/F) × ZMod M)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E), ∀ p : Ideal (𝓞 F), p.IsMaximal → Away r p → Away M p →
      ((f p, (p.absNorm : ZMod M)) ∈ H ↔ ∃ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal ∧ relNorm (𝓞 F) 𝔭 = p) := by
  obtain ⟨L, _, _, _, _, _, _, ζ, hζ⟩ := exists_compositum (F := F) (K := K) M
  let ρ : Gal(L/F) →* Gal(K/F) × ZMod M := (AlgEquiv.restrictNormalHom K).prod ((Units.coeHom _).comp (hζ.autToPow F))
  have val (P : Ideal (𝓞 L)) [P.IsMaximal] {p} (e : P.under (𝓞 F) = p) (a : Away r p) (b : Away M p) {γ} (h : IsArithFrobAt (𝓞 F) γ P) :
      ρ γ = (f p, (p.absNorm : ZMod M)) := by
    subst e
    refine Prod.ext ?_ ?_
    · rw [← under_under (B := 𝓞 K) P] at a ⊢
      refine (hf _ _ inferInstance a (frob_iff.2 fun x => ?_)).symm
      have : algebraMap _ (𝓞 L) ((ρ γ).1 • x) = γ • algebraMap _ (𝓞 L) x := RingOfIntegers.ext (γ.restrictNormal_commutes K x)
      rw [under_under, mem_comap, map_sub, map_pow, this, Ideal.absNorm_eq_natCard]; exact h _
    have e : γ ζ = ζ ^ (P.under (𝓞 F)).absNorm := by
      rw [Ideal.absNorm_eq_natCard]
      exact congrArg (algebraMap (𝓞 L) L) (h.apply_of_pow_eq_one hζ.toInteger_isPrimitiveRoot.pow_eq_one (by simpa using b.notMem IsPrime.ne_top') :)
    rw [← hζ.autToPow_spec F γ, (hζ.isOfFinOrder (NeZero.ne M)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at e
    simpa [ρ] using e
  let E := IntermediateField.fixedField (Subgroup.closure (H.comap ρ : Set Gal(L/F)))
  have mem (γ) : ρ γ ∈ H ↔ γ ∈ E.fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_fixedField, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite, Submonoid.closure_eq]; rfl
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun p _ a b => ⟨fun m => ?_, fun ⟨𝔭, _, e⟩ => ?_⟩⟩
  · obtain ⟨P, _, ⟨e⟩⟩ := p.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L)
    obtain ⟨γ, h⟩ := exists_frob F P
    rw [← val P e.symm a b h, mem] at m
    refine ⟨P.under _, inferInstance, (relNorm_eq_under fun x => ?_).trans ((under_under P).trans e.symm)⟩
    have : algebraMap _ (𝓞 L) (x : 𝓞 E) = γ • algebraMap _ (𝓞 L) x := RingOfIntegers.ext (m x.1).symm
    rw [under_under, mem_comap, map_sub, this, map_pow, Ideal.absNorm_eq_natCard]; exact h _
  obtain ⟨P, _, ⟨o⟩⟩ := 𝔭.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L)
  obtain ⟨γ, h⟩ := exists_frob E P
  have u : P.under (𝓞 F) = p := by
    rw [← under_under (B := 𝓞 E), ← o]; exact (IsMaximal.eq_of_le ‹_› IsPrime.ne_top' (e ▸ relNorm_le_comap _ 𝔭)).symm
  rw [frob_iff, ← o, ← absNorm_relNorm (𝓞 F), e, ← u] at h
  rw [← val P u a b (γ := γ.restrictScalars F) (frob_iff.2 h), mem]
  exact γ.commutes

end GaussianFoundations.Artin
end

-- ArtinReciprocity/HerbrandQuotient.lean
section
namespace GaussianFoundations.Artin
open Subgroup

variable {G M P : Type*} [Group G] [Fintype G] [CommGroup M] [CommGroup P]
  [MulDistribMulAction G M] [MulDistribMulAction G P] (σ : G)

theorem relIndex_split (f : M →* P) {H K : Subgroup M} (h : H ≤ K) :
    H.relIndex K = (H ⊓ f.ker).relIndex (K ⊓ f.ker) * (H.map f).relIndex (K.map f) := by
  rw [← relIndex_comap, comap_map_eq, ← inf_relIndex_right (H ⊔ f.ker), sup_inf_assoc_of_le _ h, inf_comm f.ker,
    ← relIndex_mul_relIndex H (H ⊔ K ⊓ f.ker) K le_sup_left (sup_le h inf_le_left), relIndex_sup_left,
    ← inf_relIndex_right H, ← inf_assoc, inf_of_le_left h]

def dif : M →* M := MonoidHom.id M / MulDistribMulAction.toMonoidHom M σ

variable (G) in
def nrm : M →* M := ∏ g : G, MulDistribMulAction.toMonoidHom M g

theorem dif_apply (x : M) : dif σ x = x / σ • x := rfl
theorem nrm_apply (x : M) : nrm G x = ∏ g : G, g • x := by simp [nrm]
theorem dif_eq_one {x : M} : dif σ x = 1 ↔ σ • x = x := div_eq_one.trans eq_comm

theorem smul_nrm (x : M) : σ • nrm G x = nrm G x := by
  simpa [nrm_apply, Finset.smul_prod', mul_smul] using (Equiv.mulLeft σ).bijective.prod_comp (· • x)

@[simp] theorem dif_nrm (x : M) : dif σ (nrm G x) = 1 := (dif_eq_one σ).2 (smul_nrm σ x)

@[simp] theorem nrm_dif (x : M) : nrm G (dif σ x) = 1 := by
  rw [dif_apply, map_div, div_eq_one]
  simpa [nrm_apply, mul_smul] using ((Equiv.mulRight σ).bijective.prod_comp (· • x)).symm

variable (G) in
def Stable (H : Subgroup M) : Prop := ∀ g : G, ∀ x ∈ H, g • x ∈ H

variable {H E W : Subgroup M}

theorem Stable.dif_le (h : Stable G H) : H.map (dif σ) ≤ H ⊓ (nrm G).ker := by
  rintro _ ⟨x, m, rfl⟩; exact ⟨H.div_mem m (h σ x m), nrm_dif σ x⟩

theorem Stable.nrm_le (h : Stable G H) : H.map (nrm G) ≤ H ⊓ (dif σ).ker := by
  rintro _ ⟨x, m, rfl⟩; exact ⟨nrm_apply (G := G) x ▸ H.prod_mem fun g _ => h g x m, dif_nrm σ x⟩

noncomputable def h0 (H : Subgroup M) : ℕ := (H.map (nrm G)).relIndex (H ⊓ (dif σ).ker)

noncomputable def h1 (H : Subgroup M) : ℕ := (H.map (dif σ)).relIndex (H ⊓ (nrm G).ker)

theorem herbrand_one (sH : Stable G H) (sE : Stable G E) (le : H ≤ E) (fin : H.relIndex E ≠ 0)
    (a : H ⊓ (dif σ).ker ≤ H.map (nrm G)) (b : H ⊓ (nrm G).ker ≤ H.map (dif σ)) : h1 σ E = h0 σ E ∧ h0 σ E ≠ 0 := by
  have x := relIndex_split (dif σ) le
  have y := relIndex_split (nrm G) le
  rw [a.antisymm (sH.nrm_le σ), ← relIndex_mul_relIndex _ _ _ (map_mono le) (sE.nrm_le σ), ← h0] at x
  rw [b.antisymm (sH.dif_le σ), ← relIndex_mul_relIndex _ _ _ (map_mono le) (sE.dif_le σ), ← h1] at y
  simp only [x, mul_ne_zero_iff] at fin
  exact ⟨mul_left_cancel₀ (mul_ne_zero fin.1.1 fin.2) (by linarith), fin.1.2⟩

section
variable {d : M →* P} (hd : ∀ (g : G) x, d (g • x) = g • d x)
include hd

theorem map_dif (x : M) : d (dif σ x) = dif σ (d x) := by simp [dif_apply, hd]
theorem map_nrm (x : M) : d (nrm G x) = nrm G (d x) := by simp [nrm_apply, hd]

theorem ambiguous {D : Subgroup P} (sW : Stable G W) (sD : Stable G D) (le : W.map d ≤ D) (fin : (W.map d).relIndex D ≠ 0)
    (h90 : W ⊓ (nrm G).ker ≤ W.map (dif σ)) (hE : h1 σ (W ⊓ d.ker) = h0 σ (W ⊓ d.ker) ∧ h0 σ (W ⊓ d.ker) ≠ 0) :
    (W.map (nrm G) ⊓ d.ker).relIndex (W ⊓ d.ker ⊓ (dif σ).ker) ∣
      ((W ⊓ (dif σ).ker).map d ⊔ D.map (nrm G)).relIndex (D ⊓ (dif σ).ker) := by
  have snake (f : M →* M) (f' : P →* P) (c : ∀ x, d (f x) = f' (d x)) :
      ((W ⊓ f.ker).map d).relIndex (W.map d ⊓ f'.ker) = ((W ⊓ d.ker).map f).relIndex (W.map f ⊓ d.ker) := by
    have a : W.map d ⊓ f'.ker = (W ⊓ (d.comp f).ker).map d := by ext; simp; grind
    have b : W.map f ⊓ d.ker = (W ⊓ (d.comp f).ker).map f := by ext; simp; grind
    rw [a, b, ← relIndex_comap, ← relIndex_comap, comap_map_eq, comap_map_eq, ← inf_relIndex_right, ← inf_assoc,
      sup_inf_assoc_of_le _ inf_le_left, ← inf_relIndex_right (_ ⊔ _), ← inf_assoc (_ ⊔ _),
      sup_inf_assoc_of_le (z := W) _ inf_le_left, sup_comm, inf_comm d.ker, inf_comm f.ker]
  have sQ : Stable G (W.map d) := by rintro g _ ⟨x, m, rfl⟩; exact ⟨_, sW g x m, hd g x⟩
  have e90 := h90.antisymm (sW.dif_le σ)
  set Q := W.map d
  set R := (W ⊓ (dif σ).ker).map d
  have RQ : R ≤ Q ⊓ (dif σ).ker := by
    rintro _ ⟨x, ⟨m, k : _ = _⟩, rfl⟩; exact ⟨⟨x, m, rfl⟩, by simp [← map_dif σ hd, k]⟩
  have QD := inf_le_inf_right (dif σ).ker le
  have s1 : R.relIndex (Q ⊓ (dif σ).ker) = h1 σ (W ⊓ d.ker) := by
    rw [snake _ _ (map_dif σ hd), ← e90, h1, inf_right_comm]
  have s2 : h1 σ Q * (W.map (nrm G) ⊓ d.ker).relIndex (W ⊓ d.ker ⊓ (dif σ).ker) = h0 σ (W ⊓ d.ker) := by
    have : Q.map (dif σ) = (W ⊓ (nrm G).ker).map d := by
      rw [e90, map_map, map_map]; congr 1; ext; simp [map_dif σ hd]
    rw [h1, this, snake _ _ (map_nrm hd)]
    refine relIndex_mul_relIndex _ _ _ ?_ ((inf_le_inf_right _ (sW.nrm_le σ)).trans (inf_right_comm ..).le)
    rintro _ ⟨x, ⟨m, k : _ = _⟩, rfl⟩; exact ⟨⟨x, m, rfl⟩, by simp [map_nrm hd, k]⟩
  have dD : D.map (dif σ) ≤ D := (sD.dif_le σ).trans inf_le_left
  have l1 : Q.map (dif σ) ≤ Q ⊓ D.map (dif σ) := le_inf ((sQ.dif_le σ).trans inf_le_left) (map_mono le)
  have split := relIndex_split (dif σ) le
  set a := (Q ⊓ (dif σ).ker).relIndex (D ⊓ (dif σ).ker)
  have co : (Q ⊔ D.map (dif σ)).relIndex D ∣ a * h1 σ Q := by
    have x := relIndex_mul_relIndex Q _ D le_sup_left (sup_le le dD)
    rw [relIndex_sup_left] at x
    rw [← relIndex_mul_relIndex _ _ _ l1 inf_le_right, inf_relIndex_right] at split
    rw [h1, ← relIndex_mul_relIndex _ _ _ l1 (inf_le_inf_left _ ((sD.dif_le σ).trans inf_le_right)), ← mul_assoc]
    exact (dvd_of_eq (mul_left_cancel₀ (left_ne_zero_of_mul (x ▸ fin)) (by linarith))).mul_right _
  have nr : R.relIndex (R ⊔ D.map (nrm G)) ∣ a * h1 σ Q := by
    rw [relIndex_sup_left, ← relIndex_comap]
    refine (relIndex_dvd_of_le_left _ (sup_le ?_ ?_)).trans co
    · rintro _ ⟨x, m, rfl⟩; exact ⟨_, sW.nrm_le σ ⟨x, m, rfl⟩, map_nrm hd x⟩
    · rintro _ ⟨x, m, rfl⟩; simp
  refine (mul_dvd_mul_iff_left (mul_ne_zero (left_ne_zero_of_mul (split ▸ fin)) (left_ne_zero_of_mul (s2 ▸ hE.2)))).1 ?_
  rw [mul_assoc, s2, ← hE.1, ← s1, mul_comm a, relIndex_mul_relIndex _ _ _ RQ QD,
    ← relIndex_mul_relIndex R _ _ le_sup_left (sup_le (RQ.trans QD) (sD.nrm_le σ))]
  exact mul_dvd_mul_right nr _

end

variable {σ} in
theorem prod_cyclic {A : Type*} [CommMonoid A] (gen : ∀ g, g ∈ zpowers σ) (f : G → A) :
    ∏ g, f g = ∏ i ∈ Finset.range (orderOf σ), f (σ ^ i) := by
  rw [Finset.prod_range]
  exact (((finEquivZPowers (isOfFinOrder_of_finite σ)).trans (Equiv.subtypeUnivEquiv gen)).prod_comp f).symm

end GaussianFoundations.Artin
end

-- ArtinReciprocity/CongruenceSubgroup.lean
section
noncomputable section
namespace GaussianFoundations.Artin
open NumberField Finset

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {r i j : ℕ} {x y : K}

def Small (r i : ℕ) (x : K) : Prop := ∃ a b : 𝓞 K, x * (1 + r * b) = r ^ i * a

theorem one_add_ne_zero (hr : 1 < r) (b : 𝓞 K) : (1 + r * b : K) ≠ 0 := fun e => by
  have : IsUnit (r : 𝓞 K) := .of_mul_eq_one (-b) (RingOfIntegers.ext (by simp; linear_combination -e))
  simpa [hr.ne', Int.ofNat_isUnit] using (isUnit_map_iff (algebraMap ℤ (𝓞 K)) (r : ℤ)).1 (by simpa using this)

namespace Small

theorem zero : Small r i (0 : K) := ⟨0, 0, by simp⟩

theorem add : Small r i x → Small r i y → Small r i (x + y) := fun ⟨a, b, e⟩ ⟨c, d, f⟩ =>
  ⟨a * (1 + r * d) + c * (1 + r * b), b + d + r * b * d, by simp; linear_combination (1 + r * d : K) * e + (1 + r * b : K) * f⟩

theorem neg : Small r i x → Small r i (-x) := fun ⟨a, b, e⟩ => ⟨-a, b, by simpa⟩

theorem mul : Small r i x → Small r j y → Small r (i + j) (x * y) := fun ⟨a, b, e⟩ ⟨c, d, f⟩ =>
  ⟨a * c, b + d + r * b * d, by simp; linear_combination congr($e * $f)⟩

theorem mono (h : Small r j x) (le : i ≤ j := by decide) : Small r i x := by
  obtain ⟨a, b, e⟩ := h; obtain ⟨k, rfl⟩ := le.dest
  exact ⟨r ^ k * a, b, by simp; linear_combination e⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K} (h : ∀ k, Small r i (f k)) : Small r i (∑ k ∈ s, f k) :=
  sum_induction f _ (fun _ _ => add) zero fun k _ => h k

theorem map (g : Gal(K/F)) : Small r i x → Small r i (g x) := fun ⟨a, b, e⟩ =>
  ⟨g • a, g • b, show g x * (1 + r * g b) = r ^ i * g a by simpa using congrArg g e⟩

theorem div (h : Small r (i + 1) x) (k : IsIntegral ℤ (r * y)) : Small r i (y * x) := by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨c, f⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 k
  exact ⟨c * a, b, by simp [f]; linear_combination y * e⟩

theorem ne_zero (hr : 1 < r) : Small r 1 (x - 1) → x ≠ 0 := by
  rintro ⟨a, b, e⟩ rfl
  exact one_add_ne_zero hr (a + b) (by simp; linear_combination -e)

theorem inv (hr : 1 < r) (h : Small r 1 (x - 1)) : Small r 0 x⁻¹ :=
  have ⟨a, b, e⟩ := h
  ⟨1 + r * b, a + b, by simp [inv_mul_eq_iff_eq_mul₀ (h.ne_zero hr)]; linear_combination -e⟩

end Small

variable (F) in
def tr : K →+ K := .mk' (fun x => ∑ g : Gal(K/F), g x) fun x y => by simp [sum_add_distrib]

theorem Small.tr (h : Small r i x) : Small r i (tr F x) := .sum h.map

theorem tr_eq [IsGalois F K] (x : K) : tr F x = algebraMap F K (Algebra.trace F K x) := (trace_eq_sum_automorphisms x).symm

variable (F K) in
structure Level where
  r : ℕ
  θ : K
  b : Gal(K/F) → K
  one_lt : 1 < r
  tr_θ : tr F θ = 1
  expand (x : K) : ∑ g, b g * tr F (θ * g x) = x
  int_θ : IsIntegral ℤ (r * θ)
  int_b (g : Gal(K/F)) : IsIntegral ℤ (r * b g)
  int_card : IsIntegral ℤ (r * (Nat.card Gal(K/F) : K)⁻¹)

instance [IsGalois F K] : Nonempty (Level F K) := by
  classical
  let e := IsGalois.normalBasis F K
  have ee (g) : e g = g (e 1) := IsGalois.normalBasis_apply g
  let t := Algebra.trace F K (e 1)
  have t0 : t ≠ 0 := fun z => one_ne_zero (Fintype.linearIndependent_iff.1 e.linearIndependent (fun _ => 1)
    (by simpa [← ee] using (trace_eq_sum_automorphisms (K := F) (e 1)).symm.trans (congrArg _ z)) 1)
  let b (g : Gal(K/F)) := t • e.traceDual g⁻¹
  obtain ⟨d, d0, h⟩ := exists_integral_multiples ℤ ℚ (insert (t⁻¹ • e 1) (insert (Nat.card Gal(K/F) : K)⁻¹ (univ.image b)))
  have k {x : K} (h : IsIntegral ℤ (d • x)) : IsIntegral ℤ ((2 * d.natAbs ^ 2 : ℕ) * x) := by
    convert h.smul (2 * d) using 1
    rw [← Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]; simp; ring
  refine ⟨2 * d.natAbs ^ 2, t⁻¹ • e 1, b, by nlinarith [Int.natAbs_pos.2 d0], ?_, fun x => ?_, k (h _ (by simp)),
    fun g => k (h _ (by simp)), k (h _ (by simp))⟩
  · rw [tr_eq, map_smul, smul_eq_mul, inv_mul_cancel₀ t0, map_one]
  refine (Fintype.sum_equiv (.inv _) _ _ fun g => ?_).trans (e.traceDual.sum_repr x)
  have : Algebra.trace F K (e 1 * g x) = Algebra.trace F K (x * e g⁻¹) := by
    rw [← Algebra.trace_eq_of_algEquiv g (x * _), ee g⁻¹]; simp [mul_comm]
  rw [tr_eq, smul_mul_assoc t⁻¹, map_smul, this, mul_comm, ← Algebra.smul_def]
  simp [b, smul_comm _ t, mul_smul, t0]

namespace Level
variable (L : Level F K)

def Λ : AddSubgroup K :=
  { carrier := {x | ∀ g : Gal(K/F), Small L.r 5 (tr F (L.θ * g x))}
    zero_mem' g := by simpa using Small.zero, add_mem' a b g := by simpa [mul_add] using (a g).add (b g)
    neg_mem' a g := by simpa using (a g).neg }

theorem mem_Λ (h : Small L.r 6 x) : x ∈ L.Λ := fun g => ((h.map g).div L.int_θ).tr
theorem small (h : x ∈ L.Λ) : Small L.r 4 x := L.expand x ▸ .sum fun g => (h g).div (L.int_b g)

def U : Subgroup Kˣ where
  carrier := {x | (x : K) - 1 ∈ L.Λ}
  one_mem' := by simp
  mul_mem' {x y} a b := by
    show (x * y : K) - 1 ∈ L.Λ
    convert add_mem (add_mem (S := AddSubgroup K) (s := L.Λ) a b) (L.mem_Λ ((L.small a).mul (L.small b)).mono) using 1; ring
  inv_mem' {x} a := by
    have s := L.small a
    show (↑x⁻¹ : K) - 1 ∈ L.Λ
    convert sub_mem (L.mem_Λ ((s.mul s).mul (.inv L.one_lt s.mono)).mono) a using 1
    push_cast; field_simp; ring

theorem stable_U : Stable Gal(K/F) L.U := fun g x h k => by simpa using h (k * g)

theorem hilbert90 [IsGalois F K] {σ : Gal(K/F)} (gen : ∀ g, g ∈ Subgroup.zpowers σ) {x : Kˣ} (m : x ∈ L.U) (h : nrm Gal(K/F) x = 1) :
    ∃ y ∈ L.U, dif σ y = x := by
  rw [nrm_apply, prod_cyclic gen, orderOf_eq_card_of_forall_mem_zpowers gen] at h
  have int := L.int_card
  have n0 : (Nat.card Gal(K/F) : K) ≠ 0 := by simp
  generalize Nat.card Gal(K/F) = n at *
  let p (i) := ∏ j ∈ range i, σ ^ j • x
  have step (i) : (x : K) * σ (p i) = p (i + 1) := by simp [p, prod_range_succ', pow_succ', mul_comm]
  obtain ⟨z, sz, ez⟩ : ∃ z : K, Small L.r 3 (z - 1) ∧ x * σ z = z := by
    refine ⟨(n : K)⁻¹ * ∑ i ∈ range n, (p i : K), ?_, ?_⟩
    · simpa [mul_sub, n0] using (Small.sum (s := range n) fun i =>
        L.small (show p i ∈ L.U from L.U.prod_mem fun j _ => L.stable_U _ _ m)).div int
    rw [map_mul, map_inv₀, map_natCast, mul_left_comm, map_sum, mul_sum]
    simp only [step]
    exact congrArg _ (sub_eq_zero.1 (by rw [← sum_sub_distrib, sum_range_sub fun i => (p i : K)]; simp only [p, h]; simp))
  obtain ⟨y, sy, ty, ey⟩ : ∃ y : Kˣ, Small L.r 2 (y - 1 : K) ∧ tr F (L.θ * y) = 1 ∧ x * σ y = y := by
    have sc : Small L.r 2 (tr F (L.θ * z) - 1) := by simpa [mul_sub, L.tr_θ] using (sz.div L.int_θ).tr (F := F)
    have c0 := Small.ne_zero L.one_lt sc.mono
    have ci := Small.inv L.one_lt sc.mono
    rw [tr_eq] at sc c0 ci
    refine ⟨.mk0 ((Algebra.trace F K (L.θ * z))⁻¹ • z) (smul_ne_zero (by simpa using c0) (Small.ne_zero L.one_lt sz.mono)), ?_, ?_,
      by simp [Algebra.smul_def, mul_left_comm (x : K), ez]⟩
    · convert (sc.neg.add sz.mono).mul ci using 1
      rw [Units.val_mk0, Algebra.smul_def, map_inv₀]; field_simp; ring
    · simp [tr_eq, inv_mul_cancel₀ c0]
  replace ey : dif σ y = x := div_eq_iff_eq_mul.2 (Units.ext ey.symm)
  refine ⟨y, fun g => ?_, ey⟩
  have u : g • y / y ∈ L.U := by
    obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 (gen g)
    have := L.U.prod_mem (t := range i) fun j _ => L.stable_U (σ ^ j) _ (L.U.inv_mem m)
    simpa only [← ey, dif_apply, inv_div, smul_div', ← mul_smul, ← pow_succ, prod_range_div (σ ^ · • y), pow_zero, one_smul] using this
  have := add_mem (L.mem_Λ ((L.small u).mul sy)) u 1
  rw [show ((g • y / y : Kˣ) - 1 : K) * (y - 1) + ((g • y / y : Kˣ) - 1) = g y - y by simp; field_simp; ring] at this
  simpa [mul_sub, ty, L.tr_θ] using this

end Level
end GaussianFoundations.Artin
end
end

-- ArtinReciprocity/LatticeHerbrandQuotient.lean
section
namespace GaussianFoundations.Artin
open Subgroup Finset

variable {G M X : Type*} [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M] [MulAction G X] {σ : G}

theorem exists_partition [IsCancelSMul G X] : ∃ e : X → ℤ, ∀ x, ∑ g : G, e (g⁻¹ • x) = 1 := by
  classical
  refine ⟨fun x => if x = (⟦x⟧ : MulAction.orbitRel.Quotient G X).out then 1 else 0, fun x => ?_⟩
  obtain ⟨h, e⟩ := Quotient.mk_out (s := MulAction.orbitRel G X) x
  have k (g : G) : g⁻¹ • x = h • x ↔ g = h⁻¹ :=
    ⟨fun e => inv_eq_iff_eq_inv.1 (IsCancelSMul.right_cancel _ _ x e), fun e => by simp [e]⟩
  simp [← e, k]

theorem exists_primitive [IsCancelSMul G X] {A : Type*} [AddCommGroup A] (gen : ∀ g, g ∈ zpowers σ) (c : X → A)
    (h : ∀ x, ∑ g : G, c (g⁻¹ • x) = 0) : ∃ b : X → A, ∀ x, b x - b (σ⁻¹ • x) = c x := by
  obtain ⟨e, he⟩ := exists_partition (G := G) (X := X)
  have k (g : G) (a : X → A) : ∃ b : X → A, ∀ x, b x - b (σ⁻¹ • x) = a x - a (g • x) := by
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (zpowers_inv (g := σ) ▸ gen g)
    exact ⟨fun x => ∑ i ∈ range n, a (σ⁻¹ ^ i • x), fun x => by
      simpa [pow_succ, mul_smul] using sum_range_sub' (fun i => a (σ⁻¹ ^ i • x)) n⟩
  choose b hb using fun g => k g fun x => e (g⁻¹ • x) • c x
  refine ⟨fun x => ∑ g, b g x, fun x => ?_⟩
  have : ∑ g : G, c (g • x) = 0 := ((Equiv.inv G).bijective.sum_comp _).symm.trans (h x)
  rw [← sum_sub_distrib]
  simp [hb, ← sum_smul, he, ← smul_sum, this]

variable [Fintype X] {E : Subgroup M} {ι : M → X → ℝ} (mul : ∀ a b, ι (a * b) = ι a + ι b)
  (act : ∀ (g : G) a x, ι (g • a) x = ι a (g⁻¹ • x)) (sE : Stable G E) (top : Submodule.span ℝ (ι '' E) = ⊤)
include mul act sE top

theorem exists_permuted : ∃ v : X → M, (∀ x, v x ∈ E) ∧ (∀ (g : G) x, g • v x = v (g • x)) ∧ LinearIndependent ℝ (ι ∘ v) := by
  classical
  let f : Additive M →+ X → ℝ := .mk' (ι ·.toMul) fun a b => mul _ _
  choose C hC using fun x : X => near (Λ := E.toAddSubgroup.map f) (w := Pi.single x 1) (top.ge trivial)
  obtain ⟨B, hB⟩ := Finite.exists_le C
  set t := B * Fintype.card X + 1 with ht
  have (x : X) : ∃ u ∈ E, ∀ y, |ι u y - if y = x then t else 0| ≤ B := by
    obtain ⟨_, ⟨u, m, rfl⟩, le⟩ := hC x t
    exact ⟨u.toMul, m, fun y => by simpa [f, Pi.single_apply] using (norm_le_pi_norm _ y).trans (le.trans (hB x))⟩
  choose u m le using this
  let v (x) := ∏ g : G, g⁻¹ • u (g • x)
  refine ⟨v, fun x => E.prod_mem fun g _ => sE _ _ (m _), fun g x => ?_, ?_⟩
  · simpa [v, smul_prod', mul_smul] using ((Equiv.mulRight g).bijective.prod_comp fun h => g • h⁻¹ • u (h • x)).symm
  have e (x y) : |ι (v x) y - Fintype.card G * if y = x then t else 0| ≤ Fintype.card G * B := by
    have : ι (v x) = ∑ g : G, ι (g⁻¹ • u (g • x)) := map_sum f (fun g : G => Additive.ofMul (g⁻¹ • u (g • x))) univ
    have hl := norm_sum_le_of_le (E := ℝ) univ fun (g : G) _ => le (g • x) (g • y)
    change ‖∑ g : G, (ι (u (g • x)) (g • y) - if g • y = g • x then t else 0)‖ ≤ _ at hl
    simpa [this, act, Finset.sum_sub_distrib] using hl
  refine Matrix.linearIndependent_rows_of_det_ne_zero (A := .of (ι ∘ v)) (det_ne_zero_of_sum_row_lt_diag fun x => ?_)
  have a : ∑ y ∈ univ.erase x, |ι (v x) y| ≤ ∑ y ∈ univ.erase x, Fintype.card G * B :=
    sum_le_sum fun y k => by simpa [ne_of_mem_erase k] using e x y
  rw [sum_erase_eq_sub (mem_univ x) (f := fun _ => Fintype.card G * B), sum_const, card_univ, nsmul_eq_mul] at a
  have b := (abs_le.1 (e x x)).1
  rw [ite_eq_left rfl, ht] at b
  have : (0 : ℝ) < Fintype.card G := by positivity
  exact a.trans_lt (lt_of_lt_of_le (by linarith) (le_abs_self (ι (v x) x)))

theorem herbrand_lattice [IsCancelSMul G X] (gen : ∀ g, g ∈ zpowers σ) (fin : ∀ C, {a | a ∈ E ∧ ‖ι a‖ ≤ C}.Finite) :
    h1 σ E = h0 σ E ∧ h0 σ E ≠ 0 := by
  obtain ⟨v, m, hv, li⟩ := exists_permuted mul act sE top
  let f : Additive M →+ X → ℝ := .mk' (ι ·.toMul) fun a b => mul _ _
  let π (c : X → ℤ) := ∏ x, v x ^ c x
  let p : Multiplicative (X → ℤ) →* M := .mk' (π ·.toAdd) fun a b => by simp [π, zpow_add, prod_mul_distrib]
  have ιπ (c) : ι (π c) = ∑ x, c x • ι (v x) :=
    (map_sum f (fun x => c x • Additive.ofMul (v x)) univ).trans (sum_congr rfl fun x _ => map_zsmul ..)
  have inj : Function.Injective π := fun a b e => funext (Fintype.linearIndependent_iffₛ.1 (li.restrict_scalars' ℤ) a b
    (by simpa only [ιπ, Function.comp] using congrArg ι e))
  have eqv (g : G) (c) : g • π c = π fun x => c (g⁻¹ • x) := by
    simpa [π, smul_prod', smul_zpow', hv] using (MulAction.toPerm g).bijective.prod_comp fun x => v x ^ c (g⁻¹ • x)
  have nr (c) : nrm G (π c) = π (∑ g : G, fun x => c (g⁻¹ • x)) := by
    simp only [nrm_apply, eqv]; exact (map_prod p (fun g : G => .ofAdd fun x => c (g⁻¹ • x)) univ).symm
  have mem (c) : π c ∈ E := E.prod_mem fun x _ => E.zpow_mem (m x) _
  have rng {a} : a ∈ p.range ↔ ∃ c, π c = a := .rfl
  refine herbrand_one (H := p.range) σ ?_ sE (fun _ ⟨c, e⟩ => e ▸ mem _) ?_ ?_ ?_
  · exact fun g _ ⟨c, e⟩ => e ▸ rng.2 ⟨_, (eqv g _).symm⟩
  · rw [← QuotientGroup.ker_mk' p.range, relIndex_ker]
    refine Nat.card_ne_zero.2 ⟨inferInstance, ((fin (∑ x, ‖ι (v x)‖)).image (QuotientGroup.mk' p.range)).subset ?_⟩
    rintro _ ⟨a, h, rfl⟩
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      ((li.span_eq_top_of_card_eq_finrank' (by simp)).ge (Submodule.mem_top (x := ι a)))
    refine ⟨a * π (-⌊c ·⌋), ⟨E.mul_mem h (mem _), ?_⟩, QuotientGroup.mk_mul_of_mem _ (rng.2 ⟨_, rfl⟩)⟩
    rw [mul, ιπ, ← e, ← sum_add_distrib]
    refine norm_sum_le_of_le _ fun x _ => ?_
    rw [neg_smul, ← Int.cast_smul_eq_zsmul ℝ, ← sub_eq_add_neg, Function.comp, ← sub_smul, norm_smul, Int.self_sub_floor,
      Real.norm_eq_abs, Int.abs_fract]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  · rintro a ⟨h, k⟩
    obtain ⟨c, rfl⟩ := rng.1 h
    obtain ⟨e, he⟩ := exists_partition (G := G) (X := X)
    have k (g : G) := congrFun (inj ((eqv g c).symm.trans (smul_eq_self_of_mem_zpowers (gen g) ((dif_eq_one σ).1 k))))
    refine ⟨π (e * c), rng.2 ⟨_, rfl⟩, (nr _).trans (congrArg π (funext fun x => ?_))⟩
    simp [k, ← sum_mul, he]
  · rintro a ⟨h, k⟩
    obtain ⟨c, rfl⟩ := rng.1 h
    obtain ⟨b, hb⟩ := exists_primitive gen c fun x => by
      simpa using congrFun (@inj _ 0 ((nr c).symm.trans (Eq.trans k (map_one p).symm))) x
    refine ⟨π b, rng.2 ⟨_, rfl⟩, ?_⟩
    rw [dif_apply, eqv, ← funext hb]
    exact (map_div p (.ofAdd b) (.ofAdd fun x => b (σ⁻¹ • x))).symm

end GaussianFoundations.Artin
end

-- ArtinReciprocity/NumbersWithLogarithms.lean
section
noncomputable section
namespace GaussianFoundations.Artin
open NumberField Complex ComplexEmbedding ComplexConjugate Finset
open scoped nonZeroDivisors

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

scoped instance instMulActionAlgEquivRingHomComplex : MulAction Gal(K/F) (K →+* ℂ) where
  smul g φ := φ.comp (g⁻¹ : Gal(K/F))
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_embedding (g : Gal(K/F)) (φ : K →+* ℂ) (x : K) : (g • φ) x = φ (g⁻¹ x) := rfl
@[simp] theorem conjugate_smul (g : Gal(K/F)) (φ : K →+* ℂ) : conjugate (g • φ) = g • conjugate φ := rfl

scoped instance instIsCancelSMulAlgEquivRingHomComplex : IsCancelSMul Gal(K/F) (K →+* ℂ) where
  right_cancel' _ _ φ e := inv_injective (AlgEquiv.ext fun x => φ.injective congr($e x))

variable (K) in
structure Cover where
  x : Kˣ
  v : (K →+* ℂ) → ℝ
  k : ℤ

namespace Cover

theorem ext {a b : Cover K} (hx : a.x = b.x) (hv : a.v = b.v) (hk : a.k = b.k) : a = b := by
  cases a; cases b; simp_all

instance : CommGroup (Cover K) where
  mul a b := ⟨a.x * b.x, a.v + b.v, a.k + b.k⟩
  one := ⟨1, 0, 0⟩
  inv a := ⟨a.x⁻¹, -a.v, -a.k⟩
  mul_assoc _ _ _ := Cover.ext (mul_assoc ..) (add_assoc ..) (add_assoc ..)
  one_mul _ := Cover.ext (one_mul _) (zero_add _) (zero_add _)
  mul_one _ := Cover.ext (mul_one _) (add_zero _) (add_zero _)
  inv_mul_cancel _ := Cover.ext (inv_mul_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  mul_comm _ _ := Cover.ext (mul_comm ..) (add_comm ..) (add_comm ..)

theorem mul_def (a b : Cover K) : a * b = ⟨a.x * b.x, a.v + b.v, a.k + b.k⟩ := rfl
theorem one_def : (1 : Cover K) = ⟨1, 0, 0⟩ := rfl
theorem inv_def (a : Cover K) : a⁻¹ = ⟨a.x⁻¹, -a.v, -a.k⟩ := rfl

instance : MulDistribMulAction Gal(K/F) (Cover K) where
  smul g a := ⟨g • a.x, fun φ => a.v (g⁻¹ • φ), a.k⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul g a b := Cover.ext (smul_mul' g a.x b.x) rfl rfl
  smul_one g := Cover.ext (smul_one (N := Kˣ) g) rfl rfl

theorem smul_def (g : Gal(K/F)) (a : Cover K) : g • a = ⟨g • a.x, fun φ => a.v (g⁻¹ • φ), a.k⟩ := rfl

theorem nrm_def (a : Cover K) :
    nrm Gal(K/F) a = ⟨nrm Gal(K/F) a.x, ∑ g : Gal(K/F), fun φ => a.v (g⁻¹ • φ), ∑ _g : Gal(K/F), a.k⟩ := by
  simp only [nrm_apply]
  induction (univ : Finset Gal(K/F)) using Finset.cons_induction with
  | empty => rfl
  | cons g S _ ih => simp only [prod_cons, sum_cons, ih]; rfl

def ideal : Cover K →* (FractionalIdeal (𝓞 K)⁰ K)ˣ := (toPrincipalIdeal (𝓞 K) K).comp (.mk' x fun _ _ => rfl)

theorem coe_ideal (a : Cover K) : (ideal a).1 = .spanSingleton _ (a.x : K) := coe_toPrincipalIdeal _

theorem ideal_eq_one {a : Cover K} : ideal a = 1 ↔ ∃ u : (𝓞 K)ˣ, (u : K) = a.x := by
  rw [eq_comm, Units.ext_iff, coe_ideal, Units.val_one, ← FractionalIdeal.spanSingleton_one, FractionalIdeal.spanSingleton_eq_spanSingleton]
  simp [Units.smul_def, Algebra.smul_def]

end Cover

@[simp] theorem complexValue_zero₂ (φ : K →+* ℂ) : cx 0 φ = 0 := by apply Complex.ext <;> simp [cx]
theorem complexValue_add (v w) (φ : K →+* ℂ) : cx (v + w) φ = cx v φ + cx w φ := by apply Complex.ext <;> simp [cx] <;> ring
theorem complexValue_neg (v) (φ : K →+* ℂ) : cx (-v) φ = -cx v φ := by apply Complex.ext <;> simp [cx] <;> ring
theorem cx_conjugate_eq_conj (v) (φ : K →+* ℂ) : cx v (conjugate φ) = conj (cx v φ) := by apply Complex.ext <;> simp [cx, conjugate, add_comm]

namespace Level
open Cover
variable (L : Level F K) {σ : Gal(K/F)}

def W : Subgroup (Cover K) where
  carrier := {a | a.x ∈ L.U ∧ ∀ φ, exp (cx a.v φ) = φ a.x}
  one_mem' := by simp [one_def]
  mul_mem' a b := ⟨mul_mem a.1 b.1, by simp [Cover.mul_def, complexValue_add, exp_add, a.2, b.2]⟩
  inv_mem' a := ⟨L.U.inv_mem a.1, by simp [Cover.inv_def, complexValue_neg, exp_neg, a.2]⟩

theorem stable_W : Stable Gal(K/F) L.W := fun g _ h => ⟨L.stable_U g _ h.1, fun φ => h.2 (g⁻¹ • φ)⟩

theorem mem_U {a : 𝓞 K} {x : Kˣ} (d : (L.r ^ 6 : 𝓞 K) ∣ a - 1) (e : (x : K) = a) : x ∈ L.U :=
  have ⟨b, h⟩ := d
  L.mem_Λ ⟨b, 0, by simp [e, eq_add_of_sub_eq h]⟩

theorem exists_fixed {t : 𝓞 F} (d : ((L.r ^ 6 : ℕ) : 𝓞 F) ∣ t - 1) : ∃ x ∈ L.U, (x : K) = algebraMap F K t := by
  have d : (L.r ^ 6 : 𝓞 K) ∣ algebraMap _ _ t - 1 := by simpa using map_dvd (algebraMap _ (𝓞 K)) d
  refine ⟨.mk0 (algebraMap _ (𝓞 K) t : K) ?_, L.mem_U d rfl, rfl⟩
  obtain ⟨b, h⟩ := d
  exact Small.ne_zero L.one_lt (Small.mono (j := 6) ⟨b, 0, by simp [eq_add_of_sub_eq h]⟩)

theorem smul_comp (g : Gal(K/F)) (φ : K →+* ℂ) : (g • φ).comp (algebraMap F K) = φ.comp (algebraMap F K) := by ext; simp

theorem exists_invariant (σ : Gal(K/F)) {t : 𝓞 F} (d : ((L.r ^ 6 : ℕ) : 𝓞 F) ∣ t - 1) (p : Pos (t : F)) :
    ∃ a ∈ L.W ⊓ (dif σ).ker, (a.x : K) = algebraMap F K t := by
  obtain ⟨x, m, e⟩ := L.exists_fixed d
  obtain ⟨c, hc⟩ := p.exists_log fun z => x.ne_zero (by rw [e, z, map_zero])
  exact ⟨⟨x, fun φ => c (φ.comp (algebraMap F K)), 0⟩, ⟨⟨m, fun φ => e ▸ hc (φ.comp _)⟩,
    (dif_eq_one σ).2 (by apply Cover.ext <;> (try ext) <;> simp [Cover.smul_def, smul_comp, e])⟩, e⟩

theorem hilbert90_W [IsGalois F K] (gen : ∀ g, g ∈ Subgroup.zpowers σ) : L.W ⊓ (nrm Gal(K/F)).ker ≤ L.W.map (dif σ) := by
  rintro a ⟨⟨m, ex⟩, h : _ = _⟩
  rw [nrm_def, one_def, Cover.mk.injEq] at h
  obtain ⟨y, my, ey⟩ := L.hilbert90 gen m h.1
  obtain ⟨b, hb⟩ := exists_primitive gen a.v fun φ => by simpa using congrFun h.2.1 φ
  let u (φ : K →+* ℂ) := φ y / exp (cx b φ)
  have step (φ) : u (σ⁻¹ • φ) = u φ := by
    have e := ex φ
    rw [show cx a.v φ = cx b φ - cx b (σ⁻¹ • φ) by apply Complex.ext <;> simp [cx, ← hb] <;> ring, ← ey] at e
    simp [exp_sub, dif_apply, div_eq_div_iff] at e
    simp [u, div_eq_div_iff]; linear_combination e
  have desc (φ : K →+* ℂ) : u (lift K (φ.comp (algebraMap F K))) = u φ := by
    obtain ⟨g, e⟩ := exists_comp_symm_eq_of_comp_eq (k := F) φ _ (lift_comp_algebraMap (K := K) _).symm
    obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 (Subgroup.zpowers_inv (g := σ) ▸ gen g)
    rw [← e]; clear e; show u (σ⁻¹ ^ i • φ) = _
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', mul_smul, step, ih]
  have uc (ψ : F →+* ℂ) : u (lift K (conjugate ψ)) = conj (u (lift K ψ)) := by
    rw [show conjugate ψ = (conjugate (lift K ψ)).comp (algebraMap F K) by ext; simp, desc]
    simp [u, cx_conjugate_eq_conj, exp_conj]
  have u0 (φ) : u φ ≠ 0 := by simp [u]
  obtain ⟨t, d, p⟩ := exists_signs (pow_pos L.one_lt.pos 6) (fun φ : F →+* ℝ => (u (lift K (ofRealHom.comp φ))).re) fun φ z => by
    have := uc (ofRealHom.comp φ)
    rw [show conjugate (ofRealHom.comp φ) = ofRealHom.comp φ from RingHom.ext fun _ => conj_ofReal _] at this
    exact u0 _ (Complex.ext z (conj_eq_iff_im.1 this.symm))
  obtain ⟨x, mx, e⟩ := L.exists_fixed d
  have t0 : (t : F) ≠ 0 := fun z => x.ne_zero (by rw [e, z, map_zero])
  obtain ⟨c, hc⟩ := exists_log (fun ψ : F →+* ℂ => ψ t * u (lift K ψ)) (by simp [uc]) (fun ψ => mul_ne_zero ((map_ne_zero ψ).2 t0) (u0 _))
    (by simpa using p)
  refine ⟨⟨x * y, (fun φ => c (φ.comp (algebraMap F K))) + b, 0⟩, ⟨mul_mem mx my, fun φ => ?_⟩, ?_⟩
  · rw [complexValue_add, exp_add]
    exact (congrArg (· * _) (hc (φ.comp _))).trans (by rw [desc]; simp [u, e, mul_assoc])
  have : a.k = 0 := by simpa using h.2.2
  apply Cover.ext <;> (try ext) <;> simp [dif_apply, div_eq_mul_inv, Cover.mul_def, Cover.inv_def, Cover.smul_def, smul_comp, e, ← hb, ← ey, this]
  · field_simp [(map_ne_zero (algebraMap F K)).2 t0]
  · ring

theorem log_eq {a : Cover K} (h : a ∈ L.W) (φ : K →+* ℂ) : Real.log ‖φ a.x‖ = a.v φ + a.v (conjugate φ) := by
  rw [← h.2, norm_exp, Real.log_exp]; rfl

def point (a : Cover K) (φ : K →+* ℂ) : ℝ := a.v φ + a.k

theorem finite_units (C : ℝ) : {a | a ∈ L.W ⊓ ideal.ker ∧ ‖point a‖ ≤ C}.Finite := by
  refine Set.Finite.of_injOn (f := fun a => ((a.x : K), a.k, fun φ => ⌊a.v φ⌋)) ?_ ?_
    ((Embeddings.finite_of_norm_le K ℂ (Real.exp (4 * C))).prod ((Set.finite_Icc ⌈-C⌉ ⌊C⌋).prod
      (Set.Finite.pi' fun _ => Set.finite_Icc ⌊-2 * C⌋ ⌊2 * C⌋)))
  · rintro a ⟨⟨m, k⟩, le⟩
    obtain ⟨u, e⟩ := ideal_eq_one.1 k
    have b (φ) : -C ≤ a.v φ + a.k ∧ a.v φ + a.k ≤ C := abs_le.1 ((norm_le_pi_norm _ φ).trans le)
    have : |(a.k : ℝ)| ≤ C := by
      have := norm_sum_le_of_le univ (f := fun w : InfinitePlace K => w.mult * Real.log (w u) + w.mult * (2 * a.k))
        (n := fun w => w.mult * (2 * C)) fun w _ => by
          rw [← mul_add, norm_mul, Real.norm_natCast, e, ← w.norm_embedding_eq, L.log_eq m, Real.norm_eq_abs]
          gcongr; have := b w.embedding; have := b (conjugate w.embedding); grind
      rw [sum_add_distrib, Units.sum_mult_mul_log, zero_add, ← sum_mul, ← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at this
      simpa [Module.finrank_pos] using this
    rw [abs_le] at this
    refine ⟨⟨show IsIntegral ℤ (a.x : K) from e ▸ u.1.2, fun φ => Real.le_exp_of_log_le ?_⟩, ⟨Int.ceil_le.2 this.1, Int.le_floor.2 this.2⟩,
      fun φ => ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩⟩ <;> linarith [b φ, b (conjugate φ), L.log_eq m φ]
  rintro a ⟨⟨m, _⟩, _⟩ b ⟨⟨n, _⟩, _⟩ e
  simp only [Prod.mk.injEq] at e
  refine Cover.ext (Units.ext e.1) (funext fun φ => ?_) e.2.1
  have lt (φ) := abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun e.2.2 φ))
  have := @log_exp (cx a.v φ - cx b.v φ)
  rw [exp_sub, m.2, n.2, e.1, div_self (by simp), log_one, Complex.ext_iff] at this
  simp only [sub_im, sub_re, cx, zero_re, zero_im] at this
  have := lt φ; have := lt (conjugate φ); have := Real.two_le_pi; grind

theorem span_units : Submodule.span ℝ (point '' SetLike.coe (L.W ⊓ ideal.ker)) = ⊤ := by
  classical
  set S := Submodule.span ℝ (point '' SetLike.coe (L.W ⊓ ideal.ker))
  have mem {x : Kˣ} {v : (K →+* ℂ) → ℝ} (k : ℤ) (h : ⟨x, v, k⟩ ∈ L.W) (u : (𝓞 K)ˣ) (e : (u : K) = x) : (fun φ => v φ + k) ∈ S :=
    Submodule.subset_span ⟨_, ⟨h, ideal_eq_one.2 ⟨u, e⟩⟩, rfl⟩
  have one := @mem 1 0 1 ⟨one_mem _, by simp⟩ 1 (by simp)
  have odd (v : (K →+* ℂ) → ℝ) : (fun φ => v φ - v (conjugate φ)) ∈ S := by
    have k (c : (K →+* ℂ) → ℤ) := @mem 1 (fun φ => Real.pi * (c φ - c (conjugate φ))) 0 ⟨one_mem _, fun φ =>
      (exp_eq_one_iff.2 ⟨c φ - c (conjugate φ), by apply Complex.ext <;> simp [cx, conjugate] <;> ring⟩).trans (by simp)⟩ 1 (by simp)
    convert S.sum_mem (t := univ) fun ψ _ => S.smul_mem (v ψ) (S.smul_mem Real.pi⁻¹ (k (Pi.single ψ 1))) using 1
    ext φ; simp [Pi.single_apply, mul_sub]
  have unit (u : (𝓞 K)ˣ) : (fun φ : K →+* ℂ => Real.log ‖φ u‖) ∈ S := by
    let J := Ideal.span {(L.r ^ 6 : 𝓞 K)}
    have : Finite (𝓞 K ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa [J] using L.one_lt.ne_bot)
    obtain ⟨n, pos, e⟩ := (isOfFinOrder_of_finite (Units.map (Ideal.Quotient.mk J : 𝓞 K →* 𝓞 K ⧸ J) (u ^ 2))).exists_pow_eq_one
    have u0 : (u : K) ^ n ≠ 0 := by simp
    obtain ⟨v, hv⟩ := (pos_sq u0).exists_log (by simp)
    have m : (⟨.mk0 _ (pow_ne_zero 2 u0), v, 0⟩ : Cover K) ∈ L.W :=
      ⟨L.mem_U (a := (u ^ 2) ^ n) (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simpa using congrArg Units.val e)))
        (by simp; ring), hv⟩
    convert S.smul_mem (2 * n : ℝ)⁻¹ (S.sub_mem (S.smul_mem 2 (mem 0 m ((u ^ n) ^ 2) (by simp))) (odd v)) using 1
    ext φ
    have := L.log_eq m φ
    simp only [Units.val_mk0, map_pow, norm_pow, Real.log_pow] at this
    simp; field_simp; linear_combination this
  have even (y : Units.dirichletUnitTheorem.logSpace K) : ∃ s : InfinitePlace K → ℝ, s ∘ InfinitePlace.mk ∈ S ∧ ∑ w, w.mult * s w = 0 ∧
      ∀ w : {w : InfinitePlace K // w ≠ Units.dirichletUnitTheorem.w₀}, w.1.mult * s w = y w := by
    have m := (Units.dirichletUnitTheorem.unitLattice_span_eq_top K).ge (Submodule.mem_top (x := y))
    induction m using Submodule.span_induction with
    | mem y m =>
      obtain ⟨u, _, rfl⟩ := m
      exact ⟨fun w => Real.log (w u.toMul), unit _, Units.sum_mult_mul_log _, fun _ => rfl⟩
    | zero => exact ⟨0, S.zero_mem, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨s, m, a, b⟩ := a; obtain ⟨t, n, c, d⟩ := ‹∃ _, _›
      exact ⟨s + t, S.add_mem m n, by simp [mul_add, sum_add_distrib, a, c], fun w => by simp [mul_add, b, d]⟩
    | smul c _ _ a =>
      obtain ⟨s, m, a, b⟩ := a
      exact ⟨c • s, S.smul_mem c m, by simp [mul_left_comm _ c, ← mul_sum, a], fun w => by simp [mul_left_comm _ c, b]⟩
  refine eq_top_iff.2 fun v _ => ?_
  let t (w : InfinitePlace K) := v w.embedding + v (conjugate w.embedding)
  obtain ⟨c, hc⟩ : ∃ c, ∑ w, w.mult * (t w - c) = 0 := ⟨(∑ w, w.mult * t w) / Module.finrank ℚ K, by
    simp [mul_sub, ← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_div_cancel₀, Module.finrank_pos.ne']⟩
  obtain ⟨s, m, a, b⟩ := even fun w => w.1.mult * (t w - c)
  have e (w) : s w = t w - c := by
    refine mul_left_cancel₀ (w.mult_coe_ne_zero) ?_
    obtain rfl | n := eq_or_ne w Units.dirichletUnitTheorem.w₀
    · rw [Fintype.sum_eq_add_sum_subtype_ne _ Units.dirichletUnitTheorem.w₀] at a hc
      simp only [b] at a; linarith
    exact b ⟨w, n⟩
  convert S.smul_mem 2⁻¹ (S.add_mem (S.add_mem m (S.smul_mem c one)) (odd v)) using 1
  ext φ
  obtain k | k := InfinitePlace.embedding_mk_eq φ <;> simp [e, t, k, conjugate] <;> ring

theorem herbrand_units (gen : ∀ g, g ∈ Subgroup.zpowers σ) :
    h1 σ (L.W ⊓ ideal.ker) = h0 σ (L.W ⊓ ideal.ker) ∧ h0 σ (L.W ⊓ ideal.ker) ≠ 0 := by
  refine herbrand_lattice (ι := point) (fun a b => by ext; simp [point, Cover.mul_def]; ring) (fun _ _ _ => rfl) ?_ L.span_units gen L.finite_units
  rintro g a ⟨m, k⟩
  obtain ⟨u, e⟩ := ideal_eq_one.1 k
  exact ⟨L.stable_W g a m, ideal_eq_one.2 ⟨Units.map (MulDistribMulAction.toMonoidHom _ g) u, congrArg g e⟩⟩

theorem card_dvd (σ : Gal(K/F)) :
    Nat.card Gal(K/F) ∣ (L.W.map (nrm Gal(K/F)) ⊓ ideal.ker).relIndex (L.W ⊓ ideal.ker ⊓ (dif σ).ker) := by
  obtain ⟨⟨a, _, e⟩, _⟩ := (L.W.map (nrm Gal(K/F)) ⊓ ideal.ker).pow_relIndex_mem (K := L.W ⊓ ideal.ker ⊓ (dif σ).ker) (g := ⟨1, 0, 1⟩)
    ⟨⟨⟨one_mem _, by simp⟩, ideal_eq_one.2 ⟨1, by simp⟩⟩, (dif_eq_one σ).2 (by apply Cover.ext <;> (try ext) <;> simp [Cover.smul_def])⟩
  have pw (n : ℕ) : ((⟨1, 0, 1⟩ : Cover K) ^ n).k = n := by induction n <;> simp_all [pow_succ, Cover.mul_def, one_def]
  exact Int.natCast_dvd_natCast.1 ⟨a.k, by simpa [pw, nrm_def] using congr(($e.symm).k)⟩

end Level
end GaussianFoundations.Artin
end
end

-- ArtinReciprocity/FirstInequality.lean
section
noncomputable section
namespace GaussianFoundations.Artin
open NumberField Ideal Cover
open scoped nonZeroDivisors Pointwise

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {𝔞 𝔟 : Ideal (𝓞 K)} {r : ℕ}

def conjIdeal (g : Gal(K/F)) := FractionalIdeal.ringEquivOfRingEquiv K K (MulSemiringAction.toRingEquiv _ (𝓞 K) g)

theorem mem_conjIdeal {g : Gal(K/F)} {I} {x : K} : x ∈ conjIdeal g I ↔ ∃ y ∈ I, g y = x := by
  have e : (IsFractionRing.ringEquivOfRingEquiv (MulSemiringAction.toRingEquiv _ (𝓞 K) g) : K ≃+* K).toRingHom = g :=
    IsFractionRing.ringHom_ext (A := 𝓞 K) (IsFractionRing.ringEquivOfRingEquiv_algebraMap _)
  exact exists_congr fun y => and_congr_right' (DFunLike.congr_fun e y).congr_left

scoped instance instMulDistribMulActionAlgEquivUnitsFractionalIdealRingOfIntegersNonZeroDivisors : MulDistribMulAction Gal(K/F) (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  smul g := Units.map (conjIdeal g).toMonoidHom
  one_smul _ := Units.ext (FractionalIdeal.ext fun _ => mem_conjIdeal.trans (by simp))
  mul_smul g h I := Units.ext (show conjIdeal _ I.1 = conjIdeal g (conjIdeal h I.1) by ext; simp [mem_conjIdeal])
  smul_mul _ := (Units.map _).map_mul
  smul_one _ := (Units.map _).map_one

theorem mem_smul_ideal {g : Gal(K/F)} {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {x : K} : x ∈ (g • I).1 ↔ ∃ y ∈ I.1, g y = x := mem_conjIdeal

theorem ideal_smul (g : Gal(K/F)) (a : Cover K) : ideal (g • a) = g • ideal a := by
  ext x
  simp only [mem_smul_ideal, coe_ideal, FractionalIdeal.mem_spanSingleton, exists_exists_eq_and, Algebra.smul_def, map_mul]
  exact (MulAction.surjective g).exists

open Classical in
def frac (𝔞 : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ := if h : 𝔞 = ⊥ then 1 else .mk0 𝔞 (by simpa)

theorem coe_frac (h : 𝔞 ≠ ⊥) : (frac 𝔞).1 = 𝔞 := by simp [frac, h]
theorem frac_mul (a : 𝔞 ≠ ⊥) (b : 𝔟 ≠ ⊥) : frac (𝔞 * 𝔟) = frac 𝔞 * frac 𝔟 := Units.ext (by simp [coe_frac, a, b])

theorem frac_smul (g : Gal(K/F)) (h : 𝔞 ≠ ⊥) : frac (g • 𝔞) = g • frac 𝔞 := by
  ext x
  simp only [mem_smul_ideal, coe_frac h, coe_frac ((smul_ne_zero_iff_ne g).2 h), FractionalIdeal.mem_coeIdeal, exists_exists_and_eq_and]
  exact (MulAction.surjective g).exists.trans (exists_congr fun _ => and_congr_left' smul_mem_pointwise_smul_iff)

theorem ideal_eq_frac {a : Cover K} {b : 𝓞 K} (e : (a.x : K) = b) : ideal a = frac (span {b}) :=
  Units.ext (by rw [coe_ideal, coe_frac (by simpa [e] using a.x.ne_zero), FractionalIdeal.coeIdeal_span_singleton, e])

theorem Away.smul [IsGalois F K] (h : Away r 𝔞) (g : Gal(K/F)) : Away r (g • 𝔞) := by rwa [← away_relNorm (F := F), relNorm_smul, away_relNorm]

theorem Away.map {𝔞 : Ideal (𝓞 F)} (h : Away r 𝔞) : Away r (𝔞.map (algebraMap _ (𝓞 K))) := by
  rw [← away_relNorm (F := F), relNorm_algebraMap]; exact h.pow _

namespace Level
variable (L : Level F K)

def D : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  carrier := {I | ∃ 𝔞 𝔟, Away L.r 𝔞 ∧ Away L.r 𝔟 ∧ frac 𝔞 / frac 𝔟 = I}
  one_mem' := ⟨⊤, ⊤, away_top, away_top, div_self' _⟩
  mul_mem' := by
    rintro _ _ ⟨_, _, a, b, rfl⟩ ⟨_, _, c, d, rfl⟩
    have l := L.one_lt
    exact ⟨_, _, a.mul c, b.mul d, by rw [frac_mul (a.ne_bot l) (c.ne_bot l), frac_mul (b.ne_bot l) (d.ne_bot l), mul_div_mul_comm]⟩
  inv_mem' := by rintro _ ⟨_, _, a, b, rfl⟩; exact ⟨_, _, b, a, (inv_div ..).symm⟩

theorem stable_D [IsGalois F K] : Stable Gal(K/F) L.D := by
  rintro g _ ⟨_, _, a, b, rfl⟩
  exact ⟨_, _, a.smul g, b.smul g, by rw [frac_smul g (a.ne_bot L.one_lt), frac_smul g (b.ne_bot L.one_lt), smul_div']⟩

theorem map_W_le : L.W.map ideal ≤ L.D := by
  rintro _ ⟨w, m, rfl⟩
  obtain ⟨a, b, e⟩ := (L.small m.1).mono (i := 1)
  have k (b : 𝓞 K) : Away L.r (span {1 + L.r * b}) := away_span (by simp)
  have f (b : 𝓞 K) := ideal_eq_frac (a := ⟨.mk0 _ (one_add_ne_zero L.one_lt b), 0, 0⟩) (b := 1 + L.r * b) (by simp)
  refine ⟨_, _, k (a + b), k b, div_eq_iff_eq_mul.2 ?_⟩
  rw [← f b, ← map_mul]
  exact (ideal_eq_frac (by simp [mul_def]; linear_combination e)).symm

theorem one_lt_pow : 1 < L.r ^ 6 := Nat.one_lt_pow (by decide) L.one_lt

theorem relIndex_W : (L.W.map ideal).relIndex L.D ≠ 0 := by
  have l := L.one_lt_pow
  have h : Ray (L.r ^ 6) fun 𝔞 => QuotientGroup.mk' (L.W.map ideal) (frac 𝔞) := by
    refine ⟨l, fun a b => by rw [frac_mul (a.ne_bot l) (b.ne_bot l), map_mul], fun {a} d p => (QuotientGroup.eq_one_iff _).2 ?_⟩
    have a0 := (away_span d).ne_zero l
    obtain ⟨v, e⟩ := p.exists_log a0
    exact ⟨⟨.mk0 _ a0, v, 0⟩, ⟨L.mem_U (mod_cast d) rfl, e⟩, ideal_eq_frac rfl⟩
  rw [← QuotientGroup.ker_mk' (L.W.map ideal), Subgroup.relIndex_ker]
  refine Nat.card_ne_zero.2 ⟨inferInstance, (h.finite.div h.finite).subset ?_⟩
  rintro _ ⟨_, ⟨𝔞, 𝔟, a, b, rfl⟩, rfl⟩
  exact ⟨_, ⟨𝔞, a.pow_right 6, rfl⟩, _, ⟨𝔟, b.pow_right 6, rfl⟩, rfl⟩

variable [IsGalois F K]

theorem descent (h : Away L.r 𝔞) (inv : ∀ g : Gal(K/F), g • frac 𝔞 = frac 𝔞) :
    ∃ 𝔠 : Ideal (𝓞 F), Away L.r 𝔠 ∧ 𝔠.map (algebraMap _ (𝓞 K)) = 𝔞 := by
  have mem (g : Gal(K/F)) {x} (m : x ∈ 𝔞) : g • x ∈ 𝔞 := by
    have := (frac_smul g (h.ne_bot L.one_lt)).trans (inv g)
    rw [Units.ext_iff, coe_frac (h.ne_bot L.one_lt), coe_frac ((h.smul g).ne_bot L.one_lt), FractionalIdeal.coeIdeal_inj] at this
    exact this ▸ smul_mem_pointwise_smul_iff.2 m
  refine ⟨𝔞.under _, (away_relNorm.2 h).mono (relNorm_le_comap _ _), map_comap_le.antisymm fun x m => ?_⟩
  obtain ⟨θ, hθ⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 L.int_θ
  choose b hb using fun g => (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 (L.int_b g)
  have e : L.r ^ 2 * x = ∑ g, b g * ∑ k : Gal(K/F), k • (θ * g • x) := RingOfIntegers.coe_injective <| by
    have (g : Gal(K/F)) (x : 𝓞 K) : algebraMap _ K (g • x) = g x := rfl
    rw [map_mul, ← L.expand (algebraMap _ K x)]
    simp only [map_sum, map_mul, this, hb, RingOfIntegers.coe_eq_algebraMap, hθ, tr, AddMonoidHom.mk'_apply, Finset.mul_sum, map_natCast, map_pow]
    congr! 2; ring
  obtain ⟨u, v, c⟩ := (h.pow_right 2).cast (R := 𝓞 K)
  rw [show x = u * x * algebraMap (𝓞 F) _ 𝔞.absNorm + v * (L.r ^ 2 * x) by simp at c ⊢; linear_combination -x * c, e]
  refine add_mem (mul_mem_left _ _ (mem_map_of_mem _ (by simpa using 𝔞.absNorm_mem)))
    (mul_mem_left _ _ (sum_mem fun g _ => mul_mem_left _ _ ?_))
  obtain ⟨t, e⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 F) (∑ k : Gal(K/F), k • (θ * g • x)) fun j : Gal(K/F) =>
    Finset.smul_sum.trans (Fintype.sum_equiv (.mulLeft j) _ _ fun _ => rfl)
  exact e ▸ mem_map_of_mem _ (mem_comap.2 (e ▸ sum_mem fun k _ => mem k (mul_mem_left _ _ (mem g m))))

theorem nrm_frac (h : Away L.r 𝔞) : nrm Gal(K/F) (frac 𝔞) = frac ((relNorm (𝓞 F) 𝔞).map (algebraMap _ (𝓞 K))) := by
  have l := L.one_lt
  have w : Away L.r (∏ g : Gal(K/F), g • 𝔞) := Finset.prod_induction _ _ (fun _ _ => Away.mul) (by simpa using away_top) fun g _ => h.smul g
  have e : nrm Gal(K/F) (frac 𝔞) = frac (∏ g : Gal(K/F), g • 𝔞) := Units.ext <| by
    simp only [nrm_apply, Units.coe_prod, ← frac_smul _ (h.ne_bot l), coe_frac ((h.smul _).ne_bot l), coe_frac (w.ne_bot l)]
    exact (map_prod (FractionalIdeal.coeIdealHom _ K) ..).symm
  obtain ⟨𝔠, _, f⟩ := L.descent w fun g => e ▸ smul_nrm g _
  have := congrArg (relNorm (𝓞 F)) f
  simp only [relNorm_algebraMap, map_prod, relNorm_smul, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
    ← IsGaloisGroup.card_eq_finrank' Gal(K/F) (𝓞 F) (𝓞 K)] at this
  rw [e, ← f, pow_left_injective Nat.card_pos.ne' this]

end Level

variable (F K) in
theorem first_inequality [IsGalois F K] [IsCyclic Gal(K/F)] : ∃ (r : ℕ) (B : Type) (_ : CommGroup B) (ψ : Ideal (𝓞 F) → B) (_ : Ray r ψ),
    (∀ 𝔞 : Ideal (𝓞 K), Away r 𝔞 → ψ (relNorm (𝓞 F) 𝔞) = 1) ∧ Nat.card Gal(K/F) ≤ (ψ '' {𝔞 | Away r 𝔞}).ncard := by
  obtain ⟨L⟩ : Nonempty (Level F K) := inferInstance
  obtain ⟨σ, gen⟩ := IsCyclic.exists_generator (α := Gal(K/F))
  have dvd := (L.card_dvd σ).trans
    (ambiguous σ ideal_smul L.stable_W L.stable_D L.map_W_le L.relIndex_W (L.hilbert90_W gen) (L.herbrand_units gen))
  set T := (L.W ⊓ (dif σ).ker).map ideal ⊔ L.D.map (nrm Gal(K/F))
  let ψ (𝔞 : Ideal (𝓞 F)) := QuotientGroup.mk' T (frac (𝔞.map (algebraMap _ (𝓞 K))))
  have l := L.one_lt_pow
  have h : Ray (L.r ^ 6) ψ := by
    refine ⟨l, fun a b => by simp only [ψ, Ideal.map_mul, frac_mul (a.map.ne_bot l) (b.map.ne_bot l), map_mul], fun d p => ?_⟩
    obtain ⟨w, m, e⟩ := L.exists_invariant σ d p
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨w, m, by rw [map_span, Set.image_singleton]; exact ideal_eq_frac e⟩)
  have one (𝔞 : Ideal (𝓞 K)) (a : Away L.r 𝔞) : ψ (relNorm (𝓞 F) 𝔞) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.mem_sup_right ⟨_, ⟨𝔞, ⊤, a, away_top, Units.ext (by simp [coe_frac])⟩, L.nrm_frac a⟩)
  refine ⟨_, _, _, ψ, h, fun 𝔞 a => one 𝔞 (a.dvd (dvd_pow_self _ (by decide))), ?_⟩
  rw [← QuotientGroup.ker_mk' T, Subgroup.relIndex_ker] at dvd
  suffices sub : ((L.D ⊓ (dif σ).ker).map (QuotientGroup.mk' T) : Set _) ⊆ ψ '' {𝔞 | Away (L.r ^ 6) 𝔞} from
    (Nat.le_of_dvd (Nat.card_pos_iff.2 ⟨inferInstance, h.finite.subset sub⟩) dvd).trans (Set.ncard_le_ncard sub h.finite)
  rintro _ ⟨I, ⟨⟨𝔞, 𝔟, a, b, e⟩, k⟩, rfl⟩
  obtain ⟨𝔡, f⟩ := dvd_iff_le.2 (map_le_of_le_comap (relNorm_le_comap (𝓞 F) 𝔟))
  have d := (away_mul.1 (f ▸ (away_relNorm.2 b).map)).2
  have l := L.one_lt
  have e : frac (𝔞 * 𝔡) = I * nrm Gal(K/F) (frac 𝔟) := by
    rw [L.nrm_frac b, f, frac_mul (a.ne_bot l) (d.ne_bot l), frac_mul (b.ne_bot l) (d.ne_bot l), ← e, ← mul_assoc, div_mul_cancel]
  obtain ⟨𝔠, c, f⟩ := L.descent (a.mul d) fun g => by rw [e, smul_mul', smul_nrm, smul_eq_self_of_mem_zpowers (gen g) ((dif_eq_one σ).1 k)]
  exact ⟨𝔠, c.pow_right 6, by
    simp only [ψ, f, e, L.nrm_frac b]; exact QuotientGroup.mk_mul_of_mem _ ((QuotientGroup.eq_one_iff _).1 (one 𝔟 b))⟩

end GaussianFoundations.Artin
end
end

-- Cube/Centre/LatticeBuilding.lean
section
noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Topology Set

theorem convex_of_increments {φ : ℝ → ℝ} (hm : Monotone φ) (h : ∀ a b e, a ≤ b → 0 ≤ e → φ (a + e) - φ a ≤ φ (b + e) - φ b) :
    ConvexOn ℝ univ φ := by
  refine convexOn_of_slope_mono_adjacent convex_univ fun {x y z} _ _ hx hz => ?_
  have lo (e : ℝ) (he : 0 ≤ e) (n : ℕ) : φ y - φ (y - n * e) ≤ n * (φ (y + e) - φ y) ∧ n * (φ (y + e) - φ y) ≤ φ (y + n * e) - φ y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := h (y - (n + 1) * e) y e (sub_le_self _ (by positivity)) he
      have h2 := h y (y + n * e) e (le_add_of_nonneg_right (by positivity)) he
      push_cast; ring_nf at *; constructor <;> linarith
  rw [← sub_pos] at hx hz; rw [div_le_iff₀ hx]
  refine ge_of_tendsto (x := atTop) (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (φ z - φ y)).const_add ((φ z - φ y) / (z - y) * (y - x))) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : 0 < (z - y) / n := by positivity
  have h2 := (lo _ he.le n).2
  rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel, ← le_div_iff₀' (by positivity)] at h2
  have h0 := sub_nonneg.2 (hm (le_add_of_nonneg_right he.le : y ≤ _))
  calc φ y - φ x ≤ φ y - φ (y - ⌈(y - x) / ((z - y) / n)⌉₊ * ((z - y) / n)) :=
        sub_le_sub_left (hm (by linarith [(div_le_iff₀ he).1 (Nat.le_ceil ((y - x) / ((z - y) / n)))])) _
    _ ≤ _ := (lo _ he.le _).1
    _ ≤ ((y - x) / ((z - y) / n) + 1) * ((φ z - φ y) / n) := by gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
    _ = _ := by field_simp

class Building (α : Type*) [Lattice α] where
  vl : α → ℝ
  tw : ℝ → α → α
  volume_mono₂ {X Y} : X ≤ Y → vl X ≤ vl Y
  volume_modular (X Y) : vl (X ⊔ Y) + vl (X ⊓ Y) = vl X + vl Y
  volume_twist₂ (a X) : vl (tw a X) = vl X - a
  tw_zero (X) : tw 0 X = X
  tw_tw (a b X) : tw a (tw b X) = tw (a + b) X
  tw_mono {a b X Y} : b ≤ a → X ≤ Y → tw a X ≤ tw b Y

export Building (vl tw volume_mono₂ volume_modular volume_twist₂ tw_zero tw_tw tw_mono)
@[simp] alias fgx485_1 := volume_twist₂
@[simp] alias fgx485_2 := tw_zero
@[simp] alias fgx485_3 := tw_tw

variable {α : Type*} [Lattice α] [Building α] {X Y Z X' Y' : α} {a b : ℝ}

def twIso (a : ℝ) : α ≃o α :=
  Equiv.toOrderIso ⟨tw a, tw (-a), fun _ => by simp, fun _ => by simp⟩ (fun _ _ => tw_mono le_rfl) fun _ _ => tw_mono le_rfl

theorem tw_sup (a : ℝ) (X Y : α) : tw a (X ⊔ Y) = tw a X ⊔ tw a Y := (twIso a).map_sup X Y
theorem tw_inf (a : ℝ) (X Y : α) : tw a (X ⊓ Y) = tw a X ⊓ tw a Y := (twIso a).map_inf X Y
theorem tw_anti (X : α) (h : b ≤ a) : tw a X ≤ tw b X := tw_mono h le_rfl
theorem tw_le (X : α) (h : 0 ≤ a) : tw a X ≤ X := by simpa using tw_anti X h
theorem le_tw (X : α) (h : a ≤ 0) : X ≤ tw a X := by simpa using tw_anti X h
theorem latticeVolume_add_le_of_le_sup_inf (X Y : α) (h : X' ≤ X ⊔ Y) (h' : Y' ≤ X ⊓ Y) : vl X' + vl Y' ≤ vl X + vl Y := by
  linarith [volume_mono₂ h, volume_mono₂ h', volume_modular X Y]

def ex (X Y : α) : ℝ := vl (X ⊔ Y) - vl Y

def gap (X Y : α) : ℝ := ex X Y + ex Y X

theorem ex_eq (X Y : α) : ex X Y = vl X - vl (X ⊓ Y) := by unfold ex; linarith [volume_modular X Y]
theorem ex_swap (X Y : α) : ex Y X = ex X Y + vl Y - vl X := by simp [ex, sup_comm]
theorem ex_nonneg (X Y : α) : 0 ≤ ex X Y := sub_nonneg.2 (volume_mono₂ le_sup_right)
theorem ex_of_le (h : X ≤ Y) : ex X Y = 0 := by simp [ex, h]
theorem gap_nonneg (X Y : α) : 0 ≤ gap X Y := add_nonneg (ex_nonneg ..) (ex_nonneg ..)
@[simp] theorem ex_tw (a : ℝ) (X Y : α) : ex (tw a X) (tw a Y) = ex X Y := by simp [ex, ← tw_sup]
theorem ex_tw_right (a : ℝ) (X Y : α) : ex X (tw a Y) = ex (tw (-a) X) Y := by rw [← ex_tw (-a)]; simp

theorem ex_triangle (X Y Z : α) : ex X Z ≤ ex X Y + ex Y Z := by
  unfold ex; linarith [latticeVolume_add_le_of_le_sup_inf (X ⊔ Y) (Y ⊔ Z) (X' := X ⊔ Z) (Y' := Y) (by order) (by order)]

theorem ex_mono (h : X ≤ X') (h' : Y' ≤ Y) : ex X Y ≤ ex X' Y' := by
  linarith [ex_triangle X X' Y, ex_triangle X' Y' Y, ex_of_le h, ex_of_le h']

theorem ex_sup (X Y X' Y' : α) : ex (X ⊔ Y) (X' ⊔ Y') ≤ ex X X' + ex Y Y' := by
  unfold ex
  linarith [latticeVolume_add_le_of_le_sup_inf (X ⊔ X') (X' ⊔ Y') (X' := X ⊔ X' ⊔ Y') (Y' := X') (by order) (by order),
    latticeVolume_add_le_of_le_sup_inf (X ⊔ X' ⊔ Y') (Y ⊔ Y') (X' := X ⊔ Y ⊔ (X' ⊔ Y')) (Y' := Y') (by order) (by order)]

theorem ex_inf (X Y X' Y' : α) : ex (X ⊓ Y) (X' ⊓ Y') ≤ ex X X' + ex Y Y' := by
  have h1 := ex_mono (inf_le_left : X ⊓ Y ≤ X) (le_refl X')
  have h2 := ex_mono (by order : X ⊓ Y ⊓ X' ≤ Y) (le_refl Y')
  simp only [ex_eq, ← inf_assoc] at *; linarith

theorem abs_vl_sub_le_gap (X Y : α) : |vl X - vl Y| ≤ gap X Y := by
  rw [abs_le, gap]; constructor <;> linarith [ex_swap X Y, ex_nonneg X Y, ex_nonneg Y X]

theorem convex_ex (X M : α) : ConvexOn ℝ univ fun b => ex (tw (-b) X) M := by
  refine convex_of_increments (fun a b h => ex_mono (tw_anti _ (by linarith)) le_rfl) fun a b e h he => ?_
  have h1 := tw_le M he; have h2 := tw_anti X (neg_le_neg h)
  have k c : ex (tw (-(c + e)) X) M = ex (tw (-c) X) (tw e M) := by rw [ex_tw_right]; simp
  rw [k, k]; unfold ex
  linarith [latticeVolume_add_le_of_le_sup_inf (tw (-b) X ⊔ tw e M) (tw (-a) X ⊔ M) (X' := tw (-b) X ⊔ M) (Y' := tw (-a) X ⊔ tw e M) (by order) (by order)]

theorem continuous_ex (X M : α) {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun a => ex (tw (f a) X) M := by
  simpa [Function.comp_def] using (continuousOn_univ.1 ((convex_ex X M).continuousOn isOpen_univ)).comp hf.neg

def IsMid (A B M : α) : Prop := ∀ a, ex (tw a A) M + ex (tw a M) B ≤ ex (tw (2 * a) A) B

theorem ex_two_le (A B M : α) (a : ℝ) : ex (tw (2 * a) A) B ≤ ex (tw a A) M + ex (tw a M) B := by
  rw [two_mul, ← tw_tw, ← ex_tw a _ M]; exact ex_triangle ..

theorem mid_defect (A B M : α) (a : ℝ) : ex (tw a A) M + ex (tw a M) B - ex (tw (2 * a) A) B =
    vl M + vl (tw a A ⊓ tw (-a) B) - vl (tw a A ⊓ M) - vl (tw (-a) B ⊓ M) := by
  rw [two_mul, ← tw_tw, ← ex_tw (-a) _ B, ← ex_tw (-a) _ B]; simp [ex_eq, inf_comm M]; ring

def mid (A B : α) : ℕ → α
  | 0 => A ⊓ B
  | n + 1 => mid A B n ⊔ tw (Denumerable.ofNat ℚ n) A ⊓ tw (-Denumerable.ofNat ℚ n) B

theorem mid_mono (A B : α) : Monotone (mid A B) := monotone_nat_of_le_succ fun _ => le_sup_left

theorem mid_le {A B : α} {n : ℕ} (h : ∀ c, tw c A ⊓ tw (-c) B ≤ mid A B n → tw c A ⊓ tw (-c) B ≤ X) : mid A B n ≤ X := by
  induction n with
  | zero => simpa [mid] using h 0
  | succ n ih => exact sup_le (ih fun c l => h c (l.trans le_sup_left)) (h _ le_sup_right)

theorem mid_split (A B : α) (n : ℕ) (a : ℝ) : mid A B n ≤ tw a A ⊓ mid A B n ⊔ tw (-a) B ⊓ mid A B n :=
  mid_le fun c l => (le_total a c).elim (fun h => le_sup_of_le_left (le_inf (inf_le_left.trans (tw_anti A h)) l))
    fun h => le_sup_of_le_right (le_inf (inf_le_right.trans (tw_anti B (neg_le_neg h))) l)

theorem ex_mid (A B A' B' : α) (n : ℕ) : ex (mid A B n) (mid A' B' n) ≤ (n + 1) * ex A A' + (n + 1) * ex B B' := by
  induction n with
  | zero => simpa [mid] using ex_inf ..
  | succ n ih => refine (ex_sup ..).trans ((add_le_add ih (ex_inf ..)).trans ?_); simp; linarith

def 𝒩 : Ultrafilter ℕ := .of atTop

theorem 𝒩_le : (𝒩 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

def Vanishes (G : ℕ → ℕ → ℝ) : Prop := Tendsto (fun p : ℕ × ℕ => G p.1 p.2) ((𝒩 : Filter ℕ).curry 𝒩) (𝓝 0)

theorem Vanishes.add {G H : ℕ → ℕ → ℝ} (h : Vanishes G) (h' : Vanishes H) : Vanishes fun n m => G n m + H n m := by
  simpa [Vanishes] using Tendsto.add h h'

theorem Vanishes.of_le {G H : ℕ → ℕ → ℝ} (h : Vanishes G) (h0 : ∀ n m, 0 ≤ H n m) (l : ∀ n m, H n m ≤ G n m) : Vanishes H :=
  squeeze_zero (fun _ => h0 _ _) (fun _ => l _ _) h

theorem Vanishes.small {G : ℕ → ℕ → ℝ} (h : Vanishes G) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in 𝒩, ∀ᶠ m in 𝒩, G n m < δ :=
  eventually_curry_iff.1 (Tendsto.eventually_lt_const hδ h)

theorem tendsto_ultra {I : Type*} {U : Ultrafilter I} {f : I → ℝ} (a b : ℝ) (h : ∀ᶠ i in U, f i ∈ Icc a b) :
    Tendsto f U (𝓝 (limUnder U f)) :=
  tendsto_nhds_limUnder <| (isCompact_Icc.ultrafilter_le_nhds (U.map f) (le_principal_iff.2 h)).imp fun _ h => h.2

theorem Vanishes.tendsto {G : ℕ → ℕ → ℝ} (h : Vanishes G) {f : ℕ → ℝ} (l : ∀ n m, |f n - f m| ≤ G n m) :
    Tendsto f 𝒩 (𝓝 (limUnder 𝒩 f)) := by
  obtain ⟨n, hn⟩ := (h.small one_pos).exists
  exact tendsto_ultra (f n - 1) (f n + 1) (hn.mono fun m h => by constructor <;> linarith [abs_le.1 (l n m)])

structure IsCau (X : ℕ → α) : Prop where
  out : Vanishes fun n m => gap (X n) (X m)

theorem IsCau.op {f : α → α → α} (l : ∀ X Y X' Y', ex (f X Y) (f X' Y') ≤ ex X X' + ex Y Y') {X Y : ℕ → α} (h : IsCau X) (h' : IsCau Y) :
    IsCau fun n => f (X n) (Y n) := by
  constructor
  refine (h.out.add h'.out).of_le (fun n m => gap_nonneg _ _) fun n m => ?_
  unfold gap; linarith [l (X n) (Y n) (X m) (Y m), l (X m) (Y m) (X n) (Y n)]

variable (α) in
def Lim : Sublattice (ℕ → α) := ⟨{X | IsCau X}, fun _ h _ h' => IsCau.op ex_sup h h', fun _ h _ h' => IsCau.op ex_inf h h'⟩

theorem Lim.cauchy (X : Lim α) : Vanishes fun n m => gap (X.1 n) (X.1 m) := IsCau.out X.2

private theorem tendsto_aux (X : Lim α) : Tendsto (fun n => vl (X.1 n)) 𝒩 (𝓝 (limUnder 𝒩 fun n => vl (X.1 n))) :=
  (Lim.cauchy X).tendsto fun _ _ => abs_vl_sub_le_gap ..

private theorem lim_volume_mono (X Y : Lim α) (h : X ≤ Y) :
    limUnder 𝒩 (fun n => vl (X.1 n)) ≤ limUnder 𝒩 (fun n => vl (Y.1 n)) :=
  le_of_tendsto_of_tendsto' (b := (𝒩 : Filter ℕ))
    (f := fun n => vl (X.1 n)) (g := fun n => vl (Y.1 n))
    (tendsto_aux X) (tendsto_aux Y)
    (fun n => Building.volume_mono₂ (α := α) (X := X.1 n) (Y := Y.1 n) (h n))

private theorem lim_volume_modular (X Y : Lim α) :
    limUnder 𝒩 (fun n => vl ((X ⊔ Y).1 n)) + limUnder 𝒩 (fun n => vl ((X ⊓ Y).1 n)) =
      limUnder 𝒩 (fun n => vl (X.1 n)) + limUnder 𝒩 (fun n => vl (Y.1 n)) :=
  tendsto_nhds_unique (((tendsto_aux (X ⊔ Y)).add (tendsto_aux (X ⊓ Y))).congr
      fun n => Building.volume_modular (X.1 n) (Y.1 n))
    ((tendsto_aux X).add (tendsto_aux Y))

instance : Building (Lim α) where
  vl X := limUnder 𝒩 fun n => vl (X.1 n)
  tw a X := ⟨fun n => tw a (X.1 n), IsCau.mk (by simpa [gap] using Lim.cauchy X)⟩
  volume_mono₂ {X Y} h := lim_volume_mono X Y h
  volume_modular X Y := lim_volume_modular X Y
  volume_twist₂ a X := by simpa using ((tendsto_aux X).sub_const a).limUnder_eq
  tw_zero _ := by simp
  tw_tw _ _ _ := by simp
  tw_mono h l n := tw_mono h (l n)

@[simp] theorem Lim.tw_apply (a : ℝ) (X : Lim α) (n : ℕ) : (tw a X).1 n = tw a (X.1 n) := rfl
theorem tendsto_volume₂ (X : Lim α) : Tendsto (fun n => vl (X.1 n)) 𝒩 (𝓝 (vl X)) := tendsto_aux X
theorem tendsto_ex (X Y : Lim α) : Tendsto (fun n => ex (X.1 n) (Y.1 n)) 𝒩 (𝓝 (ex X Y)) := (tendsto_volume₂ (X ⊔ Y)).sub (tendsto_volume₂ Y)

theorem exists_mid (A B : Lim α) (hA : Vanishes fun n m => (n + 1) * ex (A.1 n) (A.1 m))
    (hB : Vanishes fun n m => (n + 1) * ex (B.1 n) (B.1 m)) : ∃ M : Lim α, IsMid A B M ∧ ∀ n, M.1 n = mid (A.1 n) (B.1 n) n := by
  let M n := mid (A.1 n) (B.1 n) n
  have h1 : Vanishes fun n m => ex (M n) (M m) := by
    refine squeeze_zero' (.of_forall fun _ => ex_nonneg ..) (eventually_curry_iff.2 (.of_forall fun n => ?_)) (hA.add hB)
    filter_upwards [𝒩_le (eventually_ge_atTop n)] with m h using (ex_mono le_rfl (mid_mono _ _ h)).trans (ex_mid ..)
  have h2 : Tendsto (fun n => vl (M n)) 𝒩 _ := tendsto_ultra (vl (A ⊓ B) - 1) (vl (A ⊔ B) + 1) <| by
    filter_upwards [(tendsto_volume₂ (A ⊓ B)).eventually_const_le (sub_one_lt _), (tendsto_volume₂ (A ⊔ B)).eventually_le_const (lt_add_one _)] with n h h'
    refine ⟨h.trans (volume_mono₂ (mid_mono _ _ n.zero_le)), (volume_mono₂ ((mid_split _ _ n 0).trans ?_)).trans h'⟩
    exact sup_le_sup (by simp) (by simp)
  have h3 : Vanishes fun n m => gap (M n) (M m) := by
    have t1 : Tendsto Prod.fst ((𝒩 : Filter ℕ).curry (𝒩 : Filter ℕ)) 𝒩 := tendsto_fst.mono_left curry_le_prod
    have t2 : Tendsto Prod.snd ((𝒩 : Filter ℕ).curry (𝒩 : Filter ℕ)) 𝒩 := tendsto_snd.mono_left curry_le_prod
    refine h1.add ?_
    simpa [← ex_swap, Vanishes] using (Tendsto.add h1 (h2.comp t2)).sub (h2.comp t1)
  refine ⟨⟨M, IsCau.mk h3⟩, fun a => ?_, fun _ => rfl⟩
  refine Rat.denseRange_cast.induction_on a (isClosed_le (by (have fRule := @continuous_ex; fun_prop)) (by (have fRule := @continuous_ex; fun_prop))) fun q => ?_
  refine le_of_tendsto_of_tendsto ((tendsto_ex ..).add (tendsto_ex ..)) (tendsto_ex ..) ?_
  obtain ⟨k, rfl⟩ : ∃ k, Denumerable.ofNat ℚ k = q := ⟨_, Denumerable.ofNat_encode q⟩
  filter_upwards [𝒩_le (eventually_ge_atTop (k + 1))] with n h
  have := le_sup_right.trans (mid_mono (A.1 n) (B.1 n) h)
  simp only [Lim.tw_apply]; rw [← sub_nonpos, mid_defect]
  linarith [latticeVolume_add_le_of_le_sup_inf _ _ (mid_split (A.1 n) (B.1 n) n (Denumerable.ofNat ℚ k)) (le_inf (le_inf inf_le_left this) (le_inf inf_le_right this))]

end GaussianFoundations.Cube.Space
end
end

-- Cube/Volumes/RiemannSums.lean
section
noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Topology MeasureTheory Set

def Under (b g : ℝ → ℝ) : Prop := Antitone g ∧ (∀ a, 0 ≤ g a) ∧ ∀ a, 0 ≤ a → g a ≤ b a

variable {b g : ℝ → ℝ}

theorem Under.mono {b' : ℝ → ℝ} (h : Under b g) (l : ∀ a, 0 ≤ a → b a ≤ b' a) : Under b' g :=
  ⟨h.1, h.2.1, fun a ha => (h.2.2 a ha).trans (l a ha)⟩

theorem Under.integrable (h : Under b g) (hb : IntegrableOn b (Ioi 0)) : IntegrableOn g (Ioi 0) :=
  hb.mono' h.1.measurable.aestronglyMeasurable <| ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => by
    simpa [abs_of_nonneg (h.2.1 a)] using h.2.2 a (le_of_lt ha)

theorem riemann_interval (hg : Antitone g) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    |h * ∑ n ∈ .range N, g (n * h) - ∫ a in 0..N * h, g a| ≤ h * (g 0 - g (N * h)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have l : (N : ℝ) * h ≤ (N + 1) * h := by linarith
    have a := intervalIntegral.integral_mono_on (μ := volume) l hg.intervalIntegrable intervalIntegrable_const
      fun _ hx => hg hx.1
    have b := intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const hg.intervalIntegrable
      fun _ hx => hg hx.2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at a b
    rw [Finset.sum_range_succ, Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals (b := N * h)
      hg.intervalIntegrable hg.intervalIntegrable]
    rw [abs_le] at *; constructor <;> linarith [ih.1, ih.2]

theorem Under.riemann (H : Under b g) (hb : IntegrableOn b (Ioi 0)) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    |h * ∑ n ∈ .range N, g (n * h) - ∫ a in Ioi 0, g a| ≤ h * b 0 + ∫ a in Ioi (N * h), b a := by
  have T : 0 ≤ N * h := by positivity
  have i := (H.integrable hb).mono_set (Ioi_subset_Ioi T)
  have h1 := setIntegral_mono_on i (hb.mono_set (Ioi_subset_Ioi T)) measurableSet_Ioi
    fun a ha => H.2.2 a (T.trans (le_of_lt ha))
  have h2 : 0 ≤ ∫ a in Ioi (N * h), g a := integral_nonneg H.2.1
  have h3 := (riemann_interval H.1 hh N).trans
    (mul_le_mul_of_nonneg_left ((sub_le_self _ (H.2.1 _)).trans (H.2.2 0 le_rfl)) hh)
  rw [← intervalIntegral.integral_interval_add_Ioi (H.integrable hb) i]
  rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2]

theorem exists_riemann (hb : IntegrableOn b (Ioi 0)) {η : ℝ} (hη : 0 < η) : ∃ h > 0, ∃ N : ℕ, ∀ g, Under b g →
    |h * ∑ n : Fin N, g (n * h) - ∫ a in Ioi 0, g a| < η := by
  obtain ⟨h, hh, l⟩ := exists_pos_mul_lt (half_pos hη) (b 0)
  obtain ⟨N, hN⟩ := ((tendsto_integral_Ioi_zero (f := b) (μ := volume)
    (tendsto_natCast_atTop_atTop.atTop_mul_const hh)).eventually_lt_const (half_pos hη)).exists
  refine ⟨h, hh, N, fun g H => ?_⟩
  rw [Fin.sum_univ_eq_sum_range fun n => g (n * h)]
  linarith [H.riemann hb hh.le N]

theorem isClosed_under : IsClosed {g | Under b g} := by
  simp only [Under, ofPred_and, ofPred_forall]
  exact isClosed_antitone.inter <| (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter <|
    isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_le (continuous_apply a) continuous_const

theorem continuousOn_integral (hb : IntegrableOn b (Ioi 0)) :
    ContinuousOn (fun g : ℝ → ℝ => ∫ a in Ioi 0, g a) {g | Under b g} := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨η, hη, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨h, -, N, H⟩ := exists_riemann hb hη
  exact ⟨fun g => h * ∑ n : Fin N, g (n * h), by fun_prop, fun g hg => hu (by rw [dist_comm]; exact H g hg)⟩

end GaussianFoundations.Cube.CubeVolumes
end
end

-- PlanarCrossing/SortingNetworks/BatcherBitonic.lean
section
namespace GaussianFoundations.Seed.Sorting

open Finset

def pick (d : Bool) (x y : ℕ) : ℕ := if d then max x y else min x y

def layer (j k : ℕ) (f : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p.testBit j then pick (!(p - 2 ^ j).testBit k) (f (p - 2 ^ j)) (f p) else pick (p.testBit k) (f p) (f (p + 2 ^ j))

variable {H j k p : ℕ} {f g : ℕ → ℕ}

lemma testBit_up : (p + 2 ^ j).testBit j = !p.testBit j := by rw [add_comm, Nat.testBit_two_pow_add_eq]

lemma exists_down (h : p.testBit j = true) : ∃ q, q.testBit j = false ∧ p = q + 2 ^ j := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.ge_two_pow_of_testBit h)
  exact ⟨q, by simpa [testBit_up] using h, rfl⟩

lemma up_lt (hj : j < H) (hp : p < 2 ^ H) (h : p.testBit j = false) : p + 2 ^ j < 2 ^ H := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show 2 ^ (j + e + 1) = 2 * 2 ^ e * 2 ^ j by ring, ← Nat.div_lt_iff_lt_mul (by positivity)] at hp ⊢
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h
  rw [Nat.add_div_right _ (by positivity)]
  omega

lemma layer_low (h : p.testBit j = false) : layer j k f p = pick (p.testBit k) (f p) (f (p + 2 ^ j)) := by
  simp [layer, h]

lemma layer_high (h : p.testBit j = false) : layer j k f (p + 2 ^ j) = pick (!p.testBit k) (f p) (f (p + 2 ^ j)) := by
  simp [layer, testBit_up, h]

lemma layer_lt {m : ℕ} (h : ∀ p, f p < m) : layer j k f p < m := by
  unfold layer pick; split_ifs <;> simp [h]

def Step (H j k : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ p < 2 ^ H, p.testBit j = false →
    g p = pick (p.testBit k) (f p) (f (p + 2 ^ j)) ∧ g (p + 2 ^ j) = pick (!p.testBit k) (f p) (f (p + 2 ^ j))

lemma step_iff (hj : j < H) {f' : ℕ → ℕ} (hf : ∀ p < 2 ^ H, f p = f' p) :
    Step H j k f g ↔ ∀ p < 2 ^ H, g p = layer j k f' p := by
  constructor
  · intro h p hp
    cases hb : p.testBit j
    · rw [layer_low hb, (h p hp hb).1, hf p hp, hf _ (up_lt hj hp hb)]
    · obtain ⟨q, hq, rfl⟩ := exists_down hb
      have := Nat.lt_of_add_right_lt hp
      rw [layer_high hq, (h q this hq).2, hf q this, hf _ hp]
  · intro h p hp hb
    have := up_lt hj hp hb
    rw [h p hp, h _ this, hf p hp, hf _ this]
    exact ⟨layer_low hb, layer_high hb⟩

def bag (N : ℕ) (f : ℕ → ℕ) : Multiset ℕ := ∑ p ∈ range N, {f p}

lemma bag_eq_pairs (hj : j < H) (f : ℕ → ℕ) :
    bag (2 ^ H) f = ∑ p ∈ range (2 ^ H) with p.testBit j = false, ({f p} + {f (p + 2 ^ j)}) := by
  rw [bag, ← sum_filter_add_sum_filter_not _ fun p => p.testBit j = false, sum_add_distrib]
  congr 1
  symm
  refine sum_bij (fun p _ => p + 2 ^ j) ?_ (by simp) ?_ (by simp)
  · simp only [mem_filter, mem_range]
    exact fun p hp => ⟨up_lt hj hp.1 hp.2, by simp [testBit_up, hp.2]⟩
  · simp only [mem_filter, mem_range, Bool.not_eq_false]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := exists_down hp.2
    exact ⟨q, ⟨Nat.lt_of_add_right_lt hp.1, hq⟩, rfl⟩

lemma bag_layer (hj : j < H) : bag (2 ^ H) (layer j k f) = bag (2 ^ H) f := by
  rw [bag_eq_pairs hj, bag_eq_pairs hj]
  refine sum_congr rfl fun p hp => ?_
  have hb := (mem_filter.1 hp).2
  rw [layer_low hb, layer_high hb]
  rcases le_total (f p) (f (p + 2 ^ j)) with h | h <;> cases p.testBit k <;>
    simp [pick, h, -Multiset.singleton_add] <;> exact add_comm _ _

def Bitonic (n : ℕ) (S : ℕ → Prop) : Prop :=
  ∃ l r, (∀ i < n, S i ↔ l ≤ i ∧ i < r) ∨ ∀ i < n, S i ↔ i < l ∨ r ≤ i

lemma Bitonic.halve {n : ℕ} {S A B : ℕ → Prop} (h : Bitonic (n * 2) S) (hA : ∀ i < n, A i ↔ S i ∧ S (i + n))
    (hB : ∀ i < n, B i ↔ S i ∨ S (i + n)) : Bitonic n A ∧ Bitonic n B ∧ ∀ i < n, ∀ i' < n, A i → B i' := by
  obtain ⟨l, r, h | h⟩ := h
  all_goals
    replace hA := fun i hi => (hA i hi).trans (and_congr (h i (by omega)) (h (i + n) (by omega)))
    replace hB := fun i hi => (hB i hi).trans (or_congr (h i (by omega)) (h (i + n) (by omega)))
    refine ⟨?_, ?_, fun i hi i' hi' => by rw [hA i hi, hB i' hi']; omega⟩
  · exact ⟨l, r - n, .inl fun i hi => by rw [hA i hi]; omega⟩
  · by_cases r ≤ n
    · exact ⟨l, r, .inl fun i hi => by rw [hB i hi]; omega⟩
    by_cases n ≤ l
    · exact ⟨l - n, r - n, .inl fun i hi => by rw [hB i hi]; omega⟩
    · exact ⟨r - n, l, .inr fun i hi => by rw [hB i hi]; omega⟩
  · by_cases r ≤ n
    · exact ⟨l, r, .inr fun i hi => by rw [hA i hi]; omega⟩
    by_cases n ≤ l
    · exact ⟨l - n, r - n, .inr fun i hi => by rw [hA i hi]; omega⟩
    · exact ⟨r - n, l, .inl fun i hi => by rw [hA i hi]; omega⟩
  · exact ⟨l, r - n, .inr fun i hi => by rw [hB i hi]; omega⟩

def Rising (n : ℕ) (S : ℕ → Prop) : Prop := ∀ i i', i ≤ i' → i' < n → S i → S i'

lemma Rising.exists {n : ℕ} {S : ℕ → Prop} (h : Rising n S) : ∃ m ≤ n, ∀ i < n, S i ↔ m ≤ i := by
  classical
  have e : ∃ m, m = n ∨ S m := ⟨n, .inl rfl⟩
  refine ⟨Nat.find e, Nat.find_le (.inl rfl), fun i hi => ⟨fun hS => Nat.find_le (.inr hS), fun hm => ?_⟩⟩
  exact h _ _ hm hi ((Nat.find_spec e).resolve_left (by omega))

def Beyond (c : ℕ) (d : Bool) (x : ℕ) : Prop := if d then x < c else c ≤ x

def run (l : List (ℕ × ℕ)) (f : ℕ → ℕ) : ℕ → ℕ := l.foldl (fun f q => layer q.1 q.2 f) f

def merger (k : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 => (j, k) :: merger k j

lemma testBit_block {i u : ℕ} (hi : i < 2 ^ j) : (2 ^ j * u + i).testBit j = decide (u % 2 = 1) := by
  simp [Nat.testBit_two_pow_mul_add _ hi]

lemma run_merger (c : ℕ) (d : Bool) (u : ℕ) (hd : ∀ i < 2 ^ j, (2 ^ j * u + i).testBit k = d)
    (h : Bitonic (2 ^ j) fun i => Beyond c d (f (2 ^ j * u + i))) :
    (Rising (2 ^ j) fun i => Beyond c d (run (merger k j) f (2 ^ j * u + i))) ∧
      ∀ i < 2 ^ j, ∃ i' < 2 ^ j, Beyond c d (run (merger k j) f (2 ^ j * u + i)) ↔ Beyond c d (f (2 ^ j * u + i')) := by
  induction j generalizing f u with
  | zero => exact ⟨fun i i' _ _ h => by rwa [show i' = i by omega], fun i hi => ⟨i, hi, .rfl⟩⟩
  | succ j ih =>
    have e0 (i) : 2 ^ (j + 1) * u + i = 2 ^ j * (2 * u) + i := by ring
    have e1 (i) : 2 ^ j * (2 * u + 1) + i = 2 ^ j * (2 * u) + (i + 2 ^ j) := by ring
    simp only [e0] at hd h ⊢
    rw [pow_succ] at hd h ⊢
    have hb (i) (hi : i < 2 ^ j) : (2 ^ j * (2 * u) + i).testBit j = false := by simp [testBit_block hi]
    set a := 2 ^ j * (2 * u)
    have hA : ∀ i < 2 ^ j, Beyond c d (layer j k f (a + i)) ↔
        Beyond c d (f (a + i)) ∧ Beyond c d (f (a + (i + 2 ^ j))) := fun i hi => by
      rw [layer_low (hb i hi), hd i (by omega), add_assoc]; cases d <;> simp [Beyond, pick]
    have hB : ∀ i < 2 ^ j, Beyond c d (layer j k f (a + (i + 2 ^ j))) ↔
        Beyond c d (f (a + i)) ∨ Beyond c d (f (a + (i + 2 ^ j))) := fun i hi => by
      rw [← add_assoc, layer_high (hb i hi), hd i (by omega)]; cases d <;> simp [Beyond, pick]
    obtain ⟨bA, bB, hAB⟩ := h.halve hA hB
    obtain ⟨rA, vA⟩ := ih (f := layer j k f) (2 * u) (fun i hi => hd i (by omega)) bA
    have := ih (f := layer j k f) (2 * u + 1)
    simp only [e1] at this
    obtain ⟨rB, vB⟩ := this (fun i hi => hd _ (by omega)) bB
    have cs (i) (hi : i < 2 ^ j * 2) : i < 2 ^ j ∨ ∃ q < 2 ^ j, i = q + 2 ^ j :=
      (lt_or_ge _ _).imp_right fun _ => ⟨i - 2 ^ j, by omega, by omega⟩
    rw [show run (merger k (j + 1)) f = run (merger k j) (layer j k f) from rfl]
    constructor
    · intro i i' le lt hi
      obtain lt' | ⟨q', hq', rfl⟩ := cs i' lt
      · exact rA i i' le lt' hi
      obtain lt' | ⟨q, hq, rfl⟩ := cs i (by omega)
      · obtain ⟨x, hx, ex⟩ := vA i lt'
        obtain ⟨y, hy, ey⟩ := vB q' hq'
        exact ey.2 (hAB x hx y hy (ex.1 hi))
      · exact rB q q' (by omega) hq' hi
    · intro i lt
      obtain lt' | ⟨q, hq, rfl⟩ := cs i lt
      · obtain ⟨x, hx, ex⟩ := vA i lt'
        by_cases hc : Beyond c d (f (a + x))
        · exact ⟨x + 2 ^ j, by omega, ex.trans ((hA x hx).trans (by simp [hc]))⟩
        · exact ⟨x, by omega, ex.trans ((hA x hx).trans (by simp [hc]))⟩
      · obtain ⟨x, hx, ex⟩ := vB q hq
        by_cases hc : Beyond c d (f (a + x))
        · exact ⟨x, by omega, ex.trans ((hB x hx).trans (by simp [hc]))⟩
        · exact ⟨x + 2 ^ j, by omega, ex.trans ((hB x hx).trans (by simp [hc]))⟩

def sorter : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 => sorter k ++ merger (k + 1) (k + 1)

lemma run_sorter (c k u : ℕ) (f : ℕ → ℕ) :
    Rising (2 ^ k) fun i => Beyond c (u % 2 = 1) (run (sorter k) f (2 ^ k * u + i)) := by
  induction k generalizing u with
  | zero => exact fun i i' _ _ h => by rwa [show i' = i by omega]
  | succ k ih =>
    rw [show run (sorter (k + 1)) f = run (merger (k + 1) (k + 1)) (run (sorter k) f) from List.foldl_append]
    refine (run_merger c _ u (fun i hi => testBit_block hi) ?_).1
    obtain ⟨l, hl, h0⟩ := (ih (2 * u)).exists
    obtain ⟨r, hr, h1⟩ := (ih (2 * u + 1)).exists
    simp [Beyond] at h0 h1
    have key : ∀ i < 2 ^ (k + 1), c ≤ run (sorter k) f (2 ^ (k + 1) * u + i) ↔ l ≤ i ∧ i < 2 ^ k + r := by
      intro i hi
      obtain lt | le := lt_or_ge i (2 ^ k)
      · rw [pow_succ, mul_assoc, h0 i lt]; omega
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le le
        rw [show 2 ^ (k + 1) * u + (2 ^ k + q) = 2 ^ k * (2 * u + 1) + q by ring, ← not_lt, h1 q (by omega)]; omega
    refine ⟨l, 2 ^ k + r, ?_⟩
    by_cases hu : u % 2 = 1
    · exact .inr fun i hi => by have := key i hi; simp [Beyond, hu]; omega
    · exact .inl fun i hi => by simpa only [Beyond, hu, decide_false, Bool.false_eq_true, ite_false] using key i hi

lemma sorter_mono {q : ℕ} (le : p ≤ q) (lt : q < 2 ^ H) : run (sorter H) f p ≤ run (sorter H) f q := by
  simpa [Beyond] using run_sorter (run (sorter H) f p) H 0 f p q le lt

lemma mem_merger {q : ℕ × ℕ} (h : q ∈ merger k j) : q.1 < j ∧ q.2 = k := by
  induction j <;> grind [merger]

lemma mem_sorter {q : ℕ × ℕ} (h : q ∈ sorter H) : q.1 < H ∧ q.2 ≤ H := by
  induction H with
  | zero => cases h
  | succ H ih => rcases List.mem_append.1 h with h | h <;> [have := ih h; have := mem_merger h] <;> omega

lemma length_merger : (merger k j).length = j := by induction j <;> simp [merger, *]

lemma length_sorter : (sorter H).length ≤ H ^ 2 := by
  induction H with
  | zero => rfl
  | succ H ih => rw [sorter, List.length_append, length_merger]; nlinarith

lemma bag_run {l : List (ℕ × ℕ)} (h : ∀ q ∈ l, q.1 < H) : bag (2 ^ H) (run l f) = bag (2 ^ H) f := by
  induction l generalizing f with
  | nil => rfl
  | cons q l ih => rw [List.forall_mem_cons] at h; exact (ih h.2).trans (bag_layer h.1)

lemma bag_eq_list (N : ℕ) (f : ℕ → ℕ) : bag N f = ((List.range N).map f : List ℕ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [bag, sum_range_succ, ← bag, ih, List.range_succ, List.map_append]; rfl

theorem bag_eq_iff : bag (2 ^ H) f = bag (2 ^ H) g ↔ ∀ p < 2 ^ H, run (sorter H) f p = run (sorter H) g p := by
  rw [← bag_run (f := f) fun _ h => (mem_sorter h).1, ← bag_run (f := g) fun _ h => (mem_sorter h).1]
  refine ⟨fun h => ?_, fun h => sum_congr rfl fun p hp => by rw [h p (mem_range.1 hp)]⟩
  rw [bag_eq_list, bag_eq_list, Multiset.coe_eq_coe] at h
  have s (f) : ((List.range (2 ^ H)).map (run (sorter H) f)).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (List.pairwise_le_range.imp_of_mem fun _ hq le => sorter_mono le (List.mem_range.1 hq))
  simpa using h.eq_of_pairwise' (s f) (s g)

end GaussianFoundations.Seed.Sorting
end

-- Zeros/EulerProduct/ProductOverZeros.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.LFun
open Complex Filter Topology Set Metric ComplexConjugate

structure Sparse (n : ℝ → ℂ) : Prop where
  finite (T : ℝ) : {γ | |γ| ≤ T ∧ n γ ≠ 0}.Finite
  summable : Summable fun γ => ‖n γ‖ / (1 + γ ^ 2)

def Small (F : ℝ → ℂ → ℂ) : Prop :=
  ∀ R ≥ (1 : ℝ), ∃ C, ∀ γ : ℝ, 2 * R < |γ| → ∀ u : ℂ, ‖u‖ < R →
    DifferentiableAt ℂ (F γ) u ∧ ‖F γ u‖ ≤ C / γ ^ 2

variable {n : ℝ → ℂ} {F : ℝ → ℂ → ℂ} {u : ℂ} {γ : ℝ}

theorem Sparse.split (hn : Sparse n) (hF : Small F) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (s : Finset ℝ) (g : ℂ → ℂ), (∀ γ ∉ s, n γ = 0 ∨ 2 * R < |γ|) ∧ DifferentiableOn ℂ g (ball 0 R) ∧
      ∀ u ∈ ball 0 R, HasSum (fun γ : {γ // γ ∉ s} => n γ * F γ u) (g u) ∧
        HasSum (fun γ : {γ // γ ∉ s} => n γ * deriv (F γ) u) (deriv g u) := by
  obtain ⟨C, hC⟩ := hF R hR
  set s := (hn.finite (2 * R)).toFinset
  have hs : ∀ γ ∉ s, n γ = 0 ∨ 2 * R < |γ| := by intro γ h; contrapose! h; simp [s, h]
  have hu := (hn.summable.mul_right (2 * |C|)).subtype (fun γ => γ ∉ s)
  have hd (γ : {γ // γ ∉ s}) : DifferentiableOn ℂ (fun u => n γ * F γ u) (ball 0 R) := by
    rcases hs γ γ.2 with h | h
    · simp [h]
    · exact fun u hu => ((hC γ h u (by simpa using hu)).1.const_mul _).differentiableWithinAt
  have hb (γ : {γ // γ ∉ s}) (u) (hu : u ∈ ball 0 R) : ‖n γ * F γ u‖ ≤ ‖n γ‖ / (1 + γ.1 ^ 2) * (2 * |C|) := by
    rcases hs γ γ.2 with h | h
    · simp [h]
    · have h1 : 1 ≤ γ.1 ^ 2 := by rw [← sq_abs]; nlinarith
      rw [div_mul_eq_mul_div, mul_div_assoc]
      refine norm_mul_le_of_le le_rfl ((hC γ h u (by simpa using hu)).2.trans ?_)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [le_abs_self C, abs_nonneg C]
  refine ⟨s, _, hs, differentiableOn_tsum_of_summable_norm hu hd isOpen_ball hb, fun u h => ⟨?_, ?_⟩⟩
  · exact (hu.of_norm_bounded (hb · u h)).hasSum
  · exact (hasSum_deriv_of_summable_norm hu hd isOpen_ball hb h).congr_fun fun γ => (deriv_const_mul_field _).symm

theorem ball_mem (u : ℂ) : ball 0 (‖u‖ + 1) ∈ 𝓝 u := isOpen_ball.mem_nhds (by simp)

theorem Sparse.summable_mul (hn : Sparse n) (hF : Small F) (u : ℂ) : Summable fun γ => n γ * F γ u := by
  obtain ⟨s, g, -, -, h⟩ := hn.split hF (R := ‖u‖ + 1) (by simp)
  exact (s.hasSum_compl_iff.1 (h u (by simp)).1).summable

theorem Sparse.hasDerivAt (hn : Sparse n) (hF : Small F) {F' : ℝ → ℂ} (hd : ∀ γ, HasDerivAt (F γ) (F' γ) u) :
    HasDerivAt (fun u => ∑' γ, n γ * F γ u) (∑' γ, n γ * F' γ) u := by
  obtain ⟨s, g, -, hg, h⟩ := hn.split hF (R := ‖u‖ + 1) (by simp)
  have h2 := (h u (by simp)).2
  simp only [(hd _).deriv] at h2
  rw [((s.hasSum_compl_iff (f := fun γ => n γ * F' γ)).1 h2).tsum_eq]
  refine ((hg.differentiableAt (ball_mem u)).hasDerivAt.fun_add
    (HasDerivAt.fun_sum fun γ _ => (hd γ).const_mul (n γ))).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem u] with v hv
  exact (s.hasSum_compl_iff.1 (h v hv).1).tsum_eq

def lin (γ : ℝ) (u : ℂ) : ℂ := if γ = 0 then u else 1 - u / γ
def elem (γ : ℝ) (u : ℂ) : ℂ := lin γ u * exp (u / γ)
def logElem (γ : ℝ) (u : ℂ) : ℂ := log (lin γ u) + u / γ
def pole (γ : ℝ) (u : ℂ) : ℂ := (u - γ)⁻¹ + (γ : ℂ)⁻¹

theorem analyticAt_lin : AnalyticAt ℂ (lin γ) u := by unfold lin; split_ifs <;> fun_prop

theorem analyticAt_elem : AnalyticAt ℂ (elem γ) u := by unfold elem; (have fRule := @analyticAt_lin; fun_prop)

theorem lin_mem (h : u.im ≠ 0) : lin γ u ∈ slitPlane := by
  refine .inr ?_; unfold lin; split_ifs with h0 <;> simp [*]

theorem lin_mem' (h : ‖u‖ < |γ|) : lin γ u ∈ slitPlane := by
  have h0 := (norm_nonneg u).trans_lt h
  rw [lin, ite_eq_right (abs_pos.1 h0), sub_eq_add_neg]
  exact mem_slitPlane_of_norm_lt_one (by simpa [div_lt_one h0] using h)

theorem exp_logElem (h : lin γ u ∈ slitPlane) : exp (logElem γ u) = elem γ u := by
  rw [logElem, exp_add, exp_log (slitPlane_ne_zero h), elem]

theorem sub_ne (h : u.im ≠ 0) : u - γ ≠ 0 := fun h0 => h (by simpa using congrArg im h0)

theorem hasDerivAt_logElem (h : u.im ≠ 0) (γ : ℝ) : HasDerivAt (logElem γ) (pole γ u) u := by
  have hm := lin_mem (γ := γ) h
  have hd : HasDerivAt (lin γ) (lin γ u / (u - γ)) u := by
    have := sub_ne (γ := γ) h
    unfold lin; split_ifs with h0
    · exact (hasDerivAt_id' u).congr_deriv (by simp_all)
    · have : (γ : ℂ) ≠ 0 := by exact_mod_cast h0
      exact (((hasDerivAt_id' u).div_const _).const_sub 1).congr_deriv (by field_simp; ring)
  refine ((hd.clog hm).fun_add ((hasDerivAt_id' u).div_const _)).congr_deriv ?_
  rw [div_div_cancel_left' (slitPlane_ne_zero hm), one_div, pole]

theorem norm_logElem_le (h0 : γ ≠ 0) (h : ‖u / γ‖ ≤ 1 / 2) : ‖logElem γ u‖ ≤ ‖u / γ‖ ^ 2 := by
  have := norm_log_one_add_sub_self_le (z := -(u / γ)) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg] at this
  rw [logElem, lin, ite_eq_right h0]
  have h2 : (1 - ‖u / γ‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀] <;> linarith
  grw [this, h2]; simp

theorem small_logElem : Small logElem := by
  refine fun R hR => ⟨R ^ 2, fun γ hγ u hu => ⟨?_, ?_⟩⟩
  · exact (analyticAt_lin.differentiableAt.clog (lin_mem' (by linarith))).fun_add (by fun_prop)
  · have h0 : 0 < |γ| := by linarith
    have e : ‖u / γ‖ = ‖u‖ / |γ| := by simp
    grw [norm_logElem_le (abs_pos.1 h0) (by rw [e, div_le_iff₀ h0]; linarith), e, div_pow, sq_abs, hu]

theorem half_le {R : ℝ} (hγ : 2 * R < |γ|) (hu : ‖u‖ < R) : 0 < |γ| / 2 ∧ |γ| / 2 ≤ ‖u - γ‖ := by
  have := norm_sub_norm_le (γ : ℂ) u
  rw [norm_sub_rev, norm_real, Real.norm_eq_abs] at this
  constructor <;> linarith [norm_nonneg u]

theorem small_pole : Small pole := by
  refine fun R hR => ⟨2 * R, fun γ hγ u hu => ?_⟩
  obtain ⟨h0, h1⟩ := half_le hγ hu
  have h2 : u - γ ≠ 0 := norm_pos_iff.1 (h0.trans_le h1)
  have h3 : 0 < |γ| := by linarith
  have h4 : (γ : ℂ) ≠ 0 := by simpa using h3
  refine ⟨by unfold pole; fun_prop (disch := exact h2), ?_⟩
  rw [show pole γ u = u / ((u - γ) * γ) by unfold pole; field_simp; ring, norm_div, norm_mul, norm_real, Real.norm_eq_abs]
  calc _ ≤ R / (|γ| / 2 * |γ|) := by gcongr
    _ = _ := by rw [← sq_abs γ]; field_simp

theorem small_sq : Small fun γ u => ((u - γ) ^ 2)⁻¹ := by
  refine fun R hR => ⟨4, fun γ hγ u hu => ?_⟩
  obtain ⟨h0, h1⟩ := half_le hγ hu
  have h2 : (u - γ) ^ 2 ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 (h0.trans_le h1))
  refine ⟨by fun_prop (disch := exact h2), ?_⟩
  rw [norm_inv, norm_pow]
  calc _ ≤ ((|γ| / 2) ^ 2)⁻¹ := by gcongr
    _ = _ := by rw [div_pow, sq_abs]; norm_num

def logProd (n : ℝ → ℂ) (u : ℂ) : ℂ := ∑' γ, n γ * logElem γ u
def poles (n : ℝ → ℂ) (u : ℂ) : ℂ := ∑' γ, n γ * pole γ u
def product (n : ℝ → ℤ) (u : ℂ) : ℂ := ∏' γ, elem γ u ^ n γ

theorem Sparse.hasDerivAt_logProd (hn : Sparse n) (h : u.im ≠ 0) : HasDerivAt (logProd n) (poles n u) u :=
  hn.hasDerivAt small_logElem (hasDerivAt_logElem h)

theorem Sparse.hasDerivAt_poles (hn : Sparse n) (h : u.im ≠ 0) :
    HasDerivAt (poles n) (∑' γ, n γ * (-1 / (u - γ) ^ 2)) u :=
  hn.hasDerivAt small_pole fun γ => (((hasDerivAt_id' u).sub_const (γ : ℂ)).fun_inv (sub_ne h)).add_const _

section Integers
variable {n : ℝ → ℤ}

theorem conj_product (n : ℝ → ℤ) (u : ℂ) : conj (product n u) = product n (conj u) := by
  rw [product, Function.LeftInverse.map_tprod _ continuous_conj continuous_conj conj_conj]
  simp [product, elem, lin, apply_ite conj, ← exp_conj]

variable (hn : Sparse fun γ => n γ)
include hn

theorem Sparse.product_eq_exp (h : u.im ≠ 0) : product n u = exp (logProd (fun γ => n γ) u) :=
  ((hn.summable_mul small_logElem u).hasSum.cexp.congr_fun fun γ => by
    simp [exp_int_mul, exp_logElem (lin_mem h)]).tprod_eq

theorem Sparse.product_local (u : ℂ) : ∃ (s : Finset ℝ) (g : ℂ → ℂ), AnalyticAt ℂ g u ∧ (g u ≠ 0 ∧ ∀ γ ∉ s, u = γ → n γ = 0) ∧
    ∀ᶠ v in 𝓝 u, HasProd (fun γ => elem γ v ^ n γ) (g v * ∏ γ ∈ s, elem γ v ^ n γ) := by
  obtain ⟨s, g, hs, hg, h⟩ := hn.split small_logElem (R := ‖u‖ + 1) (by simp)
  refine ⟨s, fun v => exp (g v), (hg.analyticAt (ball_mem u)).cexp, ⟨exp_ne_zero _, fun γ m e =>
    mod_cast (hs γ m).resolve_right (by simp [e]; linarith [abs_nonneg γ])⟩, ?_⟩
  filter_upwards [ball_mem u] with v hv
  refine HasProd.compl_mul (s := s) ((h v hv).1.cexp.congr_fun fun γ => ?_) (s.hasProd fun γ => elem γ v ^ n γ)
  rcases hs γ γ.2 with h | h
  · simp [show n γ = 0 by exact_mod_cast h]
  · have : ‖v‖ < |γ.1| := by linarith [mem_ball_zero_iff.1 hv, norm_nonneg u]
    simp [exp_int_mul, exp_logElem (lin_mem' this)]

theorem Sparse.multipliable (u : ℂ) : Multipliable fun γ => elem γ u ^ n γ := by
  obtain ⟨s, g, -, -, h⟩ := hn.product_local u
  exact h.self_of_nhds.multipliable

theorem Sparse.analyticAt_product (hu : u.im ≠ 0 ∨ ∀ γ, 0 ≤ n γ) : AnalyticAt ℂ (product n) u := by
  obtain ⟨s, g, hg, -, h⟩ := hn.product_local u
  refine (hg.fun_mul (s.analyticAt_fun_prod fun γ _ => ?_)).congr (h.mono fun v hv => hv.tprod_eq.symm)
  rcases hu with h | h
  · exact analyticAt_elem.fun_zpow (exp_logElem (lin_mem h) ▸ exp_ne_zero _)
  · exact analyticAt_elem.fun_zpow_nonneg (h γ)

omit hn in
theorem order_elem (γ t : ℝ) : analyticOrderAt (elem γ) t = if t = γ then 1 else 0 := by
  have e : elem γ = (· - (γ : ℂ)) * fun u => (if γ = 0 then 1 else -(γ : ℂ)⁻¹) * exp (u / γ) := by
    ext u; unfold elem lin; split_ifs with h
    · simp [h]
    · have := ofReal_ne_zero.2 h; rw [Pi.mul_apply]; field_simp; ring
  rw [e, analyticOrderAt_mul (by fun_prop) (by fun_prop), add_comm, analyticOrderAt_eq_zero.2 (.inr (by split_ifs <;> simp [*]))]
  split_ifs with h <;> simp [h]

end Integers

theorem Sparse.order_product {n : ℝ → ℕ} (hn : Sparse fun γ => n γ) (t : ℝ) : analyticOrderAt (product fun γ => n γ) t = n t := by
  obtain ⟨s, g, a, ⟨ne, out⟩, e⟩ := Sparse.product_local (n := fun γ => n γ) hn t
  have A (s : Finset ℝ) : AnalyticAt ℂ (∏ γ ∈ s, elem γ ^ n γ) t := s.analyticAt_prod fun _ _ => analyticAt_elem.pow _
  have (s : Finset ℝ) : analyticOrderAt (∏ γ ∈ s, elem γ ^ n γ) t = ∑ γ ∈ s, n γ • if t = γ then 1 else 0 := by
    induction s using Finset.cons_induction with
    | empty => simp [analyticOrderAt_eq_zero]
    | cons γ s _ ih =>
      rw [Finset.prod_cons, Finset.sum_cons, analyticOrderAt_mul (analyticAt_elem.pow _) (A s), ih, analyticOrderAt_pow analyticAt_elem, order_elem]
  rw [analyticOrderAt_congr (g := g * ∏ γ ∈ s, elem γ ^ n γ) (e.mono fun v h => by rw [product, h.tprod_eq]; simp), analyticOrderAt_mul a (A s),
    a.analyticOrderAt_eq_zero.2 ne, this]
  by_cases m : t ∈ s
  · simp [m]
  · simp [m, show n t = 0 from mod_cast out t m rfl]
end GaussianFoundations.Zeros.LFun
end
end

-- Zeros/ExplicitFormula/WienerLemma.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Function Set
open scoped FourierTransform ContDiff

def lineConvolution (a b : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y, a y * b (x - y)

def l1 (a : ℝ → ℂ) : ℝ := ∫ x, ‖a x‖

structure Nice (a : ℝ → ℂ) : Prop where
  continuous : Continuous a
  integrable : Integrable a
  bdd : ∃ C, ∀ x, ‖a x‖ ≤ C

variable {a b e g g' : ℝ → ℂ}

theorem l1_nonneg (a : ℝ → ℂ) : 0 ≤ l1 a := integral_nonneg fun _ => norm_nonneg _
@[simp] theorem l1_zero : l1 0 = 0 := by simp [l1]
theorem l1_smul (z : ℂ) (a : ℝ → ℂ) : l1 (z • a) = ‖z‖ * l1 a := by simp [l1, integral_const_mul]
theorem l1_sub_comm (a b : ℝ → ℂ) : l1 (a - b) = l1 (b - a) := by simp [l1, norm_sub_rev]

theorem l1_add (ha : Nice a) (hb : Nice b) : l1 (a + b) ≤ l1 a + l1 b :=
  (integral_mono (ha.integrable.add hb.integrable).norm (ha.integrable.norm.add hb.integrable.norm)
    fun _ => norm_add_le ..).trans_eq (integral_add ha.integrable.norm hb.integrable.norm)

theorem lineConvolution_comm (a b : ℝ → ℂ) : lineConvolution a b = lineConvolution b a := by
  ext x; rw [lineConvolution, ← integral_sub_left_eq_self _ _ x]; simp [lineConvolution, mul_comm]

theorem smul_lineConvolution (z : ℂ) (a b : ℝ → ℂ) : lineConvolution (z • a) b = z • lineConvolution a b := by
  ext; simp [lineConvolution, mul_assoc, integral_const_mul]

theorem lineConvolution_smul (z : ℂ) (a b : ℝ → ℂ) : lineConvolution a (z • b) = z • lineConvolution a b := by
  simp only [lineConvolution_comm a, smul_lineConvolution]

namespace Nice

theorem add (ha : Nice a) (hb : Nice b) : Nice (a + b) := by
  obtain ⟨C, hC⟩ := ha.bdd; obtain ⟨D, hD⟩ := hb.bdd
  exact ⟨ha.1.add hb.1, ha.2.add hb.2, _, fun x => norm_add_le_of_le (hC x) (hD x)⟩

theorem smul (ha : Nice a) (z : ℂ) : Nice (z • a) := by
  obtain ⟨C, hC⟩ := ha.bdd
  exact ⟨ha.1.const_smul z, ha.2.smul z, _, fun x => norm_mul_le_of_le le_rfl (hC x)⟩

theorem sub (ha : Nice a) (hb : Nice b) : Nice (a - b) := by
  simpa [sub_eq_add_neg] using ha.add (hb.smul (-1))

theorem integrand (ha : Nice a) (hb : Nice b) (x : ℝ) : Integrable fun y => a y * b (x - y) := by
  obtain ⟨C, hC⟩ := hb.bdd
  exact ha.2.mul_bdd (hb.1.comp (continuous_sub_left x)).aestronglyMeasurable (.of_forall fun _ => hC _)

protected theorem lineConvolution (ha : Nice a) (hb : Nice b) : Nice (lineConvolution a b) := by
  obtain ⟨C, hC⟩ := hb.bdd
  have := hb.1
  have le (x) : ∀ᵐ y, ‖a y * b (x - y)‖ ≤ ‖a y‖ * C := .of_forall fun _ => norm_mul_le_of_le le_rfl (hC _)
  exact ⟨continuous_of_dominated (fun x => (ha.integrand hb x).1) le (ha.2.norm.mul_const C)
    (.of_forall fun _ => by fun_prop), ha.2.integrable_convolution (.mul ℂ ℂ) hb.2, _,
    fun x => norm_integral_le_of_norm_le (ha.2.norm.mul_const C) (le x)⟩

end Nice

theorem add_lineConvolution (ha : Nice a) (hb : Nice b) (he : Nice e) : lineConvolution (a + b) e = lineConvolution a e + lineConvolution b e := by
  ext x; simp [lineConvolution, add_mul, integral_add (ha.integrand he x) (hb.integrand he x)]

theorem sub_lineConvolution (ha : Nice a) (hb : Nice b) (he : Nice e) : lineConvolution (a - b) e = lineConvolution a e - lineConvolution b e := by
  rw [eq_sub_iff_add_eq, ← add_lineConvolution (ha.sub hb) hb he, sub_add_cancel]

theorem lineConvolution_sub (ha : Nice a) (hb : Nice b) (he : Nice e) : lineConvolution e (a - b) = lineConvolution e a - lineConvolution e b := by
  simp only [lineConvolution_comm e, sub_lineConvolution ha hb he]

theorem lineConvolution_assoc (ha : Nice a) (hb : Nice b) (he : Nice e) : lineConvolution (lineConvolution a b) e = lineConvolution a (lineConvolution b e) := by
  ext x
  obtain ⟨C, hC⟩ := he.bdd
  have := he.1
  have hi := (ha.2.convolution_integrand (.mul ℂ ℂ) hb.2).mul_bdd (g := fun p => e (x - p.1))
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => hC _)
  simp only [lineConvolution, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap (f := fun z y => a y * b (z - y) * e (x - z)) hi]
  congr 1; ext y
  rw [← integral_add_left_eq_self _ y]; simp [mul_assoc, sub_sub]

theorem l1_lineConvolution (ha : Nice a) (hb : Nice b) : l1 (lineConvolution a b) ≤ l1 a * l1 b :=
  (integral_mono (ha.lineConvolution hb).2.norm (ha.2.norm.integrable_convolution (.mul ℝ ℝ) hb.2.norm) fun _ =>
    (norm_integral_le_integral_norm _).trans_eq (by simp [convolution])).trans_eq
      (integral_convolution _ ha.2.norm hb.2.norm)

theorem integral_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) {c : ℝ} (hc : 0 < c) :
    ∫ x, c • f (c * x) = ∫ x, f x := by
  rw [integral_smul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hc), smul_inv_smul₀ hc.ne']

def osc (e : ℝ → ℂ) (y : ℝ) : ℝ := ∫ x, ‖e (x - y) - e x‖

theorem continuous_osc_of_integrable (he : Integrable e) : Continuous (osc e) := by
  have hc := Continuous.compMeasurePreservingLp (f := fun _ : ℝ => he.toL1 e)
    (g := ContinuousMap.curry ⟨fun p : ℝ × ℝ => p.2 - p.1, by fun_prop⟩) continuous_const (map_continuous _)
    (fun y => measurePreserving_sub_right volume y) ENNReal.one_ne_top
  refine (hc.dist (continuous_const (y := he.toL1 e))).congr fun y => ?_
  rw [L1.dist_eq_integral_dist]
  have hm := measurePreserving_sub_right volume y
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (he.toL1 e) hm, he.coeFn_toL1,
    hm.quasiMeasurePreserving.ae he.coeFn_toL1] with x h1 h2 h3
  rw [dist_eq_norm, h2, ← h3]
  exact congrArg (fun z => ‖z - e x‖) h1

theorem tendsto_integral_norm_mul_osc_zero (ha : Nice a) (he : Nice e) : Tendsto (fun c => ∫ y, ‖a y‖ * osc e (c * y)) (𝓝 0) (𝓝 0) := by
  have := continuous_osc_of_integrable he.2
  have := ha.1
  have le (y) : ‖osc e y‖ ≤ l1 e + l1 e :=
    (norm_integral_le_of_norm_le ((he.2.comp_sub_right y).norm.add he.2.norm)
      (.of_forall fun x => by simpa using norm_sub_le ..)).trans_eq <| by
        rw [integral_add' (he.2.comp_sub_right y).norm he.2.norm, integral_sub_right_eq_self (‖e ·‖)]; rfl
  exact (continuous_of_dominated (F := fun c y => ‖a y‖ * osc e (c * y)) (μ := volume)
    (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun c => .of_forall fun y => norm_mul_le_of_le le_rfl (le (c * y))) (ha.2.norm.norm.mul_const _)
    (.of_forall fun _ => by fun_prop)).tendsto' _ _ (by simp [osc])

theorem l1_lineConvolution_sub (ha : Nice a) (he : Nice e) {c : ℝ → ℂ} (hc : Continuous c) (h1 : ∀ y, ‖c y‖ ≤ 1) :
    l1 (lineConvolution a e - (∫ y, a y * c y) • e) ≤ ∫ y, ‖a y‖ * ∫ x, ‖e (x - y) - c y * e x‖ := by
  have hac := ha.2.mul_bdd hc.aestronglyMeasurable (.of_forall h1)
  have hi : Integrable (uncurry fun x y => a y * (e (x - y) - c y * e x)) (volume.prod volume) :=
    ((ha.2.convolution_integrand (.mul ℂ ℂ) he.2).sub (he.2.mul_prod hac)).congr
      (.of_forall fun p => by simp [uncurry]; ring)
  simp only [← integral_const_mul, ← norm_mul]
  rw [← integral_integral_swap (f := fun x y => ‖a y * (e (x - y) - c y * e x)‖) hi.norm]
  refine integral_mono ((ha.lineConvolution he).sub (he.smul _)).2.norm hi.integral_norm_prod_left fun x =>
    le_of_eq_of_le ?_ (norm_integral_le_integral_norm _)
  simp [lineConvolution, mul_sub, ← mul_assoc, integral_sub (ha.integrand he x) (hac.mul_const _), integral_mul_const]

def dil (c : ℝ) (e : ℝ → ℂ) (x : ℝ) : ℂ := c * e (c * x)

theorem Nice.dil (he : Nice e) {c : ℝ} (hc : 0 < c) : Nice (dil c e) :=
  Nice.smul ⟨he.1.comp (continuous_const_mul c), he.2.comp_mul_left' hc.ne', he.3.imp fun _ h _ => h _⟩ c

theorem l1_dil (e : ℝ → ℂ) {c : ℝ} (hc : 0 < c) : l1 (dil c e) = l1 e := by
  simpa [l1, dil, abs_of_pos hc] using integral_scale (‖e ·‖) hc

theorem exists_dil (he : Nice e) (h1 : ∫ x, e x = 1) (ha : Nice a) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, l1 (a - lineConvolution (dil c e) a) ≤ ε := by
  obtain ⟨c, hc, h⟩ := ((tendsto_integral_norm_mul_osc_zero he ha).eventually_le_const hε).exists_gt
  have hd := inv_pos.2 hc
  refine ⟨c⁻¹, hd, le_trans ?_ h⟩
  have e1 : ∫ x, dil c⁻¹ e x = 1 := (integral_scale e hd).trans h1
  have := l1_lineConvolution_sub (he.dil hd) ha (c := fun _ => 1) continuous_const (by simp)
  simp only [mul_one, one_mul, e1, one_smul] at this
  rw [l1_sub_comm, ← integral_scale _ hd]
  simpa [dil, osc, hc.ne', abs_of_pos hc, mul_assoc] using this

structure IsSmoothCompactSupport (g : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g

def ch (x : ℝ) : ℂ := 𝐞 x

theorem continuous_character₃ : Continuous ch := by unfold ch; fun_prop
@[simp] theorem norm_character₂ (x : ℝ) : ‖ch x‖ = 1 := Circle.norm_coe _
@[simp] theorem character_zero₆ : ch 0 = 1 := by simp [ch]
theorem character_add₅ (x y : ℝ) : ch (x + y) = ch x * ch y := by simp only [ch, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem fourier_eq_integral_mul_ch (a : ℝ → ℂ) (t : ℝ) : 𝓕 a t = ∫ y, a y * ch (-(t * y)) := by
  simp only [Real.fourier_real_eq, Circle.smul_def, smul_eq_mul, ch, mul_comm]

theorem fourierInv_eq_integral_mul_ch (g : ℝ → ℂ) (x : ℝ) : 𝓕⁻ g x = ∫ t, g t * ch (x * t) := by
  simp [Real.fourierInv_eq_fourier_neg, fourier_eq_integral_mul_ch]

@[simp] theorem inv_zero' : 𝓕⁻ (0 : ℝ → ℂ) = 0 := by ext; simp [fourierInv_eq_integral_mul_ch]

theorem inv_rescale (g : ℝ → ℂ) (t : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    𝓕⁻ (fun s => g (c⁻¹ * (s - t))) x = ch (t * x) * dil c (𝓕⁻ g) x := by
  rw [fourierInv_eq_integral_mul_ch, ← integral_add_left_eq_self _ t, ← integral_scale _ hc, dil, fourierInv_eq_integral_mul_ch, ← integral_const_mul,
    ← integral_const_mul]
  congr 1; ext s
  rw [show x * (t + c * s) = t * x + c * x * s by ring, character_add₅]
  simp [hc.ne']; ring

namespace IsSmoothCompactSupport

theorem zero : IsSmoothCompactSupport 0 := ⟨contDiff_const, .zero⟩
theorem add (h : IsSmoothCompactSupport g) (h' : IsSmoothCompactSupport g') : IsSmoothCompactSupport (g + g') := ⟨h.1.add h'.1, h.2.add h'.2⟩
theorem sub (h : IsSmoothCompactSupport g) (h' : IsSmoothCompactSupport g') : IsSmoothCompactSupport (g - g') := ⟨h.1.sub h'.1, h.2.sub h'.2⟩
theorem mul (h : IsSmoothCompactSupport g) (h' : IsSmoothCompactSupport g') : IsSmoothCompactSupport (g * g') := ⟨h.1.mul h'.1, h.2.mul_right⟩

theorem bump {t : ℝ} (b : ContDiffBump t) : IsSmoothCompactSupport fun s => b s :=
  ⟨Complex.ofRealCLM.contDiff.comp b.contDiff, b.hasCompactSupport.comp_left (g := Complex.ofReal) rfl⟩

theorem rescale (h : IsSmoothCompactSupport g) (t : ℝ) {c : ℝ} (hc : 0 < c) : IsSmoothCompactSupport fun s => g (c⁻¹ * (s - t)) :=
  ⟨h.1.comp (by fun_prop), h.2.comp_homeomorph ((Homeomorph.subRight t).trans (.mulLeft₀ c⁻¹ (by positivity)))⟩

theorem integrable_mul (h : IsSmoothCompactSupport g) (ha : Continuous a) : Integrable fun t => g t * a t :=
  (h.1.continuous.mul ha).integrable_of_hasCompactSupport h.2.mul_right

theorem nice (h : IsSmoothCompactSupport g) : Nice (𝓕⁻ g) := by
  change Nice (𝓕⁻ ⇑(h.2.toSchwartzMap h.1))
  rw [← SchwartzMap.fourierInv_coe]
  exact ⟨map_continuous _, SchwartzMap.integrable _, _, SchwartzMap.norm_le_seminorm ℝ _⟩

theorem fourier (h : IsSmoothCompactSupport g) : 𝓕 (𝓕⁻ g) = g :=
  h.1.continuous.fourier_fourierInv_eq (h.2.toSchwartzMap h.1).integrable (𝓕 (h.2.toSchwartzMap h.1)).integrable

theorem inv_add (h : IsSmoothCompactSupport g) (h' : IsSmoothCompactSupport g') : 𝓕⁻ (g + g') = 𝓕⁻ g + 𝓕⁻ g' := by
  ext x; simp only [Pi.add_apply, fourierInv_eq_integral_mul_ch, add_mul]
  exact integral_add (h.integrable_mul (by (have fRule := @continuous_character₃; fun_prop))) (h'.integrable_mul (by (have fRule := @continuous_character₃; fun_prop)))

theorem inv_mul (h : IsSmoothCompactSupport g) (h' : IsSmoothCompactSupport g') : 𝓕⁻ (g * g') = lineConvolution (𝓕⁻ g) (𝓕⁻ g') := by
  have n := h.nice.lineConvolution h'.nice
  have e : 𝓕 (lineConvolution (𝓕⁻ g) (𝓕⁻ g')) = g * g' := funext fun t =>
    (Real.fourier_mul_convolution_eq h.nice.2 h'.nice.2 t).trans (by rw [h.fourier, h'.fourier]; rfl)
  rw [← e, n.1.fourierInv_fourier_eq n.2 (e ▸ h.integrable_mul h'.1.continuous)]

theorem partition {Q : (ℝ → ℂ) → Prop} (h : IsSmoothCompactSupport g) (h0 : Q 0) (ha : ∀ g g', IsSmoothCompactSupport g → IsSmoothCompactSupport g' → Q g → Q g' → Q (g + g'))
    (loc : ∀ t ∈ tsupport g, ∃ U ∈ 𝓝 t, ∀ g', IsSmoothCompactSupport g' → tsupport g' ⊆ U → Q g') : Q g := by
  let P (s : Set ℝ) := ∀ g, IsSmoothCompactSupport g → ∃ u, IsSmoothCompactSupport u ∧ Q u ∧ ∀ x, x ∈ s ∨ g x = 0 → u x = g x
  suffices P (tsupport g) by
    obtain ⟨u, -, q, e⟩ := this g h
    rwa [← funext fun x => e x (or_iff_not_imp_left.2 image_eq_zero_of_notMem_tsupport)]
  refine h.2.isCompact.induction_on (fun g _ => ⟨0, zero, h0, by simp [eq_comm]⟩) (fun s t st p g hg => ?_)
    (fun s t p p' g hg => ?_) fun t ht => ?_
  · obtain ⟨u, hu, q, e⟩ := p g hg
    exact ⟨u, hu, q, fun x hx => e x (hx.imp_left (@st x))⟩
  · obtain ⟨u, hu, q, e⟩ := p g hg
    obtain ⟨u', hu', q', e'⟩ := p' _ (hg.sub hu)
    refine ⟨_, hu.add hu', ha _ _ hu hu' q q', fun x => ?_⟩
    have := e x; have := e' x
    simp only [Pi.sub_apply, Pi.add_apply, mem_union] at *; grind
  · obtain ⟨U, hU, q⟩ := loc t ht
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
    let b : ContDiffBump t := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    refine ⟨_, mem_nhdsWithin_of_mem_nhds b.eventuallyEq_one, fun g hg => ⟨_, (bump b).mul hg,
      q _ ((bump b).mul hg) (tsupport_mul_subset_left.trans <| (tsupport_comp_subset (g := Complex.ofReal) rfl b).trans <|
        b.tsupport_eq.trans_subset sub), ?_⟩⟩
    rintro x ((hx : b x = 1) | hx) <;> simp [hx]

end IsSmoothCompactSupport

theorem exists_wide (ha : Nice a) {ε : ℝ} (hε : 0 < ε) : ∃ g, IsSmoothCompactSupport g ∧ l1 (a - lineConvolution (𝓕⁻ g) a) ≤ ε := by
  let b : ContDiffBump (0 : ℝ) := default
  have hb := IsSmoothCompactSupport.bump b
  obtain ⟨c, hc, h⟩ := exists_dil hb.nice
    (by simpa [fourier_eq_integral_mul_ch, b.eventuallyEq_one.eq_of_nhds] using congrFun hb.fourier 0) ha hε
  refine ⟨_, hb.rescale 0 hc, ?_⟩
  rw [funext (inv_rescale (fun s => b s) 0 hc)]
  simpa using h

theorem exists_narrow (t : ℝ) : ∃ B, ∀ a, Nice a → ∀ ε > 0, ∃ g, IsSmoothCompactSupport g ∧ (∀ᶠ s in 𝓝 t, g s = 1) ∧
    l1 (𝓕⁻ g) = B ∧ l1 (lineConvolution a (𝓕⁻ g) - 𝓕 a t • 𝓕⁻ g) ≤ ε := by
  let b : ContDiffBump (0 : ℝ) := default
  have hb := IsSmoothCompactSupport.bump b
  refine ⟨l1 (𝓕⁻ fun s => (b s : ℂ)), fun a ha ε hε => ?_⟩
  obtain ⟨c, hc, h⟩ := ((tendsto_integral_norm_mul_osc_zero ha hb.nice).eventually_le_const hε).exists_gt
  have e := inv_rescale (fun s => b s) t hc
  generalize (𝓕⁻ fun s => (b s : ℂ)) = E at e h
  refine ⟨_, hb.rescale t hc, ?_, ?_, le_trans ?_ h⟩
  · have : Tendsto (fun s => c⁻¹ * (s - t)) (𝓝 t) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (this.eventually b.eventuallyEq_one).mono fun _ h => by simp [h]
  · rw [← l1_dil E hc]; simp [l1, e]
  rw [fourier_eq_integral_mul_ch]
  refine (l1_lineConvolution_sub ha (hb.rescale t hc).nice (by (have fRule := @continuous_character₃; fun_prop)) (by simp)).trans_eq ?_
  congr 1; ext y; congr 1
  rw [osc, ← integral_scale (fun x => ‖E (x - c * y) - E x‖) hc]
  congr 1; ext x
  trans ‖ch (t * x) * ch (-(t * y)) * c * (E (c * x - c * y) - E (c * x))‖
  · rw [e, e, dil, dil, mul_sub, mul_sub, sub_eq_add_neg (t * x), character_add₅]; congr 1; ring
  · simp [abs_of_pos hc]

end GaussianFoundations.Zeros.Formula
end
end

