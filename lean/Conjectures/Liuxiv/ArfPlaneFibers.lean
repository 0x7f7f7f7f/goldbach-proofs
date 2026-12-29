import Mathlib

namespace ArfPlaneFibersHelper

section Char2
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]

private lemma add_self_eq_zero' (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc x + x = 2 * x := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma add_eq_zero_iff' (x y : F) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + (y + y) := by rw [add_self_eq_zero', add_zero]
      _ = (x + y) + y := by ring
      _ = y := by rw [h, zero_add]
  · intro h; rw [h, add_self_eq_zero']

private lemma add_sq' (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2]; ring

private lemma zmod2_sq (a : ZMod 2) : a ^ 2 = a := by
  fin_cases a <;> rfl

private lemma frob_trace_eq (x : F) :
    Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x := by
  let f : F →ₐ[ZMod 2] F :=
    { toFun := fun a => a ^ 2
      map_one' := by simp
      map_mul' := fun a b => by ring
      map_zero' := by simp
      map_add' := add_sq'
      commutes' := fun r => by
        rw [← map_pow, zmod2_sq] }
  have hbij : Function.Bijective f :=
    (Finite.injective_iff_bijective).mp f.toRingHom.injective
  let σ : F ≃ₗ[ZMod 2] F := LinearEquiv.ofBijective f.toLinearMap hbij
  have hconj : Algebra.lmul (ZMod 2) F (x ^ 2) =
      σ.conj (Algebra.lmul (ZMod 2) F x) := by
    ext y
    change x ^ 2 * y = (x * σ.symm y) ^ 2
    rw [mul_pow]
    have hsy : (σ.symm y) ^ 2 = y := σ.apply_symm_apply y
    rw [hsy]
  change LinearMap.trace (ZMod 2) F (Algebra.lmul (ZMod 2) F (x ^ 2)) =
         LinearMap.trace (ZMod 2) F (Algebra.lmul (ZMod 2) F x)
  rw [hconj, LinearMap.trace_conj']

private lemma trace_surjective' :
    Function.Surjective (Algebra.trace (ZMod 2) F) := by
  haveI : Algebra.IsSeparable (ZMod 2) F := inferInstance
  have hnd := traceForm_nondegenerate (ZMod 2) F
  have hne : ∃ x : F, Algebra.trace (ZMod 2) F x ≠ 0 := by
    by_contra h
    push Not at h
    have h10 : (1 : F) = 0 := hnd.1 1 (fun y => by
      change Algebra.trace (ZMod 2) F (1 * y) = 0
      rw [one_mul]; exact h y)
    exact one_ne_zero h10
  obtain ⟨x, hx⟩ := hne
  intro c
  fin_cases c
  · exact ⟨0, map_zero _⟩
  · have hx1 : Algebra.trace (ZMod 2) F x = 1 := by
      generalize Algebra.trace (ZMod 2) F x = v at hx ⊢
      fin_cases v
      · exact (hx rfl).elim
      · rfl
    exact ⟨x, hx1⟩

private lemma split_iff_exists_root (b : F) :
    Algebra.trace (ZMod 2) F b = 0 ↔ ∃ t : F, t ^ 2 + t + b ^ 2 = 0 := by
  let q := Fintype.card F
  let φ : F → F := fun t => t ^ 2 + t
  let img := Finset.univ.image φ
  let kerT := Finset.univ.filter (fun y : F => Algebra.trace (ZMod 2) F y = 0)
  have hsub : img ⊆ kerT := by
    intro y hy
    simp only [img, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨t, rfl⟩ := hy
    simp only [kerT, Finset.mem_filter, Finset.mem_univ, true_and, φ]
    rw [map_add, frob_trace_eq]
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc Algebra.trace (ZMod 2) F t + Algebra.trace (ZMod 2) F t
        = 2 * Algebra.trace (ZMod 2) F t := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hcard_img : 2 * img.card = q := by
    have hfib : ∀ y ∈ img, (Finset.univ.filter (fun t : F => φ t = y)).card = 2 := by
      intro y hy
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨t, rfl⟩ := hy
      have heq : Finset.univ.filter (fun s : F => φ s = φ t) = {t, t + 1} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, φ]
        constructor
        · intro hs
          have h0 : (s + t) * (s + t + 1) = 0 := by
            have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            calc (s + t) * (s + t + 1)
                = (s ^ 2 + s) + (t ^ 2 + t) + 2 * s * t := by ring
              _ = (s ^ 2 + s) + (t ^ 2 + t) := by rw [h2]; ring
              _ = 0 := (add_eq_zero_iff' _ _).mpr hs
          rcases mul_eq_zero.mp h0 with h1 | h1
          · left; exact (add_eq_zero_iff' s t).mp h1
          · right
            rw [show s + t + 1 = s + (t + 1) by ring] at h1
            exact (add_eq_zero_iff' s (t + 1)).mp h1
        · rintro (rfl | rfl)
          · rfl
          · have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
            rw [add_sq']
            calc t ^ 2 + 1 ^ 2 + (t + 1) = t ^ 2 + t + 2 := by ring
              _ = t ^ 2 + t := by rw [h2, add_zero]
      rw [heq, Finset.card_pair]
      intro h
      have : (0 : F) = 1 := by
        have := congrArg (· + t) h
        simp only [add_self_eq_zero'] at this
        rw [show t + 1 + t = (t + t) + 1 by ring, add_self_eq_zero', zero_add] at this
        exact this
      exact zero_ne_one this
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := φ) (s := Finset.univ) (t := img)
      (fun a _ => Finset.mem_image_of_mem φ (Finset.mem_univ a))
    rw [show (Finset.univ : Finset F).card = q from rfl] at hsum
    have hsum2 : ∑ y ∈ img, (Finset.univ.filter (fun t : F => φ t = y)).card =
        ∑ _y ∈ img, 2 := Finset.sum_congr rfl hfib
    rw [hsum2, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  have hcard_ker : 2 * kerT.card = q := by
    obtain ⟨x₀, hx₀⟩ := trace_surjective' (F := F) 1
    let kerT1 := Finset.univ.filter (fun y : F => Algebra.trace (ZMod 2) F y = 1)
    have hdisj : Disjoint kerT kerT1 := by
      rw [Finset.disjoint_left]
      intro y hy0 hy1
      simp only [kerT, kerT1, Finset.mem_filter, Finset.mem_univ, true_and] at hy0 hy1
      rw [hy0] at hy1
      exact zero_ne_one hy1
    have hunion : kerT ∪ kerT1 = Finset.univ := by
      ext y
      simp only [Finset.mem_union, kerT, kerT1, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      generalize Algebra.trace (ZMod 2) F y = v
      fin_cases v
      · left; rfl
      · right; rfl
    have hbij_card : kerT.card = kerT1.card := by
      apply Finset.card_bij (fun y _ => y + x₀)
      · intro y hy
        simp only [kerT, kerT1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [map_add, hy, hx₀, zero_add]
      · intro y₁ _ y₂ _ h
        exact add_right_cancel h
      · intro z hz
        refine ⟨z + x₀, ?_, ?_⟩
        · simp only [kerT, kerT1, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [map_add, hz, hx₀]; decide
        · rw [add_assoc, add_self_eq_zero', add_zero]
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, ← hbij_card] at this
    change kerT.card + kerT.card = q at this
    omega
  have heq : img = kerT := Finset.eq_of_subset_of_card_le hsub (by omega)
  have htr_b2 : Algebra.trace (ZMod 2) F b = 0 ↔ b ^ 2 ∈ kerT := by
    simp only [kerT, Finset.mem_filter, Finset.mem_univ, true_and, frob_trace_eq]
  rw [htr_b2, ← heq]
  simp only [img, Finset.mem_image, Finset.mem_univ, true_and, φ]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, (add_eq_zero_iff' (t ^ 2 + t) (b ^ 2)).mpr ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, (add_eq_zero_iff' (t ^ 2 + t) (b ^ 2)).mp ht⟩

private lemma fiber_split (b c t : F) (ht : t ^ 2 + t + b ^ 2 = 0) :
    (Finset.univ.filter fun z : F × F => z.1 ^ 2 + z.1 * z.2 + b ^ 2 * z.2 ^ 2 = c).card =
      if c = 0 then 2 * Fintype.card F - 1 else Fintype.card F - 1 := by
  let q := Fintype.card F
  have hbt : b ^ 2 = t ^ 2 + t := ((add_eq_zero_iff' (t ^ 2 + t) (b ^ 2)).mp ht).symm
  let e : F × F ≃ F × F :=
    { toFun := fun z => (z.1 + t * z.2, z.1 + (t + 1) * z.2)
      invFun := fun w => (w.1 + t * (w.1 + w.2), w.1 + w.2)
      left_inv := fun ⟨x, y⟩ => by
        have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
        ext <;> dsimp
        · calc x + t * y + t * (x + t * y + (x + (t + 1) * y))
              = x + 2 * (t * y + t ^ 2 * y + t * x) := by ring
            _ = x := by rw [h2]; ring
        · calc x + t * y + (x + (t + 1) * y)
              = y + 2 * (x + t * y) := by ring
            _ = y := by rw [h2]; ring
      right_inv := fun ⟨u, v⟩ => by
        have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
        ext <;> dsimp
        · calc u + t * (u + v) + t * (u + v)
              = u + 2 * (t * (u + v)) := by ring
            _ = u := by rw [h2]; ring
        · calc u + t * (u + v) + (t + 1) * (u + v)
              = v + 2 * (u + t * (u + v)) := by ring
            _ = v := by rw [h2]; ring }
  have hQ : ∀ z : F × F, z.1 ^ 2 + z.1 * z.2 + b ^ 2 * z.2 ^ 2 = (e z).1 * (e z).2 := by
    intro ⟨x, y⟩
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    dsimp [e]
    rw [hbt]
    calc x ^ 2 + x * y + (t ^ 2 + t) * y ^ 2
        = (x + t * y) * (x + (t + 1) * y) - 2 * (t * x * y) := by ring
      _ = (x + t * y) * (x + (t + 1) * y) := by rw [h2]; ring
  have hcard_eq :
      (Finset.univ.filter fun z : F × F => z.1 ^ 2 + z.1 * z.2 + b ^ 2 * z.2 ^ 2 = c).card =
      (Finset.univ.filter fun w : F × F => w.1 * w.2 = c).card := by
    apply Finset.card_bij (fun z _ => e z)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rwa [← hQ z]
    · intro z₁ _ z₂ _ h; exact e.injective h
    · intro w hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [hQ, e.apply_symm_apply]; exact hw
  rw [hcard_eq]
  split_ifs with hc
  · subst hc
    let s1 := Finset.univ.filter fun w : F × F => w.1 = 0
    let s2 := Finset.univ.filter fun w : F × F => w.2 = 0
    have hun : (Finset.univ.filter fun w : F × F => w.1 * w.2 = 0) = s1 ∪ s2 := by
      ext w
      simp [s1, s2, mul_eq_zero]
    have hinter : s1 ∩ s2 = {(0, 0)} := by
      ext ⟨u, v⟩
      simp [s1, s2]
    have hs1 : s1.card = q := by
      apply Finset.card_bij (fun w _ => w.2)
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ h
        simp [s1] at h₁ h₂
        ext <;> simp_all
      · intro v _; exact ⟨(0, v), by simp [s1], rfl⟩
    have hs2 : s2.card = q := by
      apply Finset.card_bij (fun w _ => w.1)
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ h
        simp [s2] at h₁ h₂
        ext <;> simp_all
      · intro u _; exact ⟨(u, 0), by simp [s2], rfl⟩
    rw [hun]
    have hcu := Finset.card_union_add_card_inter s1 s2
    rw [hinter, Finset.card_singleton, hs1, hs2] at hcu
    omega
  · have : (Finset.univ.filter fun w : F × F => w.1 * w.2 = c).card =
        (Finset.univ.erase (0 : F)).card := by
      apply Finset.card_bij (fun w _ => w.1)
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0; rw [h0, zero_mul] at hw; exact hc hw.symm
      · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        dsimp at hu; subst hu
        have hu0 : u₁ ≠ 0 := by intro h0; rw [h0, zero_mul] at h₁; exact hc h₁.symm
        ext
        · rfl
        · exact mul_left_cancel₀ hu0 (h₁.trans h₂.symm)
      · intro u hu
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
        exact ⟨(u, c * u⁻¹), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          field_simp [hu], rfl⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma fiber_nonsplit_zero (b : F) (hno : ∀ t : F, t ^ 2 + t + b ^ 2 ≠ 0) :
    (Finset.univ.filter fun z : F × F => z.1 ^ 2 + z.1 * z.2 + b ^ 2 * z.2 ^ 2 = 0).card = 1 := by
  have heq : (Finset.univ.filter fun z : F × F =>
      z.1 ^ 2 + z.1 * z.2 + b ^ 2 * z.2 ^ 2 = 0) = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hy : y = 0
      · subst hy; simp only [mul_zero, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff] at h
        exact ⟨h, rfl⟩
      · exfalso
        apply hno (x / y)
        have : (x / y) ^ 2 + (x / y) + b ^ 2 =
            (x ^ 2 + x * y + b ^ 2 * y ^ 2) / y ^ 2 := by
          field_simp [hy]
        rw [this, h, zero_div]
    · rintro ⟨rfl, rfl⟩; simp
  rw [heq, Finset.card_singleton]

private lemma fiber_nonsplit_ne_zero (b c : F) (hc : c ≠ 0)
    (hno : ∀ t : F, t ^ 2 + t + b ^ 2 ≠ 0) :
    (Finset.univ.filter fun z : F × F => z.1 ^ 2 + z.1 * z.2 + b ^ 2 * z.2 ^ 2 = c).card =
      Fintype.card F + 1 := by
  let q := Fintype.card F
  let f : Polynomial F := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (b ^ 2)
  have hf_monic : f.Monic := by
    dsimp [f]
    have hdeg1 : (Polynomial.X + Polynomial.C (b ^ 2) : Polynomial F).degree < (2 : WithBot ℕ) := by
      calc (Polynomial.X + Polynomial.C (b ^ 2) : Polynomial F).degree
          ≤ max (Polynomial.X : Polynomial F).degree (Polynomial.C (b ^ 2)).degree :=
            Polynomial.degree_add_le _ _
        _ ≤ max 1 0 := max_le_max Polynomial.degree_X_le Polynomial.degree_C_le
        _ < 2 := by decide
    rw [add_assoc]
    exact Polynomial.monic_X_pow_add hdeg1
  have hf_deg : f.natDegree = 2 := by
    dsimp [f]
    have hdeg1 : (Polynomial.X + Polynomial.C (b ^ 2) : Polynomial F).natDegree < 2 := by
      calc (Polynomial.X + Polynomial.C (b ^ 2) : Polynomial F).natDegree
          ≤ max (Polynomial.X : Polynomial F).natDegree (Polynomial.C (b ^ 2)).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max Polynomial.natDegree_X_le (by simp)
        _ < 2 := by decide
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.natDegree_X_pow]; exact hdeg1
  have hf_irr : Irreducible f := by
    have hdeg_le : f.natDegree ≤ 3 := by omega
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) hdeg_le]
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro t ht
    rw [Polynomial.mem_roots hf_monic.ne_zero, Polynomial.IsRoot] at ht
    simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at ht
    exact hno t ht
  haveI : Fact (Irreducible f) := ⟨hf_irr⟩
  let E := AdjoinRoot f
  letI : DecidableEq E := Classical.decEq E
  let pb : PowerBasis F E := AdjoinRoot.powerBasis hf_monic.ne_zero
  have hdim : pb.dim = 2 := by
    change f.natDegree = 2; exact hf_deg
  let e : F × F ≃ E :=
    { toFun := fun z => AdjoinRoot.of f z.1 + AdjoinRoot.of f z.2 * AdjoinRoot.root f
      invFun := fun u => (pb.basis.repr u ⟨0, by omega⟩, pb.basis.repr u ⟨1, by omega⟩)
      left_inv := fun ⟨x, y⟩ => by
        have h0 : AdjoinRoot.of f x = x • pb.basis ⟨0, by omega⟩ := by
          rw [PowerBasis.coe_basis]; dsimp; rw [pow_zero, Algebra.smul_def, mul_one]; rfl
        have h1 : AdjoinRoot.of f y * AdjoinRoot.root f = y • pb.basis ⟨1, by omega⟩ := by
          rw [PowerBasis.coe_basis]; dsimp; rw [pow_one, Algebra.smul_def]; rfl
        dsimp
        rw [h0, h1, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
        ext <;> simp
      right_inv := fun u => by
        dsimp
        have hu := pb.basis.sum_repr u
        have hsum : (∑ i : Fin pb.dim, pb.basis.repr u i • pb.basis i) =
            pb.basis.repr u ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ +
            pb.basis.repr u ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩ := by
          rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩]
          · intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
          · intro i _ ⟨hi0, hi1⟩
            exfalso
            have hi : i.val < 2 := by rw [← hdim]; exact i.isLt
            have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
            omega
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hu, hsum]
        have hrepr0 : pb.basis.repr (pb.basis.repr u ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ +
            pb.basis.repr u ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩) ⟨0, by omega⟩ =
            pb.basis.repr u ⟨0, by omega⟩ := by
          rw [map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]; simp
        have hrepr1 : pb.basis.repr (pb.basis.repr u ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ +
            pb.basis.repr u ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩) ⟨1, by omega⟩ =
            pb.basis.repr u ⟨1, by omega⟩ := by
          rw [map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]; simp
        rw [hrepr0, hrepr1]
        have hb0 : pb.basis ⟨0, by omega⟩ = 1 := by
          rw [PowerBasis.coe_basis]; simp
        have hb1 : pb.basis ⟨1, by omega⟩ = AdjoinRoot.root f := by
          rw [PowerBasis.coe_basis]; simp; rfl
        rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
        rfl }
  haveI : Fintype E := Fintype.ofEquiv (F × F) e
  have hcardE : Fintype.card E = q ^ 2 := by
    rw [← Fintype.card_congr e, Fintype.card_prod, sq]
  let α : E := AdjoinRoot.root f
  let ι : F →+* E := AdjoinRoot.of f
  have hα_sq : α ^ 2 + α + ι (b ^ 2) = 0 := by
    have := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at this
    exact this
  have hα_sq_eq : α ^ 2 = α + ι (b ^ 2) := by
    have h2 : (2 : E) = 0 := by
      have := congrArg ι (CharP.cast_eq_zero F 2)
      simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using this
    calc α ^ 2 = α ^ 2 + ((α + ι (b ^ 2)) + (α + ι (b ^ 2))) := by
          rw [show (α + ι (b ^ 2)) + (α + ι (b ^ 2)) = 2 * (α + ι (b ^ 2)) by ring,
              h2, zero_mul, add_zero]
      _ = (α ^ 2 + α + ι (b ^ 2)) + (α + ι (b ^ 2)) := by ring
      _ = α + ι (b ^ 2) := by rw [hα_sq, zero_add]
  haveI : CharP E 2 := charP_of_injective_ringHom ι.injective 2
  have hpow_q_add : ∀ u v : E, (u + v) ^ q = u ^ q + v ^ q := by
    have ⟨n, _, hn⟩ := FiniteField.card F 2
    have hq_eq : q = 2 ^ n.val := by
      have : Fintype.card F = 2 ^ (n : ℕ) := hn
      exact this
    intro u v
    rw [hq_eq]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact add_pow_char_pow u v 2 n.val
  have hι_pow_q : ∀ a : F, (ι a) ^ q = ι a := by
    intro a; rw [← map_pow, FiniteField.pow_card]
  have hα_pow_q : α ^ q = α + 1 := by
    have hroot : (α ^ q) ^ 2 + α ^ q + ι (b ^ 2) = 0 := by
      have := congrArg (· ^ q) hα_sq
      simp only [hpow_q_add, hι_pow_q] at this
      rw [← pow_mul, mul_comm 2 q, pow_mul, zero_pow (Fintype.card_ne_zero (α := F))] at this
      exact this
    have hfac : (α ^ q + α) * (α ^ q + (α + 1)) = 0 := by
      have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      have hsub : (α ^ q) ^ 2 + α ^ q + ι (b ^ 2) + (α ^ 2 + α + ι (b ^ 2)) = 0 := by
        rw [hroot, hα_sq, add_zero]
      have hid : (α ^ q + α) * (α ^ q + (α + 1)) =
          (α ^ q) ^ 2 + α ^ q + ι (b ^ 2) + (α ^ 2 + α + ι (b ^ 2)) +
          2 * (α ^ q * α - ι (b ^ 2)) := by ring
      rw [hid, hsub, h2, zero_mul, add_zero]
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exfalso
      have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      have hfix : α ^ q = α := by
        calc α ^ q = α ^ q + (α + α) := by rw [show α + α = 2 * α by ring, h2, zero_mul, add_zero]
          _ = (α ^ q + α) + α := by ring
          _ = α := by rw [h1, zero_add]
      let S : Finset E := Finset.univ.image ι
      have hS_card : S.card = q := by
        rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ]
      let p : Polynomial E := Polynomial.X ^ q - Polynomial.X
      have hp_ne : p ≠ 0 := by
        intro hp
        have hq2 : 2 ≤ q := Fintype.one_lt_card
        have hcoeff : p.coeff q = 0 := by rw [hp, Polynomial.coeff_zero]
        simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          if_true, if_neg (by omega : 1 ≠ q), sub_zero] at hcoeff
        exact one_ne_zero hcoeff
      have hdeg : p.natDegree ≤ q := by
        calc (Polynomial.X ^ q - Polynomial.X : Polynomial E).natDegree
            ≤ max (Polynomial.X ^ q : Polynomial E).natDegree
                  (Polynomial.X : Polynomial E).natDegree := Polynomial.natDegree_sub_le _ _
          _ ≤ max q 1 := max_le_max (Polynomial.natDegree_X_pow_le q) Polynomial.natDegree_X_le
          _ = q := max_eq_left Fintype.one_lt_card.le
      have hroots_sub : insert α S ⊆ p.roots.toFinset := by
        intro u hu
        simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, p,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_univ, true_and] at hu
        rcases hu with rfl | ⟨a, rfl⟩
        · exact hfix
        · exact hι_pow_q a
      have hα_not_mem : α ∉ S := by
        intro hmem
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        obtain ⟨a, ha⟩ := hmem
        have : e (a, 0) = e (0, 1) := by simp [e, ι, α, ha]
        have := e.injective this
        exact (zero_ne_one (α := F)) (congrArg Prod.snd this)
      have hle : (insert α S).card ≤ p.roots.toFinset.card := Finset.card_le_card hroots_sub
      rw [Finset.card_insert_of_notMem hα_not_mem, hS_card] at hle
      have hcard_roots : p.roots.toFinset.card ≤ q :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg)
      omega
    · have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      calc α ^ q = α ^ q + ((α + 1) + (α + 1)) := by
            rw [show (α + 1) + (α + 1) = 2 * (α + 1) by ring, h2, zero_mul, add_zero]
        _ = (α ^ q + (α + 1)) + (α + 1) := by ring
        _ = α + 1 := by rw [h1, zero_add]
  have hQ_eq_pow : ∀ z : F × F, e z ^ (q + 1) = ι (z.1 ^ 2 + z.1 * z.2 + b ^ 2 * z.2 ^ 2) := by
    intro ⟨x, y⟩
    have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
    rw [pow_succ']
    change (ι x + ι y * α) * (ι x + ι y * α) ^ q = _
    rw [hpow_q_add, mul_pow, hι_pow_q, hι_pow_q, hα_pow_q]
    calc (ι x + ι y * α) * (ι x + ι y * (α + 1))
        = (ι x) ^ 2 + ι x * ι y + ι y ^ 2 * α ^ 2 + ι y ^ 2 * α +
          2 * (ι x * ι y * α) := by ring
      _ = (ι x) ^ 2 + ι x * ι y + ι y ^ 2 * α ^ 2 + ι y ^ 2 * α := by rw [h2]; ring
      _ = (ι x) ^ 2 + ι x * ι y + ι y ^ 2 * (α + ι (b ^ 2)) + ι y ^ 2 * α := by rw [hα_sq_eq]
      _ = (ι x) ^ 2 + ι x * ι y + ι (b ^ 2) * (ι y) ^ 2 + 2 * (ι y ^ 2 * α) := by ring
      _ = (ι x) ^ 2 + ι x * ι y + ι (b ^ 2) * (ι y) ^ 2 := by rw [h2]; ring
      _ = ι (x ^ 2 + x * y + b ^ 2 * y ^ 2) := by simp [map_add, map_mul, map_pow]
  -- Now count solutions to u ^ (q + 1) = ι c in Eˣ via cyclicity
  have hcardEu : Fintype.card Eˣ = q ^ 2 - 1 := by
    rw [Fintype.card_units, hcardE]
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hfac_q : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  let φ : Eˣ →* Eˣ :=
    { toFun := fun u => u ^ (q + 1)
      map_one' := one_pow _
      map_mul' := fun u v => mul_pow u v (q + 1) }
  let cu : Eˣ := Units.mk0 (ι c) (by intro h; exact hc (ι.injective (by simpa using h)))
  have hcu_mem : cu ∈ φ.range := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hord_g : orderOf g = q ^ 2 - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardEu]
    have hcu_pow : cu ^ (q - 1) = 1 := by
      ext; change (ι c) ^ (q - 1) = 1
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one]
    have hsub_le : (φ.range : Subgroup Eˣ) ≤ (Subgroup.zpowers (g ^ (q + 1))) := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨k, rfl⟩ := hg u
      refine ⟨k, ?_⟩
      change (g ^ (q + 1)) ^ k = (g ^ k) ^ (q + 1)
      rw [← zpow_natCast g, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    -- Show subgroup {u | u^(q-1) = 1} equals range φ
    have hcard_range : Fintype.card φ.range = q - 1 := by
      have hord_phi : orderOf (g ^ (q + 1)) = q - 1 := by
        rw [orderOf_pow, hord_g, hfac_q, Nat.gcd_mul_right_left,
            Nat.mul_div_cancel_left _ (by omega : 0 < q + 1)]
      have hrange_eq : φ.range = Subgroup.zpowers (g ^ (q + 1)) := by
        apply le_antisymm hsub_le
        intro x hx
        obtain ⟨k, rfl⟩ := hx
        refine ⟨g ^ k, ?_⟩
        change (g ^ k) ^ (q + 1) = (g ^ (q + 1)) ^ k
        rw [← zpow_natCast (g ^ k), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      rw [← Nat.card_eq_fintype_card, hrange_eq, Nat.card_zpowers, hord_phi]
    -- {u | u^(q-1) = 1} has ≤ q-1 elements (roots of X^(q-1) - 1)
    let p : Polynomial E := Polynomial.X ^ (q - 1) - 1
    have hp_ne : p ≠ 0 := by
      intro hp
      have hcoeff : p.coeff (q - 1) = 0 := by rw [hp, Polynomial.coeff_zero]
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        if_true, if_neg (by omega : q - 1 ≠ 0), sub_zero] at hcoeff
      exact one_ne_zero hcoeff
    have hdeg : p.natDegree ≤ q - 1 := by
      calc (Polynomial.X ^ (q - 1) - 1 : Polynomial E).natDegree
          ≤ max (Polynomial.X ^ (q - 1) : Polynomial E).natDegree (1 : Polynomial E).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ max (q - 1) 0 := max_le_max (Polynomial.natDegree_X_pow_le (q - 1)) (by simp)
        _ = q - 1 := max_eq_left (by omega)
    let T : Finset E := Finset.univ.image (fun u : φ.range => (u.1 : E))
    have hT_sub : T ⊆ p.roots.toFinset := by
      intro x hx
      simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨_, u, rfl⟩, rfl⟩ := hx
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, p,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        sub_eq_zero]
      change (u.1 ^ (q + 1)) ^ (q - 1) = 1
      rw [← pow_mul, ← hfac_q]
      have := pow_card_eq_one (x := u)
      rw [hcardEu] at this
      exact congrArg Units.val this
    have hT_card : T.card = q - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Units.ext h)),
          Finset.card_univ, hcard_range]
    have hroots_eq : T = p.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hT_sub (by
        have := (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hdeg)
        omega)
    have hcu_in_T : (cu : E) ∈ T := by
      rw [hroots_eq]
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, p,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        sub_eq_zero]
      exact congrArg Units.val hcu_pow
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hcu_in_T
    obtain ⟨⟨v, hv⟩, hveq⟩ := hcu_in_T
    have : v = cu := Units.ext hveq
    rw [← this]; exact hv
  have hker_card : (Finset.univ.filter fun u : Eˣ => φ u = 1).card = q + 1 := by
    have hfib : ∀ y ∈ φ.range, (Finset.univ.filter fun u : Eˣ => φ u = y).card =
        (Finset.univ.filter fun u : Eˣ => φ u = 1).card := by
      intro y ⟨v, hv⟩
      apply Finset.card_bij (fun u _ => u * v⁻¹)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [map_mul, map_inv, hu, ← hv, mul_inv_cancel]
      · intro u₁ _ u₂ _ h; exact mul_right_cancel h
      · intro w hw
        refine ⟨w * v, ?_, mul_inv_cancel_right w v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [map_mul, hw, one_mul, hv]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := φ) (s := Finset.univ) (t := Finset.univ.filter (· ∈ φ.range))
      (fun u _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩))
    rw [Finset.card_univ, hcardEu] at hsum
    have hsum2 : ∑ y ∈ Finset.univ.filter (· ∈ φ.range), (Finset.univ.filter fun u : Eˣ => φ u = y).card =
        ∑ _y ∈ Finset.univ.filter (· ∈ φ.range), (Finset.univ.filter fun u : Eˣ => φ u = 1).card :=
      Finset.sum_congr rfl (fun y hy => hfib y (Finset.mem_filter.mp hy).2)
    rw [hsum2, Finset.sum_const, smul_eq_mul, hfac_q] at hsum
    have hr_card : (Finset.univ.filter (· ∈ φ.range)).card = q - 1 := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
      have hord_g : orderOf g = q ^ 2 - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardEu]
      have hord_phi : orderOf (g ^ (q + 1)) = q - 1 := by
        rw [orderOf_pow, hord_g, hfac_q, Nat.gcd_mul_right_left,
            Nat.mul_div_cancel_left _ (by omega : 0 < q + 1)]
      have hrange_eq : φ.range = Subgroup.zpowers (g ^ (q + 1)) := by
        apply le_antisymm
        · rintro _ ⟨u, rfl⟩
          obtain ⟨k, rfl⟩ := hg u
          refine ⟨k, ?_⟩
          change (g ^ (q + 1)) ^ k = (g ^ k) ^ (q + 1)
          rw [← zpow_natCast g, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        · rintro _ ⟨k, rfl⟩
          refine ⟨g ^ k, ?_⟩
          change (g ^ k) ^ (q + 1) = (g ^ (q + 1)) ^ k
          rw [← zpow_natCast (g ^ k), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      calc (Finset.univ.filter (· ∈ φ.range)).card
          = Fintype.card φ.range := by
            rw [Fintype.card_subtype]
        _ = Nat.card φ.range := (Nat.card_eq_fintype_card).symm
        _ = Nat.card (Subgroup.zpowers (g ^ (q + 1))) := by rw [hrange_eq]
        _ = q - 1 := by rw [Nat.card_zpowers, hord_phi]
    rw [hr_card] at hsum
    exact mul_left_cancel₀ (by omega : q - 1 ≠ 0) (by linarith)
  have hfib_cu : (Finset.univ.filter fun u : Eˣ => φ u = cu).card = q + 1 := by
    obtain ⟨v, hv⟩ := hcu_mem
    rw [← hker_card]
    apply Finset.card_bij (fun u _ => u * v⁻¹)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [map_mul, map_inv, hu, hv, mul_inv_cancel]
    · intro u₁ _ u₂ _ h; exact mul_right_cancel h
    · intro w hw
      refine ⟨w * v, ?_, mul_inv_cancel_right w v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [map_mul, hw, one_mul, hv]
  rw [← hfib_cu]
  apply Finset.card_bij (fun z hz =>
    Units.mk0 (e z) (by
      intro h0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hpow := hQ_eq_pow z
      rw [h0, zero_pow (by omega : q + 1 ≠ 0), hz] at hpow
      exact hc (ι.injective (by simpa using hpow.symm))))
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    ext; change (e z) ^ (q + 1) = ι c
    rw [hQ_eq_pow, hz]
  · intro z₁ _ z₂ _ h
    exact e.injective (congrArg Units.val h)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨e.symm u.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply ι.injective
      rw [← hQ_eq_pow, e.apply_symm_apply]
      exact congrArg Units.val hu
    · ext; exact e.apply_symm_apply u.1

end Char2

end ArfPlaneFibersHelper

theorem Conjectures.Liuxiv.ArfPlaneFibers : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
  [Algebra (ZMod 2) F] (b : F),
  let q := Fintype.card F
  let Q := fun z : F × F => z.1 ^ 2 + z.1 * z.2 + b ^ 2 * z.2 ^ 2
  let split := Algebra.trace (ZMod 2) F b = 0
  (split ↔ ∃ t : F, t ^ 2 + t + b ^ 2 = 0) ∧
  ∀ c : F, (Finset.univ.filter fun z => Q z = c).card =
    if split then (if c = 0 then 2 * q - 1 else q - 1)
    else (if c = 0 then 1 else q + 1)) := by
  intro F _ _ _ _ _ b q Q split
  have hiff : split ↔ ∃ t : F, t ^ 2 + t + b ^ 2 = 0 :=
    ArfPlaneFibersHelper.split_iff_exists_root b
  refine ⟨hiff, fun c => ?_⟩
  by_cases hs : split
  · rw [ite_eq_left hs]
    obtain ⟨t, ht⟩ := hiff.mp hs
    exact ArfPlaneFibersHelper.fiber_split b c t ht
  · rw [ite_eq_right hs]
    have hno : ∀ t : F, t ^ 2 + t + b ^ 2 ≠ 0 := by
      intro t ht; exact hs (hiff.mpr ⟨t, ht⟩)
    split_ifs with hc
    · subst hc; exact ArfPlaneFibersHelper.fiber_nonsplit_zero b hno
    · exact ArfPlaneFibersHelper.fiber_nonsplit_ne_zero b c hc hno
