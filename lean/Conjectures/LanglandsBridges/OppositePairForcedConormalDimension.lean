import Mathlib

namespace OP
open MvPolynomial
open scoped nonZeroDivisors
noncomputable section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

def form (K : Type) [Field K] [Algebra k K] (l : Fin m → k) : MvPolynomial (Fin m) K :=
  ∑ i, C (algebraMap k K (l i)) * X i

def bad (k : Type) [Field k] [Algebra k K] (p : Ideal (MvPolynomial (Fin m) K)) :
    Submodule k (Fin m → k) := by
  refine { carrier := {l | form K l ∈ p}, add_mem' := ?_, zero_mem' := by simp [form],
           smul_mem' := ?_ }
  · intro x y hx hy
    change form K (x + y) ∈ p
    simpa only [form,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib] using
      (show form K x + form K y ∈ p from p.add_mem hx hy)
  · intro c x hx
    change form K (c • x) ∈ p
    simpa only [form,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum] using
      (show C (algebraMap k K c) * form K x ∈ p from p.mul_mem_left _ hx)

lemma choose_form (k : Type) [Field k] [Algebra k K] [Infinite k]
    (I : Ideal (MvPolynomial (Fin m) K)) :
    ∃ l : Fin m → k, ∀ p ∈ I.minimalPrimes, (∃ i : Fin m, X i ∉ p) → form K l ∉ p := by
  let S : Set (Ideal (MvPolynomial (Fin m) K)) :=
    {p | p ∈ I.minimalPrimes ∧ ∃ i : Fin m, X i ∉ p}
  have hS : S.Finite := (I.finite_minimalPrimes_of_isNoetherianRing).subset (fun _ hp => hp.1)
  let : Finite ↥S := hS.to_subtype
  have hn (p : ↥S) : bad k p.val ≠ ⊤ := by
    intro he
    obtain ⟨i,hi⟩ := p.property.2
    have hx : Pi.single i (1 : k) ∈ bad k p.val := by rw [he]; exact Submodule.mem_top
    change form K (Pi.single i (1 : k)) ∈ p.val at hx
    apply hi
    have hEq : form K (Pi.single i (1 : k)) = X i := by
      rw [form,Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    exact hEq ▸ hx
  obtain ⟨l,hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun p : ↥S => bad k p.val) hn
  exact ⟨l,fun p hp h => hl ⟨p,hp,h⟩⟩

def coneLine (x : Fin m → K) :=
  MvPolynomial.aeval (R := K) (fun i => Polynomial.X * Polynomial.C (x i))

lemma eval_line (x : Fin m → K) (t : K) (f : MvPolynomial (Fin m) K) :
    Polynomial.eval t (coneLine x f) = MvPolynomial.aeval (t • x) f := by
  have he : (Polynomial.aeval t).comp (coneLine x) = MvPolynomial.aeval (R := K) (t • x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [coneLine]
    exact mul_comm _ _
  simpa using DFunLike.congr_fun he f

lemma choose_regular (k : Type) [Field k] [Algebra k K] [Infinite k] [Infinite K]
    (Y : Set (Fin m → K)) (hY : ∀ c : K, ∀ x ∈ Y, c • x ∈ Y)
    (hn : ∃ x ∈ Y, x ≠ 0) :
    ∃ l : Fin m → k, Ideal.Quotient.mk (vanishingIdeal K Y) (form K l) ∈
      (MvPolynomial (Fin m) K ⧸ vanishingIdeal K Y)⁰ := by
  obtain ⟨l,hl⟩ := choose_form k (vanishingIdeal K Y)
  refine ⟨l,mem_nonZeroDivisors_iff_right.mpr ?_⟩
  intro z hz
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem] at hz
  rw [Ideal.Quotient.eq_zero_iff_mem,mem_vanishingIdeal_iff]
  intro x hx
  obtain ⟨y,hy,hny,t,rfl⟩ : ∃ y ∈ Y, y ≠ 0 ∧ ∃ t : K, t • y = x := by
    by_cases he : x = 0
    · obtain ⟨y,hy,hn'⟩ := hn
      exact ⟨y,hy,hn',0,by rw [zero_smul,he]⟩
    · exact ⟨x,hx,he,1,one_smul _ _⟩
  have hker : vanishingIdeal K Y ≤ RingHom.ker (coneLine y) := by
    intro g hg
    rw [RingHom.mem_ker]
    apply Polynomial.funext
    intro c
    rw [eval_line,Polynomial.eval_zero]
    exact hg _ (hY c _ hy)
  have : (RingHom.ker (coneLine y)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p,hp,hle⟩ := Ideal.exists_minimalPrimes_le hker
  have hq : ∃ i : Fin m, X i ∉ p := by
    by_contra! h
    apply hny
    funext i
    have he : coneLine y (X i) = 0 := hle (h i)
    have hu := eval_line y 1 (X i)
    simpa [he] using hu.symm
  have hf : f ∈ p := (hp.1.1.mem_or_mem (hp.1.2 hz)).resolve_right (hl p hp hq)
  have he : coneLine y f = 0 := hle hf
  rw [← eval_line,he,Polynomial.eval_zero]

end
end OP

namespace OP
open MvPolynomial
open scoped nonZeroDivisors
noncomputable section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

def dim (Y : Set (Fin m → K)) :=
  ringKrullDim (MvPolynomial (Fin m) K ⧸ vanishingIdeal K Y)

lemma dim_nonneg (Y : Set (Fin m → K)) (h : 0 ∈ Y) : 0 ≤ dim Y := by
  have hn : vanishingIdeal K Y ≠ ⊤ := by
    intro he
    have hm : (1 : MvPolynomial (Fin m) K) ∈ vanishingIdeal K Y := by rw [he]; trivial
    have e := hm 0 h
    rw [map_one] at e
    exact one_ne_zero e
  have : Nontrivial (MvPolynomial (Fin m) K ⧸ vanishingIdeal K Y) :=
    Ideal.Quotient.nontrivial_iff.mpr hn
  exact ringKrullDim_nonneg_of_nontrivial

def cut (Y : Set (Fin m → K)) (l : Fin m → k) :=
  {x ∈ Y | (∑ i, algebraMap k K (l i) * x i) = 0}

lemma cut_zero (Y : Set (Fin m → K)) (h : 0 ∈ Y) (l : Fin m → k) : 0 ∈ cut Y l :=
  ⟨h,by simp⟩

lemma cut_cone (Y : Set (Fin m → K)) (hY : ∀ c : K, ∀ x ∈ Y, c • x ∈ Y)
    (l : Fin m → k) : ∀ c : K, ∀ x ∈ cut Y l, c • x ∈ cut Y l := by
  rintro c x ⟨hx,he⟩
  refine ⟨hY _ _ hx,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,he,mul_zero]

lemma drop (k : Type) [Field k] [Algebra k K] [Infinite k] [Infinite K]
    (Y : Set (Fin m → K)) (hY : ∀ c : K, ∀ x ∈ Y, c • x ∈ Y)
    (hn : ∃ x ∈ Y, x ≠ 0) : ∃ l : Fin m → k, dim (cut Y l) + 1 ≤ dim Y := by
  obtain ⟨l,hl⟩ := choose_regular k Y hY hn
  have he : vanishingIdeal K Y ≤ vanishingIdeal K (cut Y l) :=
    vanishingIdeal_anti_mono fun _ hx => hx.1
  refine ⟨l,ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor he)
    (Ideal.Quotient.factor_surjective _) hl ?_⟩
  rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem,mem_vanishingIdeal_iff]
  rintro x ⟨_,hx⟩
  simpa [form] using hx

lemma separate (k : Type) [Field k] [Algebra k K] [Infinite k] [Infinite K]
    (Y : Set (Fin m → K)) (h0 : 0 ∈ Y) (hY : ∀ c : K, ∀ x ∈ Y, c • x ∈ Y)
    (d : ℕ) (hd : dim Y < (d : WithBot ENat) + 1) :
    ∃ A : Matrix (Fin d) (Fin m) k, ∀ x ∈ Y, (A.map (algebraMap k K)).mulVec x = 0 → x = 0 := by
  induction d generalizing Y with
  | zero =>
    refine ⟨0,fun x hx _ => ?_⟩
    by_contra hn
    obtain ⟨l,hl⟩ := drop k Y hY ⟨x,hx,hn⟩
    have hh := dim_nonneg _ (cut_zero Y h0 l)
    rw [Nat.cast_zero] at hd
    exact (not_lt_of_ge ((add_le_add_left hh 1).trans hl)) hd
  | succ n ih =>
    by_cases hn : ∃ x ∈ Y, x ≠ 0
    · obtain ⟨l,hl⟩ := drop k Y hY hn
      have hu : dim (cut Y l) < (n : WithBot ENat) + 1 := by
        by_contra! he
        rw [Nat.cast_succ] at hd
        exact (not_lt_of_ge ((add_le_add_left he 1).trans hl)) hd
      obtain ⟨A,hA⟩ := ih _ (cut_zero Y h0 l) (cut_cone Y hY l) hu
      let B : Matrix (Fin (n+1)) (Fin m) k := Matrix.of (Fin.cons l fun i => A i)
      refine ⟨B,fun x hx e => hA x ⟨hx,?_⟩ ?_⟩
      · exact congrFun e 0
      · funext i
        simpa [B,Matrix.mulVec, dotProduct] using congrFun e i.succ
    · push Not at hn
      exact ⟨0,fun x hx _ => hn x hx⟩

end
end OP

namespace OP
open MvPolynomial
open scoped nonZeroDivisors
noncomputable section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

lemma kernel_matrix {d r : ℕ} (A : Matrix (Fin d) (Fin m) k) (he : r + d ≤ m) :
    ∃ (B : Matrix (Fin m) (Fin r) k) (L : Matrix (Fin r) (Fin m) k), A * B = 0 ∧ L * B = 1 := by
  let f := Matrix.toLin' A
  have hd : Module.finrank k (Fin r → k) ≤ Module.finrank k (LinearMap.ker f) := by
    have h₁ := f.finrank_range_add_finrank_ker
    have h₂ := (LinearMap.range f).finrank_le
    simp only [Module.finrank_pi,Fintype.card_fin] at h₁ h₂ ⊢
    omega
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp hd
  let b := (LinearMap.ker f).subtype.comp g
  have hb : Function.Injective b := (LinearMap.ker f).subtype_injective.comp hg
  obtain ⟨l,hl⟩ := b.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hb)
  have hf : f.comp b = 0 := by
    apply LinearMap.ext
    intro v
    exact (g v).property
  refine ⟨LinearMap.toMatrix' b,LinearMap.toMatrix' l,?_,?_⟩
  · have hh := congrArg LinearMap.toMatrix' hf
    rw [LinearMap.toMatrix'_comp,map_zero] at hh
    simpa only [f,LinearMap.toMatrix'_toLin'] using hh
  · rw [← LinearMap.toMatrix'_comp,hl,LinearMap.toMatrix'_id]

lemma avoid (k : Type) [Field k] [Algebra k K] [Infinite k] [Infinite K]
    (Y : Set (Fin m → K)) (h0 : 0 ∈ Y) (hY : ∀ c : K, ∀ x ∈ Y, c • x ∈ Y)
    (d r : ℕ) (hd : dim Y < (d : WithBot ENat) + 1) (he : r + d ≤ m) :
    ∃ B : Matrix (Fin m) (Fin r) k, ∀ x : Fin r → K,
      (B.map (algebraMap k K)).mulVec x ∈ Y → x = 0 := by
  obtain ⟨A,hA⟩ := separate k Y h0 hY d hd
  obtain ⟨B,L,hB,hL⟩ := kernel_matrix A he
  refine ⟨B,fun x hx => ?_⟩
  have hu := hA _ hx (by
    rw [Matrix.mulVec_mulVec,← Matrix.map_mul,hB,Matrix.map_zero _ (map_zero _),Matrix.zero_mulVec])
  have ht := congrArg (L.map (algebraMap k K)).mulVec hu
  rw [Matrix.mulVec_mulVec,← Matrix.map_mul,hL,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec,Matrix.mulVec_zero] at ht
  exact ht

lemma dimension (k : Type) [Field k] [Algebra k K] [Infinite k] [Infinite K]
    (Y : Set (Fin m → K)) (h0 : 0 ∈ Y) (hY : ∀ c : K, ∀ x ∈ Y, c • x ∈ Y)
    (n : ℤ) (hn : 0 ≤ n)
    (h : ∀ r : ℕ, ∀ B : Matrix (Fin m) (Fin r) k, (∀ x : Fin r → K,
      (B.map (algebraMap k K)).mulVec x ∈ Y → x = 0) → (r : ℤ) ≤ n) :
    (((m : ℤ) - n).toNat : WithBot ENat) ≤ dim Y := by
  by_contra! hd
  cases hq : ((m : ℤ) - n).toNat with
  | zero =>
    rw [hq,Nat.cast_zero] at hd
    exact (dim_nonneg _ h0).not_gt hd
  | succ d =>
    rw [hq,Nat.cast_succ] at hd
    obtain ⟨B,hB⟩ := avoid k Y h0 hY d (m-d) hd (by omega)
    have hh := h _ B hB
    omega

end
end OP

namespace OP
open MvPolynomial

lemma scale {K : Type} [Field K] {m : ℕ} (Y : Set (Fin m → K)) (u : Fin m → K)
    (hu : ∀ i, u i ≠ 0) :
    let B := fun x : Fin m → K => fun i => x i / (u i)^2
    ringKrullDim (MvPolynomial (Fin m) K ⧸ vanishingIdeal K (B '' Y)) =
      ringKrullDim (MvPolynomial (Fin m) K ⧸ vanishingIdeal K Y) := by
  intro B
  let I := vanishingIdeal K Y
  let a : (MvPolynomial (Fin m) K) →ₐ[K] (MvPolynomial (Fin m) K) := aeval (fun i => C ((u i ^ 2)⁻¹) * X i)
  let b : (MvPolynomial (Fin m) K) →ₐ[K] (MvPolynomial (Fin m) K) := aeval (fun i => C (u i ^ 2) * X i)
  have ab : a.comp b = AlgHom.id K (MvPolynomial (Fin m) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [a,b,AlgHom.comp_apply,aeval_X,map_mul,aeval_C,algebraMap_eq,
      AlgHom.id_apply]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero 2 (hu i)),map_one,one_mul]
  let f : (MvPolynomial (Fin m) K) →+* (MvPolynomial (Fin m) K) ⧸ I := (Ideal.Quotient.mk I).comp a.toRingHom
  have fs : Function.Surjective f := by
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨b p, ?_⟩
    change Ideal.Quotient.mk I ((a.comp b) p) = _
    rw [ab]
    rfl
  have af (x : Fin m → K) : (aeval x).comp a = aeval (B x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [a,B,AlgHom.comp_apply,aeval_X,map_mul,aeval_C,div_eq_mul_inv]
    exact mul_comm _ _
  have ker : vanishingIdeal K (B '' Y) = RingHom.ker f := by
    ext p
    rw [mem_vanishingIdeal_iff,RingHom.mem_ker]
    change _ ↔ Ideal.Quotient.mk I (a p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,mem_vanishingIdeal_iff,Set.forall_mem_image]
    exact forall_congr' fun x => forall_congr' fun _ =>
      iff_of_eq (congrArg (fun h : (MvPolynomial (Fin m) K) →ₐ[K] K => h p = 0) (af x).symm)
  rw [ker]
  exact (RingHom.quotientKerEquivOfSurjective fs).ringKrullDim

end OP


theorem Conjectures.LanglandsBridges.OppositePairForcedConormalDimension : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K]
      (m : ℕ) (C q : ℤ) (H : ℤ → ℕ)
      (Y : Set (Fin m → K)),
      let I := MvPolynomial.vanishingIdeal K Y
      let W := MvPolynomial (Fin m) K
      let dim := ringKrullDim (W ⧸ I)
      let d := fun i : ℕ => (↑(i : ENat) : WithBot ENat)
      let fibre := fun r : ℕ =>
        ∃ (N : ℕ) (j : Fin N → ℤ)
          (P : Fin N → ℤ → ℕ) (F : ℕ → ℤ → ℕ),
          (∀ a, C ≤ j a) ∧
          (∀ a i, P a i ≠ 0 → (m : ℤ) ≤ -i) ∧
          (∀ i, F 0 i = 0) ∧
          (∀ (a : Fin N) i, F (a.val+1) i ≤ F a.val i + P a (i + j a)) ∧
          (∀ t, F N (-(m : ℤ)-t+r) = H t)
      let avoid := fun (r : ℕ) (A : Matrix (Fin m) (Fin r) k) =>
        ∀ x : Fin r → K, ((A.map (algebraMap k K)).mulVec x ∈ Y → x = 0)
      0 < m → 0 ∈ Y → MvPolynomial.zeroLocus K I = Y →
      (∀ a : K, ∀ y ∈ Y, a • y ∈ Y) →
      (∃ t, t ≤ q ∧ H t ≠ 0) →
      (∀ (r : ℕ) (A : Matrix (Fin m) (Fin r) k), avoid r A → fibre r) →
      ∃ j₀ : ℤ, H j₀ ≠ 0 ∧ (∀ t, H t ≠ 0 → j₀ ≤ t) ∧ C ≤ j₀ ∧ j₀ ≤ q ∧
        (∀ r : ℕ, fibre r → (r : ℤ) ≤ j₀-C) ∧
        d ((m : ℤ)-(q-C)).toNat ≤ d ((m : ℤ)-(j₀-C)).toNat ∧
        d ((m : ℤ)-(j₀-C)).toNat ≤ dim ∧
        (∀ u : Fin m → K, (∀ i, u i ≠ 0) →
          let B := fun x : Fin m → K => fun i => x i / (u i)^2
          ringKrullDim (W ⧸ MvPolynomial.vanishingIdeal K (B '' Y)) = dim)) := by
  classical
  intro k K _ _ _ _ _ m C q H Y I W dim d fibre avoid _ h0 _ hY hH hf
  have hb (r : ℕ) (hr : fibre r) (t : ℤ) (ht : H t ≠ 0) : C + r ≤ t := by
    by_contra! hn
    obtain ⟨N,j,P,F,hj,hP,hF,hstep,hend⟩ := hr
    let v := -(m : ℤ) - t + r
    have hz (s : ℕ) (hs : s ≤ N) : F s v = 0 := by
      induction s with
      | zero => exact hF _
      | succ s ih =>
        let i : Fin N := ⟨s,hs⟩
        have hp : P i (v + j i) = 0 := by
          by_contra hne
          have hh := hP i _ hne
          have hu := hj i
          unfold v at hh
          omega
        have he : F (s+1) v ≤ F s v + P i (v+j i) := hstep i v
        rw [ih (by omega),hp,zero_add] at he
        exact Nat.eq_zero_of_le_zero he
    apply ht
    rw [← hend]
    exact hz N le_rfl
  have hf0 : fibre 0 := hf 0 0 (fun _ _ => Subsingleton.elim _ _)
  obtain ⟨t,ht,hn⟩ := hH
  obtain ⟨j,hj,hmin⟩ := Int.exists_least_of_bdd (P := fun z => H z ≠ 0)
    ⟨C,fun z hz => by have h := hb 0 hf0 z hz; simpa using h⟩ ⟨t,hn⟩
  have hc : C ≤ j := by simpa using hb 0 hf0 j hj
  have hq := (hmin _ hn).trans ht
  have hr (r : ℕ) (h : fibre r) : (r : ℤ) ≤ j-C := by have hh := hb r h j hj; omega
  refine ⟨j,hj,hmin,hc,hq,hr,?_,?_,OP.scale Y⟩
  · unfold d
    rw [WithBot.coe_le_coe]
    exact_mod_cast (show ((m : ℤ)-(q-C)).toNat ≤ ((m : ℤ)-(j-C)).toNat from by omega)
  · unfold d
    rw [WithBot.coe_natCast]
    exact OP.dimension k Y h0 hY (j-C) (by omega) (fun r A he => hr r (hf r A he))
