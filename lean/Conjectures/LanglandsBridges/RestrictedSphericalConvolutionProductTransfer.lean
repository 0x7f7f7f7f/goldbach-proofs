import Mathlib

namespace LWConv
open scoped Classical

def Rep {U : Type} [Group U] (D : Subgroup U)
    (h : U → ℂ) (n : ℕ) (c : Fin n → U) :=
  (∀ i j, ((c i)⁻¹*c j ∈ D → i = j)) ∧
  (∀ t, (h t ≠ 0 → ∃ i, (c i)⁻¹*t ∈ D))

def Heck {U R : Type} [Group U] [CommRing R] [Algebra ℂ R]
    (D : Subgroup U) (q : R →ₗ[ℂ] (U → ℂ)) :=
  Function.Injective q ∧
  (∀ h, (h ∈ Set.range q ↔
    (∀ i ∈ D, ∀ j ∈ D, ∀ t, h (i*t*j) = h t) ∧ ∃ n c, Rep D h n c)) ∧
  (∀ t, q 1 t = if t ∈ D then 1 else 0) ∧
  ∀ r s n c, (Rep D (q r) n c →
    ∀ t, q (r*s) t = ∑ i, q r (c i) * q s ((c i)⁻¹*t))

def BasisElt {U : Type} [Group U] (D : Subgroup U) (h : U → ℂ) :=
  ∃ g : U, ∀ t : U, h t = if (∃ a ∈ D, ∃ b ∈ D, t = a*g*b) then 1 else 0

-- Delete one whole double coset at a time from a finite cover by right cosets.
theorem localSpan {U R : Type} [Group U] [CommRing R] [Algebra ℂ R]
    (D : Subgroup U) (q : R →ₗ[ℂ] (U → ℂ)) (hq : Heck D q) (x : R) :
    x ∈ Submodule.span ℂ {r : R | BasisElt D (q r)} := by
  let W := Submodule.span ℂ {r : R | BasisElt D (q r)}
  have image (r : R) := (hq.2.1 (q r)).mp ⟨r, rfl⟩
  obtain ⟨n, c, sep, cov⟩ := (image x).2
  suffices aux : ∀ (s : Finset (Fin n)) (r : R),
      (∀ t, q r t ≠ 0 → ∃ i ∈ s, (c i)⁻¹ * t ∈ D) → r ∈ W by
    apply aux Finset.univ
    intro t ht
    obtain ⟨i, hi⟩ := cov t ht
    exact ⟨i, Finset.mem_univ _, hi⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro r cover
    have hr : r = 0 := by
      apply hq.1
      rw [map_zero]
      funext t
      by_contra hn
      obtain ⟨i, hi, _⟩ := cover t hn
      exact Finset.notMem_empty i hi
    rw [hr]
    exact W.zero_mem
  | @insert i s _ ih =>
    intro r cover
    let orbit := fun t : U => ∃ a ∈ D, ∃ b ∈ D, t = a * c i * b
    have const (t : U) (ht : orbit t) : q r t = q r (c i) := by
      obtain ⟨a, ha, b, hb, rfl⟩ := ht
      exact (image r).1 a ha b hb _
    have shrink (t : U) (ht : q r t ≠ 0) (ho : ¬ orbit t) :
        ∃ k ∈ s, (c k)⁻¹ * t ∈ D := by
      obtain ⟨k, hk, hkt⟩ := cover t ht
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact False.elim (ho ⟨1, D.one_mem, _, hkt, by rw [one_mul, mul_inv_cancel_left]⟩)
      · exact ⟨k, hk, hkt⟩
    by_cases hz : q r (c i) = 0
    · exact ih r (fun t ht => shrink t ht (fun ho => ht ((const t ho).trans hz)))
    let h : U → ℂ := fun t => if orbit t then 1 else 0
    have hh : h ∈ Set.range q := by
      apply (hq.2.1 h).mpr
      constructor
      · intro a ha b hb t
        have iff : orbit (a*t*b) ↔ orbit t := by
          constructor
          · rintro ⟨p, hp, z, hz', he⟩
            refine ⟨a⁻¹ * p, D.mul_mem (D.inv_mem ha) hp, z * b⁻¹,
              D.mul_mem hz' (D.inv_mem hb), ?_⟩
            calc
              t = a⁻¹ * (a * t * b) * b⁻¹ := by group
              _ = _ := by rw [he]; group
          · rintro ⟨p, hp, z, hz', rfl⟩
            exact ⟨a * p, D.mul_mem ha hp, z * b, D.mul_mem hz' hb, by group⟩
        simp only [h, iff]
      · refine ⟨n, c, sep, ?_⟩
        intro t ht
        have ho : orbit t := by
          by_contra hno
          exact ht (ite_eq_right hno)
        obtain ⟨k, _, hk⟩ := cover t (by rw [const t ho]; exact hz)
        exact ⟨k, hk⟩
    obtain ⟨b, hb⟩ := hh
    have wb : b ∈ W := Submodule.subset_span (show BasisElt D (q b) from
      ⟨c i, fun t => by rw [hb]⟩)
    have rest : r - q r (c i) • b ∈ W := by
      apply ih
      intro t ht
      rw [map_sub, map_smul, hb, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ht
      by_cases ho : orbit t
      · simp only [h, ite_eq_left ho, mul_one, const t ho, sub_self, ne_eq, not_true_eq_false] at ht
      · simp only [h, ite_eq_right ho, mul_zero, sub_zero] at ht
        exact shrink t ht ho
    exact (sub_add_cancel r (q r (c i) • b)) ▸ W.add_mem rest (W.smul_mem _ wb)

end LWConv

namespace LWConv

theorem finiteSpan {V : Type} (R : V → Type)
    [∀ v, CommRing (R v)] [∀ v, Algebra ℂ (R v)]
    {U : Type} [CommRing U] [Algebra ℂ U] (i : ∀ v, R v →ₐ[ℂ] U)
    (b : ∀ v, R v → Prop)
    (all : ∀ v r, r ∈ Submodule.span ℂ {x : R v | b v x}) (D : Set V) :
    Submodule.span ℂ {z : U | ∃ (s : Finset V) (h : ∀ v, R v),
      (s : Set V) ⊆ D ∧ (∀ v ∈ s, b v (h v)) ∧ z = ∏ v ∈ s, i v (h v)} =
      (Algebra.adjoin ℂ {p : U | ∃ v ∈ D, ∃ r, p = i v r}).toSubmodule := by
  classical
  let gens := {p : U | ∃ v ∈ D, ∃ r, p = i v r}
  let tensors := {z : U | ∃ (s : Finset V) (h : ∀ v, R v),
      (s : Set V) ⊆ D ∧ (∀ v ∈ s, b v (h v)) ∧ z = ∏ v ∈ s, i v (h v)}
  let W := Submodule.span ℂ tensors
  change W = (Algebra.adjoin ℂ gens).toSubmodule
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, h, hs, _, rfl⟩
    exact (Algebra.adjoin ℂ gens).prod_mem
      (fun w hw => Algebra.subset_adjoin ⟨w, hs hw, h w, rfl⟩)
  have one : (1 : U) ∈ W :=
    Submodule.subset_span ⟨∅, fun _ => 1, by simp, by simp, by simp⟩
  -- Expand the new local factor, leaving all other coordinates unchanged.
  have fresh (v : V) (hv : v ∈ D) (s : Finset V) (h : ∀ w, R w)
      (hs : (s : Set V) ⊆ D) (hb : ∀ w ∈ s, b w (h w)) (hn : v ∉ s) (r : R v) :
      i v r * (∏ w ∈ s, i w (h w)) ∈ W := by
    refine Submodule.span_induction
      (p := fun t _ => i v t * (∏ w ∈ s, i w (h w)) ∈ W) ?_ ?_ ?_ ?_ (all v r)
    · intro x hx
      apply Submodule.subset_span
      refine ⟨insert v s, Function.update h v x, ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hv
        · exact hs hw
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [Function.update_self]
          exact hx
        · rw [Function.update_of_ne (show w ≠ v from fun he => hn (he ▸ hw))]
          exact hb _ hw
      · rw [Finset.prod_insert hn, Function.update_self]
        apply congrArg (fun y => i v x * y)
        apply Finset.prod_congr rfl
        intro w hw
        rw [Function.update_of_ne (show w ≠ v from fun he => hn (he ▸ hw))]
    · rw [map_zero, zero_mul]
      exact W.zero_mem
    · intro x y _ _ hx hy
      rw [map_add, add_mul]
      exact W.add_mem hx hy
    · intro a x _ hx
      rw [map_smul, smul_mul_assoc]
      exact W.smul_mem _ hx
  -- When a place repeats, multiply its two factors locally first.
  have stable (v : V) (hv : v ∈ D) (r : R v) (z : U) (hz : z ∈ W) : i v r * z ∈ W := by
    refine Submodule.span_induction (p := fun t _ => i v r * t ∈ W) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨s, h, hs, hb, rfl⟩
      by_cases hm : v ∈ s
      · rw [← Finset.mul_prod_erase s (fun w => i w (h w)) hm, ← mul_assoc, ← map_mul]
        exact fresh v hv (s.erase v) h
          (fun _ hw => hs (Finset.mem_erase.mp hw).2)
          (fun w hw => hb w (Finset.mem_erase.mp hw).2)
          (Finset.notMem_erase _ _) _
      · exact fresh v hv s h hs hb hm r
    · rw [mul_zero]
      exact W.zero_mem
    · intro x y _ _ hx hy
      rw [mul_add]
      exact W.add_mem hx hy
    · intro a x _ hx
      rw [mul_smul_comm]
      exact W.smul_mem _ hx
  intro z hz
  change z ∈ Algebra.adjoin ℂ gens at hz
  have preserve : ∀ y ∈ W, z * y ∈ W := by
    refine Algebra.adjoin_induction (p := fun x _ => ∀ y ∈ W, x * y ∈ W) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨v, hv, r, rfl⟩
      exact stable v hv r
    · intro a y hy
      rw [← Algebra.smul_def]
      exact W.smul_mem _ hy
    · intro x y _ _ hx hy u hu
      rw [add_mul]
      exact W.add_mem (hx u hu) (hy u hu)
    · intro x y _ _ hx hy u hu
      rw [mul_assoc]
      exact hx _ (hy _ hu)
  simpa only [mul_one] using preserve 1 one

end LWConv

namespace LWConv
noncomputable section

variable {V : Type}

abbrev Pol (R : V → Type) := MvPolynomial (Σ v, R v) ℂ

def X (R : V → Type) (v : V) (r : R v) : Pol R :=
  MvPolynomial.X (⟨v, r⟩ : Σ v, R v)

variable (R : V → Type) [∀ v, CommRing (R v)] [∀ v, Algebra ℂ (R v)]

def rel : Ideal (Pol R) :=
  Ideal.span {p : Pol R | ∃ v : V,
    (∃ r s : R v, p = X R v (r+s) - X R v r - X R v s ∨
      p = X R v (r*s) - X R v r * X R v s) ∨
    ∃ z : ℂ, p = X R v (algebraMap ℂ (R v) z) - MvPolynomial.C z}

abbrev Restricted := Pol R ⧸ rel R

-- Each variable defines a unital algebra homomorphism at its own place.
def place (v : V) : R v →ₐ[ℂ] Restricted R := by
  let i := fun r => Ideal.Quotient.mk (rel R) (X R v r)
  have add (r s : R v) : i (r+s) = i r + i s := by
    have hz : Ideal.Quotient.mk (rel R) (X R v (r+s) - X R v r - X R v s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨v, Or.inl ⟨r, s, Or.inl rfl⟩⟩)
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at hz
    exact hz.trans (add_comm _ _)
  have mul (r s : R v) : i (r*s) = i r * i s := by
    have hz : Ideal.Quotient.mk (rel R) (X R v (r*s) - X R v r * X R v s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨v, Or.inl ⟨r, s, Or.inr rfl⟩⟩)
    rw [map_sub, map_mul, sub_eq_zero] at hz
    exact hz
  have scalar (z : ℂ) : i (algebraMap ℂ (R v) z) = algebraMap ℂ (Restricted R) z := by
    have hz : Ideal.Quotient.mk (rel R)
        (X R v (algebraMap ℂ (R v) z) - MvPolynomial.C z) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨v, Or.inr ⟨z, rfl⟩⟩)
    rw [map_sub, sub_eq_zero, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap] at hz
    exact hz
  let f : R v →+* Restricted R :=
    { toFun := i
      map_add' := add
      map_mul' := mul
      map_zero' := by simpa using scalar 0
      map_one' := by simpa using scalar 1 }
  refine AlgHom.mk' f ?_
  intro z x
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg (fun c => c * i x) (scalar z)

theorem extend {S : Type} [CommRing S] [Algebra ℂ S] (φ : ∀ v, R v →ₐ[ℂ] S) :
    ∃! e : Restricted R →ₐ[ℂ] S, ∀ v r, e (place R v r) = φ v r := by
  let f : Pol R →ₐ[ℂ] S := MvPolynomial.aeval (fun z : Σ v, R v => φ z.1 z.2)
  have val (v : V) (r : R v) : f (X R v r) = φ v r := MvPolynomial.aeval_X _ _
  have kill : rel R ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro p ⟨v, (⟨r, s, rfl | rfl⟩ | ⟨z, rfl⟩)⟩
    · change f (X R v (r+s) - X R v r - X R v s) = 0
      rw [map_sub, map_sub, val, val, val, map_add, add_sub_cancel_left, sub_self]
    · change f (X R v (r*s) - X R v r * X R v s) = 0
      rw [map_sub, map_mul, val, val, val, map_mul, sub_self]
    · change f (X R v (algebraMap ℂ (R v) z) - MvPolynomial.C z) = 0
      rw [map_sub, val, AlgHom.commutes, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]
  let e := Ideal.Quotient.liftₐ (rel R) f (fun p hp => kill hp)
  have he (v : V) (r : R v) : e (place R v r) = φ v r := val v r
  refine ⟨e, he, ?_⟩
  intro g hg
  apply Ideal.Quotient.algHom_ext ℂ
  apply MvPolynomial.algHom_ext
  rintro ⟨v, r⟩
  exact (hg v r).trans (he v r).symm

theorem injective {G : Type} (S : ∀ v, R v →ₐ[ℂ] (G → ℂ))
    (inj : ∀ v, Function.Injective (S v)) (v : V) : Function.Injective (place R v) := by
  obtain ⟨e, he, _⟩ := extend R S
  intro x y h
  apply inj v
  rw [← he, ← he, h]

theorem character {G : Type} (S : ∀ v, R v →ₐ[ℂ] (G → ℂ)) (x : V → G) :
    ∃! e : Restricted R →ₐ[ℂ] ℂ, ∀ v r, e (place R v r) = S v r (x v) :=
  extend R (fun v => (Pi.evalAlgHom ℂ (fun _ : G => ℂ) (x v)).comp (S v))

end
end LWConv

theorem Conjectures.LanglandsBridges.RestrictedSphericalConvolutionProductTransfer : (by
  classical
  exact
    ∀ (V W G H : Type) [Group W] [Group G] [Group H]
      (Φ : V → W) (θ : W →* MulAut G) (η : W →* MulAut H)
      (f : G →* H) (a : W → H) (x : V → G) (y : V → H)
      (L M A B : V → Type) [∀ v, Group (L v)] [∀ v, Group (M v)]
      [∀ v, CommRing (A v)] [∀ v, Algebra ℂ (A v)]
      [∀ v, CommRing (B v)] [∀ v, Algebra ℂ (B v)]
      (K : ∀ v, Subgroup (L v)) (J : ∀ v, Subgroup (M v))
      (F : ∀ v, A v →ₗ[ℂ] (L v → ℂ)) (P : ∀ v, B v →ₗ[ℂ] (M v → ℂ))
      (S : ∀ v, A v →ₐ[ℂ] (G → ℂ)) (T : ∀ v, B v →ₐ[ℂ] (H → ℂ)),
      let rep := fun {U : Type} [Group U] (D : Subgroup U)
          (h : U → ℂ) (n : ℕ) (c : Fin n → U) =>
        (∀ i j, ((c i)⁻¹*c j ∈ D → i = j)) ∧
        (∀ t, (h t ≠ 0 → ∃ i, (c i)⁻¹*t ∈ D))
      let heck := fun {U R : Type} [Group U] [CommRing R] [Algebra ℂ R]
          (D : Subgroup U) (q : R →ₗ[ℂ] (U → ℂ)) =>
        Function.Injective q ∧
        (∀ h, (h ∈ Set.range q ↔
          (∀ i ∈ D, ∀ j ∈ D, ∀ t, h (i*t*j) = h t) ∧ ∃ n c, rep D h n c)) ∧
        (∀ t, q 1 t = if t ∈ D then 1 else 0) ∧
        ∀ r s n c, (rep D (q r) n c →
          ∀ t, q (r*s) t = ∑ i, q r (c i) * q s ((c i)⁻¹*t))
      let basisElt := fun {Q : Type} [Group Q] (D : Subgroup Q) (h : Q → ℂ) =>
        ∃ g : Q, ∀ t : Q, h t = if (∃ a ∈ D, ∃ b ∈ D, t = a*g*b) then 1 else 0
      let Pol := fun R : V → Type => MvPolynomial (Σ v, R v) ℂ
      let X := fun (R : V → Type) (v : V) (r : R v) =>
        (MvPolynomial.X (⟨v,r⟩ : Σ v, R v) : Pol R)
      let rel := fun (R : V → Type) [∀ v, CommRing (R v)] [∀ v, Algebra ℂ (R v)] =>
        Ideal.span {p : Pol R | ∃ v : V,
          (∃ r s : R v, p = X R v (r+s) - X R v r - X R v s ∨
            p = X R v (r*s) - X R v r * X R v s) ∨
          ∃ z : ℂ, p = X R v (algebraMap ℂ (R v) z) - MvPolynomial.C z}
      let U := Pol A ⧸ rel A
      let Z := Pol B ⧸ rel B
      let i := fun v (r : A v) => Ideal.Quotient.mk (rel A) (X A v r)
      let j := fun v (r : B v) => Ideal.Quotient.mk (rel B) (X B v r)
      let src := fun D : Set V =>
        Algebra.adjoin ℂ {p : U | ∃ v ∈ D, ∃ r, p = i v r}
      let tgt := fun D : Set V =>
        Algebra.adjoin ℂ {p : Z | ∃ v ∈ D, ∃ r, p = j v r}
      let eval := fun v t => f t * a (Φ v)
      let same := fun v =>
        ∃ h : H, y v = h * eval v (x v) * (η (Φ v) h)⁻¹
      (∀ g h, a (g*h) = a g * η g (a h)) →
      (∀ w t, f (θ w t) * a w = a w * η w (f t)) →
      (∀ v, heck (K v) (F v) ∧ heck (J v) (P v)) →
      (∀ v, Function.Injective (S v) ∧ Function.Injective (T v)) →
      (∀ v, ∃ r : B v →ₐ[ℂ] A v, ∀ h t, S v (r h) t = T v h (eval v t)) →
      (∀ v, ((∀ h, T v h (y v) = T v h (eval v (x v))) ↔ same v)) →
      (∀ v, Function.Injective (i v) ∧ Function.Injective (j v)) ∧
      (∀ D, Submodule.span ℂ {z : U | ∃ (s : Finset V) (h : ∀ v, A v),
        (s : Set V) ⊆ D ∧ (∀ v ∈ s, basisElt (K v) (F v (h v))) ∧
        z = ∏ v ∈ s, i v (h v)} = (src D).toSubmodule) ∧
      (∀ D, Submodule.span ℂ {z : Z | ∃ (s : Finset V) (h : ∀ v, B v),
        (s : Set V) ⊆ D ∧ (∀ v ∈ s, basisElt (J v) (P v (h v))) ∧
        z = ∏ v ∈ s, j v (h v)} = (tgt D).toSubmodule) ∧
      (∃! e : U →ₐ[ℂ] ℂ, ∀ v r, e (i v r) = S v r (x v)) ∧
      (∃! e : Z →ₐ[ℂ] ℂ, ∀ v r, e (j v r) = T v r (y v)) ∧
      ∃! br : Z →ₐ[ℂ] U,
        (∀ v r, ∃ b : A v, br (j v r) = i v b ∧
          ∀ t, S v b t = T v r (eval v t)) ∧
        (∀ D, ∀ z ∈ tgt D, br z ∈ src D) ∧
        ∀ (p : U →ₐ[ℂ] ℂ) (q : Z →ₐ[ℂ] ℂ),
          (∀ v r, p (i v r) = S v r (x v)) →
          (∀ v r, q (j v r) = T v r (y v)) →
          ∀ D, ((∀ z ∈ tgt D, q z = p (br z)) ↔ ∀ v ∈ D, same v)) := by
  classical
  intro V W G H _ _ _ Φ θ η f a x y L M A B _ _ _ _ _ _ K J F P S T
    rep heck basisElt Pol X rel U Z i j src tgt eval same _ _ model inj pull detect
  refine ⟨?_, ?_, ?_, LWConv.character A S x, LWConv.character B T y, ?_⟩
  · intro v
    exact ⟨LWConv.injective A S (fun w => (inj w).1) v,
      LWConv.injective B T (fun w => (inj w).2) v⟩
  · intro D
    exact LWConv.finiteSpan A (LWConv.place A)
      (fun v r => basisElt (K v) (F v r))
      (fun v => LWConv.localSpan (K v) (F v) (model v).1) D
  · intro D
    exact LWConv.finiteSpan B (LWConv.place B)
      (fun v r => basisElt (J v) (P v r))
      (fun v => LWConv.localSpan (J v) (P v) (model v).2) D
  -- Extend the prescribed local pullbacks into the source product.
  choose r hr using pull
  obtain ⟨br, act, unique⟩ : ∃! br : Z →ₐ[ℂ] U, ∀ v b, br (j v b) = i v (r v b) :=
    LWConv.extend B (fun v => (LWConv.place A v).comp (r v))
  refine ⟨br, ⟨fun v b => ⟨r v b, act v b, hr v b⟩, ?_, ?_⟩, ?_⟩
  · intro D z hz
    have preserve : tgt D ≤ (src D).comap br := by
      apply Algebra.adjoin_le
      rintro _ ⟨v, hv, b, rfl⟩
      change br (j v b) ∈ src D
      exact Algebra.subset_adjoin ⟨v, hv, r v b, act v b⟩
    exact preserve hz
  · intro p q hp hq D
    constructor
    · intro agree v hv
      apply (detect v).mp
      intro b
      have hj : j v b ∈ tgt D := Algebra.subset_adjoin ⟨v, hv, b, rfl⟩
      rw [← hq, agree _ hj, act, hp, hr]
    · intro matchAt
      -- Both characters agree on the generated algebra once they agree on its generators.
      have agree : tgt D ≤ q.equalizer (p.comp br) := by
        apply Algebra.adjoin_le
        rintro _ ⟨v, hv, b, rfl⟩
        change q (j v b) = p (br (j v b))
        rw [hq, act, hp, hr]
        exact (detect v).mpr (matchAt v hv) b
      exact fun _ hz => agree hz
  · intro other ho
    apply unique
    intro v b
    obtain ⟨c, hc, hS⟩ := ho.1 v b
    have he : c = r v b := by
      apply (inj v).1
      funext t
      rw [hS, hr]
    rw [hc, he]
