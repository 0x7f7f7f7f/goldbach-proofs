import Mathlib
import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.WDRestriction

namespace TameBridge

theorem roots (K : Type) [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : K) ≠ 0) :
    ∃ z : ℕ → K, (∀ n, IsPrimitiveRoot (z n) (ℓ^n)) ∧ ∀ n, z (n+1)^ℓ = z n := by
  have hp : ℓ.Prime := Fact.out
  let : NeZero (ℓ : K) := ⟨hℓ⟩
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K ℓ
  choose lift hlift using fun x : K => IsAlgClosed.exists_pow_nat_eq x hp.pos
  let w : ℕ → K := Nat.rec ξ (fun _ x => lift x)
  have step (n : ℕ) : w (n+1)^ℓ = w n := hlift _
  have prim (n : ℕ) : IsPrimitiveRoot (w n) (ℓ^(n+1)) := by
    induction n with
    | zero => exact (pow_one ℓ).symm ▸ hξ
    | succ n ih =>
      apply IsPrimitiveRoot.iff_orderOf.mpr
      apply orderOf_eq_prime_pow
      · rw [pow_succ' ℓ n,pow_mul,step]
        exact ih.pow_ne_one_of_pos_of_lt (pow_ne_zero n hp.ne_zero)
          (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self _))
      rw [pow_succ' ℓ (n+1),pow_mul,step]
      exact ih.pow_eq_one
  refine ⟨fun n => Nat.casesOn n 1 w, ?_, ?_⟩
  · rintro (_|n)
    · rw [pow_zero]
      exact (IsPrimitiveRoot.one : IsPrimitiveRoot (1 : K) 1)
    exact prim n
  rintro (_|n)
  · exact hξ.pow_eq_one
  exact step n
end TameBridge

namespace TameBridge

open IsLocalRing Finset

theorem fixed {F : Type} [Field F] (A : ValuationSubring (AlgebraicClosure F))
    (a : A.inertiaSubgroup F) {m : ℕ} (hm : (m : IsLocalRing.ResidueField A) ≠ 0)
    (z : AlgebraicClosure F) (hz : z^m = 1) : a.val.val z = z := by
  have mn : m ≠ 0 := by rintro rfl; simp at hm
  have mem : z ∈ A := by
    apply A.mem_of_valuation_le_one
    by_contra! h
    have lt := one_lt_pow₀ h mn
    rw [← map_pow, hz, map_one] at lt
    exact lt_irrefl _ lt
  let x : A := ⟨z,mem⟩
  have hx : x ^ m = 1 := by
    apply Subtype.ext
    exact (map_pow A.subtype x m).trans hz
  let y := a.val • x
  have hy : y ^ m = 1 := by
    let σ := MulSemiringAction.toRingAut (A.decompositionSubgroup F) A a.val
    change (σ x)^m = 1
    rw [← map_pow, hx, map_one]
  have hr : residue A y = residue A x := by
    have e : MulSemiringAction.toRingAut (A.decompositionSubgroup F)
        (ResidueField A) a.val = 1 := a.property
    change residue A (a.val • x) = residue A x
    exact DFunLike.congr_fun e (residue A x)
  have rn : residue A x ≠ 0 := by
    intro h
    have q := congrArg (residue A) hx
    rw [map_pow, h, zero_pow mn, map_one] at q
    exact zero_ne_one q
  have ng : (∑ i ∈ range m, y ^ i * x ^ (m - 1 - i)) ≠ 0 := by
    intro h
    have q := congrArg (residue A) h
    simp only [map_sum, map_mul, map_pow, hr, geom_sum₂_self, map_zero] at q
    exact mul_ne_zero hm (pow_ne_zero _ rn) q
  have q := geom_sum₂_mul y x m
  rw [hy,hx,sub_self] at q
  have eq : y = x := sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left ng)
  exact congrArg Subtype.val eq

end TameBridge

namespace TameBridge

/- A compatible family of residues gives a Cauchy sequence of integer
   representatives. Reduction at every level detects its group law. -/
theorem lift {A : Type} [Group A] {ℓ : ℕ} [Fact ℓ.Prime]
    (f : ∀ n : ℕ, A →* Multiplicative (ZMod (ℓ^n)))
    (h : ∀ n (a : A), ((f (n+1) a).toAdd.val : ZMod (ℓ^n)) = (f n a).toAdd) :
    ∃ φ : A →* Multiplicative ℤ_[ℓ],
      ∀ a n, PadicInt.toZModPow n (φ a).toAdd = (f n a).toAdd := by
  let u (a : A) (n : ℕ) : ℤ := (f n a).toAdd.val
  have d (a : A) (n : ℕ) : (ℓ : ℤ)^n ∣ u a (n+1) - u a n := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [u, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact (h n a).symm
  let g (a : A) : ℤ_[ℓ] := PadicInt.ofIntSeq (u a)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (u a) ℓ (d a))
  have hg (a : A) (n : ℕ) : PadicInt.toZModPow n (g a) = (f n a).toAdd := by
    unfold g
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (u a) ℓ (d a) n]
    simp only [u, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨⟨⟨fun a => Multiplicative.ofAdd (g a), ?_⟩, ?_⟩, fun a n => hg a n⟩
  · change g 1 = 0
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    simp [hg]
  · intro a b
    change g (a*b) = g a + g b
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    simp [hg]

end TameBridge

namespace TameBridge

variable {K A : Type} [Field K] [Group A] {ℓ : ℕ} [Fact ℓ.Prime]

private lemma pw {m : ℕ} [NeZero m] {z : K} (h : IsPrimitiveRoot z m) (a : ℕ) :
    z ^ (a : ZMod m).val = z ^ a := by
  rw [ZMod.val_natCast]
  conv => rhs; rw [← Nat.mod_add_div a m, pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]

private lemma uniq {m : ℕ} [NeZero m] {z : K} (h : IsPrimitiveRoot z m) {a b : ZMod m}
    (he : z ^ a.val = z ^ b.val) : a = b := by
  have s := h.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) he
  simpa using congrArg (fun t : ℕ => (t : ZMod m)) s

theorem finiteSteps (ρ : A →* (K ≃+* K)) (u : K) (hu : u ≠ 0)
    (fix : ∀ a, ρ a u = u) (r : ℕ → K) (r0 : r 0 = u) (rc : ∀ n, r (n+1)^ℓ = r n)
    (z : ℕ → K) (hz : ∀ n, IsPrimitiveRoot (z n) (ℓ^n)) (zc : ∀ n, z (n+1)^ℓ = z n)
    (fz : ∀ a n, ρ a (z n) = z n) :
    ∃ f : ∀ n : ℕ, A →* Multiplicative (ZMod (ℓ^n)),
      (∀ n (a : A), ((f (n+1) a).toAdd.val : ZMod (ℓ^n)) = (f n a).toAdd) ∧
      ∀ a n, ρ a (r n) = z n ^ (f n a).toAdd.val * r n := by
  have big (n : ℕ) : r n ^ (ℓ^n) = u := by
    induction n with
    | zero => simpa using r0
    | succ n ih => rw [pow_succ',pow_mul,rc,ih]
  have nz (n : ℕ) : r n ≠ 0 := by
    intro e
    have h := big n
    rw [e,zero_pow (by exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)] at h
    exact hu h.symm
  have pick (n : ℕ) (a : A) :
      ∃ b : ZMod (ℓ^n), ρ a (r n) = z n ^ b.val * r n := by
    have h : (ρ a (r n) / r n) ^ (ℓ^n) = 1 := by
      rw [div_pow,← map_pow,big,fix,div_self hu]
    obtain ⟨i,hi,eq⟩ := (hz n).eq_pow_of_pow_eq_one h
    exact ⟨i, by rw [pw (hz n),eq,div_mul_cancel₀ _ (nz n)]⟩
  choose b hb using pick
  let f : ∀ n : ℕ, A →* Multiplicative (ZMod (ℓ^n)) := fun n =>
    { toFun := fun a => Multiplicative.ofAdd (b n a)
      map_one' := by
        change Multiplicative.ofAdd (b n 1) = Multiplicative.ofAdd 0
        apply congrArg Multiplicative.ofAdd
        apply uniq (hz n)
        apply mul_right_cancel₀ (nz n)
        rw [← hb,map_one]
        simp
      map_mul' := by
        intro a c
        change Multiplicative.ofAdd (b n (a*c)) = Multiplicative.ofAdd (b n a + b n c)
        apply congrArg Multiplicative.ofAdd
        apply uniq (hz n)
        apply mul_right_cancel₀ (nz n)
        rw [← hb,map_mul]
        change ρ a (ρ c (r n)) = _
        rw [hb n c,map_mul,map_pow,fz,hb n a,
          ZMod.val_add,show z n ^ (((b n a).val + (b n c).val) % ℓ^n) = z n ^ ((b n a).val + (b n c).val) by rw [← ZMod.val_natCast, pw (hz n)],pow_add,mul_assoc]
        rw [mul_left_comm] }
  refine ⟨f,?_,fun a n => hb n a⟩
  intro n a
  change ((b (n+1) a).val : ZMod (ℓ^n)) = b n a
  apply uniq (hz n)
  apply mul_right_cancel₀ (nz n)
  rw [pw (hz n),← hb n a,← rc n,← zc n, map_pow,hb (n+1) a,mul_pow,← pow_mul,← pow_mul,
    Nat.mul_comm _ ℓ]

end TameBridge

namespace TameBridge
open ResearchSupport.Defs.Ramanujan.C3 IsLocalRing

lemma residue_prime {F k : Type} [Field F] [Field k] [Finite k]
    [Algebra (RatFunc k) F] (A : ValuationSubring (AlgebraicClosure F))
    (ℓ : ℕ) [Fact ℓ.Prime] (h : ringChar F ≠ ℓ) : (ℓ : ResidueField A) ≠ 0 := by
  let f := (algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))
  have h0 := CharP.ringChar_ne_zero_of_finite k
  letI : CharP F (ringChar k) := CharP.of_ringHom_of_ne_zero f _ h0
  letI : CharP (AlgebraicClosure F) (ringChar k) :=
    CharP.of_ringHom_of_ne_zero (algebraMap F (AlgebraicClosure F)) _ h0
  have : (ringChar k : A) = 0 := by
    apply Subtype.ext
    change ((↑(ringChar k) : A) : AlgebraicClosure F) = _
    simp [CharP.cast_eq_zero (AlgebraicClosure F) (ringChar k)]
  letI : CharP A (ringChar k) := by
    constructor
    intro n
    constructor
    · intro hn
      have he := congrArg A.subtype hn
      rw [map_natCast,map_zero] at he
      exact (CharP.cast_eq_zero_iff (AlgebraicClosure F) (ringChar k) n).mp he
    · rintro ⟨m, rfl⟩
      rw [Nat.cast_mul,this,zero_mul]
  letI : CharP (ResidueField A) (ringChar k) := CharP.of_ringHom_of_ne_zero (residue A) _ h0
  intro he
  exact h ((ringChar.eq F (ringChar k)).trans ((ringChar.eq (ResidueField A) (ringChar k)).symm.trans
    (CharP.ringChar_of_prime_eq_zero (Fact.out : ℓ.Prime) he)))

variable {F : Type} [Field F] {v : Place F}

noncomputable def action (p : PlaceLift v) :
    p.frame.degree.ker →* ((AlgebraicClosure F) ≃+* (AlgebraicClosure F)) where
  toFun a := a.val.val.2.val.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

lemma trivial (p : PlaceLift v) (ℓ : ℕ) (hn : (ℓ : ResidueField p.A) ≠ 0)
    (z : ℕ → AlgebraicClosure F) (hz : ∀ n, IsPrimitiveRoot (z n) (ℓ^n))
    (a : p.frame.degree.ker) (n : ℕ) : action p a (z n) = z n := by
  have ha : a.val.val.2 ∈ p.A.inertiaSubgroup F := by
    have h : a.val.val.1 = 1 := a.property
    have eq : residueAction F p.A a.val.val.2 = p.residuePowers a.val.val.1 := a.val.property
    rw [h,map_one] at eq
    exact eq
  exact fixed (m:=ℓ^n) p.A ⟨a.val.val.2, ha⟩ (by rw [Nat.cast_pow];exact pow_ne_zero _ hn) _ (hz n).pow_eq_one

end TameBridge

theorem Conjectures.GeneralizedRamanujan.TameKummerTower : (by
  classical
  exact ∀ (F k : Type) [Field F] [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] (v : ResearchSupport.Defs.Ramanujan.C3.Place F) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ → Nonempty (ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ)) := by
  classical
  intro F k _ _ _ _ _ v p ℓ hℓ h
  letI : IsDiscreteValuationRing v.val := v.property
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  let c := algebraMap F (AlgebraicClosure F) u.val
  have hc : c ≠ 0 := by
    exact (map_ne_zero (algebraMap F (AlgebraicClosure F))).mpr (fun hz => hu.ne_zero (Subtype.ext hz))
  have hp : ℓ.Prime := hℓ.out
  choose step hs using fun x : AlgebraicClosure F => IsAlgClosed.exists_pow_nat_eq x hp.pos
  let r : ℕ → AlgebraicClosure F := Nat.rec c (fun _ x => step x)
  have rc (n : ℕ) : r (n+1)^ℓ = r n := hs (r n)
  have hn : (ℓ : AlgebraicClosure F) ≠ 0 := by
    intro e
    have eF : (ℓ : F) = 0 := (algebraMap F (AlgebraicClosure F)).injective
      (by rw [map_natCast,map_zero,e])
    exact h (CharP.ringChar_of_prime_eq_zero hp eF)
  obtain ⟨z,hz,zc⟩ := TameBridge.roots (AlgebraicClosure F) ℓ hn
  have fix : ∀ a, TameBridge.action p a c = c := fun a =>
    a.val.val.2.val.commutes u.val
  obtain ⟨f,compat,law⟩ := TameBridge.finiteSteps (TameBridge.action p) c hc fix r rfl rc z hz zc
    (TameBridge.trivial p ℓ (TameBridge.residue_prime (k:=k) p.A ℓ h) z hz)
  obtain ⟨φ,hφ⟩ := TameBridge.lift f compat
  refine ⟨⟨h,u,((IsDiscreteValuationRing.irreducible_iff_uniformizer u).mp hu).symm,hu.ne_zero,
    r,rfl,rc,z,hz,zc,φ,?_⟩⟩
  intro a n
  rw [hφ]
  exact law a n
