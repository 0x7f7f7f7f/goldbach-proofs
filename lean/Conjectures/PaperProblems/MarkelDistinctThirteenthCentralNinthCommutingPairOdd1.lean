import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctThirteenthCentralNinthCommutingPairOdd1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G // (∀ y : G, p.1 ^ 13 * y = y * p.1 ^ 13) ∧ p.2 ^ 9 = 1 ∧ p.1 * p.2 = p.2 * p.1}) ∧ 1 ≤ Nat.card {p : G × G // (∀ y : G, p.1 ^ 13 * y = y * p.1 ^ 13) ∧ p.2 ^ 9 = 1 ∧ p.1 * p.2 = p.2 * p.1}) := by
  classical
  intro G _ _ _ hd
  have sing (a : G) (h : ∀ y, a*y=y*a) : (ConjClasses.mk a).carrier = {a} := by
    ext b
    rw [ConjClasses.mem_carrier_iff_mk_eq,ConjClasses.mk_eq_mk_iff_isConj]
    constructor
    · intro hb
      obtain ⟨c,hc⟩ := isConj_iff.mp hb.symm
      rw [← h c,mul_assoc,mul_inv_cancel,mul_one] at hc
      exact hc.symm
    · rintro (rfl : b = a)
      exact IsConj.refl _
  have trivial_center (a : G) (h : ∀ y, a*y=y*a) : a = 1 := by
    have hs := sing 1 (by simp)
    have he := hd (ConjClasses.mk a) (ConjClasses.mk 1) (by rw [sing a h,hs]; simp)
    have ha := ConjClasses.mem_carrier_mk (a:=a)
    rw [he,hs] at ha
    exact ha
  let A := {p : G × G // (∀ y : G, p.1 ^ 13 * y = y * p.1 ^ 13) ∧ p.2 ^ 9 = 1 ∧ p.1 * p.2 = p.2 * p.1}
  let f : A → A := fun x => ⟨(x.val.1⁻¹,x.val.2⁻¹),
    by
      dsimp only
      exact ⟨by intro y; rw [inv_pow,trivial_center _ x.property.1,inv_one,one_mul,mul_one],
        by rw [inv_pow,x.property.2.1,inv_one],
        by rw [← mul_inv_rev,← mul_inv_rev,x.property.2.2]⟩⟩
  have hf : f^[2 ^ 1] = id := by
    funext x
    change f (f x) = x
    apply Subtype.ext
    simp [f]
  let e : A := ⟨(1,1),by simp⟩
  have he : f e = e := by apply Subtype.ext; simp [f,e]
  have fix1 (g : G) (n : ℕ) (h : g^(2*n+1)=1) (hi : g⁻¹=g) : g=1 := by
    have h2 : g ^ 2 = 1 := by
      rw [sq]
      exact (congrArg (fun x => x*g) hi).symm.trans (inv_mul_cancel g)
    simpa [pow_succ,pow_mul,h2] using h
  have eq (x : A) (hx : f x = x) : x=e := by
    apply Subtype.ext
    exact Prod.ext (fix1 x.val.1 6 (trivial_center _ x.property.1) (congrArg (fun z : A => z.val.1) hx))
       (fix1 x.val.2 4 x.property.2.1 (congrArg (fun z : A => z.val.2) hx))
  let _ : Unique (Function.fixedPoints f) :=
    ⟨⟨⟨e,he⟩⟩, fun x => Subtype.ext (eq x.val x.property)⟩
  have h := Equiv.Perm.card_fixedPoints_modEq (p:=2) (n:=1) hf
  have hcard : Fintype.card (Function.fixedPoints f) = 1 := Fintype.card_unique
  rw [hcard, Nat.ModEq] at h
  change Odd (Nat.card A) ∧ 1 ≤ Nat.card A
  rw [Nat.card_eq_fintype_card,Nat.odd_iff]
  omega
