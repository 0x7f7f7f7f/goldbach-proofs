import Mathlib

namespace WeylSp
open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
abbrev Space (p n : ℕ) := Fin n → ZMod p
abbrev Phase (p n : ℕ) := Space p n × Space p n
def dot (x y : Space p n) := ∑ i, x i * y i
def symp (u v : Phase p n) := dot u.1 v.2 - dot u.2 v.1
def weyl (n : ℕ) (ψ : ZMod p → ℂ) (u : Phase p n) :
    Matrix (Space p n) (Space p n) ℂ := Matrix.of fun x y =>
  if y = x + u.1 then ψ (dot x u.2 + dot u.1 u.2 / 2) else 0

end WeylSp

namespace WeylSp
open Finset
open scoped Classical
variable {p n : ℕ} [Fact p.Prime]

theorem dotSym (x y : Space p n) : dot x y = dot y x := by
  unfold dot
  exact sum_congr rfl (fun i _ => mul_comm _ _)

theorem dotPlus (x y z : Space p n) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

theorem dotPlusRight (x y z : Space p n) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

theorem dotNegRight (x y : Space p n) : dot x (-y) = -dot x y := by
  simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib]

theorem dotZero (x : Space p n) : dot 0 x = 0 := by
  simp [dot]

theorem dotZeroRight (x : Space p n) : dot x 0 = 0 := by
  simp [dot]


theorem twoUnit (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  have h : ¬ p ∣ 2 := fun e => hp.not_ge (Nat.le_of_dvd (by decide) e)
  simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp h

theorem weylOrth (ψ : ZMod p → ℂ) (h0 : ψ 0 = 1)
    (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ψ 1 ≠ 1) (x : Space p n) :
    (∑ y, ψ (dot x y)) = if x = 0 then (Fintype.card (Space p n) : ℂ) else 0 := by
  by_cases hx : x = 0
  · simp [hx, dotZero, h0]
  rw [ite_eq_right hx]
  have hi : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hi
  let t : Space p n := fun j => if j = i then (x i)⁻¹ else 0
  have ht : dot x t = 1 := by
    unfold dot
    rw [Fintype.sum_eq_single i (fun j hj => by simp [t, hj])]
    simp [t, hi]
  have hs := Equiv.sum_comp (Equiv.addRight t) (fun y => ψ (dot x y))
  change (∑ y, ψ (dot x (y+t))) = ∑ y, ψ (dot x y) at hs
  simp only [dotPlusRight, ht, ha, ← sum_mul] at hs
  by_contra hne
  exact hn (mul_left_cancel₀ hne (hs.trans (mul_one _).symm))

theorem weylZero (n : ℕ) (ψ : ZMod p → ℂ) (h0 : ψ 0 = 1) : weyl n ψ 0 = 1 := by
  ext x y
  simp only [weyl, Matrix.of_apply, Prod.fst_zero, Prod.snd_zero, dotZeroRight, zero_div, add_zero, h0, Matrix.one_apply]
  simp only [eq_comm]

theorem weylProduct (hp : 2 < p) (ψ : ZMod p → ℂ)
    (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (u v : Phase p n) :
    weyl n ψ u * weyl n ψ v = ψ (symp u v / 2) • weyl n ψ (u+v) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_eq_single (x+u.1)]
  · simp only [weyl, Matrix.of_apply, ite_true, Matrix.smul_apply, smul_eq_mul,
      Prod.fst_add, Prod.snd_add, add_assoc x u.1 v.1]
    by_cases hy : y = x + (u.1+v.1)
    · rw [ite_eq_left hy, ite_eq_left hy, ← ha, ← ha]
      congr 1
      simp only [symp, dotPlus, dotPlusRight, dotSym v.1 u.2]
      have h₂ := twoUnit hp
      field_simp
      ring
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, mul_zero]
  · intro z hz
    simp [weyl, hz]

theorem weylTraceAway (ψ : ZMod p → ℂ) (h0 : ψ 0 = 1)
    (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ψ 1 ≠ 1)
    (u : Phase p n) (hu : u ≠ 0) : (weyl n ψ u).trace = 0 := by
  rw [Matrix.trace]
  by_cases h : u.1 = 0
  · have hd : u.2 ≠ 0 := fun e => hu (Prod.ext h e)
    have ho := weylOrth ψ h0 ha hn u.2
    rw [ite_eq_right hd] at ho
    rw [← ho]
    apply sum_congr rfl
    intro x _
    simp only [Matrix.diag_apply, weyl, Matrix.of_apply, h, dotZero, zero_div, add_zero,
      ite_true, dotSym x u.2]
  · apply sum_eq_zero
    intro x _
    have hx : x ≠ x + u.1 := fun e => h (add_left_cancel (e.symm.trans (add_zero x).symm))
    simp only [Matrix.diag_apply, weyl, Matrix.of_apply, ite_eq_right hx]

theorem weylBasis (hp : 2 < p) (n : ℕ) (ψ : ZMod p → ℂ)
    (h0 : ψ 0 = 1) (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ψ 1 ≠ 1) :
    ∃ b : Module.Basis (Phase p n) ℂ (Matrix (Space p n) (Space p n) ℂ),
      ∀ u, b u = weyl n ψ u := by
  have li : LinearIndependent ℂ (weyl n ψ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun A => Matrix.trace (A * weyl n ψ (-i))) hg
    rw [sum_mul, Matrix.trace_sum, zero_mul, Matrix.trace_zero,
      Fintype.sum_eq_single i] at h
    · have hsym : symp i (-i) = 0 := by
        simp only [symp, Prod.fst_neg, Prod.snd_neg, dotNegRight, dotSym i.1 i.2, sub_self]
      rw [Matrix.smul_mul, weylProduct hp ψ ha, hsym, zero_div, h0, add_neg_cancel, one_smul, weylZero n ψ h0, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    · intro u hu
      have he : u + -i ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hu
      rw [Matrix.smul_mul, weylProduct hp ψ ha, Matrix.trace_smul, Matrix.trace_smul,
        weylTraceAway ψ h0 ha hn _ he, smul_zero, smul_zero]
  have hcard : Fintype.card (Phase p n) =
      Module.finrank ℂ (Matrix (Space p n) (Space p n) ℂ) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one]
    exact Fintype.card_prod _ _
  exact ⟨Module.Basis.mk li (ge_of_eq (li.span_eq_top_of_card_eq_finrank hcard)),
    fun i => Module.Basis.mk_apply _ _ i⟩

theorem midDot (hp : 2 < p) (x y z : Space p n) :
    dot (fun i => (x i + y i) / 2) z = dot x z + dot (y-x) z / 2 := by
  unfold dot
  rw [div_eq_mul_inv (∑ i, (y-x) i * z i), sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Pi.sub_apply]
  have h₂ := twoUnit hp
  field_simp
  ring

theorem midZero (hp : 2 < p) (x y : Space p n) :
    (fun i => (x i + y i) / 2) = (0 : Space p n) ↔ y = -x := by
  have h₂ := twoUnit hp
  constructor
  · intro h
    funext i
    have h' : (x i + y i) / 2 = 0 := congrFun h i
    have hz : x i + y i = 0 := (div_eq_zero_iff.mp h').resolve_right h₂
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  · rintro rfl
    funext i
    simp

theorem weylParity (hp : 2 < p) (n : ℕ) (ψ : ZMod p → ℂ)
    (h0 : ψ 0 = 1) (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ψ 1 ≠ 1) :
    ∃ J : Matrix (Space p n) (Space p n) ℂ,
      (∑ u, weyl n ψ u) = (Fintype.card (Space p n):ℂ) • J ∧ J*J=1 ∧ J.trace=1 := by
  let J : Matrix (Space p n) (Space p n) ℂ := Matrix.of fun x y => if y = -x then 1 else 0
  refine ⟨J, ?_, ?_, ?_⟩
  · ext x y
    rw [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_eq_single (y-x)]
    · have he : y = x + (y-x) := by rw [add_comm, sub_add_cancel]
      simp only [weyl, Matrix.of_apply, ite_eq_left he, Matrix.smul_apply, smul_eq_mul, J,
        ← midDot hp, weylOrth ψ h0 ha hn, midZero hp]
      split <;> simp
    · intro a h
      have he : y ≠ x + a := fun e => h (by rw [e, add_comm, add_sub_cancel_right])
      apply sum_eq_zero
      intro b _
      simp only [weyl, Matrix.of_apply, ite_eq_right he]
  · ext x y
    rw [Matrix.mul_apply, Fintype.sum_eq_single (-x)]
    · simp only [J, Matrix.of_apply, ite_true, one_mul, neg_neg, Matrix.one_apply]
      simp only [eq_comm]
    · intro u hu
      simp only [J, Matrix.of_apply, ite_eq_right hu, zero_mul]
  · rw [Matrix.trace, Fintype.sum_eq_single (0 : Space p n)]
    · simp [J]
    · intro x hx
      have he : x ≠ -x := by
        intro e
        apply hx
        funext i
        have hi : x i = -x i := congrFun e i
        have hmul : (2 : ZMod p) * x i = 0 := by
          rw [two_mul]
          exact add_eq_zero_iff_eq_neg.mpr hi
        exact (mul_eq_zero.mp hmul).resolve_left (twoUnit hp)
      simp only [J, Matrix.diag_apply, Matrix.of_apply, ite_eq_right he]

theorem weylFacts {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) (ψ : ZMod p → ℂ)
    (h0 : ψ 0 = 1) (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ψ 1 ≠ 1) :
    let W := weyl n ψ
    W 0 = 1 ∧ (∀ u v, W u * W v = ψ (symp u v / 2) • W (u+v)) ∧
      (∃ b : Module.Basis (Phase p n) ℂ (Matrix (Space p n) (Space p n) ℂ),
        ∀ u, b u = W u) ∧
      (∃ J : Matrix (Space p n) (Space p n) ℂ,
        (∑ u, W u) = (Fintype.card (Space p n):ℂ) • J ∧ J*J=1 ∧ J.trace=1) := by
  exact ⟨weylZero n ψ h0, weylProduct hp ψ ha, weylBasis hp n ψ h0 ha hn,
    weylParity hp n ψ h0 ha hn⟩

end WeylSp

namespace WeylSp

theorem matrixIntertwine {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (T : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (hone : T 1 = 1)
    (hm : ∀ P Q, T (P * Q) = T P * T Q) :
    ∃ g : Matrix.GeneralLinearGroup X ℂ, ∀ P, g.val * P = T P * g.val := by
  classical
  let E := fun i j : X => Matrix.single i j (1:ℂ)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨k, hk⟩ : ∃ k : X, T (E k k) x x ≠ 0 := by
    by_contra! hz
    have h : (∑ k, T (E k k) x x) = 0 := Finset.sum_eq_zero fun k _ => hz k
    rw [← Matrix.sum_apply, ← map_sum] at h
    unfold E at h
    rw [Matrix.sum_single_one, hone, Matrix.one_apply_eq] at h
    exact one_ne_zero h
  let G := Matrix.of fun i j => T (E j k) i x
  let H := Matrix.of fun i j => (T (E k k) x x)⁻¹ * T (E k i) x j
  have hHG : H * G = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [H, G, Matrix.of_apply, mul_assoc]
    rw [← Finset.mul_sum, ← Matrix.mul_apply, ← hm]
    unfold E
    by_cases h : i = j
    · subst j
      rw [Matrix.single_mul_single_same, one_mul, ite_eq_left rfl]
      exact inv_mul_cancel₀ hk
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, map_zero, Matrix.zero_apply,
        mul_zero, ite_eq_right h]
  have hcol (P : Matrix X X ℂ) (j : X) : P * E j k = ∑ m, P m j • E m k := by
    ext i l
    rw [Matrix.mul_apply, Matrix.sum_apply]
    by_cases h : k = l <;> simp [E, Matrix.single_apply, h]
  refine ⟨⟨G, H, mul_eq_one_comm.mp hHG, hHG⟩, ?_⟩
  intro P
  change G * P = T P * G
  ext i j
  have hh : (T P * G) i j = (T P * T (E j k)) i x := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [hh, ← hm, hcol, map_sum, Matrix.sum_apply, Matrix.mul_apply]
  simp [G, mul_comm]

theorem conjugate {V X : Type} [AddCommGroup V] [Fintype V] [Fintype X]
    [DecidableEq X] [Nonempty X] {W : V → Matrix X X ℂ} (c : V → V → ℂ)
    (b : Module.Basis V ℂ (Matrix X X ℂ)) (hb : ∀ u, b u = W u)
    (hw0 : W 0 = 1) (hw : ∀ u v, W u * W v = c u v • W (u+v))
    (A : V → Matrix X X ℂ) (ha0 : A 0 = 1)
    (ha : ∀ u v, A u * A v = c u v • A (u+v)) :
    ∃ g : Matrix.GeneralLinearGroup X ℂ, ∀ u, g.val * W u = A u * g.val := by
  let T := b.constr ℂ A
  have ht (u : V) : T (W u) = A u := by
    rw [← hb u]
    exact b.constr_basis ℂ A u
  have hone : T 1 = 1 := by rw [← hw0, ht, ha0, hw0]
  have hleft (u : V) : T.comp (LinearMap.mulLeft ℂ (W u)) =
      (LinearMap.mulLeft ℂ (T (W u))).comp T := by
    apply b.ext
    intro v
    change T (W u * b v) = T (W u) * T (b v)
    rw [hb, hw, map_smul, ht, ht, ht, ha]
  have hright (Q : Matrix X X ℂ) : T.comp (LinearMap.mulRight ℂ Q) =
      (LinearMap.mulRight ℂ (T Q)).comp T := by
    apply b.ext
    intro u
    rw [hb]
    exact LinearMap.congr_fun (hleft u) Q
  obtain ⟨g, hg⟩ := matrixIntertwine T hone (fun P Q => LinearMap.congr_fun (hright Q) P)
  exact ⟨g, fun u => by rw [hg, ht]⟩

end WeylSp

namespace WeylSp
open Finset
open scoped Classical

variable {X V : Type} [Fintype X] [DecidableEq X] [Fintype V]
  {J : Matrix X X ℂ}

theorem halfRank (hj : J*J=1) (ht : J.trace=1) :
    ∃ P : Module.End ℂ (X → ℂ), IsIdempotentElem P ∧
      2 * Module.finrank ℂ (LinearMap.range P) = Fintype.card X + 1 ∧
      ∀ A : Matrix X X ℂ, A * J = J * A → Commute P (Matrix.toLinAlgEquiv' A) := by
  let E : Matrix X X ℂ := (2:ℂ)⁻¹ • (1+J)
  let P := Matrix.toLinAlgEquiv' E
  have hE : E*E=E := by
    have h : (1+J)*(1+J) = (2:ℂ) • (1+J) := by
      rw [add_mul,one_mul,mul_add,mul_one,hj]
      rw [two_smul]
      abel
    unfold E
    rw [smul_mul_assoc,mul_smul_comm,h,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  have hp : IsIdempotentElem P := by
    change Matrix.toLinAlgEquiv' E * Matrix.toLinAlgEquiv' E = _
    rw [← map_mul,hE]
  refine ⟨P,hp,?_,?_⟩
  · have tr : E.trace = (Module.finrank ℂ (LinearMap.range P) : ℂ) :=
      (Matrix.trace_toLin'_eq E).symm.trans ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr hp).trace
    rw [show E = (2:ℂ)⁻¹ • (1+J) from rfl,Matrix.trace_smul,Matrix.trace_add,
      Matrix.trace_one,ht,smul_eq_mul] at tr
    have hw : (2:ℂ)*(Module.finrank ℂ (LinearMap.range P):ℂ) = (Fintype.card X:ℂ)+1 := by
      rw [← tr,mul_inv_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
    exact_mod_cast hw
  · intro A ha
    apply Commute.map _ Matrix.toLinAlgEquiv'
    show E * A = A * E
    unfold E
    rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,ha]


theorem character (hj : J*J=1) (ht : J.trace=1) :
    ∃ δ : Matrix X X ℂ → ℂ, δ 1 = 1 ∧
      (∀ A B, B * J = J * B → δ (A*B) = δ A * δ B) ∧
      (∀ c : ℂ, c ≠ 0 → δ (c • (1 : Matrix X X ℂ)) = c) := by
  obtain ⟨P,hp,hr,hc⟩ := halfRank hj ht
  let M := X → ℂ
  let R := LinearMap.range P
  let U := Matrix.toLinAlgEquiv' (R := ℂ) (n := X)
  let t := fun A : Matrix X X ℂ =>
    (P.rangeRestrict.comp ((U A).comp R.subtype) : Module.End ℂ R)
  have hfix (v : R) : P v = (v : M) := by
    obtain ⟨w,hw⟩ := (LinearMap.mem_range.mp v.2)
    rw [← hw]
    exact DFunLike.congr_fun (show P*P=P from hp) w
  have h1 : t 1 = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change P (U 1 v) = (v : M)
    rw [map_one]
    exact hfix v
  have hmul (A B) (hb : B*J=J*B) : t (A*B) = t A*t B := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change P (U (A*B) v) = P (U A (P (U B v)))
    have he : P (U B v) = U B (P v) := DFunLike.congr_fun (hc B hb).eq (v : M)
    rw [map_mul,he,hfix]
    rfl
  have hsm (c : ℂ) : t (c • 1) = c • (1 : Module.End ℂ R) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change P (U (c • 1) v) = c • (v : M)
    rw [map_smul,map_one,LinearMap.smul_apply,one_apply_eq_self,map_smul,hfix]
  refine ⟨fun A => (LinearMap.det (t A))^2 / LinearMap.det (U A),?_,?_,?_⟩
  · simp [h1]
  · intro A B hb
    dsimp only
    rw [hmul A B hb,map_mul,map_mul,map_mul,mul_pow,div_mul_div_comm]
  · intro c h0
    dsimp only
    rw [hsm,map_smul U,map_one U,LinearMap.det_smul,LinearMap.det_smul,map_one,map_one,
      mul_one,mul_one,Module.finrank_pi,← pow_mul,mul_comm _ 2,hr,pow_succ]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ h0)


theorem scalarCommutant (b : Module.Basis V ℂ (Matrix X X ℂ)) (D : Matrix X X ℂ)
    (hc : ∀ u : V, D * b u = b u * D) : ∃ c : ℂ, D = c • (1 : Matrix X X ℂ) := by
  have hm : D ∈ Set.center (Matrix X X ℂ) := by
    apply Semigroup.mem_center_iff.mpr
    intro A
    rw [← b.sum_repr A, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl (fun i _ => by rw [smul_mul_assoc,mul_smul_comm,hc])
  rw [Matrix.center_eq_range] at hm
  obtain ⟨c,hc'⟩ := hm
  refine ⟨c,?_⟩
  rw [← hc']
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply,h]

theorem commutesReflection [Nonempty X] {W : V → Matrix X X ℂ}
    (hJ : (∑ u, W u) = (Fintype.card X:ℂ) • J)
    (A : Matrix X X ℂ) (e : V ≃ V) (ha : ∀ u, A * W u = W (e u) * A) :
    A * J = J * A := by
  have hs : A * (∑ u, W u) = (∑ u, W u) * A := by
    conv_rhs => rw [← Equiv.sum_comp e W]
    rw [Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun i _ => ha i
  rw [hJ,mul_smul_comm,smul_mul_assoc] at hs
  exact smul_right_injective (Matrix X X ℂ) (show (Fintype.card X:ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero (α := X)) hs


theorem linearize [Nonempty X] {G : Type} [Group G]
    (W : V → Matrix X X ℂ) (b : Module.Basis V ℂ (Matrix X X ℂ))
    (hb : ∀ u, b u = W u)
    (hJ : (∑ u, W u) = (Fintype.card X:ℂ) • J) (hj : J*J=1) (ht : J.trace=1)
    (e : G → V ≃ V) (he : ∀ g h u, e (g*h) u = e g (e h u))
    (hA : ∀ g, ∃ A : Matrix.GeneralLinearGroup X ℂ, ∀ u, A.val*W u = W (e g u)*A.val) :
    ∃ R : G →* Matrix.GeneralLinearGroup X ℂ, ∀ g u,
      (R g).val * W u = W (e g u) * (R g).val := by
  obtain ⟨δ,h1,hm,hs⟩ := character hj ht
  have inv (A : Matrix.GeneralLinearGroup X ℂ) (hc : A.val * J = J * A.val) :
      δ A.inv * δ A.val = 1 := by rw [← hm _ _ hc,A.inv_val,h1]
  have normalized (g : G) : ∃ B : Matrix.GeneralLinearGroup X ℂ, δ B.val = 1 ∧
      ∀ u, B.val*W u = W (e g u)*B.val := by
    obtain ⟨A,ha⟩ := hA g
    have hc := commutesReflection hJ A.val (e g) ha
    have hh := inv A hc
    have hd : δ A.val ≠ 0 := right_ne_zero_of_mul_eq_one hh
    let B : Matrix.GeneralLinearGroup X ℂ :=
      ⟨(δ A.val)⁻¹ • A.val, (δ A.val) • A.inv,
        by rw [smul_mul_assoc,mul_smul_comm,A.val_inv,inv_smul_smul₀ hd],
        by rw [smul_mul_assoc,mul_smul_comm,A.inv_val,smul_inv_smul₀ hd]⟩
    refine ⟨B,?_,?_⟩
    · change δ ((δ A.val)⁻¹ • A.val) = _
      have heq := hm ((δ A.val)⁻¹ • (1 : Matrix X X ℂ)) _ hc
      rwa [smul_mul_assoc,one_mul,hs _ (inv_ne_zero hd),inv_mul_cancel₀ hd] at heq
    · intro u
      change ((δ A.val)⁻¹ • A.val)*W u = W (e g u)*((δ A.val)⁻¹ • A.val)
      rw [smul_mul_assoc,mul_smul_comm,ha]
  choose R hr hR using normalized
  have hc (g : G) := commutesReflection hJ _ (e g) (hR g)
  have mul (g h : G) : R (g*h) = R g * R h := by
    let A := R (g*h)
    let B := R g * R h
    have hB (u : V) : B.val * W u = W (e (g*h) u) * B.val := by
      change ((R g).val * (R h).val) * W u = _ * ((R g).val * (R h).val)
      rw [he,mul_assoc,hR h,← mul_assoc,hR g,mul_assoc]
    obtain ⟨c,hc'⟩ := scalarCommutant b (A.inv * B.val) (by
      intro u
      have hrel : A.val * W u = W (e (g*h) u) * A.val := hR (g*h) u
      have hh : A.inv * W (e (g*h) u) = W u * A.inv := by
        conv_lhs => rw [← mul_one (W _),← A.val_inv,← mul_assoc (W _) _ _,← hrel]
        rw [← mul_assoc,← mul_assoc,A.inv_val,one_mul]
      rw [hb,mul_assoc,hB,← mul_assoc,hh,mul_assoc])
    have hunit : c ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at hc'
      have h1' := congrArg (fun M => A.val * M * B.inv) hc'
      rw [← mul_assoc,A.val_inv,one_mul,B.val_inv,mul_zero,zero_mul] at h1'
      exact one_ne_zero h1'
    have hA' := inv A (hc (g*h))
    rw [show δ A.val = 1 from hr _,mul_one] at hA'
    have hB' : δ B.val = 1 := by
      change δ ((R g).val * (R h).val) = _
      rw [hm _ _ (hc h),hr,hr,one_mul]
    have hcB := commutesReflection hJ _ _ hB
    have hval := congrArg δ hc'
    rw [hm _ _ hcB,hs c hunit,hA',hB',one_mul] at hval
    rw [← hval,one_smul] at hc'
    have hEq := congrArg (fun M => A.val * M) hc'
    rw [← mul_assoc,A.val_inv,one_mul,mul_one] at hEq
    exact Units.ext hEq.symm
  exact ⟨{toFun := R, map_mul' := mul, map_one' := mul_right_cancel (show R 1 * R 1 = 1 * R 1 by rw [← mul,one_mul,one_mul])},hR⟩


end WeylSp


theorem Conjectures.Liuxiv.StoneVonNeumannWeilSp : (∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ n : ℕ,
  let K := ZMod p
  let X := Fin n → K
  let V := X × X
  let dot := fun (x y : X) => ∑ i, x i * y i
  let ω := fun (u v : V) => dot u.1 v.2 - dot u.2 v.1
  ∀ ψ : K → ℂ, ψ 0 = 1 → (∀ a b, ψ (a+b) = ψ a * ψ b) → ψ 1 ≠ 1 →
  let W : V → Matrix X X ℂ := fun u => Matrix.of fun x y =>
    if y = x + u.1 then ψ (dot x u.2 + dot u.1 u.2 / 2) else 0
  let Operators := Matrix.GeneralLinearGroup X ℂ
  (∃ b : Module.Basis V ℂ (Matrix X X ℂ), ∀ u, b u = W u) ∧
  (∀ A : V → Matrix X X ℂ, A 0 = 1 →
    (∀ u v, A u * A v = ψ (ω u v / 2) • A (u+v)) →
    ∃ g : Operators, ∀ u, g.val * W u = A u * g.val) ∧
  ∀ (G : Type) [Group G] (s : G →* (V ≃ₗ[K] V)),
    (∀ g u v, ω (s g u) (s g v) = ω u v) →
    ∃ R : G →* Operators, ∀ g u, (R g).val * W u = W (s g u) * (R g).val) := by
  intro p _ hp n K X V dot ω ψ h0 ha hn W Operators
  obtain ⟨hw0,hw,⟨b,hb⟩,J,hJ,hj,ht⟩ := WeylSp.weylFacts hp n ψ h0 ha hn
  have hcon := WeylSp.conjugate (fun u v => ψ (WeylSp.symp u v / 2)) b hb hw0 hw
  refine ⟨⟨b,hb⟩,hcon,?_⟩
  intro G _ s hs
  refine WeylSp.linearize W b hb hJ hj ht (fun g => (s g).toEquiv) ?_ ?_
  · intro g h u
    change s (g*h) u = s g (s h u)
    rw [map_mul];rfl
  · intro g
    apply hcon (fun u => W (s g u))
    · rw [map_zero]
      exact hw0
    · intro u v
      have hω : WeylSp.symp (s g u) (s g v) = WeylSp.symp u v := hs g u v
      change WeylSp.weyl n ψ (s g u) * WeylSp.weyl n ψ (s g v) = _
      rw [hw,hω,map_add]
      rfl

