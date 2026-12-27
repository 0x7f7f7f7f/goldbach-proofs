import Mathlib.Analysis.Complex.Polynomial.Basic
import Conjectures.GaussianBeal.CubesSeven.Geometry

noncomputable section
open SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OrderTriple OrderTriple.Quadratic

namespace CubesSeven.Data

private lemma root_eq {K : Type*} [Field K] {w : K} (hw : Shape.hex.Root w) :
    w^2+w+1=0 := by simpa [Shape.Root,Shape.e] using hw

private lemma root_cases {K : Type*} [Field K] {w x : K}
    (hw : Shape.hex.Root w) (hx : Shape.hex.Root x) :
    x = w ∨ x = -w-1 := by
  simpa [Shape.e] using hw.cases hx

private lemma root_det {K : Type*} [Field K] [CharZero K] {w : K}
    (hw : Shape.hex.Root w) : 2*w+1 ≠ 0 := by
  intro e
  have : (3 : K) = 0 := by linear_combination 4 * root_eq hw - (2*w+1) * e
  norm_num at this

private lemma fraction {x y u v : ℂ} (hx : Shape.hex.Root x)
    (hy : Shape.hex.Root y)
    (e : (x-x^2*u)*(1-v) = (y-y^2*v)*(1-u)) :
    (y=x → v=u) ∧ (y≠x → u*v=1) := by
  constructor
  · intro h
    rw [h] at e
    apply mul_left_cancel₀ (root_det hx)
    linear_combination -e + (v-u) * root_eq hx
  · intro h
    rw [(root_cases hx hy).resolve_left h] at e
    apply mul_left_cancel₀ (root_det hx)
    linear_combination -e + (v-u) * root_eq hx

private lemma conjugate_root {w w' : Qbar} (hw : Shape.hex.Root w)
    (hw' : Shape.hex.Root w') (σ τ : Qbar →+* ℂ) :
    τ w' = σ w' ↔ τ w = σ w := by
  rcases root_cases hw hw' with rfl|e
  · rfl
  · simp [e]

private lemma mobius {w z : Qbar} (hw : Shape.hex.Root w)
    (hn : 1-z ≠ 0) (σ τ : Qbar →+* ℂ) (heq : σ (Quadratic.slope w z) = τ (Quadratic.slope w z)) :
    (τ w = σ w → τ z = σ z) ∧ (τ w ≠ σ w → σ z * τ z = 1) := by
  have hs : 1-σ z ≠ 0 := by simpa using (map_ne_zero σ).mpr hn
  have ht : 1-τ z ≠ 0 := by simpa using (map_ne_zero τ).mpr hn
  simp only [Quadratic.slope,map_div₀,map_sub,map_mul,map_pow,map_one] at heq
  exact fraction (hw.map σ) (hw.map τ) ((div_eq_div_iff hs ht).mp heq)

private def coord (a : GaussianInt) (i : ℂ) : ℂ :=
  a.re + (a.im : ℂ) * i

private def den {K : Type*} [Field K] (w A B : K) := (w+1)*A-w*B

private def num {K : Type*} [Field K] (b : Bool) (w A B : K) :=
  if b then w*A-(w+1)*B else A+B

private lemma scaled (s : Data) {i w z : Qbar} (hi : i^2 = -1)
    (hw : Shape.hex.Root w) (b : Bool)
    (hz : z^6 = s.lhs b (embG i hi) w / s.rhs b (embG i hi) w)
    (σ : Qbar →+* ℂ) :
    (σ z)^6 * den (σ w) (coord s.a (σ i)) (coord s.b (σ i)) =
      num b (σ w) (coord s.a (σ i)) (coord s.b (σ i)) := by
  let f := embG i hi
  have hn := (s.incident b f hw (embG_ne_zero i hi s.hd0) (embG_ne_zero i hi s.he0)).2.1
  have eq : z^6 * s.rhs b f w = s.lhs b f w := (eq_div_iff hn).mp hz
  let h := Shape.hex.det w
  have hY : h^s.k * s.Y f w = f s.a + f s.b := by
    unfold Y
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (det_ne hw)),map_add]
  have hX : h^s.k * s.X f w = -w * f s.a + (w+1)*f s.b := by
    unfold X
    rw [mul_add, mul_left_comm _ (-w), hY, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le s.hk,pow_one]
    have e : h = 2*w+1 := by
      simp [h,Shape.det,Shape.vel,Shape.e]; ring
    rw [e]
    ring
  have hZ : h^s.k * s.Z f w = den w (f s.a) (f s.b) := by
    rw [Z,mul_sub,hY,hX,den]
    ring
  have hu : z^6 * den w (f s.a) (f s.b) = num b w (f s.a) (f s.b) := by
    rw [← hZ,mul_left_comm]
    cases b
    · change z^6 * s.Z f w = s.Y f w at eq
      rw [eq,hY]
      rfl
    · change z^6 * (-s.Z f w) = s.X f w at eq
      rw [mul_neg,neg_eq_iff_eq_neg] at eq
      rw [eq,mul_neg,hX]
      simp only [num,ite_true]
      ring
  have hu' := congrArg σ hu
  cases b <;> simpa only [den,num,coord,f,embG_apply,ite_true,Bool.false_eq_true,
    ite_false,map_add,map_sub,map_mul,map_pow,map_one,map_intCast] using hu'

private lemma no_par {a b : GaussianInt} (par : a.re*b.im ≠ a.im*b.re)
    {i j : ℂ} (h : coord a i * coord b j = coord a j * coord b i) :
    i = j := by
  apply mul_left_cancel₀ (show ((a.re : ℂ)*b.im-a.im*b.re) ≠ 0 from
    sub_ne_zero.mpr (by exact_mod_cast par))
  unfold coord at h
  linear_combination -h

private lemma extract {w A B A' B' : ℂ} (hw : Shape.hex.Root w)
    (h : num true w A B * den w A' B' = num true w A' B' * den w A B) :
    A*B' = A'*B := by
  apply mul_left_cancel₀ (root_det hw)
  simp only [num,den,ite_true] at h
  linear_combination h

private lemma identify_i {a b : GaussianInt} (par : a.re*b.im ≠ a.im*b.re)
    {i j w w' u v : ℂ} (hw : Shape.hex.Root w) (hw' : Shape.hex.Root w')
    (h : u * den w (coord a i) (coord b i) = num true w (coord a i) (coord b i))
    (h' : v * den w' (coord a j) (coord b j) = num true w' (coord a j) (coord b j))
    (h1 : w'=w → v=u) (h2 : w'≠w → u*v=1) : i=j := by
  apply no_par par
  apply extract hw
  by_cases e : w'=w
  · rw [h1 e,e] at h'
    rw [← h,← h']
    ring
  · have hv := h2 e
    rw [(root_cases hw hw').resolve_left e] at h'
    have f : v * num true w (coord a j) (coord b j) = den w (coord a j) (coord b j) := by
      simp only [num,den,ite_true] at h' ⊢
      linear_combination -h'
    rw [← h,← f]
    linear_combination den w (coord a i) (coord b i) * num true w (coord a j) (coord b j) * hv

private lemma irrational_three {w i : ℂ} (hw : Shape.hex.Root w) (hi : i^2 = -1)
    {m n : ℤ} (hn : n ≠ 0)
    (h : 3*(m : ℂ)+(2*w+1)*i*(n : ℂ) = 0) : False := by
  have hw' : (2*w+1)^2 = -3 := by linear_combination 4 * root_eq hw
  have hs : ((2*w+1)*i)^2 = 3 := by rw [mul_pow,hw',hi];norm_num
  have he : ((-3 * (m:ℚ) / n : ℚ) : ℂ) = (2*w+1)*i := by
    push_cast
    rw [div_eq_iff (by exact_mod_cast hn : (n:ℂ) ≠ 0)]
    linear_combination -h
  have hf : IsSquare ((3:ℕ):ℚ) := by
    refine ⟨-3 * (m:ℚ) / n,?_⟩
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_mul,he,← sq,hs]
    norm_num
  obtain ⟨r,hr⟩ := Rat.isSquare_natCast_iff.mp hf
  by_cases h2 : 2 ≤ r
  · nlinarith
  · interval_cases r <;> omega

private lemma cross_false {w A B A' B' : ℂ} (hw : Shape.hex.Root w)
    (h : num false w A B * num false (-w-1) A' B' =
      den w A B * den (-w-1) A' B') :
    (1-w)*A*B'+(w+2)*B*A' = 0 := by
  simp only [num,den,Bool.false_eq_true,ite_false] at h
  linear_combination h - (A-B)*(A'-B') * root_eq hw

private lemma identify_w {a b : GaussianInt} (par : a.re*b.im ≠ a.im*b.re)
    {i j w w' u v : ℂ} (hw : Shape.hex.Root w) (hw' : Shape.hex.Root w')
    (hi : i^2 = -1) (hj : j^2 = -1) (ha : coord a i ≠ 0) (hb : coord b i ≠ 0)
    (h : u * den w (coord a i) (coord b i) = num false w (coord a i) (coord b i))
    (h' : v * den w' (coord a j) (coord b j) = num false w' (coord a j) (coord b j))
    (h2 : w'≠w → u*v=1) : w=w' := by
  by_contra he
  have hv := h2 (Ne.symm he)
  rw [(root_cases hw hw').resolve_left (Ne.symm he)] at h'
  have eq := cross_false (A:=coord a i) (B:=coord b i) (A':=coord a j) (B':=coord b j) hw (by
    rw [← h,← h',mul_mul_mul_comm,hv,one_mul])
  rcases eq_or_eq_neg_of_sq_eq_sq j i (hj.trans hi.symm) with ej|ej
  · rw [ej] at eq
    exact mul_ne_zero (mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) ha) hb (by linear_combination eq)
  · rw [ej] at eq
    apply irrational_three hw hi (m := a.re*b.re+a.im*b.im) (sub_ne_zero.mpr par)
    push_cast
    unfold coord at eq
    linear_combination eq + (3*(a.im : ℂ)*b.im)*hi

local instance : Algebra.IsAlgebraic ℚ Qbar := Cyclic.Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Cyclic.Bridge.qbar_algClosure

private lemma no_fixed {s : Shape} {x w z : Qbar} (hx : s.Root x)
    (hn : 1-z ≠ 0) (h : ∀ σ τ : Qbar →+* ℂ,
      σ (Quadratic.slope w z) = τ (Quadratic.slope w z) → σ x = τ x) :
    Nonrational w z := by
  refine ⟨hn,?_⟩
  intro r hr
  let σ : Qbar →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have ht : Quadratic.slope w z = (r : Qbar) := (div_eq_iff hn).mpr hr
  apply (hx.map σ).conj_ne
  exact (h σ ((starRingEnd ℂ).comp σ) (by rw [ht,map_ratCast,map_ratCast])).symm

theorem separate (s : CubesSeven.Data)
    (par : s.a.re*s.b.im ≠ s.a.im*s.b.re)
    {i w w' z : Qbar} (hi : i^2 = -1) (hw : Shape.hex.Root w) (hw' : Shape.hex.Root w')
    (b : Bool)
    (hz : z^6 = s.lhs b (embG i hi) w' / s.rhs b (embG i hi) w') :
    Nonrational w z ∧ CanSplit i w (Quadratic.slope w z) := by
  have inc := s.incident b (embG i hi) hw' (embG_ne_zero i hi s.hd0) (embG_ne_zero i hi s.he0)
  have hn : 1-z ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,one_pow] at hz
    exact inc.2.2 ((div_eq_one_iff_eq inc.2.1).mp hz.symm)
  have hy := scaled s hi hw' b hz
  cases b
  · have h : Neighbours.Identifies w (Quadratic.slope w z) := by
      intro σ τ ht
      have E : ∀ ρ : Qbar →+* ℂ, (ρ i)^2 = -1 := fun ρ => by
        rw [← map_pow,hi,map_neg,map_one]
      have c (a : GaussianInt) (ha : a ≠ 0) : coord a (σ i) ≠ 0 := by
        simpa only [coord,embG_apply,map_add,map_mul,map_intCast] using
          (map_ne_zero σ).mpr (embG_ne_zero i hi ha)
      have ha : s.a ≠ 0 := fun e => par (by rw [e];simp)
      have hb : s.b ≠ 0 := fun e => par (by rw [e];simp)
      have hc := conjugate_root hw hw' σ τ
      have H := (mobius hw hn σ τ ht).2
      exact ((hc.mp ((identify_w par (hw'.map σ) (hw'.map τ) (E σ) (E τ)
        (c _ ha) (c _ hb) (hy σ) (hy τ) (by
          intro he
          rw [← mul_pow,H (mt hc.mpr he),one_pow])).symm))).symm
    exact ⟨no_fixed hw hn h,.inr (.inl h)⟩
  · have h : Neighbours.Identifies i (Quadratic.slope w z) := by
      intro σ τ ht
      have hc := conjugate_root hw hw' σ τ
      obtain ⟨H,G⟩ := mobius hw hn σ τ ht
      exact identify_i par (hw'.map σ) (hw'.map τ) (hy σ) (hy τ)
        (fun he => by rw [H (hc.mp he)]) (fun he => by rw [← mul_pow,G (mt hc.mpr he),one_pow])
    have hi' : Shape.square.Root i := by simp [Shape.Root,Shape.e,hi]
    exact ⟨no_fixed hi' hn h,.inl h⟩

end CubesSeven.Data
