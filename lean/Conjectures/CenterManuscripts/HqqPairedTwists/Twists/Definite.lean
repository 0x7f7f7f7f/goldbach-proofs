import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Forest
import Conjectures.Goldbach.Lagrange1770FourSquaresAndLegendreThreeSquares

-- Twists.Definite.Defs
section

/-!
Definite genus computation, RankTheory/Definite.md.
We use one orientation at each prime, independent of the index n.
The normalizations at 2 are part of the definition of the finite sets.
-/

namespace HqqPT.Definite
open Matrix Finset
open scoped Classical
noncomputable section

abbrev Triple := ℤ × ℤ × ℤ

def normalized (n : ℕ) (L : Triple) : Prop :=
  L.1 % 4 = 1 ∧
    if n % 8 = 3 then L.2.1 % 4 = 1 ∧ L.2.2 % 4 = 1
    else L.2.1 % 2 = 0 ∧ L.2.2 % 2 = 0

def lengthSq (L : Triple) := L.1 ^ 2 + L.2.1 ^ 2 + L.2.2 ^ 2

def X (n : ℕ) : Finset Triple :=
  let I := Icc (-(n : ℤ)) (n : ℤ)
  (I ×ˢ I ×ˢ I).filter fun L => lengthSq L = n ∧ normalized n L

theorem mem_X {n : ℕ} {L : Triple} :
    L ∈ X n ↔ lengthSq L = n ∧ normalized n L := by
  simp only [X,mem_filter,mem_product,mem_Icc]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have len := h.1
  unfold lengthSq at len
  have bound (x : ℤ) (hx : x^2 ≤ n) : -(n : ℤ) ≤ x ∧ x ≤ n := by
    rcases lt_trichotomy x 0 with h | h | h
    · have : x ≤ -1 := by omega
      constructor <;> nlinarith
    · omega
    · have : 1 ≤ x := by omega
      constructor <;> nlinarith
  exact ⟨bound _ (by nlinarith [sq_nonneg L.2.1, sq_nonneg L.2.2]),
    bound _ (by nlinarith [sq_nonneg L.1, sq_nonneg L.2.2]),
    bound _ (by nlinarith [sq_nonneg L.1, sq_nonneg L.2.1])⟩

def mu (L : Triple) : ℤ := if (L.2.1 - L.2.2) % 8 = 0 then 1 else -1

private theorem oriented (p : ℕ) (hp : p.Prime) :
    ∃ z : ZMod p × ZMod p, z.1 ^ 2 + z.2 ^ 2 = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,h⟩ := ZMod.sq_add_sq p (-1)
  exact ⟨(a,b),h⟩

def orientation (p : ℕ) : ZMod p × ZMod p :=
  if hp : p.Prime then Classical.choose (oriented p hp) else (0,0)

theorem orientation_sq {p : ℕ} (hp : p.Prime) :
    (orientation p).1 ^ 2 + (orientation p).2 ^ 2 = -1 := by
  rw [orientation,dif_pos hp]
  exact Classical.choose_spec (oriented p hp)

def entry (p : ℕ) (L : Triple) : ZMod p :=
  let a := (orientation p).1
  let b := (orientation p).2
  let v := (L.1 : ZMod p) + b * L.2.1 - a * L.2.2
  if v ≠ 0 then v else (L.1 : ZMod p) - b * L.2.1 + a * L.2.2

def nu (p : ℕ) (L : Triple) : ℤ := if IsSquare (entry p L) then 1 else -1

def Y (n p₀ : ℕ) (σ : ℕ → ℤ) : Finset Triple :=
  (X n).filter fun L => ∀ p ∈ n.primeFactors, p ≠ p₀ → nu p L = σ p

def Full (n : ℕ) : Prop :=
  ∀ v : n.primeFactors → ZMod 2, Smith.lap n.primeFactors *ᵥ v = 0 →
    v = 0 ∨ v = 1

abbrev Point (n : ℕ) := ↥(X n)

end
end HqqPT.Definite

end

-- Twists.Definite.Integral
section

/-!
Integral Hamilton quaternions, reduction modulo a positive integer and
the pure quaternions attached to points. The norm here is the sum of
four squares, valued in the natural numbers.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

abbrev H := Quaternion ℤ
abbrev F (m : ℕ) := Quaternion (ZMod m)

def N (a : H) : ℕ := (normSq a).toNat

@[simp] theorem cast_N (a : H) : (N a : ℤ) = normSq a :=
  Int.toNat_of_nonneg normSq_nonneg

theorem N_eq {a : H} {m : ℕ} : N a = m ↔ normSq a = m := by
  rw [← cast_N, Nat.cast_inj]

@[simp] theorem N_mul (a b : H) : N (a*b) = N a * N b := by
  rw [N_eq, map_mul, Nat.cast_mul, cast_N, cast_N]

@[simp] theorem N_star (a : H) : N (star a) = N a := by
  rw [N_eq, normSq_star, cast_N]

@[simp] theorem N_nat (m : ℕ) : N (m : H) = m^2 := by
  rw [N_eq, normSq_natCast, Nat.cast_pow]

@[simp] theorem N_zero {a : H} : N a = 0 ↔ a = 0 := by
  rw [N_eq, Nat.cast_zero, normSq_eq_zero]

theorem N_pos {a : H} : 0 < N a ↔ a ≠ 0 := Nat.pos_iff_ne_zero.trans N_zero.not

theorem left_norm (a : H) : star a * a = (N a : H) := by
  rw [star_mul_self, ← cast_N, coe_natCast]

theorem right_norm (a : H) : a * star a = (N a : H) := by
  rw [self_mul_star, ← cast_N, coe_natCast]

def red (m : ℕ) : H →+* F m where
  toFun a := ⟨a.re,a.imI,a.imJ,a.imK⟩
  map_one' := by apply Quaternion.ext <;> simp
  map_zero' := by apply Quaternion.ext <;> simp
  map_add' a b := by apply Quaternion.ext <;> simp
  map_mul' a b := by apply Quaternion.ext <;> simp [sub_eq_add_neg]

@[simp] theorem red_re (m : ℕ) (a : H) : (red m a).re = a.re := rfl
@[simp] theorem red_i (m : ℕ) (a : H) : (red m a).imI = a.imI := rfl
@[simp] theorem red_j (m : ℕ) (a : H) : (red m a).imJ = a.imJ := rfl
@[simp] theorem red_k (m : ℕ) (a : H) : (red m a).imK = a.imK := rfl

@[simp] theorem red_star (m : ℕ) (a : H) : red m (star a) = star (red m a) := by
  apply Quaternion.ext <;> simp

theorem red_norm (m : ℕ) (a : H) : normSq (red m a) = (N a : ZMod m) := by
  rw [← Int.cast_natCast, cast_N, normSq_def', normSq_def']
  simp

theorem red_nat (m k : ℕ) : red m (k : H) = ((k : ZMod m) : F m) := by
  rw [map_natCast, coe_natCast]

@[simp] theorem red_self (m : ℕ) : red m (m : H) = 0 := by
  rw [red_nat, ZMod.natCast_self, coe_zero]

theorem red_zero {m : ℕ} {a : H} : red m a = 0 ↔ ∃ b : H, a = (m : H) * b := by
  constructor
  · intro h
    have hd : (m : ℤ) ∣ a.re ∧ (m : ℤ) ∣ a.imI ∧ (m : ℤ) ∣ a.imJ ∧ (m : ℤ) ∣ a.imK := by
      simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← red_re, ← red_i, ← red_j, ← red_k, h]
      simp
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩ := hd
    exact ⟨⟨x,y,z,w⟩, by apply Quaternion.ext <;> simp [hx,hy,hz,hw]⟩
  · rintro ⟨b,rfl⟩
    rw [map_mul, red_self, zero_mul]

theorem sq_dvd_N {m : ℕ} {a : H} (h : red m a = 0) : m*m ∣ N a := by
  obtain ⟨b,rfl⟩ := red_zero.mp h
  rw [N_mul,N_nat,sq]
  exact dvd_mul_right _ _

theorem red_ne {m : ℕ} {a : H} (h : Squarefree (N a)) (hm : m.Prime) : red m a ≠ 0 :=
  fun hz => Nat.squarefree_iff_prime_squarefree.mp h m hm (sq_dvd_N hz)

theorem red_ne_of_prime {p : ℕ} {a : H} (hp : p.Prime) (h : N a = p) : red p a ≠ 0 :=
  red_ne (h.symm ▸ hp.squarefree) hp

theorem mul_cancel_red {p : ℕ} [Fact p.Prime] {a b : F p} {r : ZMod p}
    (hr : r ≠ 0) (he : (r : F p) * a = (r : F p) * b) : a = b := by
  have h := congrArg (fun q => ((r⁻¹ : ZMod p) : F p) * q) he
  simpa only [← mul_assoc, ← coe_mul, inv_mul_cancel₀ hr, coe_one, one_mul] using h

theorem red_mul_zero {p : ℕ} [Fact p.Prime] {a : F p} {r : ZMod p}
    (hr : r ≠ 0) (he : (r : F p) * a = 0) : a = 0 :=
  mul_cancel_red hr (he.trans (mul_zero _).symm)

theorem red_cancel {p k : ℕ} [Fact p.Prime] {a : H} (h : ¬ p ∣ k)
    (he : red p ((k : H) * a) = 0) : red p a = 0 := by
  rw [map_mul, red_nat] at he
  exact red_mul_zero (mt (ZMod.natCast_eq_zero_iff k p).mp h) he

theorem red_cancel_left {p : ℕ} [Fact p.Prime] {a b : H} (h : ¬ p ∣ N a)
    (he : red p (a * b) = 0) : red p b = 0 := by
  apply red_cancel h
  rw [← left_norm, mul_assoc, map_mul, he, mul_zero]

theorem red_cancel_right {p : ℕ} [Fact p.Prime] {a b : H} (h : ¬ p ∣ N b)
    (he : red p (a * b) = 0) : red p a = 0 := by
  apply red_cancel h
  rw [(Nat.cast_commute _ _).eq, ← right_norm, ← mul_assoc, map_mul, he, zero_mul]

theorem red_prod {p q : ℕ} [Fact q.Prime] (hc : ¬ q ∣ p) {a : H}
    (hp : red p a = 0) (hq : red q a = 0) : red (p*q) a = 0 := by
  obtain ⟨b,rfl⟩ := red_zero.mp hp
  obtain ⟨c,rfl⟩ := red_zero.mp (red_cancel hc hq)
  exact red_zero.mpr ⟨c, by rw [Nat.cast_mul, mul_assoc]⟩

def vec (t : Triple) : H := ⟨0,t.1,t.2.1,t.2.2⟩
def L {n : ℕ} (x : Point n) : H := vec x.val

variable {n : ℕ}

theorem L_injective : Function.Injective (@L n) := by
  intro x y h
  exact Subtype.ext (Prod.ext (congrArg QuaternionAlgebra.imI h)
    (Prod.ext (congrArg QuaternionAlgebra.imJ h) (congrArg QuaternionAlgebra.imK h)))

@[simp] theorem L_re (x : Point n) : (L x).re = 0 := rfl
@[simp] theorem star_L (x : Point n) : star (L x) = - L x := star_eq_neg.mpr rfl
@[simp] theorem N_L (x : Point n) : N (L x) = n := by
  rw [N_eq, normSq_def']
  simpa [L,vec,lengthSq] using (mem_X.mp x.property).1

theorem L_sq (x : Point n) : L x * L x = -(n : H) := by
  have h := left_norm (L x)
  rw [star_L,neg_mul,N_L] at h
  rw [← h,neg_neg]

theorem L_primitive (hs : Squarefree n) (x : Point n) {p : ℕ} (hp : p.Prime) :
    red p (L x) ≠ 0 := red_ne (by rw [N_L]; exact hs) hp

theorem L_nonscalar (hs : Squarefree n) (x : Point n) {p : ℕ} (hp : p.Prime)
    (r : ZMod p) : red p (L x) ≠ (r : F p) := by
  intro h
  have h0 := congrArg QuaternionAlgebra.re h
  simp at h0
  exact L_primitive hs x hp (by rw [h, ← h0, coe_zero])

end
end HqqPT.Definite

end

-- Twists.Definite.Primary
section

/-!
Parity normalization in the Lipschitz order. Modulo 2 the two allowed
classes 1 and i+j+k form a group of order two. Right multiplication by
a coordinate unit brings every quaternion of odd norm into these classes.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

def tau : F 2 := ⟨0,1,1,1⟩
def Primary (a : H) := red 2 a = 1 ∨ red 2 a = tau

theorem tau_sq : tau * tau = 1 := by apply Quaternion.ext <;> decide
theorem tau_star : star tau = tau := by apply Quaternion.ext <;> decide
theorem tau_norm : normSq tau = 1 := by rw [normSq_def,tau_star,tau_sq]; rfl
theorem primary_one : Primary 1 := .inl (map_one _)

variable {a b c : H} {m : ℕ}

theorem Primary.mul (ha : Primary a) (hb : Primary b) : Primary (a*b) := by
  unfold Primary
  rw [map_mul]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb,tau_sq]

theorem Primary.conj (ha : Primary a) : Primary (star a) := by
  unfold Primary
  rw [red_star]
  rcases ha with ha|ha <;> simp [ha,tau_star]

theorem Primary.odd (ha : Primary a) : ¬ 2 ∣ N a := by
  rw [← ZMod.natCast_eq_zero_iff, ← red_norm]
  rcases ha with ha|ha <;> simp [ha,tau_norm]

theorem Primary.ne (ha : Primary a) : a ≠ 0 :=
  fun h => ha.odd (by rw [N_zero.mpr h]; exact dvd_zero 2)

theorem red_two {m : ℕ} (hm : ¬ 2 ∣ m) : red 2 (m : H) = 1 := by
  have h : (m : ZMod 2) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hm
  rw [red_nat, Smith.one_of_ne_zero h, coe_one]

theorem Primary.quot (ha : Primary a) (hm : ¬ 2 ∣ m) (h : a = (m : H)*b) : Primary b := by
  unfold Primary at ha
  rw [h,map_mul,red_two hm,one_mul] at ha
  exact ha

theorem Primary.right (ha : Primary a) (hc : Primary c) (h : c = a*b) : Primary b :=
  (ha.conj.mul hc).quot ha.odd (by rw [h, ← mul_assoc, left_norm])

theorem Primary.left (hb : Primary b) (hc : Primary c) (h : c = a*b) : Primary a :=
  (hc.mul hb.conj).quot hb.odd (by rw [h, mul_assoc, right_norm, (Nat.cast_commute _ _).eq])

theorem Primary.unit (ha : Primary a) (hn : N a = 1) : a = 1 ∨ a = -1 := by
  rw [N_eq, normSq_def', Nat.cast_one] at hn
  have hi : a.imI = 0 ∧ a.imJ = 0 ∧ a.imK = 0 := by
    rcases ha with h|h
    · have z (x : ℤ) (hx : (x : ZMod 2) = 0) (hl : x^2 ≤ 1) : x = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
        have : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
        omega
      refine ⟨z _ (by rw [← red_i,h]; rfl) ?_,z _ (by rw [← red_j,h]; rfl) ?_,
        z _ (by rw [← red_k,h]; rfl) ?_⟩
      all_goals nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
    · have h1 : a.imI ≠ 0 := by
        intro he
        have he' := congrArg QuaternionAlgebra.imI h
        simp [tau,he] at he'
      have h2 : a.imJ ≠ 0 := by
        intro he
        have he' := congrArg QuaternionAlgebra.imJ h
        simp [tau,he] at he'
      have h3 := sq_pos_of_ne_zero h1
      have h4 := sq_pos_of_ne_zero h2
      have h5 : 0 ≤ a.re^2 := sq_nonneg _
      have h6 : 0 ≤ a.imK^2 := sq_nonneg _
      omega
  rw [hi.1,hi.2.1,hi.2.2] at hn
  simp only [show (0 : ℤ)^2 = 0 by decide,add_zero] at hn
  rcases sq_eq_one_iff.mp hn with h|h
  · left; apply Quaternion.ext <;> simp [h,hi]
  · right; apply Quaternion.ext <;> simp [h,hi]

def qi : H := ⟨0,1,0,0⟩
def qj : H := ⟨0,0,1,0⟩
def qk : H := ⟨0,0,0,1⟩

theorem qi_norm : N qi = 1 := by rw [N_eq,normSq_def']; norm_num [qi]
theorem qj_norm : N qj = 1 := by rw [N_eq,normSq_def']; norm_num [qj]
theorem qk_norm : N qk = 1 := by rw [N_eq,normSq_def']; norm_num [qk]

private def pattern (q : F 2) : Prop :=
  (q.re = 1 ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0) ∨
  (q.re = 0 ∧ q.imI = 1 ∧ q.imJ = 1 ∧ q.imK = 1)

private instance (q : F 2) : Decidable (pattern q) := by unfold pattern; infer_instance

private theorem of_pattern (h : pattern (red 2 a)) : Primary a := by
  rcases h with h|h
  · exact .inl (Quaternion.ext _ _ h.1 h.2.1 h.2.2.1 h.2.2.2)
  · exact .inr (Quaternion.ext _ _ h.1 h.2.1 h.2.2.1 h.2.2.2)

set_option maxHeartbeats 500000 in
private theorem variants (r : F 2) (h : normSq r = 1) :
    pattern r ∨ pattern (r*red 2 qi) ∨ pattern (r*red 2 qj) ∨ pattern (r*red 2 qk) := by
  rw [normSq_def'] at h
  obtain ⟨w,x,y,z⟩ := r
  revert h w x y z
  decide

theorem normalize (ha : ¬ 2 ∣ N a) : ∃ b : H, N b = 1 ∧ Primary (a*b) := by
  have hn : normSq (red 2 a) = 1 := by
    rw [red_norm]
    exact Smith.one_of_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).mp ha)
  rcases variants _ hn with h|h|h|h
  · exact ⟨1,by rw [N_eq,map_one,Nat.cast_one],by rw [mul_one]; exact of_pattern h⟩
  · exact ⟨qi,qi_norm,of_pattern (by rw [map_mul]; exact h)⟩
  · exact ⟨qj,qj_norm,of_pattern (by rw [map_mul]; exact h)⟩
  · exact ⟨qk,qk_norm,of_pattern (by rw [map_mul]; exact h)⟩

/-- Integral primary elements of equal norm which divide one another
on the left represent the same rotation. -/
theorem associates (ha : Primary a) (hb : Primary b) (hn : N a = N b)
    (h : red (N a) (star a * b) = 0) : b = a ∨ b = -a := by
  obtain ⟨u,hu⟩ := red_zero.mp h
  have he : b = a*u := by
    apply mul_left_cancel₀ (show star a ≠ 0 from ha.conj.ne)
    rw [← mul_assoc,left_norm,hu]
  have h1 : N u = 1 := by
    apply Nat.mul_left_cancel (N_pos.mpr ha.ne)
    rw [mul_one,← N_mul,← he,hn]
  rcases (ha.right hb he).unit h1 with h|h <;> simp [he,h]

end
end HqqPT.Definite

end

-- Twists.Definite.Descent
section

/-!
Prime norm descent with a prescribed right ideal, following
RankTheory/Definite.md and the centered-box descent in Mathlib's
NumberTheory.SumFourSquares. We keep the congruence D a = 0 throughout,
so we do not need a count of representations by four squares.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

private def centered {m : ℕ} (r : F m) : H :=
  ⟨r.re.valMinAbs, r.imI.valMinAbs, r.imJ.valMinAbs, r.imK.valMinAbs⟩

private theorem center_red {m : ℕ} (r : F m) : red m (centered r) = r := by
  apply Quaternion.ext <;> simp [centered,ZMod.coe_valMinAbs]

private theorem small_lift {m : ℕ} (ho : ¬ 2 ∣ m) (r : F m) (hn : normSq r = 0)
    (hr : r ≠ 0) : ∃ k : ℕ, 0 < k ∧ k < m ∧ N (centered r) = k*m := by
  haveI : NeZero m := ⟨by intro h; exact ho (by rw [h]; exact dvd_zero _)⟩
  have hd : m ∣ N (centered r) := by
    rw [← ZMod.natCast_eq_zero_iff, ← red_norm, center_red, hn]
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hlt (x : ZMod m) : 2 * x.valMinAbs.natAbs < m :=
    (Nat.mul_le_mul_left _ x.natAbs_valMinAbs_le).trans_lt (Nat.mul_div_lt_iff_not_dvd.mpr ho)
  refine ⟨k,?_,?_,hk⟩
  · by_contra! hz
    have hzero := N_zero.mp (hk.trans (by rw [show k = 0 by omega, zero_mul]))
    exact hr (by rw [← center_red r, hzero, map_zero])
  · have eq : r.re.valMinAbs.natAbs^2 + r.imI.valMinAbs.natAbs^2 +
        r.imJ.valMinAbs.natAbs^2 + r.imK.valMinAbs.natAbs^2 = k*m := by
      rw [← @Nat.cast_inj ℤ, ← hk, cast_N, normSq_def']
      push_cast [sq_abs]
      rfl
    exact Int.lt_of_sum_four_squares_eq_mul eq (hlt _) (hlt _) (hlt _) (hlt _)

private def vanishes (r : F 2) : Prop :=
  r.re = 0 ∧ r.imI = 0 ∧ r.imJ = 0 ∧ r.imK = 0

private instance (r : F 2) : Decidable (vanishes r) := by unfold vanishes; infer_instance

private theorem vanishes_zero {r : F 2} (hr : vanishes r) : r = 0 :=
  Quaternion.ext _ _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2

set_option maxHeartbeats 600000 in
private theorem pairs (r : F 2) (h : normSq r = 0) :
    vanishes (r * red 2 (1+qi)) ∨ vanishes (r * red 2 (1+qj)) ∨
    vanishes (r * red 2 (1+qk)) := by
  rw [normSq_def'] at h
  obtain ⟨w,x,y,z⟩ := r
  revert h w x y z
  decide

private theorem halve {a : H} (h : 2 ∣ N a) :
    ∃ b : H, N b = 2 ∧ red 2 (a*b) = 0 := by
  have hz : normSq (red 2 a) = 0 := by
    rw [red_norm,ZMod.natCast_eq_zero_iff]
    exact h
  rcases pairs _ hz with e|e|e
  · exact ⟨1+qi, by rw [N_eq,normSq_def']; norm_num [qi], by rw [map_mul]; exact vanishes_zero e⟩
  · exact ⟨1+qj, by rw [N_eq,normSq_def']; norm_num [qj], by rw [map_mul]; exact vanishes_zero e⟩
  · exact ⟨1+qk, by rw [N_eq,normSq_def']; norm_num [qk], by rw [map_mul]; exact vanishes_zero e⟩

private theorem shrink {m p : ℕ} (hp : p.Prime) (hm : 1 < m) (hmp : m < p)
    {a : H} (ha : N a = m*p) :
    ∃ (k t : ℕ) (b : H), 0 < k ∧ k < m ∧ 0 < t ∧ t < p ∧
      N b * m = t^2 * k ∧ red t (a*b) = 0 := by
  by_cases he : 2 ∣ m
  · obtain ⟨b,hb,hz⟩ := halve (show 2 ∣ N a by rw [ha]; exact dvd_mul_of_dvd_left he _)
    exact ⟨m/2,2,b,by omega,by omega,by decide,by omega,by rw [hb]; omega,hz⟩
  have hr : red m a ≠ 0 := by
    intro hz
    have hd := sq_dvd_N hz
    rw [ha, mul_dvd_mul_iff_left (by omega : m ≠ 0)] at hd
    exact (hp.eq_one_or_self_of_dvd m hd).elim hm.ne' hmp.ne
  have hn : normSq (red m a) = 0 := by
    rw [red_norm, ZMod.natCast_eq_zero_iff, ha]
    exact dvd_mul_right _ _
  obtain ⟨k,hk,hkm,hb⟩ := small_lift he _ hn hr
  refine ⟨k,m,star (centered (red m a)),hk,hkm,by omega,hmp,?_,?_⟩
  · rw [N_star,hb]
    ring
  · rw [map_mul,red_star,center_red,self_mul_star,hn,coe_zero]

/-- Every nonzero quaternion D of zero norm modulo an odd prime
has a primary annihilator on the right of norm exactly p. -/
theorem prime_lift {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {D : F p}
    (hz : D ≠ 0) (hn : normSq D = 0) :
    ∃ a : H, Primary a ∧ N a = p ∧ D * red p a = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : ¬ 2 ∣ p := (hp.eq_two_or_odd'.resolve_left ho).not_two_dvd_nat
  have exists_mul : ∃ m : ℕ, 0 < m ∧ m < p ∧ ∃ a : H, N a = m*p ∧ D * red p a = 0 := by
    obtain ⟨k,hk,hkp,ha⟩ := small_lift h2 (star D) (by rw [normSq_star,hn]) (by simpa using hz)
    exact ⟨k,hk,hkp,_,ha,by rw [center_red,self_mul_star,hn,coe_zero]⟩
  classical
  obtain ⟨m,⟨hm,hmp,a,ha,hD⟩,hmin⟩ := Nat.findX exists_mul
  rcases (Nat.one_le_iff_ne_zero.mpr hm.ne').eq_or_lt with h|h
  · rw [← h,one_mul] at ha
    obtain ⟨u,hu,hu'⟩ := normalize (show ¬ 2 ∣ N a by rw [ha]; exact h2)
    exact ⟨a*u,hu',by rw [N_mul,ha,hu,mul_one],by rw [map_mul,← mul_assoc,hD,zero_mul]⟩
  obtain ⟨k,t,b,hk,hkm,ht,htp,hb,hz'⟩ := shrink hp h hmp ha
  obtain ⟨c,hc⟩ := red_zero.mp hz'
  exfalso
  apply hmin k hkm
  refine ⟨hk,hkm.trans hmp,c,?_,?_⟩
  · apply Nat.mul_left_cancel (pow_pos ht 2)
    calc
      t^2 * N c = N ((t : H)*c) := by rw [N_mul,N_nat]
      _ = (N b*m)*p := by rw [← hc,N_mul,ha]; ac_rfl
      _ = t^2 * (k*p) := by rw [hb,mul_assoc]
  · have ht' : (t : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
      (fun hd => htp.not_ge (Nat.le_of_dvd ht hd))
    apply red_mul_zero ht'
    rw [← mul_assoc, coe_commutes, mul_assoc, ← red_nat, ← map_mul, ← hc, map_mul,
      ← mul_assoc, hD, zero_mul]

end
end HqqPT.Definite

end

-- Twists.Definite.Local
section

/-!
Eigenlines without a choice of basis. Over the residue field we use
the polar form of the norm. A nonzero D has a dual w with
D* w + w* D = 1 (where * after an argument denotes conjugation).
Consequently D a = D b = 0 implies a* b = 0. This replaces the
rank-one matrix factorization in the construction of the steps.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

section Polar
variable {p : ℕ} [Fact p.Prime] {D a b : F p}

theorem dual (ho : p ≠ 2) (hd : D ≠ 0) :
    ∃ w : F p, star D * w + star w * D = 1 := by
  have ht : (2 : ZMod p) ≠ 0 := by
    rw [Ne,← Nat.cast_two, ZMod.natCast_eq_zero_iff]
    exact fun h => ho ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h)
  obtain ⟨v,hv⟩ : ∃ v : F p, (star D * v).re ≠ 0 := by
    by_contra! h
    exact hd (Quaternion.ext _ _
      (by simpa using h 1)
      (by simpa using h ⟨0,1,0,0⟩)
      (by simpa using h ⟨0,0,1,0⟩)
      (by simpa using h ⟨0,0,0,1⟩))
  let t := 2 * (star D * v).re
  have h0 : t ≠ 0 := mul_ne_zero ht hv
  have he : star D * v + star v * D = (t : F p) := by
    simpa only [star_mul,star_star,t] using self_add_star' (star D*v)
  refine ⟨((t⁻¹ : ZMod p) : F p)*v, ?_⟩
  rw [star_mul,star_coe, ← mul_assoc, ← coe_commutes, mul_assoc, ← coe_commutes _ (star v),
    mul_assoc, ← mul_add, he, ← coe_mul, inv_mul_cancel₀ h0, coe_one]

theorem common_kernel (ho : p ≠ 2) (hd : D ≠ 0) (ha : D*a = 0) (hb : D*b = 0) :
    star a * b = 0 := by
  obtain ⟨w,hw⟩ := dual ho hd
  have h : star a * star D = 0 := by rw [← star_mul, ha, star_zero]
  calc
    _ = star a * (star D * w + star w * D) * b := by rw [hw,mul_one]
    _ = 0 := by rw [mul_add,← mul_assoc,h,zero_mul,zero_add,mul_assoc,mul_assoc,hb,
      mul_zero,mul_zero]

theorem proportional (ho : p ≠ 2) (ha : a ≠ 0) (h1 : star a * b = 0)
    (h2 : b * star a = 0) : ∃ t : ZMod p, b = (t : F p)*a := by
  obtain ⟨w,hw⟩ := dual ho ha
  have he : star b * a = 0 := by
    have h := congrArg star h1
    simpa only [star_mul,star_star,star_zero] using h
  refine ⟨2*(b*star w).re,?_⟩
  rw [← self_add_star',star_mul,star_star,add_mul,mul_assoc w,he,mul_zero,add_zero]
  calc
    b = b * (star a * w + star w * a) := by rw [hw,mul_one]
    _ = _ := by rw [mul_add,← mul_assoc,h2,zero_mul,zero_add,mul_assoc]

end Polar

/-- All intertwiners point from the first point to the second. -/
def Joins {n : ℕ} (x y : Point n) (a : H) : Prop := L x * a = a * L y

variable {n : ℕ} {x y z : Point n} {a b : H}

theorem Joins.trans (h : Joins x y a) (k : Joins y z b) : Joins x z (a*b) := by
  unfold Joins at *
  rw [← mul_assoc,h,mul_assoc,k,mul_assoc]

theorem Joins.reverse (h : Joins x y a) : Joins y x (star a) := by
  unfold Joins at *
  have e := congrArg star h
  simpa only [star_mul,star_L,mul_neg,neg_mul,neg_inj] using e.symm

theorem Joins.cancel {m : ℕ} (h : Joins x y ((m : H)*a)) (hm : m ≠ 0) : Joins x y a := by
  unfold Joins at *
  rw [← mul_assoc,← (Nat.cast_commute m _).eq,mul_assoc,mul_assoc] at h
  have hn : (m : H) ≠ 0 := fun e => hm (by simpa using congrArg QuaternionAlgebra.re e)
  exact mul_left_cancel₀ hn h

theorem Joins.strip (h : Joins x y a) (ha : a ≠ 0) (k : Joins x z (a*b)) :
    Joins y z b := by
  unfold Joins at *
  rw [← mul_assoc,h,mul_assoc,mul_assoc] at k
  exact mul_left_cancel₀ ha k

theorem Joins.end_unique (h : Joins x y a) (k : Joins x z a) (ha : a ≠ 0) : y = z :=
  L_injective (mul_left_cancel₀ ha (h.symm.trans k))

theorem Joins.neg (h : Joins x y a) : Joins x y (-a) := by
  unfold Joins at *
  rw [mul_neg,neg_mul,h]

theorem Joins.unique (h : Joins x y a) (k : Joins x z b)
    (ha : Primary a) (hb : Primary b) (hn : N a = N b)
    (he : red (N a) (star a * b) = 0) : y = z := by
  rcases associates ha hb hn he with rfl|rfl
  · exact h.end_unique k ha.ne
  · exact h.neg.end_unique k hb.ne

def Eigen {n : ℕ} (x : Point n) {p : ℕ} (r : ZMod p) (a : H) : Prop :=
  red p (L x) * red p a = (r : F p) * red p a

section Local
variable {p : ℕ} {r : ZMod p}

theorem Eigen.append (h : Eigen x r a) (b : H) : Eigen x r (a*b) := by
  unfold Eigen at *
  rw [map_mul,← mul_assoc,h,mul_assoc]

theorem Eigen.prepend (h : Eigen y r b) (e : Joins x y a) : Eigen x r (a*b) := by
  unfold Eigen at *
  rw [map_mul,← mul_assoc,← map_mul,e,map_mul,mul_assoc,h,← mul_assoc,
    ← coe_commutes,mul_assoc]

theorem Eigen.reverse (h : Eigen x r a) (e : Joins x y a) : Eigen y (-r) (star a) := by
  unfold Eigen at *
  rw [← map_mul,e,map_mul] at h
  have he := congrArg star h
  rw [star_mul,← red_star,star_L,map_neg,neg_mul,star_mul,star_coe,← coe_commutes] at he
  rw [red_star,coe_neg,neg_mul,← he,neg_neg]

theorem Eigen.same (hp : p.Prime) (ho : p ≠ 2) (hs : Squarefree n)
    (ha : Eigen x r a) (hb : Eigen x r b) : red p (star a*b) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [map_mul,red_star]
  exact common_kernel ho (sub_ne_zero.mpr (L_nonscalar hs x hp r))
    (by rw [sub_mul,ha,sub_self]) (by rw [sub_mul,hb,sub_self])

theorem eigen_exists (hp : p.Prime) (ho : p ≠ 2) (h : Joins x y a)
    (hd : p ∣ N a) (ha : red p a ≠ 0) :
    ∃ r : ZMod p, r^2 = -(n : ZMod p) ∧ Eigen x r a := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hn : red p (N a : H) = 0 := by rw [red_nat,(ZMod.natCast_eq_zero_iff _ _).mpr hd,coe_zero]
  obtain ⟨r,hr⟩ := proportional ho ha (b := red p (L x)*red p a)
    (by rw [← map_mul,h,map_mul,← mul_assoc,← red_star,← map_mul,left_norm,hn,zero_mul])
    (by rw [mul_assoc,← red_star,← map_mul,right_norm,hn,mul_zero])
  refine ⟨r,?_,hr⟩
  by_contra he
  apply ha
  apply red_mul_zero (sub_ne_zero.mpr he)
  rw [coe_sub,sub_mul,sub_eq_zero]
  calc
    _ = (r : F p) * ((r : F p)*red p a) := by rw [coe_pow,sq,mul_assoc]
    _ = (r : F p) * (red p (L x)*red p a) := by rw [hr]
    _ = red p (L x) * ((r : F p)*red p a) := by
      rw [← mul_assoc,coe_commutes,mul_assoc]
    _ = _ := by rw [← hr,← mul_assoc,← map_mul,L_sq,map_neg,map_natCast,coe_neg,coe_natCast]

theorem Eigen.no_cancel (hp : p.Prime) (ho : p ≠ 2) (hr : r ≠ 0)
    (e : Joins x y a) (h : Eigen x r a) (k : Eigen y r b)
    (ha : red p a ≠ 0) (hb : red p b ≠ 0) : red p (a*b) ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro hz
  rw [map_mul] at hz
  have h1 : red p a * (red p (L y) - (r : F p)) = 0 := by
    rw [mul_sub,← map_mul,← e,map_mul,h,coe_commutes,sub_self]
  have h2 := common_kernel ho ha h1 hz
  rw [star_sub,← red_star,star_L,map_neg,star_coe,sub_mul,neg_mul,k,
    ← neg_mul, ← sub_mul, ← coe_neg, ← coe_sub] at h2
  have ht : (2 : ZMod p) ≠ 0 := by
    rw [Ne,← Nat.cast_two,ZMod.natCast_eq_zero_iff]
    exact fun hh => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  exact hb (red_mul_zero (show -r-r ≠ 0 by
    rw [show -r-r = -(2*r) by ring]; exact neg_ne_zero.mpr (mul_ne_zero ht hr)) h2)

end Local
end
end HqqPT.Definite

end

-- Twists.Definite.Paths
section

/-!
The factor two in a quaternion commutator reduces the required
calculation modulo 4 to a calculation modulo 2. All three coordinates
are fixed mod 4 in the three-odd case, and the first coordinate is
fixed mod 4 in the one-odd case.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

def wedge {R : Type} [CommRing R] (u v : Quaternion R) : Quaternion R :=
  ⟨0,u.imJ*v.imK-u.imK*v.imJ,u.imK*v.imI-u.imI*v.imK,u.imI*v.imJ-u.imJ*v.imI⟩

theorem wedge_eq (u v : H) : u*v - v*u = 2 * wedge u v := by
  apply Quaternion.ext <;> simp [wedge, two_mul] <;> ring

theorem red_wedge (m : ℕ) (u v : H) :
    red m (wedge u v) = wedge (red m u) (red m v) := by
  apply Quaternion.ext <;> simp [wedge]

theorem one_mod_two {x : ℤ} (hx : x % 2 = 1) : (x : ZMod 2) = 1 := by
  rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff]
  exact hx

theorem zero_mod_two {x : ℤ} (hx : x % 2 = 0) : (x : ZMod 2) = 0 := by
  rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff]
  exact hx

variable {n : ℕ} {a b : H} {x : Point n}

theorem red_L_three (x : Point n) (h : n % 8 = 3) : red 2 (L x) = tau := by
  have hx := (mem_X.mp x.property).2
  rw [normalized,ite_eq_left h] at hx
  change (x.val.1 % 4 = 1 ∧ x.val.2.1 % 4 = 1 ∧ x.val.2.2 % 4 = 1) at hx
  apply Quaternion.ext
  · simp [tau]
  · exact one_mod_two (x := x.val.1) (by omega)
  · exact one_mod_two (x := x.val.2.1) (by omega)
  · exact one_mod_two (x := x.val.2.2) (by omega)

theorem red_L_one (x : Point n) (h : n % 8 ≠ 3) : red 2 (L x) = red 2 qi := by
  have hx := (mem_X.mp x.property).2
  rw [normalized,ite_eq_right h] at hx
  apply Quaternion.ext
  · simp [qi]
  · simp [L,vec,qi,one_mod_two (x := x.val.1) (by omega)]
  · simp [L,vec,qi,zero_mod_two hx.2.1]
  · simp [L,vec,qi,zero_mod_two hx.2.2]

private theorem mod_two {m : ℕ} (ho : ¬ 2 ∣ m) {x y z : ℤ}
    (he : (m : ℤ)*(y-x) = 2*z) : y % 2 = x % 2 := by
  have h := congrArg (fun u : ℤ => u % 2) he
  rw [Int.mul_emod,show (m : ℤ) % 2 = 1 by omega] at h
  omega

private theorem mod_four {m : ℕ} (ho : ¬ 2 ∣ m) {x y z : ℤ}
    (he : (m : ℤ)*(y-x) = 2*z) (hz : (z : ZMod 2) = 0) : y % 4 = x % 4 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have h := congrArg (fun u : ℤ => u % 4) he
  rw [Int.mul_emod] at h
  rcases (show (m : ℤ) % 4 = 1 ∨ (m : ℤ) % 4 = 3 by omega) with hm|hm <;>
    rw [hm] at h <;> omega

theorem conjugate_point (ha : Primary a) (he : L x * a = a * b) :
    ∃ y : Point n, b = L y := by
  have hn : N b = n := by
    have e := congrArg N he
    rw [N_mul,N_mul,N_L,mul_comm n] at e
    exact (Nat.mul_left_cancel (N_pos.mpr ha.ne) e).symm
  have h0 : b.re = 0 := by
    apply sq_eq_neg_normSq.mp
    rw [← cast_N, hn, coe_natCast]
    apply mul_left_cancel₀ ha.ne
    rw [sq, ← mul_assoc, ← he, mul_assoc, ← he, ← mul_assoc, L_sq,
      neg_mul, mul_neg, (Nat.cast_commute _ _).eq]
  let y : Triple := (b.imI,b.imJ,b.imK)
  have hy : lengthSq y = n := by
    rw [N_eq,normSq_def',h0] at hn
    simpa [lengthSq,y] using hn
  suffices hu : normalized n y from ⟨⟨y,mem_X.mpr ⟨hy,hu⟩⟩,Quaternion.ext _ _ h0 rfl rfl rfl⟩
  let v := star a * wedge (L x) a
  have e : (N a : H)*(b - L x) = 2*v := by
    unfold v
    rw [← left_norm,mul_assoc,mul_sub,← he,wedge_eq]
    noncomm_ring
  have ei : (N a : ℤ)*(b.imI - x.val.1) = 2*v.imI := by
    simpa [L,vec,two_mul] using congrArg QuaternionAlgebra.imI e
  have ej : (N a : ℤ)*(b.imJ - x.val.2.1) = 2*v.imJ := by
    simpa [L,vec,two_mul] using congrArg QuaternionAlgebra.imJ e
  have ek : (N a : ℤ)*(b.imK - x.val.2.2) = 2*v.imK := by
    simpa [L,vec,two_mul] using congrArg QuaternionAlgebra.imK e
  have hred : red 2 v = star (red 2 a) * wedge (red 2 (L x)) (red 2 a) := by
    rw [← red_wedge, ← red_star, ← map_mul]
  have hx := (mem_X.mp x.property).2
  unfold normalized at hx ⊢
  dsimp only [y]
  by_cases h : n % 8 = 3
  · have hz : red 2 v = 0 := by
      rw [hred,red_L_three x h]
      rcases ha with ha|ha <;> rw [ha] <;> apply Quaternion.ext <;> decide
    rw [ite_eq_left h] at hx ⊢
    rwa [mod_four ha.odd ei (by rw [← red_i,hz]; rfl),
      mod_four ha.odd ej (by rw [← red_j,hz]; rfl), mod_four ha.odd ek (by rw [← red_k,hz]; rfl)]
  · have hz : (v.imI : ZMod 2) = 0 := by
      rw [← red_i,hred,red_L_one x h]
      rcases ha with ha|ha <;> rw [ha] <;> decide
    rw [ite_eq_right h] at hx ⊢
    rwa [mod_four ha.odd ei hz,mod_two ha.odd ej,mod_two ha.odd ek]

end
end HqqPT.Definite

/-!
The prime transformations of RankTheory/Definite.md. For different
primes, compare the two products in both residue fields. For equal
primes the two choices are identical or inverse.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

structure Move (n : ℕ) where
  p : ℕ
  prime : p.Prime
  odd : p ≠ 2
  r : ZMod p
  root : r^2 = -(n : ZMod p)

namespace Move

variable {n : ℕ} {x y : Point n} {a b : H}

def rev (m : Move n) : Move n :=
  ⟨m.p,m.prime,m.odd,-m.r,by rw [neg_sq,m.root]⟩

private theorem same_root (m : Move n) {s : ZMod m.p} (hs : s^2 = -(n : ZMod m.p))
    (h : s = m.r) : (⟨m.p,m.prime,m.odd,s,hs⟩ : Move n) = m := by
  subst s
  rfl

@[simp] theorem rev_rev (m : Move n) : m.rev.rev = m :=
  same_root m m.rev.rev.root (neg_neg m.r)

def ram (n : ℕ) (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) (hd : p ∣ n) : Move n :=
  ⟨p,hp,ho,0, by rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]; simp⟩

theorem pair {m k : Move n} (h : m.p = k.p) : k = m ∨ k = m.rev := by
  obtain ⟨p,hp,ho,r,hr⟩ := m
  obtain ⟨q,hq,hq2,s,hs⟩ := k
  change p = q at h
  subst q
  haveI : Fact p.Prime := ⟨hp⟩
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hs.trans hr.symm) with e|e
  · left; subst s; rfl
  · right; subst s; rfl

theorem rev_of_dvd (m : Move n) (h : m.p ∣ n) : m.rev = m := by
  haveI : Fact m.p.Prime := ⟨m.prime⟩
  have h0 : m.r = 0 := by
    have hr := m.root
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h,neg_zero] at hr
    exact sq_eq_zero_iff.mp hr
  have e : -m.r = m.r := by rw [h0,neg_zero]
  exact same_root m m.rev.root e

theorem root_ne (m : Move n) (h : ¬ m.p ∣ n) : m.r ≠ 0 := by
  intro hr
  have e := m.root
  rw [hr,zero_pow (by decide),eq_neg_iff_add_eq_zero,zero_add] at e
  exact h ((ZMod.natCast_eq_zero_iff _ _).mp e)

structure Step (m : Move n) (x y : Point n) (a : H) : Prop where
  prim : Primary a
  norm : N a = m.p
  line : Eigen x m.r a
  joins : Joins x y a

variable (m : Move n) (hs : Squarefree n)

theorem exists_step (x : Point n) (hs : Squarefree n) : ∃ y a, m.Step x y a := by
  let D := red m.p (L x) - (m.r : F m.p)
  have hd : D ≠ 0 := sub_ne_zero.mpr (L_nonscalar hs x m.prime m.r)
  have hn : normSq D = 0 := by
    have h := red_norm m.p (L x)
    rw [N_L,normSq_def'] at h
    simp only [red_re,L_re,Int.cast_zero] at h
    unfold D
    rw [normSq_def']
    simp only [re_sub,imI_sub,imJ_sub,imK_sub,re_coe,imI_coe,imJ_coe,imK_coe,
      red_re,L_re,Int.cast_zero,zero_sub,sub_zero,neg_sq,m.root]
    linear_combination h
  obtain ⟨a,ha,na,he⟩ := prime_lift m.prime m.odd hd hn
  unfold D at he
  rw [sub_mul,sub_eq_zero] at he
  have hz : red m.p (star a * (L x*a)) = 0 := by
    rw [map_mul,map_mul,he,← mul_assoc,← coe_commutes,mul_assoc,← map_mul,left_norm,
      na,red_self,mul_zero]
  obtain ⟨b,hb⟩ := red_zero.mp hz
  have h : L x*a = a*b := by
    apply mul_left_cancel₀ ha.conj.ne
    rw [← mul_assoc (star a) a,left_norm,na,hb]
  obtain ⟨y,rfl⟩ := conjugate_point ha h
  exact ⟨y,a,ha,na,he,h⟩

def go (m : Move n) (hs : Squarefree n) (x : Point n) : Point n :=
  Classical.choose (m.exists_step x hs)

theorem spec (x : Point n) : ∃ a, m.Step x (m.go hs x) a :=
  Classical.choose_spec (m.exists_step x hs)

theorem Step.unique {m : Move n} (s : m.Step x y a) (hs : Squarefree n) : m.go hs x = y := by
  obtain ⟨b,t⟩ := m.spec hs x
  exact t.joins.unique s.joins t.prim s.prim (t.norm.trans s.norm.symm)
    (by rw [t.norm]; exact Eigen.same m.prime m.odd hs t.line s.line)

theorem Step.reverse {m : Move n} (s : m.Step x y a) : m.rev.Step y x (star a) :=
  ⟨s.prim.conj,(N_star _).trans s.norm,s.line.reverse s.joins,s.joins.reverse⟩

@[simp] theorem undo (x : Point n) : m.rev.go hs (m.go hs x) = x := by
  obtain ⟨a,s⟩ := m.spec hs x
  exact s.reverse.unique hs

@[simp] theorem undo' (x : Point n) : m.go hs (m.rev.go hs x) = x := by
  simpa only [rev_rev] using m.rev.undo hs x

theorem injective : Function.Injective (m.go hs) :=
  Function.LeftInverse.injective (m.undo hs)

theorem commute (k : Move n) (x : Point n) :
    m.go hs (k.go hs x) = k.go hs (m.go hs x) := by
  by_cases he : m.p = k.p
  · rcases pair he with rfl|rfl
    · rfl
    · rw [undo,undo']
  obtain ⟨a,sa⟩ := k.spec hs x
  obtain ⟨b,sb⟩ := m.spec hs (k.go hs x)
  obtain ⟨c,sc⟩ := m.spec hs x
  obtain ⟨d,sd⟩ := k.spec hs (m.go hs x)
  haveI : Fact m.p.Prime := ⟨m.prime⟩
  apply (sa.joins.trans sb.joins).unique (sc.joins.trans sd.joins)
    (sa.prim.mul sb.prim) (sc.prim.mul sd.prim)
  · rw [N_mul,N_mul,sa.norm,sb.norm,sc.norm,sd.norm,mul_comm]
  rw [N_mul,sa.norm,sb.norm]
  apply red_prod (fun hd => he ((Nat.prime_dvd_prime_iff_eq m.prime k.prime).mp hd))
  · exact Eigen.same k.prime k.odd hs (sa.line.append b) (sd.line.prepend sc.joins)
  · exact Eigen.same m.prime m.odd hs (sb.line.prepend sa.joins) (sc.line.append d)

theorem factor (h : Eigen x m.r a) (ha : Primary a) (hs : Squarefree n) :
    ∃ b c : H, a = b*c ∧ m.Step x (m.go hs x) b ∧ Primary c := by
  obtain ⟨b,s⟩ := m.spec hs x
  obtain ⟨c,hc⟩ := red_zero.mp (Eigen.same m.prime m.odd hs s.line h)
  have he : a = b*c := by
    apply mul_left_cancel₀ s.prim.conj.ne
    rw [← mul_assoc (star b) b,left_norm,s.norm,hc]
  exact ⟨b,c,he,s,s.prim.right ha he⟩

end Move

def Central {n : ℕ} (hs : Squarefree n) (f : Point n → Point n) : Prop :=
  ∀ (m : Move n) (x : Point n), f (m.go hs x) = m.go hs (f x)

theorem Move.central {n : ℕ} (m : Move n) (hs : Squarefree n) : Central hs (m.go hs) :=
  m.commute hs

end
end HqqPT.Definite

/-!
Factoring a primary intertwiner produces a path of prime steps.
Transport along any transformation commuting with the steps preserves
the eigenvalue at every prime where the original product is nonzero.
Only this implication is needed for the order-two argument.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

variable {n : ℕ} {x y : Point n} {a b : H} {hs : Squarefree n}

theorem Joins.of_unit (h : Joins x y a) (ha : Primary a) (hn : N a = 1) : x = y := by
  rcases ha.unit hn with rfl|rfl <;> apply L_injective <;> simpa [Joins] using h

theorem Joins.peel {p : ℕ} (h : Joins x y a) (ha : Primary a) (hs : Squarefree n)
    (hp : p.Prime) (hd : p ∣ N a) (hz : red p a ≠ 0) :
    ∃ (m : Move n) (u v : H), m.p = p ∧ a = u*v ∧ m.Step x (m.go hs x) u ∧
      Primary v ∧ Joins (m.go hs x) y v := by
  have ho : p ≠ 2 := fun e => ha.odd (e ▸ hd)
  obtain ⟨r,hr,he⟩ := eigen_exists hp ho h hd hz
  let m : Move n := ⟨p,hp,ho,r,hr⟩
  obtain ⟨u,v,hv,s,hv'⟩ := m.factor he ha hs
  exact ⟨m,u,v,rfl,hv,s,hv',s.joins.strip s.prim.ne (hv ▸ h)⟩

theorem paths (hs : Squarefree n) (P : Point n → Point n → H → Prop)
    (unit : ∀ x a, Primary a → N a = 1 → P x x a)
    (scale : ∀ x y a (p : ℕ), p.Prime → p ≠ 2 → Primary a → Joins x y a →
      P x y a → P x y ((p : H)*a))
    (step : ∀ x y u v (m : Move n), m.Step x (m.go hs x) u → Primary v →
      Joins (m.go hs x) y v → P (m.go hs x) y v → P x y (u*v))
    {x y : Point n} {a : H} (ha : Primary a) (h : Joins x y a) : P x y a := by
  induction k : N a using Nat.strong_induction_on generalizing a x y with
  | ind k ih =>
    subst k
    by_cases h1 : N a = 1
    · rw [h.of_unit ha h1]
      exact unit _ _ ha h1
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have ho : p ≠ 2 := fun e => ha.odd (e ▸ hd)
    by_cases hz : red p a = 0
    · obtain ⟨b,rfl⟩ := red_zero.mp hz
      have hb := ha.quot (hp.eq_two_or_odd'.resolve_left ho).not_two_dvd_nat rfl
      have he := h.cancel hp.ne_zero
      apply scale _ _ _ _ hp ho hb he
      apply ih _ _ hb he rfl
      rw [N_mul,N_nat]
      exact lt_mul_of_one_lt_left (N_pos.mpr hb.ne) (one_lt_pow₀ hp.one_lt (by decide))
    obtain ⟨m,u,v,rfl,rfl,s,hv,hj⟩ := h.peel ha hs hp hd hz
    apply step _ _ _ _ m s hv hj
    apply ih _ _ hv hj rfl
    rw [N_mul,s.norm]
    exact lt_mul_of_one_lt_left (N_pos.mpr hv.ne) m.prime.one_lt

theorem Central.comp {f g : Point n → Point n} (hf : Central hs f) (hg : Central hs g) :
    Central hs (f ∘ g) := by
  intro m x
  simp only [Function.comp_apply,hg m,hf m]

theorem Central.identity (hs : Squarefree n) : Central hs id := fun _ _ => rfl

theorem connects (hs : Squarefree n) (ha : Primary a) (h : Joins x y a) :
    ∃ f : Point n → Point n, Central hs f ∧ f x = y ∧
      ∀ g, Central hs g → ∀ z, f (g z) = g (f z) := by
  apply paths hs (fun u v _ => ∃ f, Central hs f ∧ f u = v ∧
    ∀ g, Central hs g → ∀ z, f (g z) = g (f z)) _ _ _ ha h
  · exact fun x _ _ _ => ⟨id,Central.identity _,rfl,fun _ _ _ => rfl⟩
  · exact fun _ _ _ _ _ _ _ _ ih => ih
  · rintro u v a b m _ _ _ ⟨f,hf,hfv,he⟩
    refine ⟨f ∘ m.go hs, hf.comp (m.central hs),hfv,?_⟩
    intro g hg z
    simp only [Function.comp_apply,← hg m,he g hg]

section Transport
variable {p : ℕ} {r s : ZMod p}

theorem Eigen.right (he : Eigen x r (a*b)) (hj : Joins x y a) (hp : p.Prime)
    (hd : ¬ p ∣ N a) : Eigen y r b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hn : (N a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hd
  unfold Eigen at *
  apply mul_cancel_red hn
  rw [← red_nat,← left_norm,map_mul,mul_assoc,mul_assoc]
  have h' : red p a * (red p (L y) * red p b) =
      red p a * ((r : F p) * red p b) := by
    rw [← mul_assoc,← map_mul,← hj,map_mul,mul_assoc,← map_mul (red p) a b,he,
      ← mul_assoc (red p a),← coe_commutes,mul_assoc,map_mul]
  rw [h']

theorem Eigen.unique (hp : p.Prime) (he : Eigen x r a) (hf : Eigen x s a)
    (ha : red p a ≠ 0) : r = s := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra hn
  apply ha
  apply red_mul_zero (sub_ne_zero.mpr hn)
  rw [coe_sub,sub_mul,← he,← hf,sub_self]

private def Transport (f : Point n → Point n) (x y : Point n) (a : H) :=
  ∃ b : H, Primary b ∧ N b = N a ∧ Joins (f x) (f y) b ∧
    ∀ (p : ℕ) (_ : p.Prime) (r : ZMod p), red p a ≠ 0 → Eigen x r a → Eigen (f x) r b

theorem Central.transport {f : Point n → Point n} (hf : Central hs f)
    (ha : Primary a) (h : Joins x y a) :
    ∃ b : H, Primary b ∧ N b = N a ∧ Joins (f x) (f y) b ∧
      ∀ (p : ℕ) (_ : p.Prime) (r : ZMod p), red p a ≠ 0 → Eigen x r a → Eigen (f x) r b := by
  apply paths hs (Transport f) _ _ _ ha h
  · intro z a hprim hu
    refine ⟨1,primary_one,by rw [hu,N_eq,map_one,Nat.cast_one],by simp [Joins],?_⟩
    intro p hp r hz e
    have hr : red p (L z) = (r : F p) := by
      rcases hprim.unit hu with rfl|rfl <;> simpa [Eigen] using e
    exact (L_nonscalar hs z hp r hr).elim
  · rintro u v a q hq ho hprim hj ⟨b,hb,hN,hb',he⟩
    have h2 := (hq.eq_two_or_odd'.resolve_left ho).not_two_dvd_nat
    have hq' : Primary (q : H) := .inl (red_two h2)
    have e : Joins u u (q : H) := (Nat.cast_commute q _).eq.symm
    have e' : Joins (f u) (f u) (q : H) := (Nat.cast_commute q _).eq.symm
    refine ⟨(q : H)*b,hq'.mul hb,by rw [N_mul,N_mul,hN],e'.trans hb',?_⟩
    intro p hp r hz hr
    have hneq : p ≠ q := by
      rintro rfl
      exact hz (by rw [map_mul,red_self,zero_mul])
    have hd : ¬ p ∣ N (q : H) := by
      rw [N_nat]
      exact fun hd => hneq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))
    exact (he p hp r (fun h0 => hz (by rw [map_mul,h0,mul_zero])) (hr.right e hp hd)).prepend e'
  · rintro u v a c m s hc hj ⟨d,hd,hN,hj',he⟩
    rw [hf] at hj'
    obtain ⟨b,t⟩ := m.spec hs (f u)
    refine ⟨b*d,t.prim.mul hd,by rw [N_mul,N_mul,t.norm,s.norm,hN],t.joins.trans hj',?_⟩
    intro p hp r hz hr
    by_cases hpm : p = m.p
    · subst p
      have er := Eigen.unique hp hr (s.line.append c) hz
      rw [er]
      exact t.line.append d
    · have hn : ¬ p ∣ N a := by rw [s.norm]; exact mt (Nat.prime_dvd_prime_iff_eq hp m.prime).mp hpm
      have hh := he p hp r (fun h0 => hz (by rw [map_mul,h0,mul_zero])) (hr.right s.joins hp hn)
      rw [hf] at hh
      exact hh.prepend t.joins

end Transport
end
end HqqPT.Definite

end

-- Twists.Definite.Ramified
section

/-!
Squarefree norms dividing n. At each prime dividing such a norm the
eigenvalue is zero. Comparing these lines gives uniqueness simultaneously
at every divisor. Factoring the pure quaternion itself gives the
complementary norm, without a choice of primary associate at 2.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

variable {n d p : ℕ} {x y z : Point n} {a b : H}

theorem red_all (hs : Squarefree d) (he : ∀ p : ℕ, p.Prime → p ∣ d → red p a = 0) :
    red d a = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h1 : d = 1
    · subst d
      exact red_zero.mpr ⟨a,by simp⟩
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h1
    haveI : Fact p.Prime := ⟨hp⟩
    rw [hk] at hs he ⊢
    have hkp := Nat.coprime_of_squarefree_mul hs
    have hks := hs.squarefree_of_dvd (dvd_mul_left k p)
    have hlt : k < d := by
      rw [hk]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hks.ne_zero) hp.one_lt
    rw [mul_comm p k]
    exact red_prod (hp.coprime_iff_not_dvd.mp hkp)
      (ih k hlt hks (fun q hq hd => he q hq (dvd_mul_of_dvd_right hd _)))
      (he p hp (dvd_mul_right _ _))

theorem Joins.ram_line (ha : Joins x y a) (hs : Squarefree n) (ho : Odd n)
    (hd : N a ∣ n) (hp : p.Prime) (h : p ∣ N a) : Eigen x (0 : ZMod p) a := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr,he⟩ := eigen_exists hp (ho.ne_two_of_dvd_nat (h.trans hd)) ha h
    (red_ne (hs.squarefree_of_dvd hd) hp)
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr (h.trans hd),neg_zero,sq_eq_zero_iff] at hr
  rwa [hr] at he

theorem Joins.ram_unique (h : Joins x y a) (k : Joins x z b) (ha : Primary a)
    (hb : Primary b) (hs : Squarefree n) (ho : Odd n) (hd : N a ∣ n)
    (hn : N a = N b) : y = z := by
  apply h.unique k ha hb hn
  apply red_all (hs.squarefree_of_dvd hd)
  intro p hp hv
  exact Eigen.same hp (ho.ne_two_of_dvd_nat (hv.trans hd)) hs
    (h.ram_line hs ho hd hp hv)
    (k.ram_line hs ho (hn ▸ hd) hp (hn ▸ hv))

theorem Joins.complement (h : Joins x y a) (hs : Squarefree n) (ho : Odd n)
    (hd : N a ∣ n) : ∃ b : H, Joins y x b ∧ N a * N b = n := by
  have hz : red (N a) (star a*L x) = 0 := by
    apply red_all (hs.squarefree_of_dvd hd)
    intro p hp hv
    have e := h.ram_line hs ho hd hp hv
    unfold Eigen at e
    rw [coe_zero,zero_mul,← map_mul] at e
    rw [← star_star (L x),star_L,star_neg,mul_neg,← star_mul,map_neg,red_star,e,star_zero,neg_zero]
  obtain ⟨b,hb⟩ := red_zero.mp hz
  have ha : a ≠ 0 := N_zero.not.mp (ne_zero_of_dvd_ne_zero hs.ne_zero hd)
  have e : L x = a*b := by
    apply mul_left_cancel₀ (show star a ≠ 0 by simpa using ha)
    rw [← mul_assoc,left_norm,hb]
  refine ⟨b,h.strip ha ?_,?_⟩
  · rw [← e]
    exact rfl
  · rw [← N_mul,← e,N_L]

/-- The equivalence class generated by the ramified steps. -/
def Ram (x y : Point n) : Prop := ∃ a : H, Primary a ∧ N a ∣ n ∧ Joins x y a

theorem Ram.refl (x : Point n) : Ram x x :=
  ⟨1,primary_one,by rw [show N 1 = 1 from N_eq.mpr (by simp)]; exact one_dvd _,
    by simp [Joins]⟩

theorem Ram.symm (h : Ram x y) : Ram y x := by
  obtain ⟨a,ha,hd,e⟩ := h
  exact ⟨star a,ha.conj,by rw [N_star]; exact hd,e.reverse⟩

theorem Ram.prepend (m : Move n) (hs : Squarefree n) (ho : Odd n) (hm : m.p ∣ n)
    (h : Ram (m.go hs x) y) : Ram x y := by
  obtain ⟨a,ha,hd,e⟩ := h
  by_cases hp : m.p ∣ N a
  · haveI : Fact m.p.Prime := ⟨m.prime⟩
    have hr := m.root
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hm,neg_zero,sq_eq_zero_iff] at hr
    have he : Eigen (m.go hs x) m.r a := by
      rw [hr]
      exact e.ram_line hs ho hd m.prime hp
    obtain ⟨b,c,hc,s,hc'⟩ := m.factor he ha hs
    have hj := s.joins.strip s.prim.ne (b := c) (hc ▸ e)
    have hh : m.go hs (m.go hs x) = x := by
      simpa only [m.rev_of_dvd hm] using m.undo hs x
    rw [hh] at hj
    rw [hc,N_mul] at hd
    exact ⟨c,hc',(dvd_mul_left _ _).trans hd,hj⟩
  · obtain ⟨b,s⟩ := m.spec hs x
    exact ⟨b*a,s.prim.mul ha,by
      rw [N_mul,s.norm]
      exact (m.prime.coprime_iff_not_dvd.mpr hp).mul_dvd_of_dvd_of_dvd hm hd,s.joins.trans e⟩

theorem ram_exists (hs : Squarefree n) (ho : Odd n) (hd : d ∣ n) (x : Point n) :
    ∃ a : H, ∃ y : Point n, Primary a ∧ N a = d ∧ Joins x y a := by
  induction d using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases h1 : d = 1
    · subst d
      exact ⟨1,x,primary_one,N_eq.mpr (by simp),by simp [Joins]⟩
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h1
    rw [hk] at hd ⊢
    have hp' := (dvd_mul_right p k).trans hd
    have hk' := (dvd_mul_left k p).trans hd
    have hlt : k < d := by
      rw [hk]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hs.ne_zero hk')) hp.one_lt
    let m := Move.ram n p hp (ho.ne_two_of_dvd_nat hp') hp'
    obtain ⟨a,s⟩ := m.spec hs x
    obtain ⟨b,y,hb,nb,e⟩ := ih k hlt hk' (m.go hs x)
    exact ⟨a*b,y,s.prim.mul hb,show N (a*b) = m.p*k by rw [N_mul,s.norm,nb],s.joins.trans e⟩

structure Action (n d : ℕ) (f : Point n → Point n) : Prop where
  witness : ∀ x : Point n, ∃ a : H, Primary a ∧ N a = d ∧ Joins x (f x) a

theorem action_exists (hs : Squarefree n) (ho : Odd n) (hd : d ∣ n) :
    ∃ f : Point n → Point n, Action n d f := by
  choose a f h using ram_exists hs ho hd
  exact ⟨f,⟨fun x => ⟨a x,h x⟩⟩⟩

theorem Action.involutive {f : Point n → Point n} (s : Action n d f) (hs : Squarefree n)
    (ho : Odd n) (hd : d ∣ n) : Function.Involutive f := by
  intro x
  obtain ⟨a,ha,na,e⟩ := s.witness x
  obtain ⟨b,hb,nb,h⟩ := s.witness (f x)
  exact h.ram_unique e.reverse hb ha.conj hs ho (nb.symm ▸ hd) (by rw [N_star,na,nb])

end
end HqqPT.Definite

/-!
The integral centralizer of the pure quaternion L consists of a+bL.
For the integrality of b we use squarefreeness: the numerator of the
projection onto L has square divisible by n, hence is divisible by n.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

variable {n d : ℕ} {x y : Point n} {a : H}

def lin (x : Point n) (u v : ℤ) : H := (u : H) + (v : H)*L x

theorem lin_joins (x : Point n) (u v : ℤ) : Joins x x (lin x u v) := by
  unfold Joins lin
  rw [mul_add,add_mul,← (Int.cast_commute u _).eq,← mul_assoc,← (Int.cast_commute v _).eq]

theorem norm_lin (x : Point n) (u v : ℤ) : normSq (lin x u v) = u^2 + (n : ℤ)*v^2 := by
  have h := N_eq.mp (N_L x)
  rw [normSq_def',L_re] at h
  rw [lin,normSq_def']
  simp only [re_add,imI_add,imJ_add,imK_add,re_mul,imI_mul,imJ_mul,imK_mul,re_intCast,
    imI_intCast,imJ_intCast,imK_intCast,L_re]
  linear_combination v^2*h

theorem centralizer (hs : Squarefree n) (e : Joins x x a) :
    ∃ u v : ℤ, a = lin x u v := by
  have hi : Joins x x a.im := by
    unfold Joins at *
    rw [← sub_re_self,mul_sub,sub_mul,e,coe_commutes]
  let w := a.im * star (L x)
  have hw : w = (w.re : H) := by
    apply star_eq_self.mp
    unfold w
    rw [star_mul,star_star,star_im,star_L,mul_neg,mul_neg,hi]
  have hd : (n : ℤ) ∣ w.re^2 := by
    have h := congrArg (fun t : H => normSq t) hw
    dsimp only [w] at h ⊢
    rw [map_mul,normSq_star,N_eq.mp (N_L x),normSq_intCast] at h
    exact ⟨normSq a.im, by simpa using h.symm.trans (mul_comm _ _)⟩
  have hs' : Squarefree (n : ℤ) := by rw [← Int.squarefree_natAbs,Int.natAbs_natCast]; exact hs
  obtain ⟨v,hv⟩ := (hs'.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd
  have hn : L x ≠ 0 := N_zero.not.mp (by rw [N_L]; exact hs.ne_zero)
  have he : a.im = (v : H)*L x := by
    apply mul_right_cancel₀ (show star (L x) ≠ 0 by simpa using hn)
    change w = _
    rw [hw,hv,mul_assoc,right_norm,N_L,Int.cast_mul,Int.cast_natCast,(Nat.cast_commute _ _).eq]
  exact ⟨a.re,v,by rw [lin,← he]; exact (re_add_im a).symm⟩

theorem squarefree_square {u : ℤ} (hs : Squarefree n) (he : u^2 = n) : n = 1 := by
  have hn : u.natAbs * u.natAbs = n := by
    rw [← Int.natAbs_mul,← sq,he,Int.natAbs_natCast]
  have h1 := Nat.isUnit_iff.mp (hs u.natAbs hn.dvd)
  rw [← hn,h1,mul_one]

theorem small_fixed (hs : Squarefree n) (hd : N a ∣ n) (hl : N a ≠ n)
    (e : Joins x x a) : N a = 1 := by
  obtain ⟨u,v,ha⟩ := centralizer hs e
  have h : (N a : ℤ) = u^2 + (n : ℤ)*v^2 := by rw [cast_N,ha,norm_lin]
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd) hl
  have hv : v = 0 := by
    by_contra hv
    have h1 : (1 : ℤ) ≤ v^2 := by have := sq_pos_of_ne_zero hv; omega
    have h2 := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg n)
    nlinarith [sq_nonneg u]
  apply squarefree_square (hs.squarefree_of_dvd hd) (u := u)
  simpa [hv] using h.symm

theorem Action.free {f : Point n → Point n} (s : Action n d f) (hs : Squarefree n)
    (hd : d ∣ n) (h₁ : d ≠ 1) (h₂ : d ≠ n) (x : Point n) : f x ≠ x := by
  intro eq
  obtain ⟨a,_,ha,he⟩ := s.witness x
  rw [eq] at he
  exact h₁ (ha.symm.trans (small_fixed hs (by rwa [ha]) (by rwa [ha]) he))

end
end HqqPT.Definite

end

-- Twists.Definite.Signs
section

/-!
The local square class on the nilpotent cone. In the basis of
RankTheory/Definite.md the matrix attached to q has rows
(re + D, T), (-B, re - D). The determinant is the quaternion norm.
For a pure nilpotent, TB = D², so substitution in the associated
binary quadratic form multiplies its nonzero square class by a square.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion Classical
noncomputable section

def sgn (u : ZMod 2) : ℤ := if u = 0 then 1 else -1
def code (z : ℤ) : ZMod 2 := if z = 1 then 0 else 1

theorem sgn_add : ∀ u v, sgn (u+v) = sgn u * sgn v := by decide
theorem sgn_injective : Function.Injective sgn := by
  change ∀ u v, sgn u = sgn v → u = v
  decide

theorem sgn_code {z : ℤ} (hz : z = 1 ∨ z = -1) : sgn (code z) = z := by
  rcases hz with rfl|rfl <;> decide

theorem nu_sign (p : ℕ) (x : Triple) : nu p x = 1 ∨ nu p x = -1 := by
  unfold nu
  split <;> simp

def sig {n : ℕ} (x : Point n) (p : n.primeFactors) : ZMod 2 := code (nu p.val x.val)

theorem sgn_sig {n : ℕ} (x : Point n) (p : n.primeFactors) :
    sgn (sig x p) = nu p.val x.val := sgn_code (nu_sign _ _)

section MatrixEntries
variable {p : ℕ}

private def D (q : F p) := (orientation p).1 * q.imJ + (orientation p).2 * q.imK
private def T (q : F p) := q.imI + (orientation p).2 * q.imJ - (orientation p).1 * q.imK
private def B (q : F p) := q.imI - (orientation p).2 * q.imJ + (orientation p).1 * q.imK
private def P (q : F p) := q.re + D q
private def M (q : F p) := q.re - D q

private theorem top_mul (hp : p.Prime) (a b : F p) :
    T (a*b) = P a*T b + T a*M b := by
  simp only [P,M,D,T,imI_mul,imJ_mul,imK_mul]
  linear_combination (a.imJ*b.imK-a.imK*b.imJ) * orientation_sq hp

private theorem bottom_mul (hp : p.Prime) (a b : F p) :
    B (a*b) = B a*P b + M a*B b := by
  simp only [P,M,D,B,imI_mul,imJ_mul,imK_mul]
  linear_combination (a.imJ*b.imK-a.imK*b.imJ) * orientation_sq hp

private theorem plus_mul (hp : p.Prime) (a b : F p) :
    P (a*b) = P a*P b - T a*B b := by
  simp only [P,D,B,T,re_mul,imJ_mul,imK_mul]
  linear_combination -(a.imJ*b.imJ+a.imK*b.imK) * orientation_sq hp

private theorem minus_mul (hp : p.Prime) (a b : F p) :
    M (a*b) = M a*M b - B a*T b := by
  simp only [M,D,B,T,re_mul,imJ_mul,imK_mul]
  linear_combination -(a.imJ*b.imJ+a.imK*b.imK) * orientation_sq hp

private theorem nilpotent (hp : p.Prime) (u : F p) (hu : u.re = 0) (e : normSq u = 0) :
    T u*B u = (D u)^2 := by
  rw [normSq_def',hu] at e
  unfold T B D
  linear_combination e - (u.imJ^2+u.imK^2) * orientation_sq hp

private theorem top_conjugate (hp : p.Prime) (a u : F p) (hu : u.re = 0) :
    T (star a*(u*a)) = T u*(M a)^2 + 2*D u*M a*T a + B u*(T a)^2 := by
  rw [top_mul hp,top_mul hp,minus_mul hp]
  simp only [T,B,P,M,D,re_star,imI_star,imJ_star,imK_star,hu]
  ring

private theorem bottom_conjugate (hp : p.Prime) (a u : F p) (hu : u.re = 0) :
    B (star a*(u*a)) = T u*(-B a)^2 + 2*D u*(-B a)*P a + B u*(P a)^2 := by
  rw [bottom_mul hp,plus_mul hp,bottom_mul hp]
  simp only [T,B,P,M,D,re_star,imI_star,imJ_star,imK_star,hu]
  ring

private def pick (u : F p) := if T u ≠ 0 then T u else B u

private theorem entry_pick (p : ℕ) (x : Triple) : entry p x = pick (red p (vec x)) := rfl

variable [Fact p.Prime]

private theorem pick_ne (hp : p.Prime) (ho : p ≠ 2) {u : F p} (hu : u.re = 0)
    (hn : normSq u = 0) (hz : u ≠ 0) : pick u ≠ 0 := by
  unfold pick
  split
  · assumption
  · rename_i ht
    push Not at ht
    intro hb
    have hd := nilpotent hp _ hu hn
    rw [ht,zero_mul,eq_comm,sq_eq_zero_iff] at hd
    have h2 : (2 : ZMod p) ≠ 0 := by
      rw [Ne,← Nat.cast_two,ZMod.natCast_eq_zero_iff]
      exact fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    unfold T at ht
    unfold B at hb
    unfold D at hd
    have hx : u.imI = 0 := by
      apply (mul_eq_zero.mp (show 2*u.imI = 0 by linear_combination ht+hb)).resolve_left h2
    have he : (orientation p).2*u.imJ - (orientation p).1*u.imK = 0 := by
      linear_combination ht-hx
    apply hz
    apply Quaternion.ext
    · exact hu
    · exact hx
    · change u.imJ = 0
      linear_combination u.imJ*orientation_sq hp - (orientation p).1*hd - (orientation p).2*he
    · change u.imK = 0
      linear_combination u.imK*orientation_sq hp - (orientation p).2*hd + (orientation p).1*he

private theorem binary_square (hp : p.Prime) {u : F p} (hu : u.re = 0)
    (hn : normSq u = 0) (v w : ZMod p) :
    IsSquare (pick u * (T u*v^2 + 2*D u*v*w + B u*w^2)) := by
  have h := nilpotent hp _ hu hn
  unfold pick
  split
  · exact ⟨T u*v + D u*w, by linear_combination w^2*h⟩
  · exact ⟨D u*v + B u*w, by linear_combination v^2*h⟩

private theorem conjugate_square (hp : p.Prime) {u v a : F p} {m : ZMod p}
    (hu : u.re = 0) (hn : normSq u = 0) (he : star a*(u*a) = (m : F p)*v) :
    IsSquare (pick u * (m * pick v)) := by
  have ht : T ((m : F p)*v) = m*T v := by simp [T]; ring
  have hb : B ((m : F p)*v) = m*B v := by simp [B]; ring
  by_cases hv : T v ≠ 0
  · rw [show pick v = T v from ite_eq_left hv,← ht,← he,top_conjugate hp _ _ hu]
    exact binary_square hp hu hn (M a) (T a)
  · rw [show pick v = B v from ite_eq_right hv,← hb,← he,bottom_conjugate hp _ _ hu]
    exact binary_square hp hu hn (-B a) (P a)

end MatrixEntries

section Signs
variable {n p : ℕ} {x y : Point n} {a : H}

theorem entry_ne (hs : Squarefree n) (ho : Odd n) (hp : p.Prime) (hd : p ∣ n)
    (x : Point n) : entry p x.val ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [entry_pick]
  exact pick_ne hp (ho.ne_two_of_dvd_nat hd) (u := red p (L x)) (by simp)
    (by rw [red_norm,N_L,(ZMod.natCast_eq_zero_iff _ _).mpr hd]) (L_primitive hs x hp)

theorem Joins.sign (h : Joins x y a) (hs : Squarefree n) (ho : Odd n)
    (p : n.primeFactors) (hd : ¬ p.val ∣ N a) : sig y p = sig x p + bit p.val (N a) := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hn := Nat.dvd_of_mem_primeFactors p.property
  haveI : Fact p.val.Prime := ⟨hp⟩
  have h0 : (N a : ZMod p.val) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hd
  have sqr : IsSquare (entry p.val x.val * ((N a : ZMod p.val) * entry p.val y.val)) := by
    rw [entry_pick,entry_pick]
    apply conjugate_square hp (u := red p.val (L x)) (v := red p.val (L y)) (a := red p.val a)
    · simp
    · rw [red_norm,N_L,(ZMod.natCast_eq_zero_iff _ _).mpr hn]
    · rw [← map_mul,h,map_mul,← mul_assoc,← red_star,← map_mul,left_norm,red_nat]
  have he := (quadraticChar_one_iff_isSquare (mul_ne_zero (entry_ne hs ho hp hn x)
    (mul_ne_zero h0 (entry_ne hs ho hp hn y)))).mpr sqr
  have hν (z : Point n) : quadraticChar (ZMod p.val) (entry p.val z.val) = nu p.val z.val := by
    unfold nu
    split
    · exact (quadraticChar_one_iff_isSquare (entry_ne hs ho hp hn z)).mpr (by assumption)
    · exact quadraticChar_neg_one_iff_not_isSquare.mpr (by assumption)
  have hb : quadraticChar (ZMod p.val) (N a) = sgn (bit p.val (N a)) := by
    unfold bit
    split
    · exact (quadraticChar_one_iff_isSquare h0).mpr (by assumption)
    · exact quadraticChar_neg_one_iff_not_isSquare.mpr (by assumption)
  rw [map_mul,map_mul,hν,hν,hb] at he
  apply sgn_injective
  rw [sgn_add,sgn_sig,sgn_sig]
  have hy : nu p.val y.val ^ 2 = 1 := sq_eq_one_iff.mpr (nu_sign _ _)
  linear_combination nu p.val x.val * sgn (bit p.val (N a)) * hy - nu p.val y.val * he

end Signs
end
end HqqPT.Definite

/-!
The ramified action on the signs is Smith's Laplacian. For p dividing
the norm use the complementary intertwiner. In particular every step,
including one of split norm, translates the vector of signs.
-/

namespace HqqPT.Definite
open Matrix Finset Smith
noncomputable section

variable {n d e : ℕ} {x y : Point n} {a : H}

def supp (n d : ℕ) : n.primeFactors → Bit := fun p => if p.val ∈ d.primeFactors then 1 else 0

theorem extend_supp (d : ℕ) (q : ℕ) (hq : q ∈ n.primeFactors) :
    extend (supp n d) q = if q ∈ d.primeFactors then 1 else 0 := by
  rw [extend,dite_eq_left hq]
  rfl

theorem row_outside (hs : Squarefree n) (hd : d ∣ n) (p : n.primeFactors)
    (h : ¬ p.val ∣ d) : (lap n.primeFactors *ᵥ supp n d) p = bit p.val d := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hn : p.val ∉ d.primeFactors := fun hh => h (Nat.dvd_of_mem_primeFactors hh)
  rw [lap_apply,row,extend_apply,show supp n d p = 0 from ite_eq_right hn,
    ← bit_factor_sum hp (hs.squarefree_of_dvd hd) h]
  rw [← sum_subset (Nat.primeFactors_mono hd hs.ne_zero) (f := fun q =>
    bit p.val q * (0 + extend (supp n d) q)) (by
      intro q hq hq'
      rw [extend_supp d q hq,ite_eq_right hq',add_zero,mul_zero])]
  refine sum_congr rfl fun q hq => ?_
  rw [extend_supp d q (Nat.primeFactors_mono hd hs.ne_zero hq),ite_eq_left hq,zero_add,mul_one]

theorem complementary (hs : Squarefree n) (he : d*e = n) :
    supp n d + supp n e = 1 := by
  have se : Squarefree (d*e) := by rw [he]; exact hs
  have co := Nat.coprime_of_squarefree_mul se
  have disj := (Nat.disjoint_primeFactors se.of_mul_left.ne_zero se.of_mul_right.ne_zero).mpr co
  have union : n.primeFactors = d.primeFactors ∪ e.primeFactors := by
    rw [← he,co.primeFactors_mul]
  funext p
  have hm : p.val ∈ d.primeFactors ∪ e.primeFactors := by
    rw [← union]
    exact p.property
  rcases mem_union.mp hm with h|h
  · simp [supp,h,disjoint_left.mp disj h]
  · simp [supp,h,disjoint_right.mp disj h]

theorem row_complement (hs : Squarefree n) (he : d*e = n) :
    lap n.primeFactors *ᵥ supp n d = lap n.primeFactors *ᵥ supp n e := by
  rw [← Smith.add_eq_zero_iff,← mulVec_add,complementary hs he,lap_rows]

theorem Joins.translate (h : Joins x y a) (hs : Squarefree n) (ho : Odd n) (hd : N a ∣ n) :
    sig y = sig x + lap n.primeFactors *ᵥ supp n (N a) := by
  funext p
  rw [Pi.add_apply]
  by_cases hv : p.val ∣ N a
  · obtain ⟨b,hb,he⟩ := h.complement hs ho hd
    have hs' : Squarefree (N a*N b) := by rwa [he]
    have hp := Nat.prime_of_mem_primeFactors p.property
    have hn : ¬ p.val ∣ N b := fun hw =>
      (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hv hw) (Nat.coprime_of_squarefree_mul hs')
    rw [row_complement hs he,row_outside hs (show N b ∣ n by rw [← he]; exact dvd_mul_left _ _) p hn,
      hb.sign hs ho p hn,add_assoc,twice,add_zero]
  · rw [row_outside hs hd p hv,h.sign hs ho p hv]

theorem Action.translate {f : Point n → Point n} (s : Action n d f)
    (hs : Squarefree n) (ho : Odd n) (hd : d ∣ n) (x : Point n) :
    sig (f x) = sig x + lap n.primeFactors *ᵥ supp n d := by
  obtain ⟨a,_,ha,h⟩ := s.witness x
  rw [h.translate hs ho (by rwa [ha]),ha]

def drift (m : Move n) : n.primeFactors → Bit :=
  if m.p ∣ n then lap n.primeFactors *ᵥ supp n m.p else fun p => bit p.val m.p

theorem Move.translate (m : Move n) (hs : Squarefree n) (ho : Odd n) (x : Point n) :
    sig (m.go hs x) = sig x + drift m := by
  obtain ⟨a,s⟩ := m.spec hs x
  unfold drift
  split
  · rename_i hd
    rw [s.joins.translate hs ho (by rwa [s.norm]),s.norm]
  · rename_i hd
    funext p
    have hnp : ¬ p.val ∣ N a := by
      rw [s.norm]
      intro h
      apply hd
      have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors p.property) m.prime).mp h
      exact eq ▸ Nat.dvd_of_mem_primeFactors p.property
    rw [s.joins.sign hs ho p hnp,s.norm]
    rfl

/-- The column sum, including the sign correction when n is 1 mod 4. -/
def parity (d : ℕ) : Bit := if d % 4 = 3 then 1 else 0

theorem signs_sum (hs : Squarefree n) (ho : Odd n) :
    ∑ q, signs n.primeFactors q = parity n :=
  (sum_coe_sort n.primeFactors negBit).trans (negBit_prod hs (Nat.odd_iff.mp ho))

theorem lap_sum (hs : Squarefree n) (ho : Odd n) (v : n.primeFactors → Bit) :
    (∑ p, (lap n.primeFactors *ᵥ v) p) = (1 + parity n) * (signs n.primeFactors ⬝ᵥ v) := by
  have h := congrArg (fun A => A *ᵥ (1 : n.primeFactors → Bit))
    (lap_recip (S := n.primeFactors) (fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩))
  rw [add_mulVec,lap_rows,zero_add,add_mulVec,vecMulVec_mulVec,dotProduct_one,signs_sum hs ho] at h
  rw [← one_dotProduct,← dotProduct_transpose_mulVec,h]
  simp [dotProduct,mulVec_diagonal,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem lap_three (hs : Squarefree n) (h8 : n % 8 = 3) (v : n.primeFactors → Bit) :
    ∑ p, (lap n.primeFactors *ᵥ v) p = 0 := by
  rw [lap_sum hs (Nat.odd_iff.mpr (by omega)),parity,ite_eq_left (by omega),twice,zero_mul]

theorem parity_mul (hd : Odd d) (he : Odd e) : parity (d*e) = parity d + parity e := by
  have hd' := Nat.odd_iff.mp hd
  have he' := Nat.odd_iff.mp he
  unfold parity
  rw [Nat.mul_mod]
  rcases (show d % 4=1 ∨ d % 4=3 by omega) with h|h <;>
    rcases (show e % 4=1 ∨ e % 4=3 by omega) with k|k <;> rw [h,k] <;> decide

end
end HqqPT.Definite

end

-- Twists.Definite.Fiber
section

/-!
Deleting one sign. We keep the same finite domain for the linear map
by replacing the omitted output with the corresponding input. Its
kernel is trivial exactly when all the remaining signs are attainable
with this input zero. In the three-odd case the missing output can also
be recovered from the column sum.
-/

namespace HqqPT.Definite
open Finset Matrix Smith
noncomputable section
open scoped Classical

variable {n p₀ : ℕ}

theorem full_iff_rank (hp : p₀ ∈ n.primeFactors) :
    Full n ↔ (lap n.primeFactors).rank = n.primeFactors.card - 1 := by
  let A := (lap n.primeFactors).mulVecLin
  let K := LinearMap.ker A
  let u : K := ⟨1, LinearMap.mem_ker.mpr (lap_rows _)⟩
  have hu : u ≠ 0 := by
    intro h
    have h0 : (1 : n.primeFactors → Bit) = 0 := congrArg Subtype.val h
    exact one_ne_zero (congrFun h0 ⟨p₀,hp⟩)
  have hdim : Full n ↔ Module.finrank Bit K = 1 := by
    rw [finrank_eq_one_iff_of_ne_zero' u hu]
    constructor
    · intro h v
      rcases h v.val (LinearMap.mem_ker.mp v.property) with he|he
      · exact ⟨0,by rw [zero_smul]; exact Subtype.ext he.symm⟩
      · exact ⟨1,by rw [one_smul]; exact Subtype.ext he.symm⟩
    · intro h v hv
      obtain ⟨c,hc⟩ := h ⟨v,LinearMap.mem_ker.mpr hv⟩
      rcases (show ∀ a : Bit, a = 0 ∨ a = 1 by decide) c with rfl|rfl
      · rw [zero_smul] at hc
        exact .inl (congrArg Subtype.val hc.symm)
      · rw [one_smul] at hc
        exact .inr (congrArg Subtype.val hc.symm)
  have he := A.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_coe] at he
  change (lap n.primeFactors).rank + Module.finrank Bit K = n.primeFactors.card at he
  have hpos := card_pos.mpr (show n.primeFactors.Nonempty from ⟨p₀,hp⟩)
  rw [hdim]
  omega

def Regular (n p₀ : ℕ) : Prop :=
  ∀ v : n.primeFactors → Bit, (∀ p : n.primeFactors, p.val = p₀ → v p = 0) →
    (∀ p : n.primeFactors, p.val ≠ p₀ → (lap n.primeFactors *ᵥ v) p = 0) → v = 0

theorem regular_three (hs : Squarefree n) (h8 : n % 8 = 3) (hp : p₀ ∈ n.primeFactors) :
    Regular n p₀ ↔ Full n := by
  let p : n.primeFactors := ⟨p₀,hp⟩
  constructor
  · intro h v hv
    by_cases he : v p = 0
    · left
      exact h v (fun q hq => (congrArg v (show q = p from Subtype.ext hq)).trans he)
        (fun q _ => congrFun hv q)
    · right
      apply (Smith.add_eq_zero_iff _ _).mp
      apply h
      · intro q hq
        rw [show q = p from Subtype.ext hq,Pi.add_apply,Pi.one_apply,one_of_ne_zero he,twice]
      · intro q _
        simp only [mulVec_add,hv,lap_rows,add_zero,Pi.zero_apply]
  · intro h v hv e
    have he : lap n.primeFactors *ᵥ v = 0 := by
      have hsum := lap_three hs h8 v
      rw [sum_eq_single_of_mem p (mem_univ _) (fun q _ hq =>
        e q (fun hqp => hq (Subtype.ext hqp)))] at hsum
      funext q
      by_cases hq : q.val = p₀
      · rw [show q = p from Subtype.ext hq]
        exact hsum
      · exact e q hq
    rcases h v he with h|h
    · exact h
    · have hh := hv p rfl
      rw [h,Pi.one_apply] at hh
      exact (one_ne_zero hh).elim

theorem Regular.solve (h : Regular n p₀) (w : n.primeFactors → Bit) :
    ∃ v : n.primeFactors → Bit, ∀ q : n.primeFactors, q.val ≠ p₀ →
      (lap n.primeFactors *ᵥ v) q = w q := by
  let B (v : n.primeFactors → Bit) (q : n.primeFactors) :=
    if q.val = p₀ then v q else (lap n.primeFactors *ᵥ v) q
  have hinj : Function.Injective B := by
    intro u v he
    apply (Smith.add_eq_zero_iff _ _).mp
    apply h
    · intro q hq
      have e := congrFun he q
      simp [B,hq] at e
      rw [Pi.add_apply,e,twice]
    · intro q hq
      have e := congrFun he q
      simp [B,hq] at e
      rw [mulVec_add,Pi.add_apply,e,twice]
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective hinj w
  exact ⟨v,fun q hq => by simpa [B,hq] using congrFun hv q⟩

theorem support_divisor (hs : Squarefree n) (v : n.primeFactors → Bit) :
    ∃ d : ℕ, d ∣ n ∧ supp n d = v := by
  let S := n.primeFactors.filter (fun p => extend v p = 1)
  have sub : S ⊆ n.primeFactors := filter_subset _ _
  let d := ∏ p ∈ S, p
  have fac : d.primeFactors = S :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (sub hp))
  refine ⟨d,?_,?_⟩
  · have h := prod_dvd_prod_of_subset S n.primeFactors (fun p => p) sub
    rwa [Nat.prod_primeFactors_of_squarefree hs] at h
  · funext p
    have hb : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
    rcases hb (v p) with hv|hv <;> simp [supp,fac,S,p.property,extend_apply,hv]

theorem not_regular (hs : Squarefree n) (hp : p₀ ∈ n.primeFactors) (h : ¬ Regular n p₀) :
    ∃ d : ℕ, d ∣ n ∧ d ≠ 1 ∧ d ≠ n ∧ ∀ q : n.primeFactors, q.val ≠ p₀ →
      (lap n.primeFactors *ᵥ supp n d) q = 0 := by
  unfold Regular at h
  push Not at h
  obtain ⟨v,h0,hv,hne⟩ := h
  obtain ⟨d,hd,rfl⟩ := support_divisor hs v
  refine ⟨d,hd,?_,?_,hv⟩
  · rintro rfl
    exact hne (by ext; simp [supp])
  · rintro rfl
    have e := h0 ⟨p₀,hp⟩ rfl
    simp [supp,hp] at e

theorem Ram.eq_of_regular {x y : Point n} (h : Ram x y) (hs : Squarefree n)
    (ho : Odd n) (h8 : n % 8 = 3) (hf : Full n)
    (he : ∀ p : n.primeFactors, p.val ≠ p₀ → sig x p = sig y p)
    (hp : p₀ ∈ n.primeFactors) : x = y := by
  obtain ⟨a,ha,hd,hj⟩ := h
  have hv : lap n.primeFactors *ᵥ supp n (N a) = 0 := by
    let q : n.primeFactors := ⟨p₀,hp⟩
    have hz (p : n.primeFactors) (h : p ≠ q) :
        (lap n.primeFactors *ᵥ supp n (N a)) p = 0 := by
      have e := he p (fun h' => h (Subtype.ext h'))
      rw [hj.translate hs ho hd,Pi.add_apply] at e
      exact (add_left_cancel (e.symm.trans (add_zero _).symm))
    have sum := lap_three hs h8 (supp n (N a))
    rw [sum_eq_single_of_mem q (mem_univ _) (fun p _ => hz p)] at sum
    funext p
    by_cases h : p = q
    · exact h.symm ▸ sum
    · exact hz p h
  rcases hf _ hv with hv|hv
  · have h1 : N a = 1 := by
      by_contra hn
      obtain ⟨p,hp',hpd⟩ := Nat.exists_prime_and_dvd hn
      have e := congrFun hv ⟨p,hp'.mem_primeFactors (hpd.trans hd) hs.ne_zero⟩
      simp [supp,hp'.mem_primeFactors hpd (N_pos.mpr ha.ne).ne'] at e
    exact hj.of_unit ha h1
  · have hn : N a = n := by
      have he : (N a).primeFactors = n.primeFactors := by
        refine Subset.antisymm (Nat.primeFactors_mono hd hs.ne_zero) ?_
        intro p h
        have e := congrFun hv ⟨p,h⟩
        simpa [supp] using e
      calc
        _ = ∏ p ∈ (N a).primeFactors, p := (Nat.prod_primeFactors_of_squarefree
          (hs.squarefree_of_dvd hd)).symm
        _ = n := by rw [he,Nat.prod_primeFactors_of_squarefree hs]
    exact (hj.ram_unique (show Joins x x (L x) from rfl) ha (.inr (red_L_three x h8))
      hs ho hd (hn.trans (N_L x).symm)).symm

end
end HqqPT.Definite

/-! The sign fibre, viewed as a subset of the finite type of points. -/

namespace HqqPT.Definite
open Finset Smith Matrix
open scoped Classical
noncomputable section

def fiber (n p₀ : ℕ) (σ : ℕ → ℤ) : Finset (Point n) :=
  univ.filter fun x => ∀ p : n.primeFactors, p.val ≠ p₀ → nu p.val x.val = σ p.val

variable {n p₀ : ℕ} {σ : ℕ → ℤ} {x y : Point n}

theorem mem_fiber : x ∈ fiber n p₀ σ ↔
    ∀ p : n.primeFactors, p.val ≠ p₀ → nu p.val x.val = σ p.val := by simp [fiber]

theorem fiber_map (n p₀ : ℕ) (σ : ℕ → ℤ) :
    (fiber n p₀ σ).map (Function.Embedding.subtype (· ∈ X n)) = Y n p₀ σ := by
  ext z
  rw [mem_map,Y,mem_filter]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,fun p hp => mem_fiber.mp hx ⟨p,hp⟩⟩
  · rintro ⟨hz,h⟩
    exact ⟨⟨z,hz⟩,mem_fiber.mpr (fun p => h p.val p.property),rfl⟩

theorem same_fiber (hx : x ∈ fiber n p₀ σ) (hy : y ∈ fiber n p₀ σ)
    (q : n.primeFactors) (h : q.val ≠ p₀) : sig x q = sig y q := by
  rw [sig,sig,mem_fiber.mp hx q h,mem_fiber.mp hy q h]

theorem mem_of_signs (hx : x ∈ fiber n p₀ σ)
    (h : ∀ q : n.primeFactors, q.val ≠ p₀ → sig x q = sig y q) : y ∈ fiber n p₀ σ := by
  apply mem_fiber.mpr
  intro q hq
  rw [← sgn_sig,← h q hq,sgn_sig, mem_fiber.mp hx q hq]

theorem Regular.shift (h : Regular n p₀) (hs : Squarefree n) (ho : Odd n)
    (w : n.primeFactors → Bit) :
    ∃ (d : ℕ) (f : Point n → Point n), d ∣ n ∧ Action n d f ∧
      ∀ (x : Point n) (q : n.primeFactors), q.val ≠ p₀ → sig (f x) q = sig x q + w q := by
  obtain ⟨v,hv⟩ := h.solve w
  obtain ⟨d,hd,rfl⟩ := support_divisor hs v
  obtain ⟨f,hf⟩ := action_exists hs ho hd
  refine ⟨d,f,hd,hf,?_⟩
  intro x q hq
  rw [hf.translate hs ho hd,Pi.add_apply,hv q hq]

theorem free_shift (hs : Squarefree n) (ho : Odd n) (hp : p₀ ∈ n.primeFactors)
    (h : ¬ Regular n p₀) (σ : ℕ → ℤ) :
    ∃ (d : ℕ) (f : Point n → Point n), d ∣ n ∧ d ≠ 1 ∧ d ≠ n ∧ Action n d f ∧
      ∀ x ∈ fiber n p₀ σ, f x ∈ fiber n p₀ σ := by
  obtain ⟨d,hd,h1,hn,he⟩ := not_regular hs hp h
  obtain ⟨f,hf⟩ := action_exists hs ho hd
  refine ⟨d,f,hd,h1,hn,hf,?_⟩
  intro x hx
  apply mem_of_signs hx
  intro q hq
  rw [hf.translate hs ho hd,Pi.add_apply,he q hq,add_zero]

theorem even_pairs {α : Type} (S : Finset α) (f : α → α)
    (hi : Function.Involutive f) (hc : ∀ x ∈ S, f x ∈ S) (hf : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  have e : ∑ _ ∈ S, (1 : Bit) = 0 :=
    sum_involution (fun x _ => f x) (fun _ _ => twice 1) (fun x hx _ => hf x hx)
      hc (fun x _ => hi x)
  rw [← ZMod.natCast_eq_zero_iff_even]
  simpa using e

theorem odd_pairs {α : Type} (S : Finset α) (f : α → α) (x : α) (hx : x ∈ S)
    (hi : Function.Involutive f) (hc : ∀ y ∈ S, f y ∈ S) (he : f x = x)
    (hf : ∀ y ∈ S, f y = y → y = x) : Odd S.card := by
  have h : Even (S.erase x).card := by
    apply even_pairs _ f hi
    · intro y hy
      obtain ⟨h1,h2⟩ := mem_erase.mp hy
      exact mem_erase.mpr ⟨fun e => h1 (hi.injective (e.trans he.symm)),hc y h2⟩
    · intro y hy e
      obtain ⟨h1,h2⟩ := mem_erase.mp hy
      exact h1 (hf y h2 e)
  rw [card_erase_of_mem hx,Nat.even_iff] at h
  have hpos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  rw [Nat.odd_iff]
  omega

end
end HqqPT.Definite

end

-- Twists.Definite.One
section

/-! Partition a stable finite set into two pairs at a time. The second
transformation either swaps pairs or is a fourth root of the identity.
Only the first transformation needs to preserve the weights. -/

namespace HqqPT.Definite
open Finset
open scoped Classical

theorem four_pairs {α : Type} (S : Finset α) (s g : α → α) (w : α → ℤ)
    (hs : Function.Involutive s) (hf : ∀ x, s x ≠ x) (hc : ∀ x, g (s x) = s (g x))
    (hg : ∀ x, g (g x) = x ∨ g (g x) = s x)
    (h1 : ∀ x, g x ≠ x) (h2 : ∀ x, g x ≠ s x)
    (hw : ∀ x, w (s x) = w x) (hv : ∀ x, w x = 1 ∨ w x = -1)
    (hS : ∀ x ∈ S, s x ∈ S) (hG : ∀ x ∈ S, g x ∈ S) :
    (4 : ℤ) ∣ ∑ x ∈ S, w x := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain rfl|⟨x,hx⟩ := S.eq_empty_or_nonempty
    · simp
    let C : Finset α := {x,s x,g x,s (g x)}
    have hm (z : α) : z ∈ C ↔ z = x ∨ z = s x ∨ z = g x ∨ z = s (g x) := by simp [C]
    have hsub : C ⊆ S := by
      intro y hy
      rcases (hm y).mp hy with e|e|e|e <;> rw [e]
      · exact hx
      · exact hS _ hx
      · exact hG _ hx
      · exact hS _ (hG _ hx)
    have sc (y : α) (hy : y ∈ C) : s y ∈ C := by
      rw [hm] at hy ⊢
      rcases hy with e|e|e|e <;> rw [e] <;> simp [hs x,hs (g x)]
    have gc (y : α) (hy : y ∈ C) : g y ∈ C := by
      rw [hm] at hy ⊢
      rcases hg x with e|e <;> rcases hy with eq|eq|eq|eq <;>
        rw [eq] <;> simp [hc,e,hs x]
    have ss : S \ C ⊂ S := by
      refine ⟨sdiff_subset,fun e => ?_⟩
      exact (mem_sdiff.mp (e hx)).2 ((hm x).mpr (.inl rfl))
    have rest : (4 : ℤ) ∣ ∑ y ∈ S \ C, w y := by
      apply ih _ ss
      · intro y hy
        obtain ⟨hy,hz⟩ := mem_sdiff.mp hy
        exact mem_sdiff.mpr ⟨hS y hy,fun e => hz (by simpa only [hs y] using sc _ e)⟩
      · intro y hy
        obtain ⟨hy,hz⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨hG y hy,fun e => hz ?_⟩
        have he := gc _ e
        rcases hg y with heq|heq
        · rwa [heq] at he
        · rw [heq] at he
          simpa only [hs y] using sc _ he
    have hC : (4 : ℤ) ∣ ∑ y ∈ C, w y := by
      have h3 : x ≠ s (g x) := fun e => h2 x
        (by simpa only [hs (g x)] using (congrArg s e).symm)
      have h4 : s x ≠ s (g x) := fun e => h1 x (hs.injective e).symm
      rw [show C = insert x (insert (s x) (insert (g x) {s (g x)})) by rfl,
        sum_insert (by simp [(hf x).symm,(h1 x).symm,h3]),
        sum_insert (by simp [(h2 x).symm,h4]),
        sum_insert (by simp [(hf (g x)).symm]),sum_singleton,hw,hw]
      rcases hv x with e|e <;> rcases hv (g x) with k|k <;> rw [e,k] <;> decide
    rw [← sum_sdiff hsub]
    exact dvd_add rest hC

end HqqPT.Definite

/-!
For n congruent to 1 modulo 8, the half turn preserves the weights.
If the projected Laplacian has kernel, use a proper ramified divisor
in that kernel. Otherwise correct the sign change of the quarter turn
by a ramified divisor. Its square is the fixed-point-free half turn.
-/

namespace HqqPT.Definite
open Quaternion Finset
open scoped Quaternion Classical
noncomputable section

variable {n d : ℕ}

def spin (h8 : n % 8 = 1) (x : Point n) : Point n :=
  ⟨(x.val.1,x.val.2.2,-x.val.2.1),by
    obtain ⟨h,hx⟩ := mem_X.mp x.property
    rw [normalized,ite_eq_right (by omega)] at hx
    apply mem_X.mpr
    constructor
    · simp only [lengthSq,neg_sq] at h ⊢
      rw [add_right_comm]
      exact h
    · rw [normalized,ite_eq_right (by omega)]
      exact ⟨hx.1,hx.2.2,show -x.val.2.1 % 2 = 0 by omega⟩⟩

def flip (h8 : n % 8 = 1) (x : Point n) : Point n := spin h8 (spin h8 x)

private def turn {R : Type} [CommRing R] (a : Quaternion R) : Quaternion R :=
  ⟨a.re,a.imI,a.imK,-a.imJ⟩

private theorem turn_mul (a b : H) : turn (a*b) = turn a * turn b := by
  apply Quaternion.ext <;> simp [turn] <;> ring

private theorem turn_prim {a : H} (h : Primary a) : Primary (turn a) := by
  have he : red 2 (turn a) = turn (red 2 a) := by apply Quaternion.ext <;> simp [turn]
  unfold Primary
  rw [he]
  rcases h with h|h
  · left; rw [h]; apply Quaternion.ext <;> decide
  · right; rw [h]; apply Quaternion.ext <;> decide

private theorem turn_norm (a : H) : N (turn a) = N a := by
  rw [N_eq,cast_N,normSq_def',normSq_def']
  simp [turn,add_right_comm]

variable (h8 : n % 8 = 1)

include h8

theorem spin_join (x : Point n) : Joins x (spin h8 x) (1+qi) := by
  unfold Joins
  apply Quaternion.ext <;> simp [L,vec,qi,spin] <;> ring

theorem flip_join (x : Point n) : Joins x (flip h8 x) qi := by
  unfold Joins
  apply Quaternion.ext <;> simp [L,vec,qi,flip,spin] <;> ring

theorem spin_sign (hs : Squarefree n) (x : Point n) (q : n.primeFactors) :
    sig (spin h8 x) q = sig x q + bit q.val 2 := by
  have ht : N (1+qi) = 2 := by rw [N_eq,normSq_def']; norm_num [qi]
  have ho := Nat.odd_iff.mpr (show n % 2 = 1 by omega)
  have hn := ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors q.property)
  have hq : ¬ q.val ∣ N (1+qi) := by
    rw [ht]
    exact mt (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors q.property) Nat.prime_two).mp hn
  rw [(spin_join h8 x).sign hs ho q hq,ht]

theorem flip_sign (hs : Squarefree n) (x : Point n) (q : n.primeFactors) :
    sig (flip h8 x) q = sig x q := by
  rw [flip,spin_sign h8 hs,spin_sign h8 hs,add_assoc,Smith.twice,add_zero]

theorem flip_flip : Function.Involutive (flip h8) := by
  intro x
  apply Subtype.ext
  simp [flip,spin]

theorem flip_free (hs : Squarefree n) (hn : 1 < n) (x : Point n) : flip h8 x ≠ x := by
  intro he
  have hy : -x.val.2.1 = x.val.2.1 := congrArg (fun z : Point n => z.val.2.1) he
  have hz : -x.val.2.2 = x.val.2.2 := congrArg (fun z : Point n => z.val.2.2) he
  have eq := (mem_X.mp x.property).1
  simp only [lengthSq,show x.val.2.1 = 0 by omega,show x.val.2.2 = 0 by omega,
    show (0 : ℤ)^2 = 0 by decide,add_zero] at eq
  exact hn.ne (squarefree_square hs eq).symm

theorem flip_weight (x : Point n) : mu (flip h8 x).val = mu x.val := by
  show (if (-x.val.2.1 - -x.val.2.2) % 8 = 0 then (1 : ℤ) else -1) = _
  unfold mu
  split_ifs <;> omega

theorem spin_commute {f : Point n → Point n} (hf : Action n d f) (hs : Squarefree n)
    (hd : d ∣ n) (x : Point n) : f (spin h8 x) = spin h8 (f x) := by
  obtain ⟨a,ha,na,ja⟩ := hf.witness x
  obtain ⟨b,hb,nb,jb⟩ := hf.witness (spin h8 x)
  have he : Joins (spin h8 x) (spin h8 (f x)) (turn a) := by
    change turn (L x) * turn a = turn a * turn (L (f x))
    rw [← turn_mul,← turn_mul,ja]
  exact jb.ram_unique he hb (turn_prim ha) hs (Nat.odd_iff.mpr (by omega))
    (by rwa [nb]) (by rw [turn_norm,na,nb])

omit h8 in
theorem four_one {n p₀ : ℕ} (hs : Squarefree n) (h8 : n % 8 = 1)
    (hn : 1 < n) (hp : p₀ ∈ n.primeFactors) (σ : ℕ → ℤ) :
    (4 : ℤ) ∣ ∑ L ∈ Y n p₀ σ, mu L := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  let S := fiber n p₀ σ
  let s := flip h8
  let w := fun x : Point n => mu x.val
  have hi : Function.Involutive s := flip_flip h8
  have hfree : ∀ x, s x ≠ x := flip_free h8 hs hn
  have hS (x) (hx : x ∈ S) : s x ∈ S :=
    mem_of_signs hx (fun q _ => (flip_sign h8 hs x q).symm)
  have hv (x) : w x = 1 ∨ w x = -1 := by unfold w mu; split <;> simp
  rw [← fiber_map,sum_map]
  change (4 : ℤ) ∣ ∑ x ∈ S, w x
  by_cases hr : Regular n p₀
  · obtain ⟨d,f,hd,hf,he⟩ := hr.shift hs ho (fun q => bit q.val 2)
    let g := f ∘ spin h8
    have hgg (x) : g (g x) = s x := by
      change f (spin h8 (f (spin h8 x))) = spin h8 (spin h8 x)
      rw [← spin_commute h8 hf hs hd,hf.involutive hs ho hd _]
    refine four_pairs S s g w hi hfree ?_ (fun x => .inr (hgg x)) ?_ ?_
      (flip_weight h8) hv hS ?_
    · intro x
      rw [← hgg,← hgg]
    · intro x e
      exact hfree x (by rw [← hgg,e,e])
    · intro x e
      have hx := hgg x
      rw [e] at hx
      have he' : g (s x) = s (g x) := by rw [← hgg,← hgg]
      rw [he',e,hi x] at hx
      exact hfree x hx.symm
    · intro x hx
      apply mem_of_signs hx
      intro q hq
      rw [show g x = f (spin h8 x) by rfl,he _ q hq,spin_sign h8 hs,add_assoc,Smith.twice,add_zero]
  · obtain ⟨d,f,hd,h1,h2,hf,hG⟩ := free_shift hs ho hp hr σ
    refine four_pairs S s f w hi hfree ?_ (fun x => .inl (hf.involutive hs ho hd x))
      (hf.free hs hd h1 h2) ?_ (flip_weight h8) hv hS hG
    · intro x
      unfold s flip
      rw [spin_commute h8 hf hs hd,spin_commute h8 hf hs hd]
    · intro x e
      obtain ⟨a,_,na,ja⟩ := hf.witness x
      rw [e] at ja
      have jt : Joins x x (a*star qi) := ja.trans (flip_join h8 x).reverse
      have nt : N (a*star qi) = d := by rw [N_mul,N_star,qi_norm,na,mul_one]
      exact h1 (nt.symm.trans (small_fixed hs (by rwa [nt]) (by rwa [nt]) jt))

end
end HqqPT.Definite

end

-- Twists.Definite.Midpoint
section

/-!
The elementary factorization behind the order-two argument.
Write U=(m+x)/2, V=(m-x)/2. Since (U,V)=1 and UV=n(y/2)²,
write U=d u² with d dividing n and u dividing y/2. Either choice of
half works: both are coprime to m, and 2 is invertible modulo m.
-/

namespace HqqPT.Definite

theorem square_mod_four (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [sq,Int.mul_emod]
  rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega) with h|h|h|h <;>
    rw [h] <;> decide

theorem square_mod_eight (x : ℤ) : x^2 % 8 = if x % 2 = 1 then 1 else if x % 4 = 0 then 0 else 4 := by
  rw [sq,Int.mul_emod]
  have hx : 0 ≤ x % 8 := by omega
  have hx' : x % 8 < 8 := by omega
  generalize he : x % 8 = t at *
  interval_cases t <;> split_ifs <;> omega

private theorem coprime_square {U V n z : ℕ} (hn : n ≠ 0) (hc : U.Coprime V)
    (h : U*V = n*z^2) : ∃ d u : ℕ, d ∣ n ∧ U = d*u^2 ∧ u ∣ z := by
  obtain ⟨d,e,⟨a,ha⟩,⟨b,hb⟩,he⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show n ∣ U*V by rw [h]; exact dvd_mul_right _ _)
  have h0 : a*b = z^2 := by
    apply Nat.mul_left_cancel (Nat.pos_of_ne_zero hn)
    rw [← h,ha,hb,he]
    ac_rfl
  have hab := Nat.Coprime.of_dvd (show a ∣ U by rw [ha]; exact dvd_mul_left _ _)
    (show b ∣ V by rw [hb]; exact dvd_mul_left _ _) hc
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd a b) from
    Nat.isUnit_iff.mpr hab.gcd_eq_one) h0
  refine ⟨d,u,⟨e,he⟩,by rw [ha,hu],?_⟩
  rw [← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0),← h0,← hu]
  exact dvd_mul_right _ _

set_option maxHeartbeats 800000 in
theorem split_norm {n m : ℕ} (h8 : n % 8 = 3) (hm : Odd m) (hlt : 1 < m)
    {x y : ℤ} (h : x^2 + (n : ℤ)*y^2 = (m : ℤ)^2)
    (hx : ∀ p : ℕ, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ x) :
    ∃ (d u : ℕ) (t : ℤ), d ∣ n ∧ (2*u).Coprime m ∧
      (m : ℤ) + x = 2*d*(u : ℤ)^2 ∧ y = 2*u*t ∧
      ((d : ℤ)*u)^2 + n*t^2 = (m : ℤ)*d := by
  have hm2 := Nat.odd_iff.mp hm
  have hx4 := square_mod_four x
  have hy4 := square_mod_four y
  have h4 := congrArg (fun z : ℤ => z % 4) h
  rw [Int.add_emod,Int.mul_emod, show (n : ℤ) % 4 = 3 by omega] at h4
  have hm4 : (m : ℤ)^2 % 4 = 1 := by
    rw [sq,Int.mul_emod]
    rcases (show (m : ℤ) % 4 = 1 ∨ (m : ℤ) % 4 = 3 by omega) with e|e <;> rw [e] <;> decide
  have hpar (z : ℤ) : z^2 % 4 = 0 ↔ z % 2 = 0 := by
    rw [sq,Int.mul_emod]
    rcases (show z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 by omega) with e|e|e|e <;>
      rw [e] <;> omega
  have hx2 := hpar x
  have hy2 := hpar y
  obtain ⟨z,hz⟩ : (2 : ℤ) ∣ y := by omega
  have hxx : x^2 ≤ (m : ℤ)^2 := by nlinarith [mul_nonneg (Int.natCast_nonneg n) (sq_nonneg y)]
  have hbound : -(m : ℤ) ≤ x ∧ x ≤ m := by constructor <;> nlinarith
  let U := (((m : ℤ)+x)/2).toNat
  let V := (((m : ℤ)-x)/2).toNat
  have hu : 2*(U : ℤ) = (m : ℤ) + x := by unfold U; omega
  have hv : 2*(V : ℤ) = (m : ℤ) - x := by unfold V; omega
  have hsum : U+V = m := by omega
  have hc : U.Coprime V := by
    apply Nat.coprime_of_dvd
    intro p hp hU hV
    apply hx p hp (hsum ▸ dvd_add hU hV)
    have hsub : x = (U : ℤ) - V := by omega
    rw [hsub]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr hU) (Int.natCast_dvd_natCast.mpr hV)
  have hprod : U*V = n*z.natAbs^2 := by
    rw [← @Nat.cast_inj ℤ]
    push_cast [sq_abs]
    rw [hz] at h
    nlinarith only [h,congrArg₂ (· * ·) hu hv]
  obtain ⟨d,u,hd,hu',hdz⟩ := coprime_square (by omega) hc hprod
  obtain ⟨t,ht⟩ := Int.natCast_dvd.mpr hdz
  have hum : u.Coprime m := by
    have hU : U.Coprime m := by rw [← hsum]; exact Nat.coprime_self_add_right.mpr hc
    exact hU.of_dvd_left (by rw [hu',sq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hun : u ≠ 0 := by
    intro hh
    rw [hh,Nat.coprime_zero_left] at hum
    omega
  have hux : (m : ℤ) + x = 2*d*(u : ℤ)^2 := by
    rw [← hu,hu',Nat.cast_mul,Nat.cast_pow,mul_assoc]
  have hty : y = 2*u*t := by rw [hz,ht,mul_assoc]
  refine ⟨d,u,t,hd,(Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat).mul_left hum,
    hux,hty,?_⟩
  have hx' : x = 2*d*(u : ℤ)^2 - m := by linarith
  rw [hx',hty] at h
  apply mul_left_cancel₀ (show (4 : ℤ)*u^2 ≠ 0 by positivity)
  linear_combination h

end HqqPT.Definite

/-!
The midpoint gives an odd primitive-at-two intertwiner. For residue 1
we multiply on the right by the target pure quaternion; this makes the
intertwiner primary without changing its endpoint.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

variable {n : ℕ}

theorem even_pair (h8 : n % 8 = 1) {x : Triple} (hx : x ∈ X n) :
    x.2.1 % 4 = x.2.2 % 4 := by
  obtain ⟨he,hn⟩ := mem_X.mp hx
  rw [normalized,ite_eq_right (by omega)] at hn
  have h := congrArg (fun u : ℤ => u % 8) he
  dsimp only [lengthSq] at h
  rw [Int.add_emod,Int.add_emod (x.1^2),square_mod_eight,square_mod_eight,square_mod_eight] at h
  split_ifs at h <;> omega

private def mid (x y : Point n) : H :=
  ⟨0, (x.val.1+y.val.1)/2, (x.val.2.1+y.val.2.1)/2, (x.val.2.2+y.val.2.2)/2⟩

private theorem mid_join (x y : Point n) : Joins x y (mid x y) := by
  have hx := (mem_X.mp x.property).2
  have hy := (mem_X.mp y.property).2
  have h : ((2 : ℕ) : H)*mid x y = L x + L y := by
    unfold normalized at hx hy
    apply Quaternion.ext <;> simp [L,vec,mid,two_mul]
    all_goals split_ifs at hx hy <;> omega
  apply Joins.cancel (m := 2) _ (by decide)
  rw [h]
  unfold Joins
  rw [mul_add,add_mul,L_sq,L_sq,add_comm]

theorem three_connector (h8 : n % 8 = 3) (x y : Point n) :
    ∃ a : H, Primary a ∧ Joins x y a := by
  have hx := (mem_X.mp x.property).2
  have hy := (mem_X.mp y.property).2
  rw [normalized,ite_eq_left h8] at hx hy
  refine ⟨mid x y,.inr ?_,mid_join x y⟩
  apply Quaternion.ext
  · simp [mid,tau]
  all_goals
    simp only [red_i, red_j, red_k, mid, tau]
    apply one_mod_two
    omega

private theorem norm_one_mod_four {a : H} (h : red 2 a = 1) : N a % 4 = 1 := by
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  have er := (ZMod.intCast_eq_intCast_iff' a.re 1 2).mp (by simpa using h1)
  have ei := (ZMod.intCast_eq_intCast_iff' a.imI 0 2).mp (by simpa using h2)
  have ej := (ZMod.intCast_eq_intCast_iff' a.imJ 0 2).mp (by simpa using h3)
  have ek := (ZMod.intCast_eq_intCast_iff' a.imK 0 2).mp (by simpa using h4)
  have aux (v : ℤ) : v^2 % 4 = v % 2 := by
    rw [sq,Int.mul_emod]
    rcases (show v % 4=0 ∨ v % 4=1 ∨ v % 4=2 ∨ v % 4=3 by omega) with e|e|e|e <;>
      rw [e] <;> omega
  have hn := cast_N a
  rw [normSq_def'] at hn
  have h5 := aux a.re
  have h6 := aux a.imI
  have h7 := aux a.imJ
  have h8 := aux a.imK
  omega

theorem one_connector (h8 : n % 8 = 1) (x y : Point n)
    (he : x.val.2.1 % 4 = y.val.2.1 % 4) :
    ∃ a : H, Primary a ∧ Joins x y a ∧ N a % 4 = 1 := by
  have hx := (mem_X.mp x.property).2
  have hy := (mem_X.mp y.property).2
  rw [normalized,ite_eq_right (by omega)] at hx hy
  have ex := even_pair h8 x.property
  have ey := even_pair h8 y.property
  have hm : red 2 (mid x y) = red 2 qi := by
    apply Quaternion.ext
    · simp [mid,qi]
    · simp [mid,qi]
      apply one_mod_two
      omega
    · simp [mid,qi]
      apply zero_mod_two
      omega
    · simp [mid,qi]
      apply zero_mod_two
      omega
  have ha : red 2 (mid x y * L y) = 1 := by
    rw [map_mul,hm,red_L_one y (by omega)]
    apply Quaternion.ext <;> decide
  exact ⟨_,.inl ha,(mid_join x y).trans (show Joins y y (L y) from rfl),norm_one_mod_four ha⟩

private def orient (x : ℤ) := if x % 4 = 1 then x else -x

private theorem orient_sq (x : ℤ) : (orient x)^2 = x^2 := by
  unfold orient
  split <;> simp

private theorem orient_one {x : ℤ} (hx : x % 2 = 1) : orient x % 4 = 1 := by
  unfold orient
  split <;> omega

set_option maxHeartbeats 600000 in
theorem three_nonempty (h8 : n % 8 = 3) : Nonempty (Point n) := by
  obtain ⟨v,hv⟩ := ThreeSquares.exists_sum_sq_of_mod_eight_eq_three n h8
  rw [Fin.sum_univ_three] at hv
  let x := v 0
  let y := v 1
  let z := v 2
  have he : x^2 + y^2 + z^2 = (n : ℤ) := by simpa [x,y,z,add_assoc] using hv
  have h := congrArg (fun u : ℤ => u % 8) he
  rw [Int.add_emod,Int.add_emod (x^2),square_mod_eight,square_mod_eight,square_mod_eight] at h
  have hodd : x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by split_ifs at h <;> omega
  refine ⟨⟨(orient x,orient y,orient z),mem_X.mpr ⟨?_,?_⟩⟩⟩
  · simpa only [lengthSq,orient_sq] using he
  · exact ⟨orient_one hodd.1, by
      rw [ite_eq_left h8]
      exact ⟨orient_one hodd.2.1,orient_one hodd.2.2⟩⟩

end
end HqqPT.Definite

end

-- Twists.Definite.Ambiguous
section

/-!
Order two in the definite genus computation of RankTheory/Definite.md.
Choose a shortest primary intertwiner between a pair exchanged by a
central transformation, minimizing over all counterexamples. This
allows a ramified prime to be removed before the return path is made.
The two paths then have matching eigenvalues at each prime of the
norm, so their product is primitive. No presentation of a class group
or choice of a reduced word is needed.
-/

namespace HqqPT.Definite
open Quaternion
open scoped Quaternion
noncomputable section

variable {n m : ℕ} {x y : Point n} {a b : H}

private theorem coprime_cancel {k : ℕ} (h : k.Coprime m)
    (he : red m ((k : H)*a) = 0) : red m a = 0 := by
  have hinv := ZMod.coe_mul_inv_eq_one k h
  rw [map_mul,red_nat] at he
  have e := congrArg (fun q => (((k : ZMod m)⁻¹ : ZMod m) : F m)*q) he
  rw [← mul_assoc,← coe_mul,mul_comm _ (k : ZMod m),hinv,coe_one,one_mul,mul_zero] at e
  exact e

private theorem lin_primary (h8 : n % 8 = 3) {r s : ℤ} (h : ¬ 2 ∣ N (lin x r s)) :
    Primary (lin x r s) := by
  have he : red 2 (lin x r s) = ((r : ZMod 2) : F 2) + ((s : ZMod 2) : F 2)*tau := by
    rw [lin,map_add,map_mul,map_intCast,map_intCast,red_L_three x h8,coe_intCast,coe_intCast]
  have h0 : normSq (red 2 (lin x r s)) ≠ 0 := by
    rw [red_norm,Ne,ZMod.natCast_eq_zero_iff]
    exact h
  unfold Primary
  rw [he] at h0 ⊢
  have dich : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases dich r with hr|hr <;> rcases dich s with hs|hs <;>
    rw [hr,hs] at h0 ⊢ <;> simp [tau_norm] at h0 ⊢
  exact (h0 (by rw [normSq_def']; decide)).elim

private theorem half_return (hs : Squarefree n) (h8 : n % 8 = 3)
    (ha : Primary a) (h : Joins x y a) (k : Joins y x b)
    (na : N a = m) (nb : N b = m) (hm : 1 < m)
    (cop : ∀ p : ℕ, p.Prime → p ∣ m → ¬ p ∣ n)
    (prim : ∀ p : ℕ, p.Prime → p ∣ m → red p (a*b) ≠ 0) : Ram x y := by
  obtain ⟨r,s,hlin⟩ := centralizer hs (h.trans k)
  have he : r^2 + n*s^2 = (m : ℤ)^2 := by
    rw [← norm_lin x,← hlin,← cast_N,N_mul,na,nb,Nat.cast_mul,sq (m : ℤ)]
  have hr (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : ¬ (p : ℤ) ∣ r := by
    haveI : Fact p.Prime := ⟨hp⟩
    intro hv
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mpr hv
    have hn := mt (ZMod.natCast_eq_zero_iff n p).mp (cop p hp hd)
    have e := congrArg (fun u : ℤ => (u : ZMod p)) he
    push_cast at e
    simp only [hz,(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_pow (by decide : 2 ≠ 0),
      zero_add,mul_eq_zero,hn,false_or,sq_eq_zero_iff] at e
    apply prim p hp hd
    rw [hlin,lin,map_add,map_mul,map_intCast,map_intCast,← coe_intCast,← coe_intCast,
      hz,e,coe_zero,zero_mul,add_zero]
  have hodd := ha.odd
  rw [na] at hodd
  obtain ⟨d,u,t,hd,hco,hru,hst,hN⟩ := split_norm h8 (Nat.odd_iff.mpr (by omega)) hm he hr
  let C := lin x ((d : ℤ)*u) t
  have nc : N C = m*d := by rw [N_eq,norm_lin,Nat.cast_mul,hN]
  have hc : Primary C := by
    apply lin_primary h8
    rw [show N (lin x ((d : ℤ)*u) t) = m*d from nc]
    intro hdiv
    rcases Nat.prime_two.dvd_mul.mp hdiv with e|e
    · exact hodd e
    · have := e.trans hd
      omega
  have mulC : ((2*u : ℕ) : H)*C = (m : H)+a*b := by
    have e1 : (2*u : ℕ) * ((d : ℤ)*u) = (m : ℤ) + r := by
      push_cast
      rw [hru]
      ring
    have e2 : (2*u : ℕ) * t = s := by push_cast; exact hst.symm
    unfold C
    rw [hlin,lin,lin,mul_add,← mul_assoc,← Int.cast_natCast (R := H),
      ← Int.cast_mul,← Int.cast_mul,e1,e2,Int.cast_add,Int.cast_natCast,add_assoc]
  have hz : red m (star a*C) = 0 := by
    apply coprime_cancel hco
    rw [← mul_assoc,(Nat.cast_commute _ _).eq,mul_assoc,mulC,mul_add,← mul_assoc,left_norm,
      na,map_add,map_mul,map_mul,red_self,zero_mul,mul_zero,add_zero]
  obtain ⟨c,hc'⟩ := red_zero.mp hz
  have eq : C = a*c := by
    apply mul_left_cancel₀ ha.conj.ne
    rw [← mul_assoc (star a) a,left_norm,na,hc']
  have ncd : N c = d := by
    apply Nat.mul_left_cancel (by omega : 0 < m)
    rw [← na,← N_mul,← eq,nc,na]
  have hj := lin_joins x ((d : ℤ)*u) t
  change Joins x x C at hj
  rw [eq] at hj
  exact Ram.symm ⟨c,ha.right hc eq,by rwa [ncd],h.strip ha.ne hj⟩

private def Bad (hs : Squarefree n) (m : ℕ) : Prop :=
  ∃ (x y : Point n) (f : Point n → Point n) (a : H),
    Central hs f ∧ f x = y ∧ f y = x ∧ ¬ Ram x y ∧ Primary a ∧ N a = m ∧ Joins x y a

private theorem shortest_primitive {hs : Squarefree n} (hmin : ∀ k < m, ¬ Bad hs k)
    {f : Point n → Point n} (hf : Central hs f) (ex : f x = y) (ey : f y = x)
    (hr : ¬ Ram x y) (ha : Primary a) (na : N a = m) (j : Joins x y a)
    {p : ℕ} (hp : p.Prime) : red p a ≠ 0 := by
  intro hz
  obtain ⟨c,rfl⟩ := red_zero.mp hz
  have ho : ¬ 2 ∣ p := by
    intro h
    apply ha.odd
    rw [N_mul,N_nat,sq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  have hc := ha.quot ho rfl
  apply hmin (N c) _
  · exact ⟨x,y,f,c,hf,ex,ey,hr,hc,rfl,j.cancel hp.ne_zero⟩
  · rw [← na,N_mul,N_nat]
    exact lt_mul_of_one_lt_left (N_pos.mpr hc.ne) (one_lt_pow₀ hp.one_lt (by decide))

private theorem no_bad (hs : Squarefree n) (h8 : n % 8 = 3) : ¬ ∃ m, Bad hs m := by
  classical
  intro h
  obtain ⟨m,⟨x,y,f,a,hf,ex,ey,hr,ha,na,j⟩,hmin⟩ := Nat.findX h
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hprim {p : ℕ} (hp : p.Prime) := shortest_primitive hmin hf ex ey hr ha na j hp
  have hm : 1 < m := by
    have hpos := N_pos.mpr ha.ne
    by_contra! hl
    exact hr (by rw [j.of_unit ha (by omega)]; exact Ram.refl _)
  have cop (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : ¬ p ∣ n := by
    intro hn
    obtain ⟨k,u,v,hp',ha',s,hv,hj⟩ := j.peel ha hs hp (by rwa [na]) (hprim hp)
    have hk : k.p ∣ n := hp'.symm ▸ hn
    have lt : N v < m := by
      rw [← na,ha',N_mul,s.norm]
      exact lt_mul_of_one_lt_left (N_pos.mpr hv.ne) k.prime.one_lt
    apply hmin (N v) lt
    refine ⟨k.go hs x,y,k.go hs ∘ f,v,(k.central hs).comp hf,?_,?_,
      fun hr' => hr (Ram.prepend k hs ho hk hr'),hv,rfl,hj⟩
    · simp only [Function.comp_apply,hf k,ex]
      simpa only [k.rev_of_dvd hk] using k.undo hs y
    · rw [Function.comp_apply,ey]
  obtain ⟨b,hb,nb,jb,lines⟩ := hf.transport ha j
  rw [ex,ey] at jb
  rw [ex] at lines
  rw [na] at nb
  have hprim' {p : ℕ} (hp : p.Prime) :=
    shortest_primitive hmin hf ey ex (fun h => hr h.symm) hb nb jb hp
  apply hr
  apply half_return hs h8 ha j jb na nb hm cop
  intro p hp hd
  have hodd : p ≠ 2 := fun eq => ha.odd (by rw [na,← eq]; exact hd)
  obtain ⟨r,root,he⟩ := eigen_exists hp hodd j (by rwa [na]) (hprim hp)
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide),eq_neg_iff_add_eq_zero,zero_add] at root
    exact cop p hp hd ((ZMod.natCast_eq_zero_iff _ _).mp root)
  exact Eigen.no_cancel hp hodd hr0 j he (lines p hp r (hprim hp) he) (hprim hp) (hprim' hp)

theorem ambiguous (hs : Squarefree n) (h8 : n % 8 = 3) {f : Point n → Point n}
    (hf : Central hs f) (ex : f x = y) (ey : f y = x) : Ram x y := by
  by_contra h
  obtain ⟨a,ha,e⟩ := three_connector h8 x y
  exact no_bad hs h8 ⟨N a,x,y,f,a,hf,ex,ey,h,ha,rfl,e⟩

end
end HqqPT.Definite

end

-- Twists.Definite.Three
section

/-!
Inversion with a chosen base point on X₃. We construct it directly
from the commuting transformations. On a sign fibre containing the base
point all its fixed points are ramified translates, and hence reduce to
the base point when the projected Laplacian is nonsingular.
-/

namespace HqqPT.Definite
open Finset Matrix Smith
open scoped Classical
noncomputable section

variable {n p₀ : ℕ} {hs : Squarefree n} {x y : Point n}

theorem Central.difference {f : Point n → Point n} (hf : Central hs f)
    (h8 : n % 8 = 3) (x y : Point n) : sig (f x) + sig x = sig (f y) + sig y := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨a,ha,h⟩ := three_connector h8 x y
  apply paths hs (fun u v _ => sig (f u) + sig u = sig (f v) + sig v) _ _ _ ha h
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ _ _ _ _ _ ih => ih
  · intro u v b c m _ _ _ ih
    rw [← ih,hf m,m.translate hs ho,m.translate hs ho,add_add_add_comm,
      (Smith.add_eq_zero_iff (drift m) (drift m)).mpr rfl,add_zero]

theorem Central.determined {f : Point n → Point n} (hf : Central hs f)
    (h8 : n % 8 = 3) (hx : f x = x) (y : Point n) : f y = y := by
  obtain ⟨a,ha,h⟩ := three_connector h8 x y
  obtain ⟨g,_,rfl,hg⟩ := connects hs ha h
  rw [← hg f hf,hx]

theorem Central.inj {f : Point n → Point n} (hf : Central hs f) (h8 : n % 8 = 3) :
    Function.Injective f := by
  intro x y h
  obtain ⟨a,ha,e⟩ := three_connector h8 (f x) x
  obtain ⟨g,hg,hgx,_⟩ := connects hs ha e
  have ey := (hg.comp hf).determined (x := x) h8 hgx y
  rw [← hgx, h]
  exact ey

theorem inverse_on_three (hs : Squarefree n) (h8 : n % 8 = 3) (x : Point n) :
    ∃ inv : Point n → Point n, Function.Involutive inv ∧ inv x = x ∧
      (∀ y, sig (inv y) = sig y) ∧ (∀ y, inv y = y → Ram x y) := by
  have tr (y : Point n) :
      ∃ g, Central hs g ∧ g y = x ∧ ∀ f, Central hs f → ∀ z, g (f z) = f (g z) := by
    obtain ⟨a,ha,h⟩ := three_connector h8 y x
    exact connects hs ha h
  choose g hg using tr
  refine ⟨fun y => g y x,?_,(hg x).2.1,?_,?_⟩
  · intro y
    apply (hg y).1.inj h8
    exact ((hg y).2.2 _ (hg (g y x)).1 x).trans
      ((hg (g y x)).2.1.trans (hg y).2.1.symm)
  · intro y
    have h := (hg y).1.difference h8 x y
    rw [(hg y).2.1,add_comm (sig x)] at h
    exact add_right_cancel h
  · intro y e
    exact ambiguous hs h8 (hg y).1 e (hg y).2.1

theorem fiber_nonempty (hs : Squarefree n) (h8 : n % 8 = 3) (hp : p₀ ∈ n.primeFactors)
    (σ : ℕ → ℤ) (hσ : ∀ p ∈ n.primeFactors, p ≠ p₀ → σ p = 1 ∨ σ p = -1)
    (hf : Full n) : (fiber n p₀ σ).Nonempty := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  let x : Point n := Classical.choice (three_nonempty h8)
  obtain ⟨d,f,_,_,he⟩ := ((regular_three hs h8 hp).mpr hf).shift hs ho
    (fun q => sig x q + code (σ q.val))
  refine ⟨f x,mem_fiber.mpr ?_⟩
  intro q hq
  rw [← sgn_sig,he x q hq,← add_assoc,twice,zero_add,sgn_code (hσ _ q.property hq)]

theorem odd_three {n p₀ : ℕ} (hs : Squarefree n) (h8 : n % 8 = 3)
    (hp : p₀ ∈ n.primeFactors) (σ : ℕ → ℤ)
    (hσ : ∀ p ∈ n.primeFactors, p ≠ p₀ → σ p = 1 ∨ σ p = -1) :
    Odd (Y n p₀ σ).card ↔ Full n := by
  rw [← fiber_map,card_map]
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  constructor
  · intro h
    by_contra hnf
    obtain ⟨d,f,hd,h1,hn,s,hc⟩ := free_shift hs ho hp (mt (regular_three hs h8 hp).mp hnf) σ
    exact (Nat.not_even_iff_odd.mpr h) (even_pairs _ f (s.involutive hs ho hd) hc
      (fun x _ => s.free hs hd h1 hn x))
  · intro hf
    obtain ⟨x,hx⟩ := fiber_nonempty hs h8 hp σ hσ hf
    obtain ⟨inv,hi,he,hg,hr⟩ := inverse_on_three hs h8 x
    refine odd_pairs _ inv x hx hi ?_ he ?_
    · exact fun y hy => mem_of_signs hy (fun q _ => congrFun (hg y).symm q)
    · intro y hy h
      exact ((hr y h).eq_of_regular hs ho h8 hf (same_fiber hx hy) hp).symm

end
end HqqPT.Definite

end

-- Twists.Definite.Product
section

/-!
The character product over all primes of n. At a split step quadratic
reciprocity and the root condition give the same correction term as
the column sum at a ramified step. Factoring the midpoint then computes
the correction for arbitrary pairs.
-/

namespace HqqPT.Definite
open Smith Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

private theorem split_bit (m : Move n) (hd : ¬ m.p ∣ n) :
    bit m.p n = negBit m.p := by
  have : Fact m.p.Prime := ⟨m.prime⟩
  have hn : (n : ZMod m.p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hd
  have ht : (n : ZMod m.p) = (-1) * m.r^2 := by rw [m.root,neg_one_mul,neg_neg]
  have he : IsSquare (n : ZMod m.p) ↔ IsSquare (-1 : ZMod m.p) := by
    rw [← quadraticChar_one_iff_isSquare hn,
      ← quadraticChar_one_iff_isSquare (show (-1 : ZMod m.p) ≠ 0 from neg_ne_zero.mpr one_ne_zero),
      ht,map_mul,quadraticChar_sq_one' (m.root_ne hd),mul_one]
  simp [bit,negBit,he]

theorem drift_sum (m : Move n) (hs : Squarefree n) (ho : Odd n) :
    (∑ p, drift m p) = (1 + parity n) * parity m.p := by
  have hpar : negBit m.p = parity m.p := negBit_mod m.prime m.odd
  unfold drift
  split
  · rename_i hd
    have hsub := Nat.primeFactors_mono hd hs.ne_zero
    rw [lap_sum hs ho,indicator_sign hsub _ (extend_supp m.p),m.prime.primeFactors,sum_singleton,hpar]
  · rename_i hd
    rw [sum_coe_sort n.primeFactors (fun q => bit q m.p)]
    have e : (∑ q ∈ n.primeFactors, bit q m.p) + ∑ q ∈ n.primeFactors, bit m.p q =
        (∑ q ∈ n.primeFactors, negBit q) * negBit m.p := by
      rw [← sum_add_distrib,sum_mul]
      refine sum_congr rfl fun q hq => ?_
      exact bit_recip (Nat.prime_of_mem_primeFactors hq) m.prime
        (ho.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)) m.odd
        (fun h => hd (h ▸ Nat.dvd_of_mem_primeFactors hq))
    rw [bit_factor_sum m.prime hs hd,split_bit m hd,negBit_prod hs (Nat.odd_iff.mp ho),hpar] at e
    have ht := congrArg (fun b : Bit => b + parity m.p) e
    rw [add_assoc,twice,add_zero] at ht
    rw [ht,add_mul,one_mul,add_comm (parity m.p)]
    rfl

theorem Joins.total {x y : Point n} {a : H} (h : Joins x y a)
    (ha : Primary a) (hs : Squarefree n) (ho : Odd n) :
    (∑ p, sig y p) = (∑ p, sig x p) + (1 + parity n) * parity (N a) := by
  apply paths hs (fun u v a => (∑ p, sig v p) =
    (∑ p, sig u p) + (1 + parity n) * parity (N a)) _ _ _ ha h
  · intro u b _ hb
    simp [hb,parity]
  · intro u v b p hp h2 hb _ ih
    have hp' := hp.eq_two_or_odd'.resolve_left h2
    have hb' := Nat.odd_iff.mpr (show N b % 2 = 1 by have := hb.odd; omega)
    rw [N_mul,N_nat,parity_mul (hp'.pow : Odd (p^2)) hb',sq,parity_mul hp' hp',twice,zero_add,ih]
  · intro u v b c m s hc _ ih
    have hc' := Nat.odd_iff.mpr (show N c % 2 = 1 by have := hc.odd; omega)
    rw [ih,N_mul,s.norm,parity_mul (m.prime.eq_two_or_odd'.resolve_left m.odd) hc',mul_add,
      m.translate hs ho]
    simp only [Pi.add_apply,sum_add_distrib,drift_sum m hs ho,add_assoc]

private theorem nu_product (x : Point n) :
    (∏ p ∈ n.primeFactors, nu p x.val) = sgn (∑ p, sig x p) := by
  rw [← prod_coe_sort n.primeFactors (fun p => nu p x.val)]
  have e (S : Finset n.primeFactors) : (∏ p ∈ S, nu p.val x.val) = sgn (∑ p ∈ S, sig x p) := by
    induction S using Finset.induction_on with
    | empty => rw [prod_empty,sum_empty]; decide
    | @insert p S hp ih => rw [prod_insert hp,sum_insert hp,sgn_add,sgn_sig,ih]
  exact e univ

theorem product_three {n : ℕ} (hs : Squarefree n) (h8 : n % 8 = 3)
    {x y : Triple} (hx : x ∈ X n) (hy : y ∈ X n) :
    (∏ p ∈ n.primeFactors, nu p x) = ∏ p ∈ n.primeFactors, nu p y := by
  let u : Point n := ⟨x,hx⟩
  let v : Point n := ⟨y,hy⟩
  obtain ⟨a,ha,h⟩ := three_connector h8 u v
  have he := h.total ha hs (Nat.odd_iff.mpr (by omega))
  rw [show parity n = 1 by rw [parity,ite_eq_left (by omega)],twice,zero_mul,add_zero] at he
  exact (nu_product u).trans ((congrArg sgn he.symm).trans (nu_product v).symm)

theorem product_one {n : ℕ} (hs : Squarefree n) (h8 : n % 8 = 1)
    {x y : Triple} (hx : x ∈ X n) (hy : y ∈ X n)
    (he : x.2.1 % 4 = y.2.1 % 4) :
    (∏ p ∈ n.primeFactors, nu p x) = ∏ p ∈ n.primeFactors, nu p y := by
  let u : Point n := ⟨x,hx⟩
  let v : Point n := ⟨y,hy⟩
  obtain ⟨a,ha,h,h4⟩ := one_connector h8 u v he
  have ht := h.total ha hs (Nat.odd_iff.mpr (by omega))
  rw [show parity (N a) = 0 by rw [parity,ite_eq_right (by omega)],mul_zero,add_zero] at ht
  exact (nu_product u).trans ((congrArg sgn ht.symm).trans (nu_product v).symm)

end
end HqqPT.Definite

end
