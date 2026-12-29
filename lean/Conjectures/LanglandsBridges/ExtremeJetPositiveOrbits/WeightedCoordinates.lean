import Mathlib
import Conjectures.LanglandsBridges.ExtremeJetPositiveOrbits.PositiveWords

/-!
Weighted coordinates and stabilizers.

A product first changes in a given degree by the sum of the first changes
of its factors. Projecting to chosen Cartan entries therefore recovers the
root variables one height at a time. The exceptional columns instead enter
the orbit in their multiplied weights. A linear retraction restricted to
each such weight produces a polynomial inverse on the image.

Over test algebras we transfer identities of polynomial maps from the
infinite field. In the two distinguished weights no products of two positive
terms of the stabilizer arcs can contribute. This gives addition on the
infinitesimal kernel.
-/

section

noncomputable section
open scoped Classical
namespace Jet
open MvPolynomial

variable {I J L k : Type} [Field k]

def onAlg (P : J → MvPolynomial I k) {S : Type} [CommRing S] [Algebra k S]
    (x : I → S) (j : J) : S := aeval x (P j)

theorem onAlg_map (P : J → MvPolynomial I k) {S T : Type}
    [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    (φ : S →ₐ[k] T) (x : I → S) :
    (fun j => φ (onAlg P x j)) = onAlg P (fun i => φ (x i)) := by
  have hh : φ.comp (aeval x : MvPolynomial I k →ₐ[k] S) =
      (aeval (fun i => φ (x i)) : MvPolynomial I k →ₐ[k] T) := by
    ext i
    simp
  funext j
  exact DFunLike.congr_fun hh (P j)

theorem onAlg_k (P : J → MvPolynomial I k) (x : I → k) (j : J) :
    onAlg P x j = eval x (P j) := by rw [onAlg, aeval_eq_eval]

def Regular (F : (I → k) → J → k) : Prop :=
  ∃ P : J → MvPolynomial I k, ∀ x : I → k, onAlg P x = F x

theorem Regular.congr {F G : (I → k) → J → k} (h : Regular F) (e : ∀ x, F x = G x) :
    Regular G := funext e ▸ h

theorem Regular.id : Regular (fun x : I → k => x) := by
  exact ⟨X, fun x => funext fun i => aeval_X x i⟩

theorem Regular.const (z : J → k) : Regular (fun _ : I → k => z) := by
  refine ⟨fun j => C (z j),fun x => funext fun j => ?_⟩
  rw [onAlg_k, eval_C]

theorem Regular.comp {F : (J → k) → L → k} {G : (I → k) → J → k}
    (hF : Regular F) (hG : Regular G) : Regular (fun x => F (G x)) := by
  obtain ⟨P,hP⟩ := hF
  obtain ⟨Q,hQ⟩ := hG
  refine ⟨onAlg P Q, fun x => ?_⟩
  simp only [← hQ, ← hP]
  exact onAlg_map P (aeval x : MvPolynomial I k →ₐ[k] k) Q

theorem Regular.add {F G : (I → k) → J → k} (hF : Regular F) (hG : Regular G) :
    Regular (fun x => F x + G x) := by
  obtain ⟨P,hP⟩ := hF
  obtain ⟨Q,hQ⟩ := hG
  refine ⟨P + Q,fun x => ?_⟩
  simp only [← hP, ← hQ]
  exact funext fun j => map_add (aeval x : MvPolynomial I k →ₐ[k] k) (P j) (Q j)

theorem Regular.sub {F G : (I → k) → J → k} (hF : Regular F) (hG : Regular G) :
    Regular (fun x => F x - G x) := by
  obtain ⟨P,hP⟩ := hF
  obtain ⟨Q,hQ⟩ := hG
  refine ⟨P - Q,fun x => ?_⟩
  simp only [← hP, ← hQ]
  exact funext fun j => map_sub (aeval x : MvPolynomial I k →ₐ[k] k) (P j) (Q j)

theorem Regular.linear [Fintype I] (A : (I → k) →ₗ[k] (J → k)) :
    Regular (fun x => A x) := by
  let e : I → I → k := fun i j => if i = j then 1 else 0
  refine ⟨fun j => ∑ i, X i * C (A (e i) j), fun x => ?_⟩
  have hx : ∑ i, x i • e i = x := by
    funext i
    simp [Finset.sum_apply, e]
  funext j
  calc
    _ = A (∑ i, x i • e i) j := by
      simp [onAlg_k, map_sum, Finset.sum_apply]
    _ = A x j := by rw [hx]

def Below (w : I → ℕ) (n : ℕ) (x y : I → k) : Prop :=
  ∀ i, w i < n → x i = y i

def Diagonal (w : I → ℕ) (F : (I → k) → I → k) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x y, Below w n x y → ∀ i, w i ≤ n → F x i - F y i = x i - y i

def correct (F : (I → k) → I → k) (x y : I → k) := x + (y - F x)

def recover (F : (I → k) → I → k) (y : I → k) : ℕ → I → k
  | 0 => 0
  | n + 1 => correct F (recover F y n) y

theorem regular_recover {F : (I → k) → I → k} (h : Regular F) (n : ℕ) :
    Regular (fun y => recover F y n) := by
  induction n with
  | zero => exact Regular.const 0
  | succ n ih => exact ih.add (Regular.id.sub (h.comp ih))

theorem Diagonal.corrects {w : I → ℕ} {F : (I → k) → I → k} (hf : Diagonal w F)
    {n : ℕ} (hn : 0 < n) (x y : I → k) (e : Below w n (F x) y) :
    Below w (n+1) (F (correct F x y)) y := by
  have he : Below w n (correct F x y) x := by
    intro i hi
    simp [correct, e i hi]
  intro i hi
  have eq := hf n hn _ _ he i (by omega)
  simp only [correct, Pi.add_apply, Pi.sub_apply] at eq
  exact sub_left_inj.mp (eq.trans (add_sub_cancel_left _ _))

theorem Diagonal.inj {w : I → ℕ} {F : (I → k) → I → k} (hf : Diagonal w F)
    (hw : ∀ i, 0 < w i) : Function.Injective F := by
  intro x y h
  have hxy (n : ℕ) : Below w n x y := by
    induction n with
    | zero => exact fun i hi => False.elim (by omega)
    | succ n ih =>
      intro i hi
      have hn := hw i
      have e := hf n (by omega) x y ih i (by omega)
      rw [h, sub_self] at e
      exact sub_eq_zero.mp e.symm
  exact funext fun i => hxy (w i+1) i (by omega)

theorem Diagonal.inverse [Fintype I] {w : I → ℕ} {F : (I → k) → I → k} (hf : Diagonal w F)
    (hw : ∀ i, 0 < w i) (hr : Regular F) :
    ∃ G : (I → k) → I → k, Regular G ∧ Function.LeftInverse G F ∧ Function.RightInverse G F := by
  let M := Finset.univ.sup w
  let G := fun y => recover F y M
  have hG : Function.RightInverse G F := by
    intro y
    have aux (n : ℕ) : Below w (n+1) (F (recover F y n)) y := by
      induction n with
      | zero =>
        intro i hi
        have := hw i
        omega
      | succ n ih => exact hf.corrects (by omega : 0 < n+1) _ _ ih
    exact funext fun i => aux M i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  exact ⟨G,regular_recover hr M,fun x => hf.inj hw (hG (F x)),hG⟩

end Jet

end
end

section

noncomputable section
open scoped Classical
namespace Jet
variable {I J k : Type} [Field k]

def scale (w : I → ℕ) (s : k) (x : I → k) := fun i => s ^ w i * x i

def jump (m : ℕ) (d : ℤ) (c : k) : k := if d = m then c else 0

variable [DecidableEq J]

structure MatrixLaw (w : I → ℕ) (v : J → ℤ)
    (M T : (I → k) → Matrix J J k) : Prop where
  flat : ∀ (x : I → k) (i j : J), v i ≤ v j → M x i j = (1 : Matrix J J k) i j
  grade : ∀ (s : k) (x : I → k) (i j : J),
    M (scale w s x) i j = s ^ (v i - v j).toNat * M x i j
  diff : ∀ (m : ℕ), 0 < m → ∀ (x y : I → k), Below w m x y →
    ∀ (i j : J), v i - v j ≤ m →
    M x i j - M y i j = jump m (v i - v j) (T (x - y) i j)

namespace MatrixLaw

variable {w : I → ℕ} {v : J → ℤ} {M N T U : (I → k) → Matrix J J k}

theorem one (w : I → ℕ) (v : J → ℤ) :
    MatrixLaw w v (fun (_ : I → k) => 1) (fun _ => 0) := by
  refine ⟨fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro s x i j
    by_cases e : i = j
    · simp [e]
    · simp [e]
  · intro m hm x y h i j hd
    simp [jump]

theorem van (A : MatrixLaw w v M T) (x : I → k) (i j : J) (h : v i < v j) :
    M x i j = 0 := by
  rw [A.flat x i j h.le, Matrix.one_apply, ite_eq_right (ne_of_apply_ne v h.ne)]

theorem same (A : MatrixLaw w v M T) {m : ℕ} (hm : 0 < m) {x y : I → k}
    (h : Below w m x y) (i j : J) (hd : v i - v j < m) : M x i j = M y i j := by
  have e := A.diff m hm x y h i j hd.le
  rwa [jump, ite_eq_right hd.ne, sub_eq_zero] at e

theorem mul [Fintype J] (A : MatrixLaw w v M T) (B : MatrixLaw w v N U) :
    MatrixLaw w v (fun x => M x * N x) (fun x => T x + U x) := by
  constructor
  · intro x i j h
    calc
      _ = (1 * 1 : Matrix J J k) i j := by
        simp only [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro r _
        by_cases ha : v i ≤ v r
        · rw [A.flat _ _ _ ha]
          by_cases hir : i = r
          · subst r
            rw [B.flat _ _ _ h]
          · simp [Matrix.one_apply,hir]
        · rw [B.flat _ _ _ (by omega)]
          have hr : r ≠ j := by rintro rfl; omega
          simp [Matrix.one_apply,hr]
      _ = _ := by rw [one_mul]
  · intro s x i j
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [A.grade, B.grade]
    by_cases ha : v i < v r
    · simp [A.van x i r ha]
    by_cases hb : v r < v j
    · simp [B.van x r j hb]
    rw [show (v i - v j).toNat = (v i - v r).toNat + (v r - v j).toNat by omega, pow_add]
    ring
  · intro m hm x y h i j hd
    let P : Matrix J J k := Matrix.of fun l r => jump m (v l - v r) (T (x-y) l r)
    let Q : Matrix J J k := Matrix.of fun l r => jump m (v l - v r) (U (x-y) l r)
    have e₁ : ((M x - M y) * N x) i j = (P * 1 : Matrix J J k) i j := by
      simp only [Matrix.mul_apply, Matrix.sub_apply]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : v r ≤ v j
      · rw [B.flat x r j hr]
        by_cases e : r = j
        · subst r
          rw [A.diff m hm x y h i j hd]
          rfl
        · simp [e]
      · have he : r ≠ j := by rintro rfl; omega
        simp [A.same hm h i r (by omega), he]
    have e₂ : (M y * (N x - N y)) i j = (1 * Q : Matrix J J k) i j := by
      simp only [Matrix.mul_apply, Matrix.sub_apply]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : v i ≤ v r
      · rw [A.flat y i r hr]
        by_cases e : i = r
        · subst r
          rw [B.diff m hm x y h i j hd]
          rfl
        · simp [e]
      · have he : i ≠ r := by rintro rfl; omega
        simp [B.same hm h r j (by omega), he]
    have H : M x * N x - M y * N y = (M x - M y) * N x + M y * (N x - N y) := by
      rw [sub_mul,mul_sub,sub_add_sub_cancel]
    change (M x * N x - M y * N y) i j = _
    rw [H, Matrix.add_apply,e₁,e₂,mul_one,one_mul]
    simp only [P,Q,Matrix.of_apply,jump,Matrix.add_apply]
    split <;> simp

end MatrixLaw
end Jet

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable (D : Jet.Data) {k : Type} [Field k]

def height (j : D.J) : ℤ := D.ht (D.root j)

theorem ht_wt (i : D.I) : D.ht (D.a i) = (D.wt i : ℤ) := by
  exact (Int.toNat_of_nonneg (D.ht_pos_a i).le).symm

theorem pos_wt (i : D.I) : 0 < D.wt i := by
  have h := D.ht_pos_a i
  unfold wt
  omega

def coeffM {S : Type} [CommRing S] (i : D.I) (d : ℕ) : Matrix D.J D.J S :=
  let a := D.a i
  Matrix.of fun l j =>
    let v := D.root j
    match j with
    | Sum.inl q => if d = 1 ∧ D.root l = a then -(D.pairing a q : S) else 0
    | Sum.inr _ =>
      if v = -a then
        match l with
        | Sum.inl q => if d = 1 then -((a q * D.len q / D.B a a : ℤ) : S) else 0
        | Sum.inr _ => if d = 2 ∧ D.root l = a then 1 else 0
      else
        let b := ((Finset.range 3).filter (fun n => D.rt (v - (n + 1) • a))).card
        if D.root l = v + d • a then
          (if D.B a v % 2 = 0 then (1 : S) else -1) * (Nat.choose (b+d) d : S)
        else 0

theorem step_sum {S : Type} [CommRing S] (i : D.I) (t : S) (l j : D.J) :
    D.step (D.a i) t l j = (1 : Matrix D.J D.J S) l j +
      ∑ d ∈ Finset.Icc 1 3, D.coeffM i d l j * t ^ d := by
  have hI : Finset.Icc (1 : ℕ) 3 = {1,2,3} := by decide
  simp only [step,Matrix.of_apply,Matrix.one_apply]
  congr 1
  cases j with
  | inl q =>
    simp [coeffM, pairing,hI,ite_mul]
  | inr j =>
    by_cases e : D.root (.inr j) = -D.a i
    · cases l <;> simp [e,hI,coeffM,ite_mul]
    · simp [e,coeffM,ite_mul]

theorem coeff_root {S : Type} [CommRing S] (i : D.I) (d : ℕ) (l j : D.J)
    (h : D.coeffM (S := S) i d l j ≠ 0) :
    D.root l = D.root j + d • D.a i := by
  simp only [coeffM,Matrix.of_apply] at h
  cases j with
  | inl q =>
    by_cases he : d = 1 ∧ D.root l = D.a i
    · rw [he.1,he.2,one_smul,show D.root (.inl q) = 0 by rfl,zero_add]
    · simp [he] at h
  | inr j =>
    dsimp only at h
    split at h
    · rename_i e
      rw [e]
      cases l with
      | inl q =>
        by_cases hd : d = 1
        · rw [hd, one_smul, neg_add_cancel]
          rfl
        · simp [hd] at h
      | inr l =>
        by_cases hd : d = 2 ∧ D.root (.inr l) = D.a i
        · rw [hd.1,hd.2,two_smul,neg_add_cancel_left]
        · simp [hd] at h
    · by_contra hn
      exact h (ite_eq_right hn)

theorem coeff_gap {S : Type} [CommRing S] (i : D.I) (d : ℕ) (l j : D.J)
    (h : D.coeffM (S := S) i d l j ≠ 0) :
    D.height l - D.height j = (d * D.wt i : ℕ) := by
  simp only [height, D.coeff_root i d l j h, ht_add, ht_nsmul, ht_wt, Nat.cast_mul]
  omega

theorem coeff_self {S : Type} [CommRing S] (i t : D.I) (j : Fin D.r) :
    D.coeffM (S := S) t 1 (.inr (true,i)) (.inl j) =
      if t = i then -(D.pairing (D.a i) j : S) else 0 := by
  by_cases e : t = i
  · subst t
    simp [coeffM,root]
  · simp [coeffM,root,D.inj.eq_iff,Ne.symm e,e]

end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data

variable {D : Jet.Data} {k : Type} [Field k] (W : D.Spec k)
variable {S : Type} [CommRing S]

def Spec.mask (x : D.I → S) (i : D.I) : S := if i = W.q ∨ i = W.l then 0 else x i

def Spec.top (x : D.I → S) (i : D.I) : S :=
  if i = W.q ∨ i = W.l then x i ^ D.p else x i

def Spec.sel (x : D.I → S) (j i : D.I) := if i = j then x j else 0

def Spec.liftWt (i : D.I) : ℕ :=
  if i = W.q ∨ i = W.l then D.p * D.wt i else D.wt i

def Spec.ker (x : D.I → S) : Prop :=
  ∀ i, if i = W.q ∨ i = W.l then x i ^ D.p = 0 else x i = 0

def Spec.column (i : D.I) := (W.reg i).choose

def Spec.proj [Algebra k S] (M : Matrix D.J D.J S) (i : D.I) : S :=
  algebraMap k S ((-(D.pairing (D.a i) (W.column i) : k))⁻¹) *
    M (.inr (true,i)) (.inl (W.column i))

def Spec.ar [Algebra k S] (A : D.Arc k) (t : S) : Matrix D.J D.J S :=
  D.arc (A.map (fun e => (e.1,e.2.1,algebraMap k S e.2.2))) t

def Spec.prod [Algebra k S] (x : D.I → S) : Matrix D.J D.J S :=
  Spec.ar W.B (x W.l) * Spec.ar W.A (x W.q) * D.g (W.mask x)

def Spec.initial [Algebra k S] (x : D.I → S) (j : D.J) : S :=
  D.ξ j + D.lowSlot (x W.q * algebraMap k S W.u) j +
  D.highSlot (x W.l * algebraMap k S W.v) j

def Spec.orbit [Algebra k S] (x : D.I → S) : D.J → S :=
  Matrix.vecMul (W.initial x) (D.g (W.mask x))

end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable (D : Jet.Data) {k : Type} [Field k]

theorem step_flat {S : Type} [CommRing S] (i : D.I) (t : S) (l j : D.J)
    (h : D.height l ≤ D.height j) :
    D.step (D.a i) t l j = (1 : Matrix D.J D.J S) l j := by
  by_contra hn
  obtain ⟨d,hd,e⟩ := D.step_support _ _ _ _ hn
  simp only [height,e,ht_add,ht_nsmul] at h
  have hh : 0 < (d : ℤ) * D.ht (D.a i) := mul_pos (by omega) (D.ht_pos_a i)
  omega

theorem step_scale (i : D.I) (s t : k) (l j : D.J) :
    D.step (D.a i) (s ^ D.wt i * t) l j =
      s ^ (D.height l - D.height j).toNat * D.step (D.a i) t l j := by
  rw [step_sum,step_sum,mul_add,Finset.mul_sum]
  congr 1
  · by_cases e : l = j
    · simp [e]
    · simp [e]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hc : D.coeffM (S := k) i d l j = 0
  · simp [hc]
  have hm := D.coeff_gap i d l j hc
  rw [hm,Int.toNat_natCast,Nat.mul_comm d,mul_pow,pow_mul]
  ring

theorem low_step (i : D.I) (z : k) (l j : D.J) (h : D.height l - D.height j ≤ D.wt i) :
    D.step (D.a i) z l j = (1 : Matrix D.J D.J k) l j + D.coeffM i 1 l j * z := by
  rw [step_sum,Finset.sum_eq_single_of_mem 1 (by simp), pow_one]
  intro d hd hd'
  by_cases hc : D.coeffM (S := k) i d l j = 0
  · simp [hc]
  have hp := (Finset.mem_Icc.mp hd).1
  have hg := D.coeff_gap i d l j hc
  have hn : D.wt i < d * D.wt i := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) (D.pos_wt i)
  omega

theorem law_atom {w : D.I → ℕ} (hw : ∀ i, 0 < w i)
    (i q : D.I) (c : k) (e : ℕ) (he : c ≠ 0 → D.wt i = w q * e) :
    Jet.MatrixLaw w D.height
      (fun x : D.I → k => D.step (D.a i) (c * x q ^ e))
      (fun x => (if e = 1 then c * x q else 0) • D.coeffM i 1) := by
  constructor
  · intro x l j h
    exact D.step_flat _ _ _ _ h
  · intro s x l j
    have ht : c * (Jet.scale w s x q) ^ e = s ^ D.wt i * (c * x q ^ e) := by
      by_cases hc : c = 0
      · simp [hc]
      rw [Jet.scale,he hc,mul_pow,pow_mul]
      ring
    rw [ht,step_scale]
  · intro m hm x y h l j hd
    by_cases hc : c = 0
    · simp [hc,jump]
    have hwt := he hc
    have hwq := hw q
    have hi := D.pos_wt i
    have ep : 0 < e := by by_contra hn; simp [Nat.eq_zero_of_not_pos hn] at hwt; omega
    by_cases hq : w q < m
    · simp [h q hq, jump]
    have hle : w q ≤ w q * e := Nat.le_mul_of_pos_right _ ep
    rw [low_step _ _ _ _ _ (by omega), low_step _ _ _ _ _ (by omega)]
    rw [add_sub_add_left_eq_sub, Matrix.smul_apply, smul_eq_mul]
    by_cases hz : D.coeffM (S := k) i 1 l j = 0
    · simp [hz,jump]
    have hg := D.coeff_gap i 1 l j hz
    rw [one_mul] at hg
    have heq : e = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hwq
      omega
    rw [heq, jump, ite_eq_left (by omega : D.height l - D.height j = m)]
    simp only [pow_one,ite_true,Pi.sub_apply]
    ring

end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable (D : Jet.Data) {k : Type} [Field k]

def dg (x : D.I → k) : Matrix D.J D.J k := ∑ i, (x i) • D.coeffM i 1

theorem law_rg {w : D.I → ℕ} (hw : ∀ i, 0 < w i)
    (r : D.I → k) (hr : ∀ i, r i ≠ 0 → D.wt i = w i) :
    MatrixLaw w D.height (fun x => D.g (r * x)) (fun x => D.dg (r * x)) := by
  let f (i : D.I) (x : D.I → k) := (r i * x i) • D.coeffM (S := k) i 1
  have aux (is : List D.I) :
      MatrixLaw w D.height (fun x => D.product is (r * x))
        (fun x => (is.map (fun i => f i x)).sum) := by
    induction is with
    | nil => exact MatrixLaw.one w D.height
    | cons i is ih =>
      have H := D.law_atom hw i i (r i) 1 (fun h => by rw [hr i h, mul_one])
      simp only [pow_one,ite_true] at H
      simpa only [List.map_cons, List.sum_cons, product_cons, Pi.mul_apply, f] using H.mul ih
  have hs (x : D.I → k) : ((List.finRange D.n).map (fun i => f i x)).sum = D.dg (r*x) := by
    rw [← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
    rfl
  simpa only [hs, ← g_product] using aux (List.finRange D.n)

theorem law_g :
    MatrixLaw D.wt D.height (D.g (S := k)) (D.dg (k := k)) := by
  simpa only [one_mul] using D.law_rg D.pos_wt (1 : D.I → k) (fun _ _ => rfl)

theorem dg_c (x : D.I → k) (i : D.I) (j : Fin D.r) :
    D.dg x (.inr (true,i)) (.inl j) = x i * -(D.pairing (D.a i) j : k) := by
  simp [dg,Matrix.sum_apply,Matrix.smul_apply,coeff_self,mul_ite]

def dArc (A : D.Arc k) (z : k) : Matrix D.J D.J k :=
  (A.map (fun e =>
    (if e.2.1 = 1 then e.2.2 * z else 0) • D.coeffM (S := k) e.1 1)).sum

theorem law_arc (A : D.Arc k) (q : D.I)
    (h : ∀ e ∈ A, D.wt e.1 = D.wt q * e.2.1) :
    MatrixLaw D.wt D.height (fun x => D.arc A (x q)) (fun x => D.dArc A (x q)) := by
  induction A with
  | nil => exact MatrixLaw.one D.wt D.height
  | cons e A ih =>
    have H := D.law_atom D.pos_wt e.1 q e.2.2 e.2.1 (fun _ => h e (List.mem_cons_self ..))
    have J := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simpa only [arc,dArc,List.map_cons,List.prod_cons,List.sum_cons] using H.mul J

theorem dArc_c (A : D.Arc k) (z : k) (i : D.I) (j : Fin D.r) :
    D.dArc A z (.inr (true,i)) (.inl j) =
      D.arcLin A i * z * -(D.pairing (D.a i) j : k) := by
  induction A with
  | nil => simp [dArc,arcLin]
  | cons e A ih =>
    unfold dArc arcLin at *
    simp only [List.map_cons,List.sum_cons,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,coeff_self,ih,add_mul]
    by_cases h : e.1 = i <;> by_cases h' : e.2.1 = 1 <;> simp [h,h']

theorem arcLin_zero (A : D.Arc k) {n : ℕ}
    (h : ∀ e ∈ A, D.wt e.1 = n * e.2.1)
    {i : D.I} (hi : D.wt i ≠ n) : D.arcLin A i = 0 := by
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  refine ite_eq_right ?_
  rintro ⟨eq,h1⟩
  apply hi
  rw [← eq, h e he, h1,mul_one]

end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data.Spec
variable {D : Jet.Data} {k : Type} [Field k] (W : D.Spec k)

theorem p_cases : D.p = 2 ∨ D.p = 3 := by
  have h := D.cases
  omega

theorem hp (D : Jet.Data) : 0 < D.p := by
  have h := D.cases
  omega

theorem q_ne_l (h : D.r = 8) : W.q ≠ W.l := by
  intro e
  have hl := W.wl
  rw [ite_eq_left h,← e,W.wq] at hl
  have := D.cases
  omega

theorem l_eq_q (h : D.r ≠ 8) : W.l = W.q := by simpa only [ite_eq_right h] using W.wl

theorem wl10 (h : D.r = 8) : D.wt W.l = 10 := by simpa only [ite_eq_left h] using W.wl

theorem Bl_nil (h : D.r ≠ 8) : W.B = [] := by simpa only [ite_eq_right h] using W.Bl

theorem Awt : ∀ e ∈ W.A, D.wt e.1 = D.wt W.q * e.2.1 := by
  rw [W.wq]
  exact fun e he => (W.Aw e he).1

theorem Bwt : ∀ e ∈ W.B, D.wt e.1 = D.wt W.l * e.2.1 := by
  by_cases h : D.r = 8
  · rw [W.wl10 h]
    exact W.Bw
  · simp [W.Bl_nil h]

theorem A0 {i : D.I} (hi : D.wt i ≠ D.wt W.q) : D.arcLin W.A i = 0 :=
  D.arcLin_zero _ W.Awt hi

theorem B0 {i : D.I} (hi : D.wt i ≠ D.wt W.l) : D.arcLin W.B i = 0 :=
  D.arcLin_zero _ W.Bwt hi

theorem A_l (hr : D.r = 8) : D.arcLin W.A W.l = 0 := by
  apply W.A0
  rw [W.wq, W.wl10 hr]
  have := D.cases
  omega

theorem B_q : D.arcLin W.B W.q = 0 := by
  apply D.arcLin_zero _ W.Bw
  rw [W.wq]
  have := D.cases
  omega

def shear (x : D.I → k) (i : D.I) :=
  D.arcLin W.A i * x W.q + D.arcLin W.B i * x W.l + W.mask x i

theorem shear_q (x : D.I → k) : W.shear x W.q = x W.q := by
  simp [shear,W.Aq,W.B_q,mask]

theorem shear_l (x : D.I → k) : W.shear x W.l = x W.l := by
  by_cases h : D.r = 8
  · have hbl : D.arcLin W.B W.l = 1 := by simpa only [ite_eq_left h] using W.Bl
    simp [shear,W.A_l h,hbl,mask]
  · rw [W.l_eq_q h,W.shear_q]

def un : (D.I → k) →ₗ[k] (D.I → k) where
  toFun x i := if i = W.q ∨ i = W.l then x i
    else x i - (D.arcLin W.A i * x W.q + D.arcLin W.B i * x W.l)
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' := by
    intro c x
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply,smul_eq_mul]
    split <;> ring

theorem un_apply (x : D.I → k) (i : D.I) :
    W.un x i = if i = W.q ∨ i = W.l then x i
      else x i - (D.arcLin W.A i * x W.q + D.arcLin W.B i * x W.l) := rfl

theorem un_inj : Function.Injective W.un := by
  intro x y h
  have hq := congrFun h W.q
  have hl := congrFun h W.l
  simp only [un_apply,or_true,true_or,ite_true] at hq hl
  funext i
  have he := congrFun h i
  simp only [un_apply,hq,hl] at he
  split at he
  · exact he
  · exact sub_left_inj.mp he

theorem un_shear (x : D.I → k) : W.un (W.shear x) = x := by
  funext i
  rw [un_apply]
  split
  · next h =>
    rcases h with e|e
    · rw [e,W.shear_q]
    · rw [e,W.shear_l]
  · next h =>
    rw [W.shear_q,W.shear_l,shear,mask,ite_eq_right h,add_sub_cancel_left]

theorem un_dep {m : ℕ} {x y : D.I → k} (h : ∀ i, D.wt i ≤ m → x i = y i)
    (i : D.I) (hi : D.wt i ≤ m) : W.un x i = W.un y i := by
  have ha : D.arcLin W.A i * x W.q = D.arcLin W.A i * y W.q := by
    by_cases e : D.wt i = D.wt W.q
    · rw [h _ (e ▸ hi)]
    · simp [W.A0 e]
  have hb : D.arcLin W.B i * x W.l = D.arcLin W.B i * y W.l := by
    by_cases e : D.wt i = D.wt W.l
    · rw [h _ (e ▸ hi)]
    · simp [W.B0 e]
  rw [un_apply, un_apply, ha,hb,h _ hi]

end Jet.Data.Spec

end
end

section

/-!
Every coefficient of the step, the two distinguished arcs and the
coordinate projection commutes with change of the test algebra.
-/
noncomputable section
open scoped Classical
namespace Jet.Data

variable {k S T : Type} [Field k] [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
variable (D : Jet.Data) (φ : S →ₐ[k] T)

theorem map_step (a : D.V) (t : S) :
    φ.mapMatrix (D.step a t) = D.step a (φ t) := by
  ext l j
  cases j <;> cases l <;> simp [step, apply_ite φ, map_sum]

theorem map_g (x : D.I → S) :
    φ.mapMatrix (D.g x) = D.g (fun i => φ (x i)) := by
  simp only [g, map_list_prod, List.map_ofFn, Function.comp_def, D.map_step]

theorem map_ar (A : D.Arc k) (t : S) :
    φ.mapMatrix (Spec.ar A t) = Spec.ar A (φ t) := by
  simp only [Spec.ar, arc, map_list_prod, List.map_map, Function.comp_def,
    D.map_step, map_mul, map_pow, AlgHom.commutes]

theorem map_vecMul (v : D.J → S) (M : Matrix D.J D.J S) :
    (fun j => φ (Matrix.vecMul v M j)) = Matrix.vecMul (fun j => φ (v j)) (φ.mapMatrix M) :=
  funext (φ.toRingHom.map_vecMul M v)

theorem map_ξ : (fun j => φ (D.ξ j)) = D.ξ := by
  funext j
  simp [ξ, apply_ite φ]

theorem map_F (x : D.I → S) : (fun j => φ (D.F x j)) = D.F (fun i => φ (x i)) := by
  rw [F, F, D.map_vecMul, D.map_ξ, D.map_g]

variable {D} (W : D.Spec k)

theorem Spec.map_mask (x : D.I → S) : (fun i => φ (W.mask x i)) = W.mask (fun i => φ (x i)) := by
  funext i
  simp [mask, apply_ite φ]

theorem Spec.map_top (x : D.I → S) : (fun i => φ (W.top x i)) = W.top (fun i => φ (x i)) := by
  funext i
  simp [top, apply_ite φ]

theorem Spec.map_proj (M : Matrix D.J D.J S) :
    (fun i => φ (W.proj M i)) = W.proj (φ.mapMatrix M) := by
  funext i
  simp [proj, AlgHom.commutes]

theorem Spec.map_prod (x : D.I → S) :
    φ.mapMatrix (W.prod x) = W.prod (fun i => φ (x i)) := by
  rw [prod, prod, map_mul, map_mul, D.map_ar, D.map_ar, D.map_g, W.map_mask]

theorem Spec.map_initial (x : D.I → S) :
    (fun j => φ (W.initial x j)) = W.initial (fun i => φ (x i)) := by
  funext j
  simp [initial, ξ, lowSlot, highSlot, apply_ite φ, AlgHom.commutes]

theorem Spec.map_orbit (x : D.I → S) :
    (fun j => φ (W.orbit x j)) = W.orbit (fun i => φ (x i)) := by
  rw [orbit, orbit, D.map_vecMul, W.map_initial, D.map_g, W.map_mask]

end Jet.Data

end
end

section

/-! Substituting the independent variables yields the coordinate polynomials. -/
noncomputable section
open scoped Classical
namespace Jet

open MvPolynomial
variable {k S I J L : Type} [Field k] [CommRing S] [Algebra k S]

theorem onAlg_apply (P : J → MvPolynomial I k) (x : I → S) :
    onAlg P x = fun j => (aeval x : MvPolynomial I k →ₐ[k] S) (P j) := rfl

theorem onAlg_X (x : I → S) : onAlg (X : I → MvPolynomial I k) x = x :=
  funext (aeval_X x)

theorem onAlg_comp (P : L → MvPolynomial J k) (Q : J → MvPolynomial I k) (x : I → S) :
    onAlg (onAlg P Q) x = onAlg P (onAlg Q x) :=
  onAlg_map P (aeval x : MvPolynomial I k →ₐ[k] S) Q

namespace Data
variable {D : Jet.Data} (W : D.Spec k)

theorem Spec.regular_g : Jet.Regular (fun x : D.I → k => W.proj (D.g x)) := by
  refine ⟨W.proj (D.g MvPolynomial.X), fun x => ?_⟩
  rw [onAlg_apply, W.map_proj, D.map_g]
  simp only [aeval_X]

theorem Spec.regular_prod : Jet.Regular (fun x : D.I → k => W.proj (W.prod x)) := by
  refine ⟨W.proj (W.prod MvPolynomial.X), fun x => ?_⟩
  rw [onAlg_apply, W.map_proj, W.map_prod]
  simp only [aeval_X]

theorem Spec.regular_orbit : Jet.Regular (W.orbit (S := k)) := by
  refine ⟨W.orbit MvPolynomial.X, fun x => ?_⟩
  rw [onAlg_apply, W.map_orbit]
  simp only [aeval_X]

end Data
end Jet

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data.Spec
variable {D : Jet.Data} {k : Type} [Field k] (W : D.Spec k)

theorem mask_zero {S : Type} [CommRing S] : W.mask (0 : D.I → S) = 0 := by
  ext i
  simp [mask]

theorem mask_mask {S : Type} [CommRing S] (x : D.I → S) : W.mask (W.mask x) = W.mask x := by
  ext i
  simp only [mask]
  split <;> rfl

theorem mask_q {S : Type} [CommRing S] (x : D.I → S) : W.mask x W.q = 0 := by simp [mask]

theorem mask_l {S : Type} [CommRing S] (x : D.I → S) : W.mask x W.l = 0 := by simp [mask]

theorem ar_k (A : D.Arc k) (z : k) : Spec.ar A z = D.arc A z := by
  simp [ar]

theorem law_mask {w : D.I → ℕ} (hw : ∀ i, 0 < w i)
    (h : ∀ i : D.I, ¬ (i = W.q ∨ i = W.l) → D.wt i = w i) :
    MatrixLaw w D.height (fun x : D.I → k => D.g (W.mask x)) (fun x => D.dg (W.mask x)) := by
  let r : D.I → k := fun i => if i = W.q ∨ i = W.l then 0 else 1
  have hm (x : D.I → k) : r * x = W.mask x := by
    funext i
    simp [r,mask,ite_mul]
  have hr : ∀ i, r i ≠ 0 → D.wt i = w i := by
    intro i hi
    exact h i (fun e => hi (ite_eq_left e))
  simpa only [hm] using D.law_rg hw r hr

def dprod (x : D.I → k) :=
  D.dArc W.B (x W.l) + D.dArc W.A (x W.q) + D.dg (W.mask x)

theorem law_prod : MatrixLaw D.wt D.height (W.prod (S := k)) W.dprod := by
  have h₁ := D.law_arc W.B W.l W.Bwt
  have h₂ := D.law_arc W.A W.q W.Awt
  have h₃ := W.law_mask D.pos_wt (fun _ _ => rfl)
  unfold prod dprod
  simp only [ar_k]
  exact (h₁.mul h₂).mul h₃

theorem dprod_c (x : D.I → k) (i : D.I) (j : Fin D.r) :
    W.dprod x (.inr (true,i)) (.inl j) = W.shear x i * -(D.pairing (D.a i) j : k) := by
  simp only [dprod,Matrix.add_apply,dArc_c,dg_c,shear]
  ring

theorem recover_entry {M T : (D.I → k) → Matrix D.J D.J k} {L : (D.I → k) → D.I → k}
    (h : MatrixLaw D.wt D.height M T)
    (ht : ∀ (x : D.I → k) (i : D.I) (j : Fin D.r),
      T x (.inr (true,i)) (.inl j) = L x i * -(D.pairing (D.a i) j : k))
    (m : ℕ) (hm : 0 < m) (x y : D.I → k) (e : Below D.wt m x y) (i : D.I)
    (hi : D.wt i = m) :
    W.proj (M x) i - W.proj (M y) i = L (x-y) i := by
  have hh (j : Fin D.r) :
      D.height (.inr (true,i)) - D.height (.inl j) = m := by
    have h0 : D.ht 0 = 0 := by simp [Data.ht]
    change D.ht (D.a i) - D.ht 0 = _
    rw [D.ht_wt,hi,h0,sub_zero]
  have hz : (-(D.pairing (D.a i) (W.column i) : k)) ≠ 0 :=
    neg_ne_zero.mpr (W.reg i).choose_spec
  rw [proj,proj,← mul_sub,h.diff m hm x y e _ _ (hh _).le, jump, ite_eq_left (hh _),ht]
  change (-(D.pairing (D.a i) (W.column i) : k))⁻¹ * (L (x-y) i *
    -(D.pairing (D.a i) (W.column i) : k)) = _
  rw [mul_comm (L _ _), ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

theorem diag_g : Diagonal D.wt (fun x : D.I → k => W.proj (D.g x)) := by
  intro m hm x y e i hi
  exact W.recover_entry D.law_g (L := id) D.dg_c (D.wt i) (D.pos_wt i) x y
    (fun j hj => e j (hj.trans_le hi)) i rfl

theorem diag_prod : Diagonal D.wt (fun x : D.I → k => W.un (W.proj (W.prod x))) := by
  intro m hm x y e i hi
  have hw (j : D.I) (hj : D.wt j ≤ m) :
      (W.proj (W.prod x) - W.proj (W.prod y)) j = W.shear (x-y) j :=
    W.recover_entry W.law_prod W.dprod_c (D.wt j) (D.pos_wt j) x y
      (fun l hl => e l (hl.trans_le hj)) j rfl
  have eq := W.un_dep hw i hi
  rw [W.un_shear,map_sub] at eq
  exact eq

end Jet.Data.Spec

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable {D : Jet.Data} {k : Type} [Field k] (W : D.Spec k)

structure Param where
  C : D.I → MvPolynomial D.I k
  P : D.I → MvPolynomial D.I k
  L : D.I → MvPolynomial D.I k
  CP : ∀ x : D.I → k, onAlg C (onAlg P x) = x
  PC : ∀ x : D.I → k, onAlg P (onAlg C x) = x
  Pg : ∀ x : D.I → k, D.g (onAlg P x) = W.prod x
  Lg : ∀ x : D.I → k, onAlg L (W.proj (D.g x)) = x

theorem arc_upper (A : D.Arc k) (z : k) : D.arc A z ∈ D.upper := by
  apply D.upper.list_prod_mem
  intro b hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
  exact Submonoid.subset_closure ⟨D.a e.1,D.a_rt _,D.ht_pos_a _,_,rfl⟩

theorem Spec.prod_upper (x : D.I → k) : W.prod x ∈ D.upper := by
  rw [prod, ar_k, ar_k]
  exact D.upper.mul_mem (D.upper.mul_mem (arc_upper _ _) (arc_upper _ _)) (Word.g_upper D _)

theorem Spec.hasParam (H : D.WordLaws k) : Nonempty (Param W) := by
  obtain ⟨G,hG,gL,gR⟩ := W.diag_g.inverse D.pos_wt W.regular_g
  obtain ⟨U,hU,uL,uR⟩ := W.diag_prod.inverse D.pos_wt
    ((Regular.linear W.un).comp W.regular_prod)
  obtain ⟨C,hC⟩ := hU.comp ((Regular.linear W.un).comp W.regular_g)
  obtain ⟨P,hP⟩ := hG.comp W.regular_prod
  obtain ⟨L,hL⟩ := hG
  change ∀ x, onAlg C x = U (W.un (W.proj (D.g x))) at hC
  change ∀ x, onAlg P x = G (W.proj (W.prod x)) at hP
  have gg (x : D.I → k) : W.proj (D.g (G x)) = x := gR x
  have uu (x : D.I → k) : W.un (W.proj (W.prod (U x))) = x := uR x
  refine ⟨⟨C,P,L,?_,?_,?_,?_⟩⟩
  · intro x
    rw [hC,hP,gg]
    exact uL x
  · intro x
    rw [hP,hC]
    have hh := W.un_inj (uu (W.un (W.proj (D.g x))))
    rw [hh]
    exact gL x
  · intro x
    obtain ⟨y,hy⟩ := D.collect H _ (W.prod_upper x)
    rw [hP,← hy]
    exact congrArg D.g (gL y)
  · intro x
    rw [hL]
    exact gL x

include W in
theorem Spec.g_injective : Function.Injective (D.g (S := k)) := by
  intro x y eq
  exact W.diag_g.inj D.pos_wt (congrArg W.proj eq)

theorem Spec.arc_zero (A : D.Arc k) (q : D.I) (h : ∀ e ∈ A, D.wt e.1 = D.wt q * e.2.1) :
    D.arc A 0 = 1 := by
  apply List.prod_eq_one
  intro t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  have hn : e.2.1 ≠ 0 := by
    intro hz
    have hw := h e he
    rw [hz,mul_zero] at hw
    exact (D.pos_wt e.1).ne' hw
  rw [zero_pow hn,mul_zero,D.step_zero]

theorem Spec.prod_mask (x : D.I → k) : W.prod (W.mask x) = D.g (W.mask x) := by
  rw [prod,ar_k,ar_k,W.mask_l,W.mask_q,W.mask_mask,arc_zero W.B W.l W.Bwt,
    arc_zero W.A W.q W.Awt,one_mul,one_mul]

namespace Param
variable {W} (P : Param W)

theorem mask (x : D.I → k) : onAlg P.P (W.mask x) = W.mask x := by
  apply W.g_injective
  rw [P.Pg, W.prod_mask]

theorem homogeneous (s : k) (x : D.I → k) :
    onAlg P.P (scale D.wt s x) = scale D.wt s (onAlg P.P x) := by
  apply W.g_injective
  rw [P.Pg]
  ext i j
  rw [W.law_prod.grade, D.law_g.grade, P.Pg]

end Param
end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable {D : Jet.Data} {k : Type} [Field k]

def stays (M : Matrix D.J D.J k) : Prop :=
  ∀ l j, D.lev (D.root j) → M l j ≠ 0 → D.lev (D.root l)

theorem stays_one : stays (1 : Matrix D.J D.J k) := by
  intro l j h e
  by_cases eq : l = j
  · exact eq.symm ▸ h
  · simp [eq] at e

theorem stays_mul {A B : Matrix D.J D.J k} (a : stays A) (b : stays B) : stays (A*B) := by
  intro l j h e
  rw [Matrix.mul_apply] at e
  obtain ⟨i,_,en⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp en
  exact a l i (b i j h hr) hl

theorem stays_list (L : List (Matrix D.J D.J k)) (h : ∀ t ∈ L, stays t) : stays L.prod := by
  induction L with
  | nil => exact stays_one
  | cons t L ih =>
    rw [List.prod_cons]
    exact stays_mul (h _ (List.mem_cons_self ..)) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem stays_step (a : D.V) (ha : D.lev a) (t : k) : stays (D.step a t) := by
  intro l j h e
  by_cases he : D.step a t l j = (1 : Matrix D.J D.J k) l j
  · exact stays_one l j h (he ▸ e)
  obtain ⟨d,_,eq⟩ := D.step_support a t l j he
  rw [eq]
  intro i hi
  simp only [Pi.add_apply, Pi.smul_apply,h i hi,ha i hi,smul_zero,zero_add]

theorem stays_g (x : D.I → k) (h : ∀ i, ¬D.lev (D.a i) → x i = 0) : stays (D.g x) := by
  apply stays_list
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  by_cases he : D.lev (D.a i)
  · exact stays_step _ he _
  · rw [h i he,D.step_zero]
    exact stays_one

namespace Spec
variable (W : D.Spec k)

theorem proj_off {M : Matrix D.J D.J k} (h : stays M) (i : D.I) (hi : ¬D.lev (D.a i)) :
    W.proj M i = 0 := by
  have hz : M (.inr (true,i)) (.inl (W.column i)) = 0 := by
    by_contra hn
    exact hi (h _ _ (fun _ _ => rfl) hn)
  rw [proj,hz,mul_zero]

include W in
theorem stays_coords (x : D.I → k) (h : stays (D.g x)) :
    ∀ i, ¬D.lev (D.a i) → x i = 0 := by
  let y := fun i : D.I => if D.lev (D.a i) then x i else 0
  have hy : stays (D.g y) := stays_g y (fun i hi => ite_eq_right hi)
  have hx (n : ℕ) : Below D.wt n x y := by
    induction n with
    | zero => exact fun _ e => False.elim (by omega)
    | succ n ih =>
      intro i hi
      by_cases he : D.lev (D.a i)
      · exact (ite_eq_left he).symm
      have hp := D.pos_wt i
      have H : W.proj (D.g x) i - W.proj (D.g y) i = x i - y i :=
        W.diag_g n (by omega) x y ih i (by omega)
      rw [W.proj_off h i he,W.proj_off hy i he,sub_zero] at H
      exact sub_eq_zero.mp H.symm
  intro i hi
  exact (hx (D.wt i+1) i (by omega)).trans (ite_eq_right hi)

theorem onmask (x : D.I → k) {i : D.I} (hi : i = W.q ∨ i = W.l) :
    W.mask (Spec.sel x i) = 0 := by
  funext t
  by_cases e : t = i
  · rw [e,mask,ite_eq_left hi]
    rfl
  · simp [mask,sel,e]

theorem prod_q (x : D.I → k) :
    W.prod (Spec.sel x W.q) = D.arc W.A (x W.q) := by
  rw [prod,ar_k,ar_k,W.onmask x (Or.inl rfl),D.g_zero,mul_one]
  have h : D.arc W.B (Spec.sel x W.q W.l) = 1 := by
    by_cases hr : D.r = 8
    · rw [sel,ite_eq_right (Ne.symm (W.q_ne_l hr)),arc_zero _ _ W.Bwt]
    · simp [W.Bl_nil hr,arc]
  rw [h,one_mul,sel,ite_eq_left rfl]

theorem prod_l (hr : D.r = 8) (x : D.I → k) :
    W.prod (Spec.sel x W.l) = D.arc W.B (x W.l) := by
  rw [prod,ar_k,ar_k,W.onmask x (Or.inr rfl),D.g_zero,mul_one,
    sel,ite_eq_left rfl,sel,ite_eq_right (W.q_ne_l hr),arc_zero _ _ W.Awt,mul_one]

end Spec

namespace Param
variable {W : D.Spec k} (P : Param W)

theorem levi (x : D.I → k) :
    ∀ i, ¬D.lev (D.a i) → onAlg P.P (Spec.sel x W.q) i = 0 := by
  apply W.stays_coords
  rw [P.Pg,W.prod_q]
  apply stays_list
  intro t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  exact stays_step _ (W.Aw e he).2 _

theorem factor (x : D.I → k) :
    D.g (onAlg P.P x) =
      (if D.r = 8 then D.g (onAlg P.P (Spec.sel x W.l)) else 1) *
      D.g (onAlg P.P (Spec.sel x W.q)) * D.g (onAlg P.P (W.mask x)) := by
  rw [P.Pg,P.Pg, P.Pg,W.prod_q,P.mask]
  by_cases hr : D.r = 8
  · rw [ite_eq_left hr,W.prod_l hr,Spec.prod,Spec.ar_k,Spec.ar_k]
  · rw [ite_eq_right hr,Spec.prod,Spec.ar_k,Spec.ar_k,W.Bl_nil hr]
    simp [arc]

end Param
end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable {D : Jet.Data} {k : Type} [Field k] (W : D.Spec k)

include W in
theorem Spec.min_height (j : D.J) : -29 ≤ D.height j := by
  rcases j with j | ⟨b,j⟩
  · change -29 ≤ D.ht 0
    simp [ht]
  · have hj := W.bottom j
    cases b
    · change -29 ≤ D.ht (-D.a j)
      rw [ht_neg,ht_wt]
      omega
    · change -29 ≤ D.ht (D.a j)
      have := D.ht_pos_a j
      omega

theorem Spec.high_fixed (x : D.I → k) (v : k) :
    Matrix.vecMul (D.highSlot v) (D.arc W.A (x W.q)) = D.highSlot v := by
  calc
    _ = Matrix.vecMul (D.highSlot v) 1 := by
      funext j
      simp only [Matrix.vecMul, dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : D.height i = -29
      · have he := (D.law_arc W.A W.q W.Awt).flat x i j (by rw [hi]; exact W.min_height j)
        rw [he]
      · simp [highSlot, height] at hi ⊢
        simp [hi]
    _ = _ := Matrix.vecMul_one _

theorem Spec.top_q (x : D.I → k) : W.top x W.q = x W.q ^ D.p := by simp [top]

theorem Spec.top_l (x : D.I → k) : W.top x W.l = x W.l ^ D.p := by simp [top]

theorem Spec.mask_top (x : D.I → k) : W.mask (W.top x) = W.mask x := by
  funext i
  simp only [mask,top]
  split <;> rfl

theorem Spec.surj_top [IsAlgClosed k] : Function.Surjective (W.top (S := k)) := by
  intro y
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (y i) (hp D)
  refine ⟨fun i => if i = W.q ∨ i = W.l then z i else y i, ?_⟩
  funext i
  simp only [top]
  split <;> simp [*]

theorem Spec.initial_eq (x : D.I → k) : W.initial x =
    D.ξ + D.lowSlot (x W.q * W.u) + D.highSlot (x W.l * W.v) := rfl

theorem Spec.acts (x : D.I → k) :
    Matrix.vecMul D.ξ (W.prod x) = W.orbit (W.top x) := by
  rw [prod,ar_k,ar_k,← Matrix.vecMul_vecMul,← Matrix.vecMul_vecMul,orbit,
    W.initial_eq, W.top_q,W.top_l,W.mask_top]
  have hB : Matrix.vecMul D.ξ (D.arc W.B (x W.l)) = D.ξ + D.highSlot (x W.l ^ D.p * W.v) :=
    funext (W.actB _)
  have hA : Matrix.vecMul D.ξ (D.arc W.A (x W.q)) = D.ξ + D.lowSlot (x W.q ^ D.p * W.u) :=
    funext (W.actA _)
  rw [hB,Matrix.add_vecMul,hA, W.high_fixed x]

theorem Spec.orbit_zero : W.orbit (0 : D.I → k) = D.ξ := by
  rw [orbit,W.mask_zero,D.g_zero,Matrix.vecMul_one]
  funext j
  simp [initial,lowSlot,highSlot]

namespace Param
variable {W} (P : Param W)

theorem F_eq (x : D.I → k) : D.F (onAlg P.P x) = W.orbit (W.top x) := by
  rw [F,P.Pg,W.acts]

include P in
theorem range_orbit [IsAlgClosed k] (H : D.WordLaws k) :
    Set.range (W.orbit (S := k)) = D.X := by
  rw [← D.range_F_eq_X H (D.collect H)]
  ext f
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := W.surj_top x
    exact ⟨_,P.F_eq y⟩
  · rintro ⟨x,rfl⟩
    refine ⟨W.top (onAlg P.C x),?_⟩
    rw [← P.F_eq,P.PC]

end Param
end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable (D : Jet.Data) {k : Type} [Field k]

theorem simple_column (v : D.V) (h : D.rt v) (hv : D.ht v = 1) :
    ∃ j : D.J, D.root j = v ∧ ∀ l, D.root l = v → l = j := by
  obtain ⟨i,e⟩ := D.rt_exists h
  refine ⟨.inr i,e,?_⟩
  rintro (q | l) he
  · change (0 : D.V) = v at he
    simp [← he,ht] at hv
  · exact congrArg Sum.inr (D.root_inr_injective (he.trans e.symm))

theorem xi_coeff (i : D.I) (j : D.J) :
    Matrix.vecMul (D.ξ (S := k)) (D.coeffM i 1) j = D.tangent i j := by
  let u := D.root j + D.a i
  have van (l : D.J) (h : D.root l ≠ u) : D.coeffM (S := k) i 1 l j = 0 := by
    by_contra e
    exact h (by simpa only [u,one_smul] using D.coeff_root i 1 l j e)
  rw [Matrix.vecMul,dotProduct]
  by_cases he : D.rt u ∧ D.ht u = 1
  · obtain ⟨l,hl,h⟩ := D.simple_column u he.1 he.2
    rw [Finset.sum_eq_single l]
    · have hxi : D.ξ (S := k) l = 1 := ite_eq_left (hl ▸ he.2)
      rw [hxi,one_mul]
      dsimp only [u] at hl he
      cases j with
      | inl q =>
        have hz : D.root (.inl q) = 0 := rfl
        rw [hz,zero_add] at hl he
        simp [coeffM,tangent,hl,he.2]
      | inr a =>
        have hn : D.root (.inr a) ≠ -D.a i := by
          intro hn
          have ht := he.2
          rw [hn, neg_add_cancel] at ht
          simp [Data.ht] at ht
        simp [coeffM,tangent,hn,hl,he]
    · intro t _ ht
      rw [van _ (mt (h t) ht),mul_zero]
    · simp
  · have h0 : ∀ l, D.ξ (S := k) l * D.coeffM i 1 l j = 0 := by
      intro l
      by_cases hl : D.root l = u
      · have hn : D.ht (D.root l) ≠ 1 := by
          intro hh
          apply he
          rw [← hl]
          refine ⟨?_,hh⟩
          cases l with
          | inl q => simp [root,ht] at hh
          | inr t => exact D.rt_root t
        rw [ξ,ite_eq_right hn,zero_mul]
      · rw [van _ hl,mul_zero]
    rw [Finset.sum_eq_zero (fun l _ => h0 l)]
    dsimp only [u] at he
    cases j with
    | inl q =>
      rw [show D.root (.inl q) = 0 by rfl,zero_add] at he
      simp [tangent, show D.ht (D.a i) ≠ 1 from fun hh => he ⟨D.a_rt i,hh⟩]
    | inr a => simp [tangent,he]

theorem xi_dg (x : D.I → k) (j : D.J) :
    Matrix.vecMul D.ξ (D.dg x) j = ∑ i, x i * D.tangent i j := by
  simp only [dg, Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← D.xi_coeff i j, Matrix.vecMul,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem tan_support (i : D.I) (j : D.J) (h : D.tangent (k := k) i j ≠ 0) :
    1 - D.height j = (D.wt i : ℤ) := by
  rw [← D.xi_coeff,Matrix.vecMul,dotProduct] at h
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hl
  have hh : D.height l = 1 := by
    by_contra hn
    exact ha (ite_eq_right hn)
  have hg := D.coeff_gap _ _ _ _ hb
  rwa [one_mul,hh] at hg

end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet

variable {I J k : Type} [Field k]

def multiply [Fintype I] (A : I → J → k) : (I → k) →ₗ[k] (J → k) where
  toFun x j := ∑ i, x i * A i j
  map_add' := by intro x y; funext j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intro c x; funext j; simp [Finset.mul_sum,mul_assoc]

theorem multiply_apply [Fintype I] (A : I → J → k) (x : I → k) (j : J) :
    multiply A x j = ∑ i, x i * A i j := rfl

def HomBands (w : I → ℕ) (d : J → ℤ) (A : I → J → k) :=
  ∀ i j, A i j ≠ 0 → d j = w i

namespace Data
variable {D : Jet.Data}

def deg (D : Jet.Data) (j : D.J) := 1 - D.height j

structure RowLaw (w : D.I → ℕ) (F T : (D.I → k) → D.J → k) : Prop where
  flat : ∀ x j, 1 ≤ D.height j → F x j = D.ξ j
  grade : ∀ s x j, F (scale w s x) j = s ^ (D.deg j).toNat * F x j
  diff : ∀ (m : ℕ), 0 < m → ∀ x y, Below w m x y →
    ∀ j, D.deg j ≤ m → F x j - F y j = jump m (D.deg j) (T (x-y) j)

theorem law_linear {w : D.I → ℕ} (hw : ∀ i, 0 < w i) (A : D.I → D.J → k)
    (h : HomBands w D.deg A) :
    RowLaw (D := D) w (fun x => D.ξ + multiply A x) (fun x => multiply A x) := by
  constructor
  · intro x j hj
    simp only [Pi.add_apply,multiply_apply,add_eq_left]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : A i j = 0
    · simp [hi]
    have he := h i j hi
    have hp := hw i
    unfold deg at he
    omega
  · intro s x j
    simp only [Pi.add_apply, multiply_apply,mul_add,Finset.mul_sum]
    congr 1
    · by_cases hj : D.height j = 1
      · simp [deg,hj]
      · have hx : D.ξ (S := k) j = 0 := ite_eq_right hj
        simp [hx]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : A i j = 0
    · simp [hi]
    rw [h i j hi, Int.toNat_natCast, scale, mul_assoc]
  · intro m hm x y hb j hd
    simp only [Pi.add_apply, add_sub_add_left_eq_sub, map_sub, Pi.sub_apply]
    by_cases hj : D.deg j = m
    · simp [jump,hj]
    rw [jump,ite_eq_right hj,sub_eq_zero,multiply_apply,multiply_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : A i j = 0
    · simp [hi]
    have he := h i j hi
    rw [hb i (by omega)]

theorem RowLaw.mul {w : D.I → ℕ} {F T : (D.I → k) → D.J → k}
    {M U : (D.I → k) → Matrix D.J D.J k}
    (A : RowLaw (D := D) w F T) (B : MatrixLaw w D.height M U) :
    RowLaw (D := D) w (fun x => Matrix.vecMul (F x) (M x))
      (fun x => T x + Matrix.vecMul D.ξ (U x)) := by
  have hf (x : D.I → k) (i : D.J) (h : 1 < D.height i) : F x i = 0 := by
    rw [A.flat x i h.le]
    exact ite_eq_right h.ne'
  constructor
  · intro x j hj
    calc
      _ = Matrix.vecMul (F x) 1 j := by
        simp only [Matrix.vecMul, dotProduct]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : D.height i ≤ D.height j
        · rw [B.flat x i j h]
        · rw [hf _ _ (by omega),zero_mul,zero_mul]
      _ = D.ξ j := by rw [Matrix.vecMul_one,A.flat x j hj]
  · intro s x j
    simp only [Matrix.vecMul,dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [A.grade,B.grade]
    by_cases hi : 1 < D.height i
    · simp [hf x i hi]
    by_cases hij : D.height i < D.height j
    · simp [B.van x i j hij]
    have e : (D.deg j).toNat = (D.deg i).toNat + (D.height i - D.height j).toNat := by
      unfold deg
      omega
    rw [e,pow_add]
    ring
  · intro m hm x y h j hj
    have e₁ : Matrix.vecMul (F x - F y) (M x) j = (F x - F y) j := by
      calc
        _ = Matrix.vecMul (F x - F y) 1 j := by
          simp only [Matrix.vecMul,dotProduct]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : D.height i ≤ D.height j
          · rw [B.flat x i j hi]
          · have hd : D.deg i < m := by unfold deg at *; omega
            rw [Pi.sub_apply,A.diff m hm x y h i hd.le, jump,ite_eq_right hd.ne,zero_mul,zero_mul]
        _ = _ := by rw [Matrix.vecMul_one]
    have e₂ : Matrix.vecMul (F y) (M x - M y) j =
        jump m (D.deg j) (Matrix.vecMul D.ξ (U (x-y)) j) := by
      let V := if D.deg j = m then U (x-y) else 0
      calc
        _ = Matrix.vecMul D.ξ V j := by
          simp only [Matrix.vecMul,dotProduct,Matrix.sub_apply]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : D.height i = 1
          · have he : D.height i - D.height j = D.deg j := by rw [hi,deg]
            rw [A.flat y i hi.ge,B.diff m hm x y h i j (he ▸ hj),he]
            simp only [jump,V]
            split <;> simp
          have ho : D.ξ (S := k) i = 0 := ite_eq_right hi
          rw [ho,zero_mul]
          rcases lt_or_gt_of_ne hi with hlt | hgt
          · rw [B.same hm h i j (by unfold deg at hj; omega),sub_self,mul_zero]
          · rw [hf _ _ hgt,zero_mul]
        _ = _ := by
          simp only [V,jump]
          split <;> simp
    have he : Matrix.vecMul (F x) (M x) - Matrix.vecMul (F y) (M y) =
        Matrix.vecMul (F x - F y) (M x) + Matrix.vecMul (F y) (M x - M y) := by
      rw [Matrix.sub_vecMul,Matrix.vecMul_sub, sub_add_sub_cancel]
    change (Matrix.vecMul (F x) (M x) - Matrix.vecMul (F y) (M y)) j = _
    rw [he,Pi.add_apply,e₁,e₂,Pi.sub_apply,A.diff m hm x y h j hj]
    simp only [jump, Pi.add_apply]
    split <;> simp

end Data
end Jet

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data.Spec

variable {D : Jet.Data} {k : Type} [Field k] (W : D.Spec k)

def starts (i : D.I) (j : D.J) :=
  (if i = W.q then D.lowSlot W.u j else 0) + (if i = W.l then D.highSlot W.v j else 0)

def columns := D.fixedT W.q W.l W.u W.v

theorem lift_pos (i : D.I) : 0 < W.liftWt i := by
  rw [liftWt]
  split
  · exact mul_pos (hp _) (D.pos_wt _)
  · exact D.pos_wt _

theorem low_degree (j : D.J) (h : D.lowSlot W.u j ≠ 0) : D.deg j = W.liftWt W.q := by
  have hh : D.height j = 1 - (↑(D.p*(D.p+1)) : ℤ) := by
    by_contra hn
    apply h
    exact ite_eq_right (fun h' => hn h'.2)
  rw [deg,hh,liftWt,ite_eq_left (Or.inl rfl),W.wq]
  omega

theorem high_degree (j : D.J) (h : D.highSlot W.v j ≠ 0) : D.deg j = W.liftWt W.l := by
  have hh : D.height j = -29 := by
    by_contra hn
    exact h (ite_eq_right hn)
  have hr : D.r = 8 := by
    by_contra hn
    have e : W.v = 0 := by simpa only [ite_eq_right hn] using W.hv
    simp [highSlot,e] at h
  have hp : D.p = 3 := by have := D.cases; omega
  rw [deg,hh,liftWt,ite_eq_left (Or.inr rfl),W.wl10 hr,hp]
  norm_num

theorem start_bands : HomBands W.liftWt D.deg W.starts := by
  intro i j h
  unfold starts at h
  by_cases h₁ : (if i = W.q then D.lowSlot W.u j else 0) = 0
  · rw [h₁,zero_add] at h
    by_cases e : i = W.l
    · subst i
      apply W.high_degree
      simpa using h
    · simp [e] at h
  · by_cases e : i = W.q
    · subst i
      apply W.low_degree
      simpa using h₁
    · simp [e] at h₁

theorem init_mul (x : D.I → k) : W.initial x = D.ξ + multiply W.starts x := by
  funext j
  simp only [W.initial_eq,Pi.add_apply,multiply_apply,starts,mul_add,
    Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [lowSlot,highSlot, mul_ite, add_assoc]

theorem lift_same (i : D.I) (hi : ¬ (i = W.q ∨ i = W.l)) : D.wt i = W.liftWt i :=
  (ite_eq_right hi).symm

theorem col_bands : HomBands W.liftWt D.deg W.columns := by
  intro i j h
  unfold columns fixedT at h
  split at h
  · next e => rw [e]; exact W.low_degree _ h
  · next hn =>
    split at h
    · next e => rw [e]; exact W.high_degree _ h
    · next hn' =>
      rw [← W.lift_same i (by simp [hn,hn'])]
      exact D.tan_support i j h

theorem col_add (x : D.I → k) :
    multiply W.starts x + Matrix.vecMul D.ξ (D.dg (W.mask x)) = multiply W.columns x := by
  funext j
  rw [Pi.add_apply, multiply_apply, D.xi_dg, ← Finset.sum_add_distrib,multiply_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hq : i = W.q
  · subst i
    by_cases hl : W.q = W.l
    · have hr : D.r ≠ 8 := fun e => W.q_ne_l e hl
      have hv : W.v = 0 := by simpa only [ite_eq_right hr] using W.hv
      simp [starts,columns,fixedT,hv,highSlot,W.mask_q]
    · simp [starts,columns,fixedT,hl,W.mask_q]
  · by_cases hl : i = W.l
    · subst i
      simp [starts,columns,fixedT,hq,W.mask_l]
    · simp [starts,columns,fixedT,hq,hl,mask]

theorem orbit_law : RowLaw (D := D) W.liftWt (W.orbit (S := k)) (multiply W.columns) := by
  have a := law_linear W.lift_pos W.starts W.start_bands
  have b := W.law_mask W.lift_pos W.lift_same
  have e : (fun x => multiply W.starts x + Matrix.vecMul D.ξ (D.dg (W.mask x))) =
      (multiply W.columns : (D.I → k) → D.J → k) := funext W.col_add
  have ab := a.mul b
  rw [e] at ab
  unfold orbit
  simp only [W.init_mul]
  exact ab

theorem grade_orbit (s : k) (x : D.I → k) :
    W.orbit (scale W.liftWt s x) =
      fun j => s ^ (1 - D.ht (D.root j)).toNat * W.orbit x j :=
  funext (W.orbit_law.grade s x)

end Jet.Data.Spec

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable {D : Jet.Data} {k : Type} [Field k] (W : D.Spec k)

structure Coords where
  C : D.I → MvPolynomial D.I k
  P : D.I → MvPolynomial D.I k
  E : D.J → MvPolynomial D.I k
  R : D.I → MvPolynomial D.J k
  L : D.I → MvPolynomial D.I k
  CP : ∀ x : D.I → k, Jet.onAlg C (Jet.onAlg P x) = x
  PC : ∀ x : D.I → k, Jet.onAlg P (Jet.onAlg C x) = x
  RE : ∀ x : D.I → k, Jet.onAlg R (Jet.onAlg E x) = x
  Pg : ∀ x : D.I → k, D.g (Jet.onAlg P x) = W.prod x
  Etop : ∀ x : D.I → k, D.F (Jet.onAlg P x) = Jet.onAlg E (W.top x)
  Ezero : Jet.onAlg E (0 : D.I → k) = D.ξ
  Lg : ∀ x : D.I → k, Jet.onAlg L (W.proj (D.g x)) = x

structure LawsS {S : Type} [CommRing S] [Algebra k S] (Q : Coords W) : Prop where
  stab : ∀ x : D.I → S, D.F x = D.ξ ↔ ∃! z : D.I → S, W.ker z ∧ Jet.onAlg Q.P z = x
  mult : ∀ x y : D.I → S, ∃ z : D.I → S, D.g z = D.g x * D.g y
  Pg : ∀ x : D.I → S, D.g (Jet.onAlg Q.P x) = W.prod x

end Jet.Data

end
end

section

noncomputable section
open scoped Classical
namespace Jet
variable {I J k : Type} [Field k]

def focus (w : I → ℕ) (d : J → ℤ) (K : (J → k) →ₗ[k] (I → k)) :
    (J → k) →ₗ[k] (I → k) where
  toFun y i := K (fun j => if d j = w i then y j else 0) i
  map_add' := by
    intro x y
    funext i
    have h : (fun j => if d j = w i then (x+y) j else 0) =
        (fun j => if d j = w i then x j else 0) + (fun j => if d j = w i then y j else 0) := by
      ext j
      simp only [Pi.add_apply]
      split <;> simp
    simp only [h,map_add]
    rfl
  map_smul' := by
    intro c x
    funext i
    have h : (fun j => if d j = w i then (c • x) j else 0) =
        c • (fun j => if d j = w i then x j else 0) := by
      ext j
      simp only [Pi.smul_apply]
      split <;> simp
    simp only [h,map_smul]
    rfl

theorem focus_apply (w : I → ℕ) (d : J → ℤ) (K : (J → k) →ₗ[k] (I → k))
    (y : J → k) (i : I) :
    focus w d K y i = K (fun j => if d j = w i then y j else 0) i := rfl

namespace Data.Spec
variable {D : Jet.Data} (W : D.Spec k)

theorem ranked : ∃ K : (D.J → k) →ₗ[k] (D.I → k), ∀ x : D.I → k, K (multiply W.columns x) = x := by
  have hk : (multiply W.columns).ker = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    change multiply W.columns x = 0 at hx
    exact W.rank x (fun j => congrFun hx j)
  obtain ⟨K,e⟩ := (multiply W.columns).exists_leftInverse_of_injective hk
  exact ⟨K, fun x => DFunLike.congr_fun e x⟩

theorem orbit_layer {x y : D.I → k} {m : ℕ} (hm : 0 < m) (h : Below W.liftWt m x y) :
    (fun j => if D.deg j = m then (W.orbit x - W.orbit y) j else 0) =
      multiply W.columns (fun i => if W.liftWt i = m then (x-y) i else 0) := by
  funext j
  by_cases hj : D.deg j = m
  · rw [ite_eq_left hj,Pi.sub_apply,W.orbit_law.diff _ hm x y h j hj.le,jump,ite_eq_left hj,
      multiply_apply, multiply_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : W.columns i j = 0
    · simp [hi]
    · have he := W.col_bands i j hi
      rw [ite_eq_left (by omega : W.liftWt i = m)]
  · rw [ite_eq_right hj, multiply_apply]
    symm
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : W.columns i j = 0
    · simp [hi]
    · have he := W.col_bands i j hi
      rw [ite_eq_right (by omega : W.liftWt i ≠ m),zero_mul]

theorem orbit_diagonal (K : (D.J → k) →ₗ[k] (D.I → k))
    (hK : ∀ x : D.I → k, K (multiply W.columns x) = x) :
    Diagonal W.liftWt (fun x : D.I → k => focus W.liftWt D.deg K (W.orbit x)) := by
  intro m hm x y h i hi
  have hl := W.orbit_layer (x := x) (y := y) (W.lift_pos i) (fun j hj => h j (hj.trans_le hi))
  change (focus W.liftWt D.deg K (W.orbit x) - focus W.liftWt D.deg K (W.orbit y)) i = _
  rw [← map_sub, focus_apply,hl,hK,ite_eq_left rfl]
  rfl

theorem has_left : ∃ R : D.I → MvPolynomial D.J k, ∀ x : D.I → k, onAlg R (W.orbit x) = x := by
  obtain ⟨K,hK⟩ := W.ranked
  have f := Regular.linear (focus W.liftWt D.deg K)
  obtain ⟨G,hG,h₁,_⟩ := (W.orbit_diagonal K hK).inverse W.lift_pos (f.comp W.regular_orbit)
  obtain ⟨R,hR⟩ := hG.comp f
  exact ⟨R,fun x => (hR _).trans (h₁ x)⟩

end Data.Spec

namespace Data
variable {D : Jet.Data} {W : D.Spec k}

theorem Param.coords (P : Param W) :
    ∃ Q : Coords W, Q.C = P.C ∧ Q.P = P.P ∧ ∀ x : D.I → k, onAlg Q.E x = W.orbit x := by
  obtain ⟨R,hR⟩ := W.has_left
  obtain ⟨E,e⟩ := W.regular_orbit
  have re (x : D.I → k) : onAlg R (onAlg E x) = x := by rw [e,hR]
  have ee (x : D.I → k) : D.F (onAlg P.P x) = onAlg E (W.top x) := by rw [P.F_eq,e]
  exact ⟨⟨P.C, P.P, E, R, P.L, P.CP, P.PC, re, P.Pg, ee,
    (e 0).trans W.orbit_zero, P.Lg⟩,rfl,rfl,e⟩

end Data
end Jet

end
end

section

/-!
Equality over an infinite field determines the coefficients. We first
prove polynomial identities, then apply them to any commutative test
algebra, including those with nilpotents.
-/
noncomputable section
open scoped Classical
namespace Jet
open MvPolynomial

variable {I J k : Type} [Field k] [Infinite k] {S : Type} [CommRing S] [Algebra k S]

theorem onAlg_ext {P Q : J → MvPolynomial I k}
    (h : ∀ x : I → k, onAlg P x = onAlg Q x) : P = Q := by
  funext j
  apply MvPolynomial.funext
  exact fun x => congrFun (h x) j

theorem matrix_ext_eval [Fintype J] [DecidableEq J] {P Q : Matrix J J (MvPolynomial I k)}
    (h : ∀ x : I → k, (aeval x : MvPolynomial I k →ₐ[k] k).mapMatrix P =
      (aeval x : MvPolynomial I k →ₐ[k] k).mapMatrix Q) : P = Q := by
  apply Matrix.ext
  intro i j
  apply MvPolynomial.funext
  exact fun x => congrArg (fun M : Matrix J J k => M i j) (h x)

theorem onAlg_cancel {P : J → MvPolynomial I k} {Q : I → MvPolynomial J k}
    (h : ∀ x : I → k, onAlg Q (onAlg P x) = x) (x : I → S) :
    onAlg Q (onAlg P x) = x := by
  have he : onAlg Q P = X := onAlg_ext fun y => by rw [onAlg_comp, h, onAlg_X]
  rw [← onAlg_comp, he, onAlg_X]

namespace Data
variable {D : Jet.Data} (W : D.Spec k) (Q : Coords W)

theorem Coords.Pg_alg (x : D.I → S) :
    D.g (onAlg Q.P x) = W.prod x := by
  have he : D.g Q.P = W.prod MvPolynomial.X := by
    apply matrix_ext_eval
    intro y
    rw [D.map_g, W.map_prod]
    simp only [aeval_X]
    exact Q.Pg y
  have h := congrArg (aeval x : MvPolynomial D.I k →ₐ[k] S).mapMatrix he
  rw [D.map_g, W.map_prod] at h
  simpa only [aeval_X, onAlg_apply] using h

theorem Coords.Etop_alg (x : D.I → S) :
    D.F (onAlg Q.P x) = onAlg Q.E (W.top x) := by
  have he : D.F Q.P = onAlg Q.E (W.top MvPolynomial.X) := by
    apply onAlg_ext
    intro y
    rw [onAlg_comp, onAlg_apply, D.map_F]
    rw [onAlg_apply (W.top _), W.map_top]
    simp only [aeval_X]
    exact Q.Etop y
  have h := congrArg (fun P => onAlg P x) he
  rw [onAlg_comp, onAlg_apply, D.map_F, onAlg_apply (W.top _), W.map_top] at h
  simpa only [aeval_X, onAlg_apply] using h

omit [Infinite k] in
theorem Coords.Ezero_alg : onAlg Q.E (0 : D.I → S) = D.ξ := by
  have h := onAlg_map Q.E (Algebra.ofId k S) (0 : D.I → k)
  rw [Q.Ezero, D.map_ξ] at h
  have hz : (fun i => Algebra.ofId k S ((0 : D.I → k) i)) = 0 := by
    funext i
    exact map_zero _
  rw [hz] at h
  exact h.symm

omit [Infinite k] [Algebra k S] in
theorem Spec.top_zero_iff (x : D.I → S) : W.top x = 0 ↔ W.ker x := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  simp only [top, Pi.zero_apply]
  split <;> simp

theorem Coords.stab_alg (x : D.I → S) :
    D.F x = D.ξ ↔ ∃! z : D.I → S, W.ker z ∧ onAlg Q.P z = x := by
  have hPC := onAlg_cancel Q.PC x
  have hCP := onAlg_cancel Q.CP (S := S)
  constructor
  · intro hx
    refine ⟨onAlg Q.C x, ⟨?_, hPC⟩, ?_⟩
    · rw [← W.top_zero_iff]
      have he : onAlg Q.E (W.top (onAlg Q.C x)) = onAlg Q.E (0 : D.I → S) := by
        rw [← Q.Etop_alg W, hPC, hx, Q.Ezero_alg W]
      exact Function.LeftInverse.injective (onAlg_cancel Q.RE (S := S)) he
    · intro z hz
      rw [← hz.2, hCP]
  · rintro ⟨z, ⟨hk, rfl⟩, _⟩
    rw [Q.Etop_alg W, (W.top_zero_iff z).mpr hk, Q.Ezero_alg W]

end Data
end Jet

end
end

section

/-!
The product is collected over the base field. Applying the polynomial
left inverse of the projection gives a formula for its coordinates.
This formula can be evaluated over every test algebra.
-/
noncomputable section
open scoped Classical
namespace Jet.Data
open MvPolynomial

variable {D : Jet.Data} {k : Type} [Field k] (W : D.Spec k) (Q : Coords W)
variable {S : Type} [CommRing S] [Algebra k S]

theorem Coords.map_recover {T : Type} [CommRing T] [Algebra k T]
    (φ : S →ₐ[k] T) (M : Matrix D.J D.J S) :
    φ.mapMatrix (D.g (onAlg Q.L (W.proj M))) = D.g (onAlg Q.L (W.proj (φ.mapMatrix M))) := by
  rw [D.map_g, onAlg_map, W.map_proj]

variable [Infinite k]

theorem Coords.mult_alg (hm : ∀ x y : D.I → k, ∃ z : D.I → k, D.g z = D.g x * D.g y)
    (x y : D.I → S) : D.g (onAlg Q.L (W.proj (D.g x * D.g y))) = D.g x * D.g y := by
  let a : D.I → MvPolynomial (D.I ⊕ D.I) k := fun i => MvPolynomial.X (.inl i)
  let b : D.I → MvPolynomial (D.I ⊕ D.I) k := fun i => MvPolynomial.X (.inr i)
  have he : D.g (onAlg Q.L (W.proj (D.g a * D.g b))) = D.g a * D.g b := by
    apply matrix_ext_eval
    intro v
    rw [Q.map_recover W, map_mul, D.map_g, D.map_g]
    obtain ⟨z, hz⟩ := hm (fun i => aeval v (a i)) (fun i => aeval v (b i))
    rw [← hz, Q.Lg]
  have h := congrArg (aeval (Sum.elim x y) : MvPolynomial (D.I ⊕ D.I) k →ₐ[k] S).mapMatrix he
  rw [Q.map_recover W, map_mul, D.map_g, D.map_g] at h
  simpa only [a, b, aeval_X, Sum.elim_inl, Sum.elim_inr] using h

end Jet.Data

theorem Jet.Data.Spec.lawsS {D : Jet.Data} {k : Type} [Field k] [Infinite k]
    (W : D.Spec k) (Q : Jet.Data.Coords W)
    (hm : ∀ x y : D.I → k, ∃ z : D.I → k, D.g z = D.g x * D.g y)
    {S : Type} [CommRing S] [Algebra k S] : Jet.Data.LawsS W (S := S) Q :=
  ⟨Q.stab_alg W, fun x y => ⟨_, Q.mult_alg W hm x y⟩, Q.Pg_alg W⟩

end
end

section

/-!
Off the identity, the two distinguished arcs raise height by h = p + 1,
or by at least 2h. None of the heights selected for reading coordinates
is a sum of two allowed rises. This is also true at height 10 in E₈
because h = 4 there.
-/
noncomputable section
open scoped Classical
namespace Jet.Data

variable (D : Jet.Data) {S : Type} [CommRing S]

def ArcGap (d : ℤ) : Prop :=
  d = (D.p : ℤ) + 1 ∨ 2 * ((D.p : ℤ) + 1) ≤ d

def FirstGap (d : ℤ) : Prop :=
  d = (D.p : ℤ) + 1 ∨ (D.r = 8 ∧ d = 10)

def Sparse (M : Matrix D.J D.J S) : Prop :=
  ∀ l j, (M - 1) l j ≠ 0 → D.ArcGap (D.height l - D.height j)

variable {D}

theorem FirstGap.arc {d : ℤ} (h : D.FirstGap d) : D.ArcGap d := by
  have hc := D.cases
  unfold FirstGap at h
  unfold ArcGap
  omega

theorem ArcGap.add {a b : ℤ} (ha : D.ArcGap a) (hb : D.ArcGap b) :
    D.ArcGap (a + b) := by
  unfold ArcGap at *
  omega

theorem ArcGap.not_first {a b : ℤ} (ha : D.ArcGap a) (hb : D.ArcGap b) :
    ¬D.FirstGap (a + b) := by
  have hc := D.cases
  unfold ArcGap at *
  unfold FirstGap
  omega

theorem ArcGap.scale {m n : ℕ} (h : D.ArcGap m) (hn : 0 < n) :
    D.ArcGap (↑(n * m) : ℤ) := by
  by_cases he : n = 1
  · simpa only [he, one_mul]
  · have hh := Nat.mul_le_mul_right m (show 2 ≤ n by omega)
    unfold ArcGap at *
    omega

theorem FirstGap.exponent {m n d : ℕ} (hm : D.FirstGap m) (hn : D.FirstGap n)
    (he : m = n * d) : d = 1 := by
  have hp : 0 < m := by unfold FirstGap at hm; omega
  by_contra hd
  have hd' : 0 < d - 1 := by
    have : d ≠ 0 := fun h => (by simp [h] at he; omega)
    omega
  have hs : (m : ℤ) = (n : ℤ) + ↑((d - 1) * n) := by
    rw [← Nat.cast_add, show n + (d - 1) * n = m by
      rw [Nat.add_comm, ← Nat.succ_mul, show (d - 1).succ = d by omega, Nat.mul_comm, ← he]]
  exact (hn.arc.not_first (hn.arc.scale hd')) (hs ▸ hm)

variable {M N : Matrix D.J D.J S}

theorem Sparse.one (D : Jet.Data) : D.Sparse (1 : Matrix D.J D.J S) := by
  intro i j h
  simp at h

theorem Sparse.cross (hM : D.Sparse M) (hN : D.Sparse N) {i j : D.J}
    (h : ((M - 1) * (N - 1)) i j ≠ 0) :
    D.ArcGap (D.height i - D.height j) ∧ ¬D.FirstGap (D.height i - D.height j) := by
  rw [Matrix.mul_apply] at h
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ha := hM i r (left_ne_zero_of_mul hr)
  have hb := hN r j (right_ne_zero_of_mul hr)
  rw [← sub_add_sub_cancel (D.height i) (D.height r) (D.height j)]
  exact ⟨ha.add hb, ha.not_first hb⟩

private theorem mul_identity (M N : Matrix D.J D.J S) :
    M * N - 1 = (M - 1) + (N - 1) + (M - 1) * (N - 1) := by
  rw [sub_mul, mul_sub, one_mul, mul_one]
  abel

theorem Sparse.mul (hM : D.Sparse M) (hN : D.Sparse N) : D.Sparse (M * N) := by
  intro i j h
  rw [mul_identity, Matrix.add_apply, Matrix.add_apply] at h
  by_cases hm : (M - 1) i j = 0
  · by_cases hn : (N - 1) i j = 0
    · rw [hm, hn, zero_add, zero_add] at h
      exact (hM.cross hN h).1
    · exact hN i j hn
  · exact hM i j hm

theorem Sparse.entry_add (hM : D.Sparse M) (hN : D.Sparse N) {i j : D.J}
    (h : D.FirstGap (D.height i - D.height j)) : (M * N) i j = M i j + N i j := by
  have hzero : ((M - 1) * (N - 1)) i j = 0 :=
    Classical.byContradiction fun hn => (hM.cross hN hn).2 h
  have hn : i ≠ j := by
    rintro rfl
    unfold FirstGap at h
    omega
  have e := congrArg (fun A : Matrix D.J D.J S => A i j) (mul_identity M N)
  simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, ite_eq_right hn,
    sub_zero, hzero, add_zero] using e

theorem sparse_step (D : Jet.Data) {i : D.I} (hi : D.ArcGap (D.wt i)) (t : S) :
    D.Sparse (D.step (D.a i) t) := by
  intro l j h
  rw [Matrix.sub_apply, step_sum, add_sub_cancel_left] at h
  obtain ⟨d, hd, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [D.coeff_gap i d l j (left_ne_zero_of_mul he)]
  exact hi.scale (Finset.mem_Icc.mp hd).1

end Jet.Data

end
end

section

/-!
On a distinguished Cartan column the projection of a single step is
its scalar parameter. The two first heights read only exponent one
from the arc, so the coefficient list sums to the prescribed arcLin.
-/
noncomputable section
open scoped Classical
namespace Jet.Data.Spec

variable {D : Jet.Data} {k : Type} [Field k] (W : D.Spec k)
variable {S : Type} [CommRing S] [Algebra k S]

theorem first_q : D.FirstGap (D.wt W.q) := by
  left
  rw [W.wq, Nat.cast_add, Nat.cast_one]

theorem first_l : D.FirstGap (D.wt W.l) := by
  by_cases hr : D.r = 8
  · exact Or.inr ⟨hr, by rw [W.wl10 hr]; norm_num⟩
  · rw [W.l_eq_q hr]
    exact W.first_q

theorem proj_mul_sparse {M N : Matrix D.J D.J S} (hM : D.Sparse M) (hN : D.Sparse N)
    {i : D.I} (hi : D.FirstGap (D.wt i)) :
    W.proj (M * N) i = W.proj M i + W.proj N i := by
  have hg : D.FirstGap (D.height (.inr (true, i)) - D.height (.inl (W.column i))) := by
    change D.FirstGap (D.ht (D.a i) - D.ht 0)
    rw [D.ht_wt, show D.ht 0 = 0 by simp [Jet.Data.ht], sub_zero]
    exact hi
  simp only [proj, hM.entry_add hN hg, mul_add]

theorem proj_step (i j : D.I) (t : S) :
    W.proj (D.step (D.a j) t) i = if j = i then t else 0 := by
  by_cases he : j = i
  · subst j
    have hn : -(D.pairing (D.a i) (W.column i) : k) ≠ 0 :=
      neg_ne_zero.mpr (W.reg i).choose_spec
    have hmul : algebraMap k S ((-(D.pairing (D.a i) (W.column i) : k))⁻¹) *
        -(D.pairing (D.a i) (W.column i) : S) = 1 := by
      simpa only [map_mul, map_neg, map_intCast, map_one] using
        congrArg (algebraMap k S) (inv_mul_cancel₀ hn)
    simp only [proj, step, Matrix.of_apply, Sum.inr_ne_inl, ite_false, zero_add,
      show D.root (.inr (true, i)) = D.a i from rfl, ite_true]
    change _ * (-(D.pairing (D.a i) (W.column i) : S) * t) = t
    rw [← mul_assoc, hmul, one_mul]
  · simp [proj, step, root, D.inj.eq_iff, he, Ne.symm he]

theorem ar_sparse {n : ℕ} (hn : D.FirstGap n) (A : D.Arc k)
    (hw : ∀ e ∈ A, D.wt e.1 = n * e.2.1) (t : S) :
    D.Sparse (ar A t) ∧ ∀ i : D.I, D.FirstGap (D.wt i) →
      W.proj (ar A t) i = algebraMap k S (D.arcLin A i) * t := by
  induction A with
  | nil =>
    refine ⟨Sparse.one D, ?_⟩
    simp [proj, ar, arc, arcLin]
  | cons e A ih =>
    obtain ⟨hA, pA⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    have he := hw e (List.mem_cons_self ..)
    have hd : 0 < e.2.1 := by
      have hh := D.pos_wt e.1
      by_contra h
      simp [Nat.eq_zero_of_not_pos h] at he
      omega
    have hg : D.ArcGap (D.wt e.1) := by
      rw [he, Nat.mul_comm]
      exact hn.arc.scale hd
    have hu := D.sparse_step hg (algebraMap k S e.2.2 * t ^ e.2.1)
    have har : ar (e :: A) t =
        D.step (D.a e.1) (algebraMap k S e.2.2 * t ^ e.2.1) * ar A t := rfl
    rw [har]
    refine ⟨hu.mul hA, ?_⟩
    intro i hi
    rw [W.proj_mul_sparse hu hA hi, W.proj_step, pA i hi]
    have hdlin : D.arcLin (e :: A) i =
        (if e.1 = i ∧ e.2.1 = 1 then e.2.2 else 0) + D.arcLin A i := rfl
    rw [hdlin, map_add, add_mul]
    by_cases h : e.1 = i
    · have h1 : e.2.1 = 1 := hi.exponent hn (by rw [← h, he])
      simp [h, h1]
    · simp [h]

omit [Algebra k S] in
theorem ker_off {x : D.I → S} (hx : W.ker x) {i : D.I} (hi : ¬(i = W.q ∨ i = W.l)) :
    x i = 0 := by
  simpa only [ite_eq_right hi] using hx i

omit [Algebra k S] in
theorem ker_mask {x : D.I → S} (hx : W.ker x) : W.mask x = 0 := by
  funext i
  rw [mask]
  split
  · rfl
  · next h => exact W.ker_off hx h

theorem prod_sparse {x : D.I → S} (hx : W.ker x) :
    D.Sparse (W.prod x) ∧ W.proj (W.prod x) W.q = x W.q ∧ W.proj (W.prod x) W.l = x W.l := by
  obtain ⟨hA, pA⟩ := W.ar_sparse W.first_q W.A W.Awt (x W.q)
  obtain ⟨hB, pB⟩ := W.ar_sparse W.first_l W.B W.Bwt (x W.l)
  rw [prod, W.ker_mask hx, D.g_zero, mul_one]
  have hq : W.proj (ar W.B (x W.l) * ar W.A (x W.q)) W.q = x W.q := by
    rw [W.proj_mul_sparse hB hA W.first_q, pB _ W.first_q, pA _ W.first_q, W.B_q, W.Aq]
    simp
  refine ⟨hB.mul hA, hq, ?_⟩
  by_cases hr : D.r = 8
  · have hl : D.arcLin W.B W.l = 1 := by simpa only [ite_eq_left hr] using W.Bl
    rw [W.proj_mul_sparse hB hA W.first_l, pB _ W.first_l, pA _ W.first_l, hl, W.A_l hr]
    simp
  · simpa only [W.l_eq_q hr] using hq

end Jet.Data.Spec

end
end

section

/-!
On the kernel, the two projected entries recover the parameters.
The stabilizer law then gives a parameter for the product, and the
projection of a product at either distinguished height is additive.
-/
noncomputable section
open scoped Classical
namespace Jet.Data.Spec

variable {D : Jet.Data} {k : Type} [Field k] (W : D.Spec k)
variable {Q : Coords W} {S : Type} [CommRing S] [Algebra k S]

theorem ker_stabilizes (U : LawsS W (S := S) Q) (z : D.I → S) (hz : W.ker z) :
    D.F (onAlg Q.P z) = D.ξ := by
  apply (U.stab _).mpr
  refine ⟨z, ⟨hz, rfl⟩, ?_⟩
  rintro y ⟨hy, he⟩
  have hp : W.prod y = W.prod z := by rw [← U.Pg, ← U.Pg, he]
  obtain ⟨_, yq, yl⟩ := W.prod_sparse hy
  obtain ⟨_, zq, zl⟩ := W.prod_sparse hz
  funext i
  by_cases hi : i = W.q ∨ i = W.l
  · rcases hi with rfl | rfl
    · rw [← yq, ← zq, hp]
    · rw [← yl, ← zl, hp]
  · rw [W.ker_off hy hi, W.ker_off hz hi]

theorem ker_product {x z t : D.I → S} (hx : W.ker x) (hz : W.ker z) (ht : W.ker t)
    (he : W.prod x = W.prod z * W.prod t) : x = z + t := by
  obtain ⟨_, xq, xl⟩ := W.prod_sparse hx
  obtain ⟨hZ, zq, zl⟩ := W.prod_sparse hz
  obtain ⟨hT, tq, tl⟩ := W.prod_sparse ht
  funext i
  rw [Pi.add_apply]
  by_cases hi : i = W.q ∨ i = W.l
  · rcases hi with rfl | rfl
    · rw [← xq, he, W.proj_mul_sparse hZ hT W.first_q, zq, tq]
    · rw [← xl, he, W.proj_mul_sparse hZ hT W.first_l, zl, tl]
  · rw [W.ker_off hx hi, W.ker_off hz hi, W.ker_off ht hi, zero_add]

theorem laws_add (U : LawsS W (S := S) Q) (z t : D.I → S) (hz : W.ker z) (ht : W.ker t) :
    D.g (Jet.onAlg Q.P (z + t)) = D.g (Jet.onAlg Q.P z) * D.g (Jet.onAlg Q.P t) := by
  obtain ⟨y, hy⟩ := U.mult (onAlg Q.P z) (onAlg Q.P t)
  have hfix : D.F y = D.ξ := by
    have h := W.ker_stabilizes U z hz
    rw [F] at h
    rw [F, hy, ← Matrix.vecMul_vecMul, h]
    exact W.ker_stabilizes U t ht
  obtain ⟨x, ⟨hx, he⟩, _⟩ := (U.stab y).mp hfix
  have hprod : W.prod x = W.prod z * W.prod t := by
    rw [← U.Pg, ← U.Pg, ← U.Pg, he, hy]
  rw [← W.ker_product hx hz ht hprod, he, hy]

end Jet.Data.Spec

end
end

section

noncomputable section
open scoped Classical
namespace Jet.Data
variable (D : Jet.Data) (k : Type) [Field k]

def result : Prop :=
  let ev := fun {U W : Type} (f : W → MvPolynomial U k) (x : U → k) =>
    fun i => MvPolynomial.eval x (f i)
  ∃ (q l : D.I) (C P : D.I → MvPolynomial D.I k)
    (E : D.J → MvPolynomial D.I k) (R : D.I → MvPolynomial D.J k) (u v : k),
    D.wt q = D.p + 1 ∧ (if D.r = 8 then D.wt l = 10 else l = q) ∧
    u ≠ 0 ∧ (if D.r = 8 then v ≠ 0 else v = 0) ∧
    let b := fun (x : D.I → k) (i : D.I) => if i = q ∨ i = l then 0 else x i
    let single := fun (x : D.I → k) (j i : D.I) => if i = j then x j else 0
    let top := fun (x : D.I → k) (i : D.I) => if i = q ∨ i = l then x i ^ D.p else x i
    Set.range (ev E) = D.X ∧
    (∀ x : D.I → k,
      ev C (ev P x) = x ∧ ev P (ev C x) = x ∧ ev R (ev E x) = x ∧
      D.F (ev P x) = ev E (top x) ∧
      (∀ i, ¬D.lev (D.a i) → ev P (single x q) i = 0) ∧
      D.g (ev P x) =
        (if D.r = 8 then D.g (ev P (single x l)) else 1) *
        D.g (ev P (single x q)) * D.g (ev P (b x)) ∧
      ev E x = Matrix.vecMul
        (fun j => D.ξ j +
          (if D.lev (D.root j) ∧ D.ht (D.root j) = 1 - (↑(D.p*(D.p+1)) : ℤ) then x q * u else 0) +
          (if D.ht (D.root j) = -29 then x l * v else 0))
        (D.g (ev P (b x)))) ∧
    (∀ (s : k) (x : D.I → k),
      ev P (fun i => s ^ D.wt i * x i) = (fun i => s ^ D.wt i * ev P x i) ∧
      ev E (fun i => s ^ (if i = q ∨ i = l then D.p * D.wt i else D.wt i) * x i) =
        (fun j => s ^ (1 - D.ht (D.root j)).toNat * ev E x j)) ∧
    ∀ (S : Type) [CommRing S] [Algebra k S],
      let d := fun (x : D.I → S) i => MvPolynomial.eval₂Hom (algebraMap k S) x (P i)
      let ker := fun z : D.I → S =>
        ∀ i : D.I, if i = q ∨ i = l then z i ^ D.p = 0 else z i = 0
      (∀ x : D.I → S, (Matrix.vecMul (D.ξ (S := S)) (D.g x) = D.ξ (S := S) ↔
        ∃! z : (D.I → S), ker z ∧ d z = x)) ∧
      (∀ z t : D.I → S, ker z → ker t → D.g (d (z + t)) = D.g (d z) * D.g (d t))

set_option maxHeartbeats 4000000 in
theorem assemble [IsAlgClosed k] (H : D.WordLaws k) (W : D.Spec k) : D.result k := by
  obtain ⟨A⟩ := W.hasParam H
  obtain ⟨Q,_,eP,eE⟩ := A.coords
  have hm (x y : D.I → k) : ∃ z : D.I → k, D.g z = D.g x * D.g y :=
    D.collect H _ (D.upper.mul_mem (Word.g_upper D x) (Word.g_upper D y))
  refine ⟨W.q,W.l,Q.C,Q.P,Q.E,Q.R,W.u,W.v,W.wq,W.wl,W.hu,W.hv,?_,?_,?_,?_⟩
  · change Set.range (onAlg Q.E (S := k)) = D.X
    rw [show (onAlg Q.E (S := k)) = W.orbit from funext eE]
    exact A.range_orbit H
  · intro x
    refine ⟨Q.CP x,Q.PC x,Q.RE x,Q.Etop x,?_,?_,?_⟩
    · rw [eP]
      exact A.levi x
    · rw [eP]
      exact A.factor x
    · change onAlg Q.E x = Matrix.vecMul (W.initial x) (D.g (onAlg Q.P (W.mask x)))
      rw [eE,eP,A.mask]
      rfl
  · intro s x
    constructor
    · rw [eP]
      exact A.homogeneous s x
    · change onAlg Q.E (scale W.liftWt s x) = fun j =>
        s ^ (1 - D.ht (D.root j)).toNat * onAlg Q.E x j
      rw [eE,eE]
      exact W.grade_orbit s x
  · intro S _ _
    have U := W.lawsS Q hm (S := S)
    exact ⟨U.stab,W.laws_add U⟩

end Jet.Data

end
end
