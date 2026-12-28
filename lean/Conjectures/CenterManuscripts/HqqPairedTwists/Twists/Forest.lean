import Mathlib
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Descent

-- Twists.Smith.Parity
section

/-! A characteristic vector test in characteristic two.
For a nonsingular symmetric matrix the self pairing of a characteristic
vector must be the dimension modulo two. We use the contrapositive. -/

namespace HqqPT.Smith

open Matrix

abbrev Bit := ZMod 2

theorem twice (a : Bit) : a + a = 0 := by
  revert a
  decide

theorem idempotent (a : Bit) : a * a = a := by
  revert a
  decide

theorem one_of_ne_zero {a : Bit} (ha : a ≠ 0) : a = 1 := by
  revert ha a
  decide

variable {ι : Type} [DecidableEq ι]

private theorem sum_symmetric (f : ι → ι → Bit)
    (hf : ∀ i j, f j i = f i j) (s : Finset ι) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) = ∑ i ∈ s, f i i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.sum_add_distrib, ih]
    have eq : ∑ j ∈ s, f j i = ∑ j ∈ s, f i j :=
      Finset.sum_congr rfl fun j _ => hf i j
    rw [eq, ← add_assoc, add_assoc (f i i), twice, add_zero]

variable [Fintype ι] {M : Matrix ι ι Bit}

theorem self_pairing (hs : M.IsSymm) (x : ι → Bit) :
    x ⬝ᵥ M *ᵥ x = M.diag ⬝ᵥ x := by
  simp only [mulVec, dotProduct, Finset.mul_sum, diag_apply]
  rw [sum_symmetric (fun i j => x i * (M i j * x j))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, idempotent]
  · intro i j
    rw [hs.apply i j]
    ring

private theorem trace_inv (hs : M.IsSymm) :
    trace (M * M⁻¹) = M.diag ⬝ᵥ M⁻¹.diag := by
  simp only [trace, diag_apply, dotProduct]
  apply sum_symmetric (fun i j => M i j * M⁻¹ j i)
  intro i j
  rw [hs.apply i j, hs.inv.apply j i]

theorem characteristic (hs : M.IsSymm) (hu : M.det ≠ 0)
    {v : ι → Bit} (hv : M *ᵥ v = M.diag) :
    M.diag ⬝ᵥ v = (Fintype.card ι : Bit) := by
  have hd := isUnit_iff_ne_zero.mpr hu
  have hinv : M⁻¹ *ᵥ M.diag = v := by
    rw [← hv, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  calc
    _ = M.diag ⬝ᵥ M⁻¹ *ᵥ M.diag := by rw [hinv]
    _ = M⁻¹.diag ⬝ᵥ M.diag := self_pairing hs.inv _
    _ = trace (M * M⁻¹) := by rw [trace_inv hs, dotProduct_comm]
    _ = _ := by rw [mul_nonsing_inv _ hd, trace_one]

def border (M : Matrix ι ι Bit) (w : ι → Bit) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) Bit :=
  fromBlocks M (of fun i _ => w i) (of fun _ i => w i) 0

theorem border_det (hs : M.IsSymm) (hm : M.det = 0) (w : ι → Bit)
    (h : ∀ x, M *ᵥ x = 0 → w ⬝ᵥ x = 0 → x = 0) :
    (border M w).det = 1 := by
  obtain ⟨v, hv, hMv⟩ := (M.exists_mulVec_eq_zero_iff).mpr hm
  have hvw : v ⬝ᵥ w = 1 :=
    one_of_ne_zero fun e => hv (h v hMv ((dotProduct_comm w v).trans e))
  apply one_of_ne_zero
  intro hb
  obtain ⟨u, hu, hMu⟩ := ((border M w).exists_mulVec_eq_zero_iff).mpr hb
  let x := u ∘ Sum.inl
  let t := u (Sum.inr ())
  rw [border, fromBlocks_mulVec] at hMu
  have he : M *ᵥ x + t • w = 0 := by
    funext i
    simpa [x, t, mulVec, dotProduct, mul_comm] using congrFun hMu (.inl i)
  have hw : w ⬝ᵥ x = 0 := by
    simpa [x, mulVec, dotProduct] using congrFun hMu (.inr ())
  have heq : v ⬝ᵥ M *ᵥ x = 0 := by
    have eq := dotProduct_transpose_mulVec M v x
    rw [hs.eq, hMv, dotProduct_zero] at eq
    exact eq
  have ht := congrArg (v ⬝ᵥ ·) he
  rw [dotProduct_add, heq, dotProduct_smul, hvw, dotProduct_zero,
    zero_add, smul_eq_mul, mul_one] at ht
  rw [ht, zero_smul, add_zero] at he
  have hx := h x he hw
  apply hu
  funext i
  cases i with
  | inl i => exact congrFun hx i
  | inr i => cases i; exact ht

end HqqPT.Smith

end

-- Twists.Smith.Matrix
section

/-!
The symmetric Monsky form and the 5(b) border from Smith,
arXiv:1603.08479, Table 2. The proof uses only binary linear algebra.
-/

namespace HqqPT.Smith
open Matrix

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def core (A : Matrix ι ι Bit) (z : ι → Bit) :=
  fromBlocks (A + Aᵀ) Aᵀ A (diagonal z)

def second (z : ι → Bit) : ι ⊕ ι → Bit := Sum.elim 0 z

def fiveB (A : Matrix ι ι Bit) (y z : ι → Bit) := border (core A z) (second y)

theorem core_symm (A : Matrix ι ι Bit) (z : ι → Bit) : (core A z).IsSymm := by
  rw [IsSymm, core, fromBlocks_transpose, transpose_add, transpose_transpose,
    diagonal_transpose, add_comm Aᵀ]

theorem core_diag (A : Matrix ι ι Bit) (z : ι → Bit) : (core A z).diag = second z := by
  funext i
  cases i <;> simp [core, second, twice]

theorem second_dot (y : ι → Bit) (v : ι ⊕ ι → Bit) :
    second y ⬝ᵥ v = y ⬝ᵥ (v ∘ Sum.inr) := by
  simp [second, dotProduct, Fintype.sum_sum_type]

variable {A : Matrix ι ι Bit} {y z : ι → Bit}

theorem core_singular (hA : A *ᵥ 1 = 0) (hz : ∑ i, z i = 1) : (core A z).det = 0 := by
  have key : core A z *ᵥ 1 = (core A z).diag := by
    rw [core_diag, core, fromBlocks_mulVec]
    have l : (1 : ι ⊕ ι → Bit) ∘ Sum.inl = 1 := rfl
    have r : (1 : ι ⊕ ι → Bit) ∘ Sum.inr = 1 := rfl
    rw [l,r,add_mulVec,hA,zero_add,zero_add]
    funext i
    cases i <;> simp [second, twice, mulVec_diagonal]
  by_contra h
  have eq := characteristic (core_symm A z) h key
  rw [core_diag, second_dot,
    show (1 : ι ⊕ ι → Bit) ∘ Sum.inr = 1 from rfl,
    dotProduct_one, hz, Fintype.card_sum, Nat.cast_add, twice] at eq
  exact one_ne_zero eq

theorem add_eq_zero_iff (x y : ι → Bit) : x + y = 0 ↔ x = y := by
  have hy : y + y = 0 := funext fun i => twice (y i)
  exact ⟨fun h => add_right_cancel (h.trans hy.symm), fun h => h ▸ hy⟩

/-- Reciprocity, zero row sums, the two supplementary symbols and
the rigidity statement restricted to vectors with even sign character. -/
structure Constraints (A : Matrix ι ι Bit) (y z : ι → Bit) : Prop where
  rows : A *ᵥ 1 = 0
  neg : ∑ i, y i = 0
  two : ∑ i, z i = 1
  reciprocity : ∀ v, y ⬝ᵥ v = 0 → (A + Aᵀ) *ᵥ v = diagonal y *ᵥ v
  rigid : ∀ x b, y ⬝ᵥ x = 0 → A *ᵥ x = diagonal y *ᵥ b →
    A *ᵥ b = diagonal y *ᵥ b + diagonal z *ᵥ x → x = 0 ∧ b = 0

theorem Constraints.columns (s : Constraints A y z) : Aᵀ *ᵥ 1 = y := by
  have h := s.reciprocity 1 ((dotProduct_one y).trans s.neg)
  rw [add_mulVec,s.rows,zero_add] at h
  rw [h]
  funext i
  rw [mulVec_diagonal, Pi.one_apply, mul_one]

theorem Constraints.vanish (s : Constraints A y z) (v : ι ⊕ ι → Bit)
    (h : core A z *ᵥ v = 0) (hy : second y ⬝ᵥ v = 0) : v = 0 := by
  let d := v ∘ Sum.inl
  let x := v ∘ Sum.inr
  rw [second_dot] at hy
  have hz : z ⬝ᵥ x = 0 := by
    rw [← show (second z ⬝ᵥ v) = z ⬝ᵥ x from second_dot z v,
        ← core_diag A, ← self_pairing (core_symm A z), h, dotProduct_zero]
  rw [core, fromBlocks_mulVec] at h
  have ht : (A + Aᵀ) *ᵥ d = Aᵀ *ᵥ x :=
    (add_eq_zero_iff _ _).mp (funext fun i => congrFun h (.inl i))
  have hb : A *ᵥ d = diagonal z *ᵥ x :=
    (add_eq_zero_iff _ _).mp (funext fun i => congrFun h (.inr i))
  have hd : y ⬝ᵥ d = 0 := by
    rw [dotProduct_comm, ← s.columns, dotProduct_transpose_mulVec, hb,
      one_dotProduct]
    simp only [mulVec_diagonal]
    exact hz
  have hx : A *ᵥ x = diagonal y *ᵥ (d+x) := by
    rw [s.reciprocity d hd] at ht
    have e := s.reciprocity x hy
    rw [add_mulVec, ← ht] at e
    rw [mulVec_add, ← e, add_comm (diagonal y *ᵥ d), add_assoc,
      (add_eq_zero_iff _ _).mpr rfl, add_zero]
  have hdx : A *ᵥ (d+x) = diagonal y *ᵥ (d+x) + diagonal z *ᵥ x := by
    rw [mulVec_add,hx,hb,add_comm]
  obtain ⟨h₁,h₂⟩ := s.rigid x (d+x) hy hx hdx
  rw [h₁,add_zero] at h₂
  funext i
  cases i with
  | inl i => exact congrFun h₂ i
  | inr i => exact congrFun h₁ i

theorem Constraints.det (s : Constraints A y z) : (fiveB A y z).det = 1 :=
  border_det (core_symm A z) (core_singular s.rows s.two) _ s.vanish

end HqqPT.Smith

end

-- Twists.Smith.Arithmetic
section

/-! Translation from the prime-factor equations to the 5(b) matrix. -/

namespace HqqPT.Smith
open Matrix Finset
noncomputable section

def signs (S : Finset ℕ) : S → Bit := fun p => negBit p
def twos (S : Finset ℕ) : S → Bit := fun p => bit p 2
def edges (S : Finset ℕ) : Matrix S S Bit := of fun p q => bit p q
def lap (S : Finset ℕ) : Matrix S S Bit :=
  edges S + diagonal (fun p : S => ∑ q ∈ S, bit p q)

variable {S J : Finset ℕ}

def extend (x : S → Bit) (p : ℕ) : Bit := if h : p ∈ S then x ⟨p,h⟩ else 0

theorem extend_apply (x : S → Bit) (p : S) : extend x p = x p :=
  dite_eq_left p.property

theorem lap_apply (x : S → Bit) (p : S) :
    (lap S *ᵥ x) p = row S (extend x) p := by
  rw [lap, add_mulVec, Pi.add_apply, mulVec_diagonal, row, extend_apply]
  simp only [mul_add, sum_add_distrib, sum_mul]
  rw [add_comm]
  congr 1
  rw [← sum_coe_sort S (fun q => bit p q * extend x q)]
  simp only [edges, mulVec, dotProduct, of_apply, extend_apply]

theorem lap_rows (S : Finset ℕ) : lap S *ᵥ 1 = 0 := by
  funext p
  rw [lap_apply, row, extend_apply, Pi.one_apply, Pi.zero_apply]
  exact sum_eq_zero fun q hq => by simp [extend,hq,twice]

theorem lap_recip (ho : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) :
    lap S + (lap S)ᵀ = diagonal (signs S) + vecMulVec (signs S) (signs S) := by
  ext p q
  by_cases h : p = q
  · subst q
    simp [vecMulVec, idempotent, twice]
  simp only [lap, Matrix.add_apply, transpose_apply, diagonal_apply_ne _ h,
    diagonal_apply_ne _ (Ne.symm h), add_zero, zero_add]
  obtain ⟨hp,hp2⟩ := ho p p.property
  obtain ⟨hq,hq2⟩ := ho q q.property
  exact bit_recip hp hq hp2 hq2 (fun e => h (Subtype.ext e))

theorem lap_zero_sign (ho : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (x : S → Bit) (hx : signs S ⬝ᵥ x = 0) :
    (lap S + (lap S)ᵀ) *ᵥ x = diagonal (signs S) *ᵥ x := by
  rw [lap_recip ho, add_mulVec, vecMulVec_mulVec, hx]
  simp

theorem indicator_sign (hj : J ⊆ S) (x : S → Bit)
    (hx : ∀ p ∈ S, extend x p = if p ∈ J then 1 else 0) :
    signs S ⬝ᵥ x = ∑ p ∈ J, negBit p := by
  calc
    signs S ⬝ᵥ x = ∑ p ∈ S, negBit p * extend x p := by
      rw [← sum_coe_sort S (fun p => negBit p * extend x p)]
      simp only [dotProduct,signs,extend_apply]
    _ = ∑ p ∈ J, negBit p * extend x p := by
      exact (sum_subset hj fun p hp h => by rw [hx p hp, ite_eq_right h, mul_zero]).symm
    _ = ∑ p ∈ J, negBit p := sum_congr rfl fun p hp => by
      rw [hx p (hj hp), ite_eq_left hp, mul_one]

theorem lap_rigid (hj : J ⊆ S) (hodd : ∑ p ∈ J, negBit p = 1) (h : Rigid S J)
    (x b : S → Bit) (hx : signs S ⬝ᵥ x = 0)
    (h₁ : lap S *ᵥ x = diagonal (signs S) *ᵥ b)
    (h₂ : lap S *ᵥ b = diagonal (signs S) *ᵥ b + diagonal (twos S) *ᵥ x) :
    x = 0 ∧ b = 0 := by
  have he : Equations S (extend x) (extend b) := by
    intro p hp
    let i : S := ⟨p,hp⟩
    change row S (extend x) i = negBit i * extend b i ∧
      row S (extend b) i = negBit i * extend b i + bit i 2 * extend x i
    rw [← lap_apply, ← lap_apply, h₁, h₂, Pi.add_apply, mulVec_diagonal, mulVec_diagonal,
      extend_apply, extend_apply]
    exact ⟨rfl,rfl⟩
  rcases h _ _ he with h0|hJ
  · refine ⟨funext fun p => ?_, funext fun p => ?_⟩
    · exact (extend_apply x p).symm.trans (h0 p p.property).1
    · exact (extend_apply b p).symm.trans (h0 p p.property).2
  rw [indicator_sign hj x hJ,hodd] at hx
  exact (one_ne_zero hx).elim

def matrix (N : ℕ) :=
  fiveB (lap N.primeFactors) (signs N.primeFactors) (twos N.primeFactors)

theorem constraints {N j : ℕ} (hs : Squarefree N) (h8 : N % 8 = 5)
    (hj : j ∣ N) (hj8 : j % 8 = 7) (hr : Rigid N.primeFactors j.primeFactors) :
    Constraints (lap N.primeFactors) (signs N.primeFactors) (twos N.primeFactors) := by
  have ho (p : ℕ) (hp : p ∈ N.primeFactors) : Nat.Prime p ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.odd_iff.mpr (by omega : N % 2 = 1)).ne_two_of_dvd_nat
      (Nat.dvd_of_mem_primeFactors hp)⟩
  have hodd : ∑ p ∈ j.primeFactors, negBit p = 1 := by
    rw [negBit_prod (hs.squarefree_of_dvd hj) (by omega), ite_eq_left (by omega)]
  refine ⟨lap_rows _,?_,?_,lap_zero_sign ho,lap_rigid (Nat.primeFactors_mono hj hs.ne_zero) hodd hr⟩
  · exact (sum_coe_sort N.primeFactors negBit).trans
      ((negBit_prod hs (by omega)).trans (ite_eq_right (by omega)))
  · exact (sum_coe_sort N.primeFactors (fun p => bit p 2)).trans
      ((twoBit_prod hs (by omega)).trans (ite_eq_left (by omega)))

theorem det_one {N j : ℕ} (hs : Squarefree N) (h8 : N % 8 = 5)
    (hj : j ∣ N) (hj8 : j % 8 = 7) (hr : Rigid N.primeFactors j.primeFactors) :
    (matrix N).det = 1 := (constraints hs h8 hj hj8 hr).det

end
end HqqPT.Smith

end

-- Twists.Forest.Defs
section

/-!
Forest coefficients in the case 5(b) of Smith, arXiv:1603.08479, Theorem 2.2.
The diagonal of a weight table records the weight of selecting a root.
Off the diagonal it records directed edges. Restricting the vertex set
recomputes the row sums, so edges leaving the set are discarded.
-/

namespace HqqPT.Forest
open Matrix Finset Smith
open scoped Classical
noncomputable section

def g (S : Finset ℕ) : Prop :=
  ∀ v : S → Bit, lap S *ᵥ v = 0 → v = 0 ∨ v = 1

def Good (a : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ g S ∧ (∏ p ∈ S, p) % 8 = a

def RecOn (S : Finset ℕ) (c : Finset ℕ → Bit) : Prop :=
  c ∅ = 1 ∧ ∀ T ⊆ S, ∀ p ∈ T,
    c T = ∑ U ∈ T.powerset, if p ∈ U ∧ Good 3 U then c (T \ U) else 0

abbrev Table := ℕ → ℕ → Bit

def total (S : Finset ℕ) : Bit := ∑ p ∈ S, negBit p

def L (S : Finset ℕ) (w : Table) : Matrix S S Bit :=
  of fun i j => w i j + if i = j then ∑ q ∈ S, w i q else 0

def roots (S : Finset ℕ) (w : Table) : S → Bit := fun i => w i i

def form {ι : Type} [DecidableEq ι] (A : Matrix ι ι Bit) (y z : ι → Bit) :=
  fromBlocks (diagonal y) Aᵀ A (diagonal z)

def mass (S : Finset ℕ) (w : Table) : Bit :=
  (form (L S w) (signs S) (roots S w)).det

def pin (S : Finset ℕ) (w : Table) (r : ℕ) : Matrix S S Bit :=
  of fun i j => if i.val = r then (if i = j then w i i else 0) else L S w i j

def connected (S : Finset ℕ) (w : Table) : Bit :=
  total S * ∑ r ∈ S, (pin S w r).det

def pointed (S : Finset ℕ) (p : ℕ) (w : Table) : Bit :=
  ∑ U ∈ S.powerset, if p ∈ U then connected U w * mass (S \ U) w else 0

def unitRow (r : ℕ) : ℕ → Bit := fun j => if r = j then 1 else 0

def choice (f : ℕ → ℕ) : Table := fun i => unitRow (f i)

def weights : Table := fun p q => if p = q then bit p 2 else bit p q

theorem form_symm {ι : Type} [DecidableEq ι] (A : Matrix ι ι Bit) (y z : ι → Bit) :
    (form A y z).IsSymm := by
  rw [IsSymm, form, fromBlocks_transpose, transpose_transpose,
    diagonal_transpose, diagonal_transpose]

end
end HqqPT.Forest

end

-- Twists.Forest.Blocks
section

/-! Restriction of a deterministic table to a closed set. The diagonal
and off-diagonal blocks restrict together across a closed cut. -/

namespace HqqPT.Forest
open Matrix Finset Smith
noncomputable section

variable {S U V : Finset ℕ} {f : ℕ → ℕ}

def Stable (S : Finset ℕ) (f : ℕ → ℕ) : Prop := ∀ i ∈ S, f i ∈ S

theorem L_choice (h : Stable S f) (i j : S) :
    L S (choice f) i j =
      (if f i = j.val then 1 else 0) + (if i = j then 1 else 0) := by
  have hsum : ∑ q ∈ S, choice f i q = 1 := by
    simp [choice,unitRow,h i i.property]
  simp only [L,of_apply,hsum]
  rfl

theorem L_escape (i : S) (h : f i ∉ S) (j : S) : L S (choice f) i j = 0 := by
  have hn (q : S) : f i ≠ q := fun e => h (e.symm ▸ q.property)
  simp [L,choice,unitRow,h,hn j]

theorem mass_stable (h : mass S (choice f) ≠ 0) : Stable S f := by
  intro i hi
  by_contra he
  let a : S := ⟨i,hi⟩
  have hn : f i ≠ i := fun e => he (e.symm ▸ hi)
  apply h
  apply det_eq_zero_of_row_eq_zero (.inr a)
  rintro (j|j)
  · exact L_escape a he j
  · simp [form,diagonal_apply,roots,choice,unitRow,a,hn]

theorem pin_stable {r : ℕ} (h : (pin S (choice f) r).det ≠ 0) : Stable S f := by
  intro i hi
  by_contra he
  let a : S := ⟨i,hi⟩
  have hn : f i ≠ i := fun e => he (e.symm ▸ hi)
  apply h
  apply det_eq_zero_of_row_eq_zero a
  intro j
  have hz := L_escape (f := f) a he j
  have hz' : choice f a a = 0 := by simp [a,choice,unitRow,hn]
  simp only [pin,of_apply,hz',hz,ite_self]

theorem connected_stable (h : connected S (choice f) ≠ 0) : Stable S f := by
  by_contra hn
  have hz (r : ℕ) : (pin S (choice f) r).det = 0 := by
    by_contra he
    exact hn (pin_stable he)
  exact h (by simp [connected,hz])

private def localForm (S : Finset ℕ) (f : ℕ → ℕ) :=
  form (L S (choice f)) (signs S) (roots S (choice f))

private theorem inside (hs : Stable S f) (hu : Stable U f)
    (e : U → S) (he : ∀ i, (e i).val = i.val) (x y : U ⊕ U) :
    localForm S f (Sum.map e e x) (Sum.map e e y) = localForm U f x y := by
  have hin : Function.Injective e := by
    intro i j eq
    exact Subtype.ext ((he i).symm.trans ((congrArg Subtype.val eq).trans (he j)))
  rcases x with (i|i) <;> rcases y with (j|j) <;>
    simp [localForm,form,diagonal_apply,signs,roots,L_choice hs,L_choice hu,he,hin.eq_iff]

private theorem across (hs : Stable S f) (hu : Stable U f) (hv : Stable V f)
    (hd : Disjoint U V) (e : U → S) (g : V → S)
    (he : ∀ i, (e i).val = i.val) (hg : ∀ i, (g i).val = i.val)
    (x : U ⊕ U) (y : V ⊕ V) :
    localForm S f (Sum.map e e x) (Sum.map g g y) = 0 := by
  have hne (i : U) (j : V) : i.val ≠ j.val := fun eq =>
    disjoint_left.mp hd i.property (eq.symm ▸ j.property)
  have h₁ (i : U) (j : V) : e i ≠ g j := by
    intro eq
    exact hne i j ((he i).symm.trans ((congrArg Subtype.val eq).trans (hg j)))
  have h₂ (i : U) (j : V) : f i ≠ j.val := hne ⟨_,hu i i.property⟩ j
  have h₃ (i : V) (j : U) : f i ≠ j.val := (hne j ⟨_,hv i i.property⟩).symm
  have h₄ (i : V) (j : U) : g i ≠ e j := (h₁ j i).symm
  rcases x with (i|i) <;> rcases y with (j|j) <;>
    simp [localForm,form,L_choice hs,he,hg,h₁,h₂,h₃,h₄]

theorem mass_union (hu : Stable U f) (hv : Stable V f) (hd : Disjoint U V) :
    mass (U ∪ V) (choice f) = mass U (choice f) * mass V (choice f) := by
  have hs : Stable (U ∪ V) f := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_union_left _ (hu i h)
    · exact mem_union_right _ (hv i h)
  let e := Equiv.Finset.union U V hd
  let l : U → ↥(U ∪ V) := fun i => e (.inl i)
  let r : V → ↥(U ∪ V) := fun i => e (.inr i)
  let E := (Equiv.sumSumSumComm U U V V).trans (Equiv.sumCongr e e)
  have hl (x : U ⊕ U) : E (.inl x) = Sum.map l l x := by cases x <;> rfl
  have hr (x : V ⊕ V) : E (.inr x) = Sum.map r r x := by cases x <;> rfl
  have eq : (localForm (U ∪ V) f).submatrix E E =
      fromBlocks (localForm U f) 0 0 (localForm V f) := by
    ext x y
    rcases x with (x|x) <;> rcases y with (y|y) <;> simp only [submatrix_apply,hl,hr]
    · exact inside hs hu l (fun _ => rfl) x y
    · exact across hs hu hv hd l r (fun _ => rfl) (fun _ => rfl) x y
    · exact across hs hv hu hd.symm r l (fun _ => rfl) (fun _ => rfl) x y
    · exact inside hs hv r (fun _ => rfl) x y
  change (localForm (U ∪ V) f).det = (localForm U f).det * (localForm V f).det
  rw [← det_submatrix_equiv_self E,eq,det_fromBlocks_zero₂₁]

end
end HqqPT.Forest

end

-- Twists.Forest.Root
section

/-! The pinned Laplacian detects a one-dimensional right kernel.
On a connected block with one root the incidence pairing leaves
just the value of the top diagonal on the constant vector. -/

namespace HqqPT.Forest
open Matrix Smith
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def FullKer (A : Matrix ι ι Bit) : Prop :=
  ∀ x, A *ᵥ x = 0 → x = 0 ∨ x = 1

def anchor (A : Matrix ι ι Bit) (r : ι) := A.updateRow r (Pi.single r 1)

theorem anchor_ker (A : Matrix ι ι Bit) (r : ι) (x : ι → Bit) :
    anchor A r *ᵥ x = 0 ↔ x r = 0 ∧ ∀ i, i ≠ r → (A *ᵥ x) i = 0 := by
  rw [anchor,updateRow_mulVec,single_one_dotProduct]
  constructor
  · intro e
    refine ⟨by simpa using congrFun e r, fun i hi => ?_⟩
    simpa [hi] using congrFun e i
  · rintro ⟨h,h'⟩
    funext i
    by_cases hi : i = r
    · simp [hi,h]
    · simp [hi,h' i hi]

theorem anchor_iff (A : Matrix ι ι Bit) (r : ι) (ha : A *ᵥ 1 = 0)
    (hr : ∀ x : ι → Bit, (∀ i, i ≠ r → (A *ᵥ x) i = 0) → (A *ᵥ x) r = 0) :
    (anchor A r).det ≠ 0 ↔ FullKer A := by
  constructor
  · intro hd x hx
    have eq : A *ᵥ (x + x r • (1 : ι → Bit)) = 0 := by
      rw [mulVec_add,mulVec_smul,ha,hx,smul_zero,add_zero]
    have hz : x + x r • (1 : ι → Bit) = 0 := by
      by_contra hn
      apply hd
      exact (anchor A r).exists_mulVec_eq_zero_iff.mp
        ⟨_,hn,(anchor_ker _ _ _).mpr ⟨by simp [twice], fun i _ => congrFun eq i⟩⟩
    have h := (Smith.add_eq_zero_iff _ _).mp hz
    by_cases h0 : x r = 0
    · left; simpa [h0] using h
    · right; simpa [one_of_ne_zero h0] using h
  · intro h hd
    obtain ⟨x,hx,he⟩ := (anchor A r).exists_mulVec_eq_zero_iff.mpr hd
    obtain ⟨hz,ho⟩ := (anchor_ker _ _ _).mp he
    have ha' : A *ᵥ x = 0 := by
      funext i
      rcases eq_or_ne i r with rfl|hi
      · exact hr x ho
      · exact ho i hi
    rcases h x ha' with h0|h1
    · exact hx h0
    · rw [h1,Pi.one_apply] at hz
      exact one_ne_zero hz

theorem form_ker {A : Matrix ι ι Bit} {y z : ι → Bit} {v : ι ⊕ ι → Bit} :
    form A y z *ᵥ v = 0 ↔
      diagonal y *ᵥ (v ∘ Sum.inl) = Aᵀ *ᵥ (v ∘ Sum.inr) ∧
      A *ᵥ (v ∘ Sum.inl) = diagonal z *ᵥ (v ∘ Sum.inr) := by
  rw [form,fromBlocks_mulVec]
  constructor
  · intro h
    exact ⟨(Smith.add_eq_zero_iff _ _).mp (funext fun i => congrFun h (.inl i)),
      (Smith.add_eq_zero_iff _ _).mp (funext fun i => congrFun h (.inr i))⟩
  · rintro ⟨h₁,h₂⟩
    rw [(Smith.add_eq_zero_iff _ _).mpr h₁, (Smith.add_eq_zero_iff _ _).mpr h₂]
    funext i
    cases i <;> rfl

theorem diag_single_zero (r : ι) (x : ι → Bit) (h : x r = 0) :
    diagonal (Pi.single r (1 : Bit)) *ᵥ x = 0 := by
  funext i
  by_cases hi : i = r <;> simp [mulVec_diagonal,hi,h]

theorem root_det (A : Matrix ι ι Bit) (y : ι → Bit) (r : ι)
    (ha : A *ᵥ 1 = 0) (hr : ∀ j, A r j = 0) (hf : FullKer A) :
    (form A y (Pi.single r 1)).det = ∑ i, y i := by
  have hrow (x : ι → Bit) : (A *ᵥ x) r = 0 := by simp [mulVec,dotProduct,hr]
  let B := anchor A r
  have hdet : Bᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact (anchor_iff A r ha fun x _ => hrow x).mpr hf
  have heq (x : ι → Bit) (hx : x r = 0) : Bᵀ *ᵥ x = Aᵀ *ᵥ x := by
    funext i
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = r
    · simp [hj,hx]
    · simp [B,anchor,updateRow_apply,hj]
  have hon : B *ᵥ 1 = Pi.single r 1 := by
    change (A.updateRow r (Pi.single r 1)) *ᵥ 1 = Function.update (0 : ι → Bit) r 1
    rw [updateRow_mulVec,ha,single_one_dotProduct,Pi.one_apply]
  have hy : diagonal y *ᵥ (1 : ι → Bit) = y := by
    funext i; rw [mulVec_diagonal,Pi.one_apply,mul_one]
  by_cases hs : ∑ i, y i = 0
  · rw [hs]
    let b := Bᵀ⁻¹ *ᵥ y
    have hb : Bᵀ *ᵥ b = y := by
      unfold b
      rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),one_mulVec]
    have hz : b r = 0 := by
      rw [← single_one_dotProduct r b, ← hon, dotProduct_comm,
        ← dotProduct_transpose_mulVec, hb, one_dotProduct,hs]
    apply (form A y (Pi.single r 1)).exists_mulVec_eq_zero_iff.mp
    refine ⟨Sum.elim 1 b, fun h => one_ne_zero (congrFun h (.inl r)),form_ker.mpr ?_⟩
    change diagonal y *ᵥ (1 : ι → Bit) = Aᵀ *ᵥ b ∧ A *ᵥ 1 = diagonal (Pi.single r 1) *ᵥ b
    rw [hy,← heq b hz,hb,ha,diag_single_zero r b hz]
    exact ⟨rfl,rfl⟩
  · rw [one_of_ne_zero hs]
    apply one_of_ne_zero
    intro hd
    obtain ⟨v,hv,h⟩ := (form A y (Pi.single r 1)).exists_mulVec_eq_zero_iff.mpr hd
    let a := v ∘ Sum.inl
    let b := v ∘ Sum.inr
    obtain ⟨ht,hb⟩ := form_ker.mp h
    change diagonal y *ᵥ a = Aᵀ *ᵥ b at ht
    change A *ᵥ a = diagonal (Pi.single r 1) *ᵥ b at hb
    have hz : b r = 0 := by
      have e := (hrow a).symm.trans (congrFun hb r)
      simpa [mulVec_diagonal] using e.symm
    rw [diag_single_zero r b hz] at hb
    have h0 : a = 0 := by
      rcases hf a hb with h0|h1
      · exact h0
      · exfalso
        apply hs
        rw [h1,hy] at ht
        rw [← one_dotProduct y, ht, dotProduct_transpose_mulVec,ha,dotProduct_zero]
    rw [h0,mulVec_zero,← heq b hz] at ht
    have hb0 : b = 0 := by
      by_contra hn
      exact hdet (Bᵀ.exists_mulVec_eq_zero_iff.mp ⟨b,hn,ht.symm⟩)
    apply hv
    funext i
    cases i with
    | inl i => exact congrFun h0 i
    | inr i => exact congrFun hb0 i

end
end HqqPT.Forest

/-! Read the special root from the radical. Replacing row and column i
by the corresponding unit vector detects the i-th bit of the unique
nonzero null vector. This evaluates the border without a third block. -/

namespace HqqPT.Forest
open Matrix Smith
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {A : Matrix ι ι Bit} {y z : ι → Bit}

private theorem vanish (s : Constraints A y z) (v : ι ⊕ ι → Bit)
    (h : form A y z *ᵥ v = 0) (hy : second y ⬝ᵥ v = 0) : v = 0 := by
  obtain ⟨ht,hb⟩ := form_ker.mp h
  have he : y ⬝ᵥ (v ∘ Sum.inl) = 0 := by
    have e := congrArg ((1 : ι → Bit) ⬝ᵥ ·) ht
    rw [one_dotProduct,dotProduct_transpose_mulVec,s.rows,dotProduct_zero] at e
    simp only [mulVec_diagonal] at e
    exact e
  apply s.vanish v _ hy
  rw [core,fromBlocks_mulVec,s.reciprocity _ he,
    (Smith.add_eq_zero_iff _ _).mpr ht,(Smith.add_eq_zero_iff _ _).mpr hb]
  funext i; cases i <;> rfl

theorem radical (s : Constraints A y z) :
    ∃ v : ι ⊕ ι → Bit, form A y z *ᵥ v = 0 ∧ second y ⬝ᵥ v = 1 ∧
      ∀ u, form A y z *ᵥ u = 0 → u = 0 ∨ u = v := by
  obtain ⟨v,hv,h⟩ := (core A z).exists_mulVec_eq_zero_iff.mpr (core_singular s.rows s.two)
  let d := v ∘ Sum.inl
  let x := v ∘ Sum.inr
  have hx : z ⬝ᵥ x = 0 := by
    rw [← show (second z ⬝ᵥ v) = z ⬝ᵥ x from second_dot z v,
        ← core_diag A, ← self_pairing (core_symm A z), h, dotProduct_zero]
  rw [core,fromBlocks_mulVec] at h
  have ht : (A + Aᵀ) *ᵥ d = Aᵀ *ᵥ x :=
    (Smith.add_eq_zero_iff _ _).mp (funext fun i => congrFun h (.inl i))
  have hb : A *ᵥ d = diagonal z *ᵥ x :=
    (Smith.add_eq_zero_iff _ _).mp (funext fun i => congrFun h (.inr i))
  have hd : y ⬝ᵥ d = 0 := by
    rw [dotProduct_comm, ← s.columns, dotProduct_transpose_mulVec, hb, one_dotProduct]
    simp only [mulVec_diagonal]
    exact hx
  rw [s.reciprocity d hd] at ht
  have hn : form A y z *ᵥ v = 0 := form_ker.mpr ⟨ht,hb⟩
  have hy : second y ⬝ᵥ v = 1 := one_of_ne_zero fun e => hv (vanish s v hn e)
  refine ⟨v,hn,hy,fun u hu => ?_⟩
  by_cases hz : second y ⬝ᵥ u = 0
  · exact .inl (vanish s u hu hz)
  right
  apply (Smith.add_eq_zero_iff _ _).mp
  apply vanish s
  · rw [mulVec_add,hu,hn,add_zero]
  · rw [dotProduct_add,hy,one_of_ne_zero hz,twice]

theorem isolated_det {M B : Matrix ι ι Bit} {v : ι → Bit}
    (hs : M.IsSymm) (hv : v ≠ 0) (hm : M *ᵥ v = 0)
    (hu : ∀ u, M *ᵥ u = 0 → u = 0 ∨ u = v)
    (i : ι) (hr : ∀ j, B i j = if i = j then 1 else 0)
    (he : ∀ a b, a ≠ i → b ≠ i → B a b = M a b) : B.det = v i := by
  have brow (x : ι → Bit) : (B *ᵥ x) i = x i := by
    simp [mulVec,dotProduct,hr]
  have agree (x : ι → Bit) (hx : x i = 0) (a : ι) (ha : a ≠ i) :
      (B *ᵥ x) a = (M *ᵥ x) a := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b = i
    · simp [hb,hx]
    · exact congrArg (· * x b) (he a b ha hb)
  by_cases hi : v i = 0
  · rw [hi]
    apply B.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hv,funext fun a => ?_⟩
    rcases eq_or_ne a i with rfl|ha
    · exact (brow v).trans hi
    · exact (agree v hi a ha).trans (congrFun hm a)
  rw [one_of_ne_zero hi]
  apply one_of_ne_zero
  intro hd
  obtain ⟨u,hn,hb⟩ := B.exists_mulVec_eq_zero_iff.mpr hd
  have hz : u i = 0 := (brow u).symm.trans (congrFun hb i)
  have hout (a : ι) (ha : a ≠ i) : (M *ᵥ u) a = 0 :=
    (agree u hz a ha).symm.trans (congrFun hb a)
  have hsum := dotProduct_transpose_mulVec M v u
  rw [hs.eq,hm,dotProduct_zero,dotProduct,Finset.sum_eq_single i] at hsum
  · rw [one_of_ne_zero hi,one_mul] at hsum
    have hm' : M *ᵥ u = 0 := by
      funext a
      rcases eq_or_ne a i with rfl|ha
      · exact hsum
      · exact hout a ha
    rcases hu u hm' with h0|h1
    · exact hn h0
    · exact hi (h1 ▸ hz)
  · intro a _ ha; rw [hout a ha,mul_zero]
  · simp

end
end HqqPT.Forest

end

-- Twists.Forest.Hinge
section

/-! A symmetric row and column count as just one linear argument over F₂.
At their intersection put the product of the two diagonal inputs. The
result is bilinear after taking determinants, with the original diagonal
recovered by idempotence. Transposition then cancels both mixed terms. -/

namespace HqqPT.Forest
open Matrix Smith
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι]

private def hinge (A : Matrix ι ι Bit) (i : ι) (u v : ι → Bit) : Matrix ι ι Bit :=
  (A.updateCol i v).updateRow i (fun j => if j = i then u j * v j else u j)

private theorem hinge_add (A : Matrix ι ι Bit) (i : ι) (u v w : ι → Bit) :
    (hinge A i (u+v) w).det = (hinge A i u w).det + (hinge A i v w).det := by
  unfold hinge
  rw [← det_updateRow_add]
  congr 2
  funext j
  simp only [Pi.add_apply]
  split <;> simp [add_mul]

private theorem hinge_swap {A : Matrix ι ι Bit} (hA : A.IsSymm) (i : ι) (u v : ι → Bit) :
    (hinge A i u v).det = (hinge A i v u).det := by
  rw [← det_transpose]
  congr 1
  ext a b
  simp only [hinge, transpose_apply, updateCol_apply, updateRow_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha,hb,mul_comm,hA.apply b a]

omit [Fintype ι] in
private theorem hinge_eq {A B : Matrix ι ι Bit} (hB : B.IsSymm) (i : ι)
    (h : ∀ a b, a ≠ i → b ≠ i → A a b = B a b) :
    hinge A i (B i) (B i) = B := by
  ext a b
  simp only [hinge, updateRow_apply, updateCol_apply]
  by_cases ha : a = i
  · subst a
    simp [idempotent]
  by_cases hb : b = i
  · simp [ha,hb,hB.apply i a]
  simp [ha,hb,h a b ha hb]

theorem det_symm_add {A B C : Matrix ι ι Bit} (i : ι)
    (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm)
    (hAB : ∀ a b, a ≠ i → b ≠ i → A a b = B a b)
    (hAC : ∀ a b, a ≠ i → b ≠ i → A a b = C a b)
    (hr : C i = A i + B i) : C.det = A.det + B.det := by
  have eA := hinge_eq (A := A) hA i (fun _ _ _ _ => rfl)
  have eB := hinge_eq hB i hAB
  have eC := hinge_eq hC i hAC
  rw [hr] at eC
  rw [← eC, hinge_add, hinge_swap hA i (A i), hinge_swap hA i (B i),
    hinge_add, hinge_add, hinge_swap hA i (B i) (A i), eA, eB]
  rw [← add_assoc, add_assoc A.det, twice, add_zero]

theorem det_row_add {A B C : Matrix ι ι Bit} (i : ι)
    (hAB : ∀ a b, a ≠ i → A a b = B a b)
    (hAC : ∀ a b, a ≠ i → A a b = C a b)
    (hr : C i = A i + B i) : C.det = A.det + B.det := by
  have eB : A.updateRow i (B i) = B := by
    ext a b
    rw [updateRow_apply]
    split
    · subst a; rfl
    · exact hAB a b ‹_›
  have eC : A.updateRow i (A i + B i) = C := by
    ext a b
    rw [← hr, updateRow_apply]
    split
    · subst a; rfl
    · exact hAC a b ‹_›
  rw [← eC, det_updateRow_add, updateRow_eq_self, eB]

end
end HqqPT.Forest

end

-- Twists.Forest.Rows
section

/-! Both sides of the pointed forest identity are separately additive
in each row of the table. A restriction only sees its own square. -/

namespace HqqPT.Forest
open Matrix Finset Smith Function
noncomputable section

variable {S : Finset ℕ} {w v : Table} {p : ℕ}

def Agree (S : Finset ℕ) (w v : Table) := ∀ i ∈ S, ∀ j ∈ S, w i j = v i j

theorem Agree.sub {U : Finset ℕ} (e : Agree S w v) (h : U ⊆ S) : Agree U w v :=
  fun i hi j hj => e i (h hi) j (h hj)

theorem L_congr (e : Agree S w v) : L S w = L S v := by
  ext i j
  simp only [L, of_apply, e i i.property j j.property,
    sum_congr (rfl : S = S) (e i i.property)]

theorem mass_congr (e : Agree S w v) : mass S w = mass S v := by
  have er : roots S w = roots S v := funext fun i => e i i.property i i.property
  rw [mass, mass, L_congr e, er]

theorem pin_congr (e : Agree S w v) (r : ℕ) : pin S w r = pin S v r := by
  ext i j
  simp only [pin, of_apply, L_congr e, e i i.property i i.property]

theorem connected_congr (e : Agree S w v) : connected S w = connected S v := by
  simp only [connected, pin_congr e]

theorem pointed_congr (e : Agree S w v) : pointed S p w = pointed S p v := by
  apply sum_congr rfl
  intro U hU
  rw [connected_congr (e.sub (mem_powerset.mp hU)), mass_congr (e.sub sdiff_subset)]

theorem update_out (w : Table) (h : p ∉ S) (a : ℕ → Bit) : Agree S (update w p a) w := by
  intro i hi j _
  rw [update_of_ne (show i ≠ p from fun e => h (e ▸ hi))]

def RowAdd (S : Finset ℕ) (F : Table → Bit) : Prop :=
  ∀ (w : Table) (p : ℕ), p ∈ S → ∀ a b : ℕ → Bit,
    F (update w p (a+b)) = F (update w p a) + F (update w p b)

private theorem L_other (w : Table) (a : ℕ → Bit) (i j : S) (h : i.val ≠ p) :
    L S (update w p a) i j = L S w i j := by simp [L,update_of_ne h]

private theorem L_add (w : Table) (a b : ℕ → Bit) (i j : S) :
    L S (update w i.val (a+b)) i j =
      L S (update w i.val a) i j + L S (update w i.val b) i j := by
  by_cases h : i = j <;> simp [L,h,sum_add_distrib]
  abel

private theorem form_other (w : Table) (a : ℕ → Bit) (i : S) (u v : S ⊕ S)
    (hu : u ≠ .inr i) (hv : v ≠ .inr i) :
    form (L S (update w i.val a)) (signs S) (roots S (update w i.val a)) u v =
      form (L S w) (signs S) (roots S w) u v := by
  cases u with
  | inl x =>
    cases v with
    | inl y => rfl
    | inr y => exact L_other w a y x (fun e => hv (congrArg Sum.inr (Subtype.ext e)))
  | inr x =>
    have hx : x.val ≠ i.val := fun e => hu (congrArg Sum.inr (Subtype.ext e))
    cases v with
    | inl y => exact L_other w a x y hx
    | inr y => simp [form, diagonal_apply, roots, update_of_ne hx]

theorem mass_add (S : Finset ℕ) : RowAdd S (mass S) := by
  intro w p hp a b
  let i : S := ⟨p,hp⟩
  refine det_symm_add (Sum.inr i) (form_symm _ _ _) (form_symm _ _ _) (form_symm _ _ _)
    (fun u v hu hv => (form_other w a i u v hu hv).trans (form_other w b i u v hu hv).symm)
    (fun u v hu hv => (form_other w a i u v hu hv).trans
      (form_other w (a+b) i u v hu hv).symm) ?_
  funext j
  cases j with
  | inl j => exact L_add w a b i j
  | inr j =>
    by_cases h : i = j
    · subst j
      simp [form, roots, i]
    · simp [form, diagonal_apply_ne _ h]

private theorem pin_other (w : Table) (a : ℕ → Bit) (r : ℕ) (i j t : S) (h : j ≠ i) :
    pin S (update w i.val a) r j t = pin S w r j t := by
  have hn : j.val ≠ i.val := fun e => h (Subtype.ext e)
  simp [pin,L_other w a j t hn,update_of_ne hn]

theorem pin_add (S : Finset ℕ) (r : ℕ) : RowAdd S (fun w => (pin S w r).det) := by
  intro w p hp a b
  let i : S := ⟨p,hp⟩
  refine det_row_add i
    (fun u v hu => (pin_other w a r i u v hu).trans (pin_other w b r i u v hu).symm)
    (fun u v hu => (pin_other w a r i u v hu).trans (pin_other w (a+b) r i u v hu).symm) ?_
  funext j
  by_cases h : i.val = r
  · simp only [pin, of_apply, ite_eq_left h, Pi.add_apply]
    by_cases h' : i = j
    · subst j; simp [i]
    · simp [h']
  · simp only [pin, of_apply, ite_eq_right h, Pi.add_apply]
    exact L_add w a b i j

theorem connected_add (S : Finset ℕ) : RowAdd S (connected S) := by
  intro w p hp a b
  unfold connected
  rw [← mul_add, ← sum_add_distrib]
  exact congrArg (total S * ·) (sum_congr rfl fun r _ => pin_add S r w p hp a b)

theorem pointed_add (S : Finset ℕ) (r : ℕ) : RowAdd S (pointed S r) := by
  intro w p hp a b
  unfold pointed
  rw [← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : r ∈ U
  · simp only [ite_eq_left h]
    by_cases hu : p ∈ U
    · have hn : p ∉ S \ U := fun hx => (mem_sdiff.mp hx).2 hu
      rw [mass_congr (update_out w hn _), mass_congr (update_out w hn a),
        mass_congr (update_out w hn b), connected_add U w p hu, add_mul]
    · rw [connected_congr (update_out w hu _), connected_congr (update_out w hu a),
        connected_congr (update_out w hu b), mass_add _ w p (mem_sdiff.mpr ⟨hp,hu⟩), mul_add]
  · simp [h]

end
end HqqPT.Forest

end

-- Twists.Forest.Components
section

/-! The component of p is the set of vertices taking the same value as
p under every edge-invariant bit function. This describes both the
kernel of a deterministic Laplacian and the unique contributing cut. -/

namespace HqqPT.Forest
open Matrix Finset Smith
open scoped Classical
noncomputable section

variable {S U : Finset ℕ} {f : ℕ → ℕ} {p r : ℕ}

def FixedOn (S : Finset ℕ) (f : ℕ → ℕ) (x : ℕ → Bit) : Prop :=
  ∀ i ∈ S, x (f i) = x i

def component (S : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  S.filter fun i => ∀ x : ℕ → Bit, FixedOn S f x → x i = x p

theorem mem_component : p ∈ S → p ∈ component S f p :=
  fun hp => mem_filter.mpr ⟨hp,fun _ _ => rfl⟩

theorem component_sub : component S f p ⊆ S := filter_subset _ _

theorem comp_mem (h : Stable S f) (i : ℕ) (hi : i ∈ S) :
    f i ∈ component S f p ↔ i ∈ component S f p := by
  simp only [component,mem_filter,h i hi,hi,true_and]
  exact ⟨fun e x hx => (hx i hi).symm.trans (e x hx),
    fun e x hx => (hx i hi).trans (e x hx)⟩

theorem comp_stable (h : Stable S f) : Stable (component S f p) f :=
  fun i hi => (comp_mem h i (component_sub hi)).mpr hi

theorem rest_stable (h : Stable S f) : Stable (S \ component S f p) f := by
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨h i hi,fun e => hn ((comp_mem h i hi).mp e)⟩

theorem L_mul (h : Stable S f) (x : S → Bit) (i : S) :
    (L S (choice f) *ᵥ x) i = x ⟨f i,h i i.property⟩ + x i := by
  let j : S := ⟨f i,h i i.property⟩
  have eq (q : S) : f i = q.val ↔ j = q := ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  change _ = x j + x i
  simp [mulVec,dotProduct,L_choice h,eq,add_mul,ite_mul,sum_add_distrib]

theorem L_rows (h : Stable S f) : L S (choice f) *ᵥ 1 = 0 := by
  funext i
  rw [L_mul h]
  exact twice 1

theorem fixed_eq (h : Stable S f) (hk : FullKer (L S (choice f)))
    (x : ℕ → Bit) (hx : FixedOn S f x) (hi : p ∈ S) (hj : r ∈ S) : x p = x r := by
  let v : S → Bit := fun i => x i
  have hv : L S (choice f) *ᵥ v = 0 := by
    funext i
    rw [L_mul h]
    exact (congrArg (· + x i) (hx i i.property)).trans (twice _)
  rcases hk v hv with e|e <;> exact (congrFun e ⟨p,hi⟩).trans (congrFun e ⟨r,hj⟩).symm

theorem comp_full (h : Stable S f) (hp : p ∈ S) :
    FullKer (L (component S f p) (choice f)) := by
  let W := component S f p
  let a : W := ⟨p,mem_component hp⟩
  intro x hx
  have he : FixedOn S f (extend x) := by
    intro i hi
    by_cases hw : i ∈ W
    · let b : W := ⟨i,hw⟩
      let c : W := ⟨f i,comp_stable h i hw⟩
      have eq := congrFun hx b
      rw [L_mul (comp_stable h)] at eq
      have ex : x c = x b := by
        exact add_right_cancel (eq.trans (twice (x b)).symm)
      exact (extend_apply x c).trans (ex.trans (extend_apply x b).symm)
    · have hn : f i ∉ W := mt (comp_mem h i hi).mp hw
      unfold W at hw hn
      simp [extend,hw,hn]
  have ex (i : W) : x i = x a :=
    (extend_apply x i).symm.trans (((mem_filter.mp i.property).2 (extend x) he).trans
      (extend_apply x a))
  by_cases hz : x a = 0
  · exact .inl (funext fun i => (ex i).trans hz)
  · exact .inr (funext fun i => (ex i).trans (one_of_ne_zero hz))

theorem pin_root (hr : r ∈ S) (hd : (pin S (choice f) r).det ≠ 0) : f r = r := by
  by_contra hn
  apply hd
  apply det_eq_zero_of_row_eq_zero (⟨r,hr⟩ : S)
  intro j
  simp [pin,choice,unitRow,hn]

theorem root_row (h : Stable S f) (a : S) (ha : f a = a.val) (j : S) :
    L S (choice f) a j = 0 := by
  simp only [L_choice h,ha,Subtype.val_inj,twice]

theorem pin_anchor (a : S) (ha : f a = a.val) :
    pin S (choice f) a = anchor (L S (choice f)) a := by
  ext i j
  by_cases hi : i = a
  · subst i
    simp [pin,anchor,choice,unitRow,ha,Pi.single_apply,eq_comm]
  · simp [pin,anchor,updateRow_apply,hi]

theorem pin_full (h : Stable S f) (a : S) (ha : f a = a.val) :
    (pin S (choice f) a).det ≠ 0 ↔ FullKer (L S (choice f)) := by
  rw [pin_anchor a ha]
  exact anchor_iff _ _ (L_rows h) (fun x _ => by simp [mulVec,dotProduct,root_row h a ha])

theorem connected_full (hd : connected S (choice f) ≠ 0) :
    FullKer (L S (choice f)) := by
  by_contra hn
  have hz (r : ℕ) (hr : r ∈ S) : (pin S (choice f) r).det = 0 := by
    by_contra he
    exact hn ((pin_full (connected_stable hd) ⟨r,hr⟩ (pin_root hr he)).mp he)
  exact hd (by rw [connected,sum_eq_zero hz,mul_zero])

theorem mass_full (h : Stable S f) (hp : p ∈ S) (hk : FullKer (L S (choice f))) :
    mass S (choice f) = connected S (choice f) := by
  by_cases he : ∃ r ∈ S, f r = r
  · obtain ⟨r,hr,he⟩ := he
    let a : S := ⟨r,hr⟩
    have hd : (pin S (choice f) r).det ≠ 0 := (pin_full h a he).mpr hk
    have hn (i : ℕ) (hi : i ∈ S) (hne : i ≠ r) : f i ≠ i := by
      intro hh
      apply hd
      apply det_eq_zero_of_row_eq_zero (⟨i,hi⟩ : S)
      intro j
      rw [pin,of_apply,ite_eq_right (show (⟨i,hi⟩ : S).val ≠ r from hne)]
      exact root_row h ⟨i,hi⟩ hh j
    have hz : roots S (choice f) = Pi.single a 1 := by
      funext i
      by_cases hi : i = a
      · subst i; simp [roots,choice,unitRow,a,he]
      · have hne := hn i i.property (fun e => hi (Subtype.ext e))
        simp [roots,choice,unitRow,hne,hi]
    rw [mass,hz,root_det _ _ a (L_rows h) (root_row h a he) hk,connected,
      sum_eq_single_of_mem r hr,one_of_ne_zero hd,mul_one]
    · exact sum_coe_sort S negBit
    · intro i hi hne
      by_contra hd'
      exact hn i hi hne (pin_root hi hd')
  · have hn (i : ℕ) (hi : i ∈ S) : f i ≠ i := fun e => he ⟨i,hi,e⟩
    have hz (i : ℕ) (hi : i ∈ S) : (pin S (choice f) i).det = 0 := by
      by_contra hd
      exact hn i hi (pin_root hi hd)
    rw [connected,sum_eq_zero hz,mul_zero,mass]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    have hd : (L S (choice f))ᵀ.det = 0 := by
      rw [det_transpose]
      exact (L S (choice f)).exists_mulVec_eq_zero_iff.mp
        ⟨1,fun e => one_ne_zero (congrFun e ⟨p,hp⟩),L_rows h⟩
    obtain ⟨b,hb,hb'⟩ := (L S (choice f))ᵀ.exists_mulVec_eq_zero_iff.mpr hd
    refine ⟨Sum.elim 0 b,fun e => hb (funext fun i => congrFun e (.inr i)),form_ker.mpr ?_⟩
    change diagonal (signs S) *ᵥ (0 : S → Bit) = (L S (choice f))ᵀ *ᵥ b ∧
      L S (choice f) *ᵥ 0 = diagonal (roots S (choice f)) *ᵥ b
    rw [mulVec_zero,hb',mulVec_zero]
    refine ⟨rfl,funext fun i => ?_⟩
    simp [mulVec_diagonal,roots,choice,unitRow,hn i i.property]

theorem component_unique (hu : U ⊆ S) (hp : p ∈ U)
    (hc : connected U (choice f) ≠ 0) (hm : mass (S \ U) (choice f) ≠ 0) :
    U = component S f p := by
  have hU := connected_stable hc
  have hV := mass_stable hm
  apply Subset.antisymm
  · intro i hi
    exact mem_filter.mpr ⟨hu hi,fun x hx =>
      fixed_eq hU (connected_full hc) x (fun a ha => hx a (hu ha)) hi hp⟩
  · intro i hi
    let x : ℕ → Bit := fun t => if t ∈ U then 1 else 0
    have hx : FixedOn S f x := by
      intro a ha
      by_cases he : a ∈ U
      · simp [x,he,hU a he]
      · simp [x,he,(mem_sdiff.mp (hV a (mem_sdiff.mpr ⟨ha,he⟩))).2]
    have eq := (mem_filter.mp hi).2 x hx
    by_contra hn
    simp [x,hn,hp] at eq

theorem deterministic (S : Finset ℕ) (p : ℕ) (hp : p ∈ S) (f : ℕ → ℕ) (h : Stable S f) :
    mass S (choice f) = pointed S p (choice f) := by
  let W := component S f p
  have hw : W ⊆ S := component_sub
  have hpw : p ∈ W := mem_component hp
  have he := mass_union (comp_stable (p := p) h) (rest_stable (p := p) h)
    disjoint_sdiff_self_right
  rw [union_sdiff_of_subset hw] at he
  rw [pointed,sum_eq_single_of_mem W (mem_powerset.mpr hw),ite_eq_left hpw,he,
    mass_full (comp_stable h) hpw (comp_full h hp)]
  intro U hu hn
  split
  · rename_i hpu
    by_cases hc : connected U (choice f) = 0
    · rw [hc,zero_mul]
    by_cases hm : mass (S \ U) (choice f) = 0
    · rw [hm,mul_zero]
    exact (hn (component_unique (mem_powerset.mp hu) hpu hc hm)).elim
  · rfl

end
end HqqPT.Forest

/-! Separate additivity lets us reduce to deterministic tables without
indexing or matching any sums over functions. -/

namespace HqqPT.Forest
open Matrix Finset Smith Function
noncomputable section

variable {S : Finset ℕ} {p : ℕ}

private theorem one_row (p : ℕ) {i : ℕ} (hi : i ∈ S) (w : Table)
    (h : ∀ q ∈ S,
      mass S (update w i (unitRow q)) = pointed S p (update w i (unitRow q))) :
    mass S w = pointed S p w := by
  let D := fun a => mass S (update w i a) + pointed S p (update w i a)
  have hadd (a b : ℕ → Bit) : D (a+b) = D a + D b := by
    unfold D
    rw [mass_add S w i hi,pointed_add S p w i hi]
    abel
  have hz : D 0 = 0 := by
    have he := hadd 0 0
    rwa [zero_add,twice] at he
  let v := fun q => if w i q = 0 then (0 : ℕ → Bit) else unitRow q
  have hu (U : Finset ℕ) (hs : U ⊆ S) : D (∑ q ∈ U, v q) = 0 := by
    induction U using Finset.induction_on with
    | empty => simpa using hz
    | @insert q U hq ih =>
      rw [sum_insert hq,hadd,ih (subset_trans (subset_insert _ _) hs),add_zero]
      unfold v
      split
      · exact hz
      · unfold D
        rw [h q (hs (mem_insert_self _ _)),twice]
  have he : Agree S (update w i (∑ q ∈ S, v q)) w := by
    intro a ha b hb
    by_cases e : a = i
    · subst a
      rw [update_self,Finset.sum_apply,sum_eq_single_of_mem b hb]
      · by_cases h0 : w i b = 0
        · simp [v,h0]
        · simp [v,one_of_ne_zero h0,unitRow]
      · intro q _ hq
        by_cases h0 : w i q = 0 <;> simp [v,h0,unitRow,hq]
    · rw [update_of_ne e]
  have hd := hu S Subset.rfl
  unfold D at hd
  rw [mass_congr he,pointed_congr he] at hd
  exact add_right_cancel (hd.trans (twice _).symm)

private theorem many_rows (hp : p ∈ S) (U : Finset ℕ) (hs : U ⊆ S)
    (w : Table) (hw : ∀ i ∈ S, i ∉ U → ∃ q ∈ S, ∀ j ∈ S, w i j = unitRow q j) :
    mass S w = pointed S p w := by
  induction U using Finset.induction_on generalizing w with
  | empty =>
    have e (i : S) : ∃ q ∈ S, ∀ j ∈ S, w i j = unitRow q j :=
      hw i i.property (notMem_empty _)
    choose q hq he using e
    let f := fun i => if h : i ∈ S then q ⟨i,h⟩ else i
    have hf : Stable S f := by
      intro i hi
      simpa [f,hi] using hq ⟨i,hi⟩
    have ha : Agree S w (choice f) := by
      intro i hi j hj
      simpa [choice,f,hi] using he ⟨i,hi⟩ j hj
    rw [mass_congr ha,pointed_congr ha,deterministic S p hp f hf]
  | @insert i U hi ih =>
    apply one_row p (hs (mem_insert_self i U))
    intro q hq
    apply ih (subset_trans (subset_insert _ _) hs)
    intro a ha hn
    by_cases e : a = i
    · subst a
      exact ⟨q,hq,fun j _ => by rw [update_self]⟩
    · obtain ⟨r,hr,he⟩ := hw a ha (by simp [e,hn])
      exact ⟨r,hr,fun j hj => by rw [update_of_ne e,he j hj]⟩

theorem forest_expansion (hp : p ∈ S) (w : Table) : mass S w = pointed S p w :=
  many_rows hp S Subset.rfl w fun _ h h' => (h' h).elim

end
end HqqPT.Forest

end

-- Twists.Forest.Weights
section

/-! Apply the forest formulas to the arithmetic weights. Reciprocity
makes every row redundant when the sign sum of the component is odd. -/

namespace HqqPT.Forest
open Matrix Finset Smith Function
open scoped Classical
noncomputable section

variable {S : Finset ℕ}

def OddPrimes (S : Finset ℕ) := ∀ i ∈ S, Nat.Prime i ∧ i ≠ 2

theorem OddPrimes.sub {U : Finset ℕ} (h : OddPrimes S) (hu : U ⊆ S) : OddPrimes U :=
  fun i hi => h i (hu hi)

theorem L_weights (S : Finset ℕ) : L S weights = lap S := by
  ext i j
  simp only [L,lap,Matrix.add_apply,edges,of_apply,diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
    rw [← add_sum_erase S (weights i) i.property, ← add_sum_erase S (bit i) i.property,
      ← add_assoc, ← add_assoc, twice, twice, zero_add, zero_add]
    refine sum_congr rfl fun j hj => ?_
    exact ite_eq_right (mem_erase.mp hj).1.symm
  · have hn : i.val ≠ j.val := fun e => h (Subtype.ext e)
    simp [h,weights,hn]

theorem roots_weights (S : Finset ℕ) : roots S weights = twos S := by
  funext i; simp [roots,weights,twos]

theorem odd_columns (ho : OddPrimes S) (hy : total S = 1) : (lap S)ᵀ *ᵥ 1 = 0 := by
  have h := congrArg (fun M : Matrix S S Bit => M *ᵥ 1) (lap_recip ho)
  have ht : signs S ⬝ᵥ 1 = 1 := (dotProduct_one _).trans ((sum_coe_sort S negBit).trans hy)
  change (lap S + (lap S)ᵀ) *ᵥ 1 = _ at h
  rw [add_mulVec,lap_rows,zero_add,add_mulVec,vecMulVec_mulVec,ht] at h
  change (lap S)ᵀ *ᵥ 1 = diagonal (signs S) *ᵥ 1 + (1 : MulOpposite Bit) • signs S at h
  rw [h,one_smul]
  funext i
  rw [Pi.add_apply,mulVec_diagonal,Pi.one_apply,mul_one,twice]
  rfl

theorem anchor_bit (ho : OddPrimes S) (hy : total S = 1) (r : S) :
    (anchor (lap S) r).det = if g S then 1 else 0 := by
  have hr (v : S → Bit) (hv : ∀ i, i ≠ r → (lap S *ᵥ v) i = 0) :
      (lap S *ᵥ v) r = 0 := by
    have h := dotProduct_transpose_mulVec (lap S) v 1
    rw [odd_columns ho hy,dotProduct_zero,one_dotProduct,sum_eq_single r] at h
    · exact h.symm
    · exact fun i _ hi => hv i hi
    · simp
  have eq := anchor_iff (lap S) r (lap_rows S) hr
  split
  · rename_i hg
    exact one_of_ne_zero (eq.mpr hg)
  · rename_i hg
    by_contra hn
    exact hg (eq.mp hn)

theorem pin_weight (r : S) :
    (pin S weights r).det = bit r 2 * (anchor (lap S) r).det := by
  have he : pin S weights r =
      (lap S).updateRow r ((bit r 2) • Pi.single r (1 : Bit)) := by
    ext i j
    by_cases h : i = r
    · subst i
      simp [pin,updateRow_apply,Pi.single_apply,weights,eq_comm]
    · simp [pin,h,updateRow_apply,L_weights]
  rw [he,det_updateRow_smul]
  rfl

def force (r : ℕ) : Table := update weights r (unitRow r)

theorem pin_force (r : S) : pin S (force r) r = anchor (lap S) r := by
  ext i j
  by_cases h : i = r
  · subst i
    simp [pin,force,unitRow,anchor,Pi.single_apply,eq_comm]
  · have hn : i.val ≠ r.val := fun e => h (Subtype.ext e)
    have he : L S (force r) i j = L S weights i j := by
      simp [force,L,update_of_ne hn]
    simp [pin,he,anchor,updateRow_apply,h,L_weights]

theorem force_row (r : S) (j : S) : L S (force r) r j = 0 := by
  simp only [force,L,of_apply,update_self,unitRow]
  have hsum : (∑ q ∈ S, if r.val = q then (1 : Bit) else 0) = 1 := by simp [r.property]
  simp only [hsum,Subtype.val_inj,twice]

theorem connected_force (r : S) :
    connected S (force r) = total S * (anchor (lap S) r).det := by
  rw [connected,sum_eq_single_of_mem r.val r.property,pin_force]
  intro q _ hn
  apply det_eq_zero_of_row_eq_zero r
  intro j
  simp [pin,hn.symm,force_row]

private theorem force_off (r : S) (a b : S ⊕ S) (ha : a ≠ .inr r) (hb : b ≠ .inr r) :
    form (L S (force r)) (signs S) (roots S (force r)) a b =
      form (lap S) (signs S) (twos S) a b := by
  rw [← L_weights,← roots_weights]
  have hL (i j : S) (hi : i ≠ r) : L S (force r) i j = L S weights i j := by
    have hn : i.val ≠ r.val := fun e => hi (Subtype.ext e)
    simp [L,force,update_of_ne hn]
  rcases a with (i|i) <;> rcases b with (j|j)
  · rfl
  · exact hL j i (fun e => hb (congrArg Sum.inr e))
  · exact hL i j (fun e => ha (congrArg Sum.inr e))
  · have hn : i.val ≠ r.val := fun e => ha (congrArg Sum.inr (Subtype.ext e))
    simp [form,roots,diagonal_apply,force,update_of_ne hn]

theorem special_sum (s : Constraints (lap S) (signs S) (twos S)) :
    (∑ r ∈ S, negBit r * mass S (force r)) = 1 := by
  obtain ⟨v,hm,hy,hu⟩ := radical s
  have hv : v ≠ 0 := by
    intro he
    rw [he,dotProduct_zero] at hy
    exact zero_ne_one hy
  have h (r : S) : mass S (force r) = v (.inr r) := by
    refine isolated_det (form_symm _ _ _) hv hm hu (.inr r) ?_ (force_off r)
    rintro (j|j)
    · simp [form,force_row]
    · simp [form,diagonal_apply,roots,force,unitRow]
  rw [second_dot] at hy
  rw [← sum_coe_sort S (fun r => negBit r * mass S (force r))]
  rw [← hy]
  apply Finset.sum_congr rfl
  intro r _
  exact congrArg (negBit r * ·) (h r)

theorem residues (ho : OddPrimes S) :
    total S = (if (∏ p ∈ S, p) % 4 = 3 then 1 else 0) ∧
    (∑ p ∈ S, bit p 2) =
      (if (∏ p ∈ S, p) % 8 = 3 ∨ (∏ p ∈ S, p) % 8 = 5 then 1 else 0) := by
  let n := ∏ p ∈ S, p
  have hp : n.primeFactors = S := Nat.primeFactors_prod (fun p h => (ho p h).1)
  have hs : Squarefree n := by simpa only [hp] using Nat.squarefree_prod_primeFactors n
  have hn : n % 2 = 1 := by
    change n ≡ 1 [MOD 2]
    exact Nat.ModEq.prod_one fun p h =>
      (ho p h).1.mod_two_eq_one_iff_ne_two.mpr (ho p h).2
  simpa only [hp,total] using And.intro (negBit_prod hs hn) (twoBit_prod hs hn)

theorem connected_weights (ho : OddPrimes S) :
    connected S weights = if Good 3 S then 1 else 0 := by
  have hr := residues ho
  by_cases hy : total S = 1
  · have h4 : (∏ p ∈ S, p) % 4 = 3 := by
      by_contra hn
      rw [hr.1,ite_eq_right hn] at hy
      exact zero_ne_one hy
    have hne : S.Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he] at h4
      simp at h4
    have hsum : (∑ r ∈ S, (pin S weights r).det) =
        (∑ r ∈ S, bit r 2) * (if g S then 1 else 0) := by
      rw [sum_mul]
      exact sum_congr rfl fun r h => (pin_weight (S := S) ⟨r,h⟩).trans
        (congrArg (bit r 2 * ·) (anchor_bit ho hy ⟨r,h⟩))
    have hn : (∏ p ∈ S, p) % 8 ≠ 5 := by omega
    rw [connected,hy,one_mul,hsum,hr.2]
    by_cases hg : g S <;> simp [Good,hne,hg,hn]
  · have hz : total S = 0 := by by_contra hn; exact hy (one_of_ne_zero hn)
    have hn : ¬ Good 3 S := by
      rintro ⟨_,_,h3⟩
      exact hy (hr.1.trans (ite_eq_left (by omega)))
    rw [connected,hz,zero_mul,ite_eq_right hn]

end
end HqqPT.Forest

end

-- Twists.Forest
section

/-!
Forest parity, following RankTheory/Forest.md and the case 5(b) in
Smith, arXiv:1603.08479, Theorem 2.2. The ordinary component recursion
and the special root use the same pointed expansion. The special root
is constrained to the selected component by giving it only a loop.
-/

namespace HqqPT.Forest
open Matrix Finset Smith
open scoped Classical
noncomputable section

variable {S T : Finset ℕ} {c : Finset ℕ → Bit}

theorem ordinary (ho : OddPrimes S) (p : ℕ) (hp : p ∈ S) :
    mass S weights =
      ∑ U ∈ S.powerset, if p ∈ U ∧ Good 3 U then mass (S \ U) weights else 0 := by
  rw [forest_expansion hp,pointed]
  refine sum_congr rfl fun U hu => ?_
  rw [connected_weights (ho.sub (mem_powerset.mp hu))]
  by_cases h : p ∈ U <;> by_cases hg : Good 3 U <;> simp [h,hg]

theorem mass_eq (ho : OddPrimes S) (hc : RecOn S c) (ht : T ⊆ S) :
    mass T weights = c T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · rw [hc.1,mass]
      exact Matrix.det_isEmpty
    rw [ordinary (ho.sub ht) p hp,hc.2 T ht p hp]
    refine sum_congr rfl fun U _ => ?_
    split
    · rename_i h
      exact ih (T \ U) ⟨sdiff_subset,fun he => (mem_sdiff.mp (he hp)).2 h.1⟩
        (subset_trans sdiff_subset ht)
    · rfl

private theorem allowed (hc : RecOn S c) (ht : T ⊆ S) (hne : c T ≠ 0) :
    (∏ p ∈ T, p) % 8 = 1 ∨ (∏ p ∈ T, p) % 8 = 3 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · simp
    rw [hc.2 T ht p hp] at hne
    obtain ⟨U,hu,hU⟩ := exists_ne_zero_of_sum_ne_zero hne
    split at hU
    · rename_i he
      have hs : T \ U ⊂ T :=
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hp)).2 he.1⟩
      have hr := ih _ hs (subset_trans sdiff_subset ht) hU
      rw [← prod_sdiff (mem_powerset.mp hu) (f := fun p => p),Nat.mul_mod,he.2.2.2]
      rcases hr with h|h <;> rw [h] <;> decide
    · exact (hU rfl).elim

private def special (U : Finset ℕ) : Bit := total U * (if g U then 1 else 0)

private theorem force_component (ho : OddPrimes S) (r : ℕ) (hr : r ∈ S) :
    connected S (force r) = special S := by
  rw [connected_force (S := S) ⟨r,hr⟩,special]
  by_cases h : total S = 1
  · rw [anchor_bit ho h]
  · have hz : total S = 0 := by by_contra hn; exact h (one_of_ne_zero hn)
    rw [hz,zero_mul,zero_mul]

private theorem force_sum (ho : OddPrimes S) (hc : RecOn S c) (r : ℕ) (hr : r ∈ S) :
    mass S (force r) =
      ∑ U ∈ S.powerset, if r ∈ U then special U * c (S \ U) else 0 := by
  rw [forest_expansion hr,pointed]
  refine sum_congr rfl fun U hu => ?_
  by_cases h : r ∈ U
  · have hn : r ∉ S \ U := fun e => (mem_sdiff.mp e).2 h
    have he : Agree (S \ U) (force r) weights := update_out weights hn _
    rw [ite_eq_left h,ite_eq_left h,force_component (ho.sub (mem_powerset.mp hu)) r h,
      mass_congr he,mass_eq ho hc sdiff_subset]
  · simp [h]

private theorem collect (hu : T ⊆ S) (b : Bit) :
    (∑ r ∈ S, negBit r * (if r ∈ T then special T * b else 0)) = special T * b := by
  calc
    _ = ∑ r ∈ T, negBit r * (if r ∈ T then special T * b else 0) :=
      (sum_subset hu fun i _ hn => by simp [hn]).symm
    _ = total T * (special T * b) := by
      rw [total,sum_mul]
      exact sum_congr rfl fun r hr => by rw [ite_eq_left hr]
    _ = _ := by rw [special,← mul_assoc,← mul_assoc,idempotent]

private theorem special_seven (ho : OddPrimes S) (hc : RecOn S c)
    (h5 : (∏ p ∈ S, p) % 8 = 5) (ht : T ⊆ S) :
    special T * c (S \ T) = if Good 7 T then c (S \ T) else 0 := by
  by_cases hz : c (S \ T) = 0
  · simp [hz]
  have hprod := h5
  rw [← prod_sdiff ht (f := fun p => p), Nat.mul_mod] at hprod
  have hm : (∏ p ∈ T, p) % 8 = 5 ∨ (∏ p ∈ T, p) % 8 = 7 := by
    rcases allowed hc sdiff_subset hz with h|h <;> rw [h] at hprod <;> omega
  have he : T.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hm
    simp at hm
  rw [special,(residues (ho.sub ht)).1]
  rcases hm with h|h
  · have hn : (∏ p ∈ T, p) % 4 ≠ 3 := by omega
    simp [hn,Good,h]
  · have hy : (∏ p ∈ T, p) % 4 = 3 := by omega
    by_cases hg : g T <;> simp [hy,Good,h,he,hg]

theorem parity_of_constraints (ho : OddPrimes S) (h5 : (∏ p ∈ S, p) % 8 = 5)
    (s : Constraints (lap S) (signs S) (twos S)) (hc : RecOn S c) :
    (∑ U ∈ S.powerset, if Good 7 U then c (S \ U) else 0) = 1 := by
  have h := special_sum s
  have e (r : ℕ) (hr : r ∈ S) :
      negBit r * mass S (force r) =
        ∑ U ∈ S.powerset, negBit r * (if r ∈ U then special U * c (S \ U) else 0) := by
    rw [force_sum ho hc r hr,mul_sum]
  rw [sum_congr rfl e,sum_comm] at h
  refine Eq.trans (sum_congr rfl fun U hu => ?_) h
  have ht := mem_powerset.mp hu
  rw [collect ht,special_seven ho hc h5 ht]

theorem parity {N j : ℕ} (hs : Squarefree N) (h8 : N % 8 = 5)
    (hj : j ∣ N) (hj8 : j % 8 = 7) (hr : Rigid N.primeFactors j.primeFactors)
    {c : Finset ℕ → Bit} (hc : RecOn N.primeFactors c) :
    (∑ U ∈ N.primeFactors.powerset,
      if Good 7 U then c (N.primeFactors \ U) else 0) = 1 := by
  apply parity_of_constraints _ _ (constraints hs h8 hj hj8 hr) hc
  · intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, (Nat.odd_iff.mpr (by omega : N % 2 = 1)).ne_two_of_dvd_nat
      (Nat.dvd_of_mem_primeFactors hp)⟩
  · rwa [Nat.prod_primeFactors_of_squarefree hs]

end
end HqqPT.Forest

end
