import Mathlib
import Conjectures.LanglandsBridges.CosetCoinvariantModulus

section
noncomputable section
namespace Osc61
open MeasureTheory

abbrev L (K : Type) := K × K
abbrev V (K : Type) (j : ℕ) := Fin j → L K

variable {K : Type} [Field K]

def mul (a b : K) (x y : L K) : L K :=
  (x.1*y.1 + b*x.2*y.2, x.1*y.2 + x.2*y.1 + a*x.2*y.2)
def bar (a : K) (x : L K) : L K := (x.1 + a*x.2, -x.2)
def nm (a b : K) (x : L K) := x.1^2 + a*x.1*x.2 - b*x.2^2
def tr (a : K) (x : L K) := 2*x.1 + a*x.2
def herm (a : K) {j : ℕ} (T : Matrix (Fin j) (Fin j) (L K)) :=
  ∀ i l, T i l = bar a (T l i)
def det (a b : K) {j : ℕ} (T : Matrix (Fin j) (Fin j) (L K)) :=
  ∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ).val : ℤ) •
    (List.ofFn (fun i => T i (σ i))).foldl (mul a b) (1,0)
def quad (a b : K) {j : ℕ} (T : Matrix (Fin j) (Fin j) (L K)) (x : V K j) :=
  (∑ i, ∑ l, mul a b (bar a (x i)) (mul a b (T i l) (x l))).1
def pair (a b : K) (x y : L K) := tr a (mul a b (bar a x) y)
def lat {X : Type} [AddCommGroup X] [TopologicalSpace X] (B : AddSubgroup X) :=
  IsCompact (B : Set X) ∧ IsOpen (B : Set X)
def stable {X : Type} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) (f : X → ℂ) (r : ℂ) :=
  ∃ B : AddSubgroup X, lat B ∧ ∀ A : AddSubgroup X, lat A → B ≤ A →
    (∫ x in (A : Set X), f x ∂m) = r

def absK [MeasurableSpace K] (μ : Measure K) (U : Set K) (x : K) :=
  (μ ((fun y => x*y) '' U)).toReal / (μ U).toReal

def settled {X : Type} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) (f : X → ℂ) (r : ℂ) :=
  ∃ B : AddSubgroup X, lat B ∧ ∀ A : Set X, IsCompact A → (B : Set X) ⊆ A →
    (∀ x ∈ A, ∀ y ∈ B, x + y ∈ A) → (∫ x in A, f x ∂m) = r

theorem settled.stable {X : Type} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    {m : Measure X} {f : X → ℂ} {r : ℂ} (h : settled m f r) : stable m f r := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun A hA hle => h _ hA.1 hle (fun _ hx _ hy => A.add_mem hx (hle hy))⟩

open scoped Pointwise

theorem lat.sup {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {A B : AddSubgroup X} (hA : lat A) (hB : lat B) : lat (A ⊔ B) := by
  unfold lat
  rw [show ((A ⊔ B : AddSubgroup X) : Set X) = (A : Set X) + (B : Set X) from Set.ext fun _ => AddSubgroup.mem_sup]
  exact ⟨hA.1.add hB.1, hA.2.add_right⟩

theorem stable.unique {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] {m : Measure X} {f : X → ℂ} {r s : ℂ}
    (hr : stable m f r) (hs : stable m f s) : r = s := by
  obtain ⟨A,hA,hr⟩ := hr
  obtain ⟨B,hB,hs⟩ := hs
  exact (hr _ (hA.sup hB) le_sup_left).symm.trans (hs _ (hA.sup hB) le_sup_right)

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory Filter
open scoped ENNReal NNReal
variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

def nScale (x : K) : ℝ≥0 := by
  classical
  exact if hx : x ≠ 0 then addEquivAddHaarChar (ContinuousAddEquiv.mulLeft (Units.mk0 x hx)) else 0

omit [ContinuousInv₀ K] [T2Space K] [SecondCountableTopology K] in
lemma nScale_eq {x : K} (hx : x ≠ 0) :
    nScale x = addEquivAddHaarChar (ContinuousAddEquiv.mulLeft (Units.mk0 x hx)) := by
  simp [nScale, hx]

lemma nScale_pos {x : K} (hx : x ≠ 0) : 0 < nScale x := by
  rw [nScale_eq hx]
  exact addEquivAddHaarChar_pos _

lemma nScale_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : nScale (x*y) = nScale x * nScale y := by
  rw [nScale_eq (mul_ne_zero hx hy), nScale_eq hx, nScale_eq hy, ← addEquivAddHaarChar_trans]
  congr 1
  apply ContinuousAddEquiv.ext
  intro z
  change (x*y)*z = y*(x*z)
  ring

lemma nScale_one : nScale (1 : K) = 1 := by
  rw [nScale_eq one_ne_zero, ← addEquivAddHaarChar_refl (G := K)]
  congr 1
  apply ContinuousAddEquiv.ext
  intro z
  exact one_mul z

lemma nScale_inv {x : K} (hx : x ≠ 0) : nScale x⁻¹ = (nScale x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← nScale_mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, nScale_one]

variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)
include hu huc hun

lemma absK_eq {x : K} (hx : x ≠ 0) : absK μ U x = (nScale x : ℝ) := by
  have hv : (μ U).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hu.measure_pos μ hun).ne' (huc.measure_lt_top.ne)).ne'
  let e := ContinuousAddEquiv.mulLeft (Units.mk0 x hx)
  have h := addEquivAddHaarChar_smul_preimage μ (X := e '' U) e
  rw [Set.preimage_image_eq _ e.injective, Measure.nnreal_smul_coe_apply] at h
  unfold absK
  rw [nScale_eq hx]
  change (μ (e '' U)).toReal / _ = _
  rw [← h, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_div_cancel_right₀ _ hv]

lemma absK_one : absK μ U 1 = 1 := by
  rw [absK_eq μ U hu huc hun one_ne_zero, nScale_one, NNReal.coe_one]

lemma absK_pos {x : K} (hx : x ≠ 0) : 0 < absK μ U x := by
  rw [absK_eq μ U hu huc hun hx]
  exact nScale_pos hx

lemma absK_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    absK μ U (x*y) = absK μ U x * absK μ U y := by
  rw [absK_eq μ U hu huc hun (mul_ne_zero hx hy), absK_eq μ U hu huc hun hx,
    absK_eq μ U hu huc hun hy, nScale_mul hx hy, NNReal.coe_mul]

end Osc61
end
end

section
noncomputable section
namespace Osc64
open MeasureTheory
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

abbrev I (n : ℕ) := Fin (n+1)
abbrev W (n : ℕ) := Fin (2*(n+1))
abbrev X (K : Type) (n : ℕ) := W n → K
abbrev J (n : ℕ) := I n ⊕ (W n ⊕ I n)
abbrev a : I n → J n := Sum.inl
abbrev b (i : W n) : J n := Sum.inr (Sum.inl i)
abbrev c (i : I n) : J n := Sum.inr (Sum.inr i)
abbrev G (K : Type) (n : ℕ) := Matrix (J n) (J n) K
abbrev D (K : Type) (n : ℕ) := Matrix (W n) (W n) K
abbrev R (K : Type) (n : ℕ) := X K n → ℂ

def V (g : G K n) : Prop :=
  (∀ i j : I n, (j ≤ i → g (a i) (a j) = if i = j then 1 else 0)) ∧
  (∀ i j : I n, (i ≤ j → g (c i) (c j) = if i = j then 1 else 0)) ∧
  (∀ i j : W n, g (b i) (b j) = if i = j then 1 else 0) ∧
  (∀ i j : I n, g (c i) (a j) = 0) ∧
  (∀ i j, g (b i) (a j) = 0 ∧ g (c j) (b i) = 0)
def B (g : G K n) : X K n := fun i => g (b i) (c (Fin.last n))
def z (g : G K n) := g (a (Fin.last n)) (c (Fin.last n))
def chi (ψ : K → ℂ) (g : G K n) := ψ (∑ i : Fin n,
  (g (a i.castSucc) (a i.succ) - g (c i.succ) (c i.castSucc)))
def phase (ψ : K → ℂ) (g : G K n) (x : X K n) :=
  chi ψ g * ψ (z g - ∑ i, g (a (Fin.last n)) (b i) * (x i + B g i))
def emb (d : D K n) : G K n := Matrix.of fun i j : J n =>
  match i,j with
  | Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) => d u v
  | _, _ => if i = j then 1 else 0
def lev (d : D K n) := ∀ i j : W n,
  ((i.val < n+1 ↔ j.val < n+1) ∨ d i j = 0)
def S [TopologicalSpace K] (f : R K n) := IsLocallyConstant f ∧ HasCompactSupport f
def P (ψ : K → ℂ) (g : G K n) (f : R K n) (x : X K n) :=
  phase ψ g x * f (x + B g)
def O (abs : K → ℝ) (μ₀ : K → ℂ) (d : D K n) (f : R K n) (x : X K n) :=
  μ₀ d.det * (Real.sqrt (abs d.det) : ℂ)⁻¹ * f ((d⁻¹).mulVec x)

def extendsV [TopologicalSpace K] (abs : K → ℝ) (ψ μ₀ : K → ℂ)
    (L : D K n → R K n → R K n) : Prop :=
  (∀ f : R K n, (S f → L 1 f = f ∧
    (∀ᶠ d in nhds (1 : D K n), d.det ≠ 0 → L d f = f))) ∧
  (∀ (d e : D K n) (f : R K n), (d.det ≠ 0 → e.det ≠ 0 → S f →
    L (d*e) f = L d (L e f))) ∧
  (∀ (d : D K n) (f h : R K n) (s : ℂ), (d.det ≠ 0 → S f → S h →
    S (L d f) ∧ L d (f + s • h) = L d f + s • L d h)) ∧
  ∀ (d : D K n) (f : R K n), (d.det ≠ 0 → S f →
    (lev d → L d f = O abs μ₀ d f) ∧
    ∀ g : G K n, (V g → L d (P ψ g f) = P ψ (emb d * g * emb (d⁻¹)) (L d f)))

structure Psi (ψ : K → ℂ) : Prop where
  zero : ψ 0 = 1
  nontrivial : ∃ x, ψ x ≠ 1
  add : ∀ x y, ψ (x+y) = ψ x * ψ y

variable {E : Type} [AddCommGroup E] [Module ℂ E]
def A (E : Type) [AddCommGroup E] [Module ℂ E] (K : Type)
    [TopologicalSpace K] (n : ℕ) := Submodule.span ℂ {f : X K n → E |
      ∃ (v : E) (u : R K n), S u ∧ f = fun x => u x • v}
def Q [TopologicalSpace K] (ψ : K → ℂ) (ρ : G K n → Module.End ℂ E) :=
  Submodule.span ℂ {f : X K n → E | ∃ (g : G K n) (h : X K n → E),
    V g ∧ h ∈ A E K n ∧ f = fun x => (phase ψ g x)⁻¹ • ρ g (h (x+B g)) - h x}
def Z (ψ : K → ℂ) (ρ : G K n → Module.End ℂ E) :=
  Submodule.span ℂ {u : E | ∃ (g : G K n) (v : E), V g ∧
    B g = 0 ∧ u = ρ g v - (chi ψ g * ψ (z g)) • v}


end Osc64
end
end

section
noncomputable section
namespace Osc64
open MeasureTheory
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}


def wing (x : X K n) : G K n :=
  Matrix.of fun i j => match i,j with
    | .inr (.inl u), .inr (.inr v) => if v = Fin.last n then x u else 0
    | _, _ => 0

def shift (x : X K n) : G K n := 1 + wing x

def modu (i : W n) (t : K) : G K n :=
  1 + Matrix.of fun p q => if p = a (Fin.last n) ∧ q = b i then t else 0

lemma shift_V (x : X K n) : V (shift x) := by
  simp [V,shift,wing,a,b,c, Matrix.one_apply]

lemma modu_V (i : W n) (t : K) : V (modu i t) := by
  simp [V,modu,a,b,c, Matrix.one_apply]

lemma shift_B (x : X K n) : B (shift x) = x := by
  ext i
  simp [B,shift,wing,b,c]

lemma modu_B (i : W n) (t : K) : B (modu i t) = 0 := by
  ext j
  simp [B,modu,a,b,c]

lemma shift_zero : shift (0 : X K n) = 1 := by
  ext (i|i|i) (j|j|j) <;> simp [shift,wing]

lemma shift_mul (x y : X K n) : shift x * shift y = shift (x+y) := by
  have hh : wing x * wing y = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    rintro (k|k|k) _
    all_goals rcases i with i|i|i <;> rcases j with j|j|j <;> simp [wing]
  have ha : wing (x+y) = wing x + wing y := by
    ext (i|i|i) (j|j|j) <;> simp [wing,ite_add_ite]
  simp only [shift,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,hh,ha]
  abel

lemma shift_det (x : X K n) : (shift x).det ≠ 0 := by
  have h := congrArg Matrix.det (shift_mul x (-x))
  rw [Matrix.det_mul,add_neg_cancel,shift_zero,Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

lemma shift_cont [TopologicalSpace K] [IsTopologicalRing K] :
    Continuous (shift (K := K) (n := n)) := by
  apply continuous_matrix
  rintro (i|i|i) (j|j|j) <;> simp only [shift, wing, Matrix.add_apply, Matrix.of_apply] <;>
    try split
  all_goals fun_prop

variable {ψ : K → ℂ}
lemma Psi.ne (hψ : Psi ψ) (u : K) : ψ u ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((hψ.add _ (-u)).symm.trans (by simp [hψ.zero]))

lemma phase_ne (hψ : Psi ψ) (g : G K n) (x : X K n) : phase ψ g x ≠ 0 :=
  mul_ne_zero (hψ.ne _) (hψ.ne _)

private lemma pred_ne (i : Fin n) : i.castSucc ≠ i.succ := by
  intro h
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val h)
private lemma ne_pred (i : Fin n) : i.succ ≠ i.castSucc := (pred_ne i).symm

lemma shift_phase (hψ : Psi ψ) (u x : X K n) : phase ψ (shift u) x = 1 := by
  simp [phase,chi,z,shift,wing,a,b,c,pred_ne,ne_pred,
    hψ.zero]

lemma modu_phase (hψ : Psi ψ) (i : W n) (t : K) (x : X K n) :
    phase ψ (modu i t) x = ψ (-(t*x i)) := by
  rw [phase,modu_B]
  simp [chi,z,modu,a,b,c,pred_ne,ne_pred,
    hψ.zero,ite_mul]

lemma phase_zero {g : G K n} (hg : B g = 0) :
    phase ψ g 0 = chi ψ g * ψ (z g) := by simp [phase,hg]

lemma shift_P (hψ : Psi ψ) (u : X K n) (f : R K n) :
    P ψ (shift u) f = fun x => f (x+u) := by ext; simp [P,shift_B,shift_phase hψ]

lemma one_P (hψ : Psi ψ) (f : R K n) : P ψ 1 f = f := by
  simpa [shift_zero] using shift_P hψ 0 f

end Osc64
end
end

section
namespace Osc64
noncomputable section

variable {K : Type} [Field K] {n : ℕ}

theorem V_one (K : Type) [Field K] (n : ℕ) : V (1 : G K n) := by
  simp [V,Matrix.one_apply,a,b,c]

lemma mul_entry (g h : G K n) (i j : J n) :
    (g*h) i j = (∑ t, g i (a t) * h (a t) j) + (∑ t, g i (b t) * h (b t) j) +
      ∑ t, g i (c t) * h (c t) j := by
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,a,b,c,add_assoc]

namespace MatAux

def upper (g : I n → I n → K) :=
  ∀ i j : I n, j ≤ i → g i j = if i = j then 1 else 0

variable {g h : I n → I n → K}

lemma upper_zero (hg : upper g) {i j : I n} (hij : j < i) : g i j = 0 := by
  rw [hg _ _ hij.le,ite_eq_right hij.ne']

lemma upper_mul (hg : upper g) (hh : upper h) {i j : I n} (hij : j ≤ i) :
    (∑ t, g i t * h t j) = if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [hg _ _ le_rfl,hh _ _ hij]
  intro t _ ht
  rcases lt_or_gt_of_ne ht with lt|gt
  · rw [upper_zero hg lt, zero_mul]
  rw [upper_zero hh (hij.trans_lt gt),mul_zero]

lemma upper_adj (hg : upper g) (hh : upper h) (i : Fin n) :
    (∑ t, g i.castSucc t * h t i.succ) = g i.castSucc i.succ + h i.castSucc i.succ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ),
    Finset.sum_eq_single_of_mem i.castSucc (Finset.mem_erase.mpr ⟨Fin.castSucc_lt_succ.ne,Finset.mem_univ _⟩)]
  · simp [hg _ _ le_rfl,hh _ _ le_rfl]
  intro t ht hne
  have ht' := (Finset.mem_erase.mp ht).1
  rcases (show t < i.castSucc ∨ i.succ < t by simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]; simp only [ne_eq, Fin.ext_iff,Fin.val_succ,Fin.val_castSucc] at ht' hne; omega) with lt|gt
  · rw [upper_zero hg lt,zero_mul]
  rw [upper_zero hh gt,mul_zero]

end MatAux

variable {g h : G K n}

lemma V.ba (hg : V g) (i j) : g (b i) (a j) = 0 := (hg.2.2.2.2 i j).1
lemma V.cb (hg : V g) (i j) : g (c i) (b j) = 0 := (hg.2.2.2.2 j i).2
lemma V.ca (hg : V g) (i j) : g (c i) (a j) = 0 := hg.2.2.2.1 i j
lemma V.bb (hg : V g) (i j) : g (b i) (b j) = if i = j then 1 else 0 := hg.2.2.1 i j
lemma V.aa (hg : V g) : MatAux.upper (fun i j => g (a i) (a j)) := hg.1
lemma V.cc (hg : V g) : MatAux.upper (fun i j => g (c j) (c i)) := by
  intro i j hij
  exact (hg.2.1 _ _ hij).trans (if_congr eq_comm rfl rfl)

lemma mul_aa (hh : V h) (i j : I n) :
    (g*h) (a i) (a j) = ∑ t, g (a i) (a t) * h (a t) (a j) := by
  simp [mul_entry,hh.ba,hh.ca]

lemma mul_cc (hg : V g) (i j : I n) :
    (g*h) (c i) (c j) = ∑ t, h (c t) (c j) * g (c i) (c t) := by
  simp [mul_entry,hg.ca,hg.cb,mul_comm]

theorem V_mul (hg : V g) (hh : V h) : V (g*h) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hij
    rw [mul_aa hh]
    exact MatAux.upper_mul hg.aa hh.aa hij
  · intro i j hij
    rw [mul_cc hg]
    exact (MatAux.upper_mul hh.cc hg.cc hij).trans (if_congr eq_comm rfl rfl)
  · intro i j
    simp [mul_entry,hg.ba,hh.cb,hg.bb,hh.bb,mul_ite]
  · intro i j
    simp [mul_entry,hg.ca,hg.cb,hh.ca]
  · intro i j
    simp [mul_entry,hg.ca,hg.cb,hh.ca,hh.cb,hg.ba,hh.ba]


theorem V_det (hg : V g) : g.det ≠ 0 := by
  have h₁ : g.toBlocks₂₁ = 0 := by
    ext (i|i) j
    · exact hg.ba _ _
    · exact hg.ca _ _
  have h₂ : g.toBlocks₂₂.toBlocks₂₁ = 0 := by ext i j; exact hg.cb _ _
  have h₃ : g.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j; rw [Matrix.one_apply]; exact hg.bb _ _
  have h₄ : g.toBlocks₁₁.IsUpperTriangular := fun _ _ h => MatAux.upper_zero hg.aa h
  have h₅ : g.toBlocks₂₂.toBlocks₂₂.IsLowerTriangular := fun _ _ h => MatAux.upper_zero hg.cc h
  have ha (i : I n) : g.toBlocks₁₁ i i = 1 := (hg.1 i i le_rfl).trans (ite_eq_left rfl)
  have hc (i : I n) : g.toBlocks₂₂.toBlocks₂₂ i i = 1 :=
    (hg.2.1 i i le_rfl).trans (ite_eq_left rfl)
  rw [← Matrix.fromBlocks_toBlocks g,h₁,Matrix.det_fromBlocks_zero₂₁,
    ← Matrix.fromBlocks_toBlocks g.toBlocks₂₂,h₂,Matrix.det_fromBlocks_zero₂₁,h₃,
    Matrix.det_of_isUpperTriangular h₄,Matrix.det_of_isLowerTriangular _ h₅]
  simp [ha,hc]

lemma V.al (hg : V g) (i : I n) :
    g (a (Fin.last n)) (a i) = if Fin.last n = i then 1 else 0 := hg.1 _ _ (Fin.le_last _)
lemma V.cl (hg : V g) (i : I n) :
    g (c i) (c (Fin.last n)) = if i = Fin.last n then 1 else 0 := hg.2.1 _ _ (Fin.le_last _)

theorem B_mul (hg : V g) (hh : V h) : B (g*h) = B g + B h := by
  funext i
  simp [B,mul_entry,hg.ba,hg.bb,hh.cl,ite_mul,mul_ite,add_comm]

lemma z_mul (hg : V g) (hh : V h) :
    z (g*h) = z g + z h + ∑ i, g (a (Fin.last n)) (b i) * B h i := by
  simp [z,B,mul_entry,hg.al,hh.cl,ite_mul,mul_ite,add_comm,add_assoc]

lemma mul_ab (hg : V g) (hh : V h) (i : W n) :
    (g*h) (a (Fin.last n)) (b i) = g (a (Fin.last n)) (b i) + h (a (Fin.last n)) (b i) := by
  simp [mul_entry,hg.al,hh.bb,hh.cb,ite_mul,mul_ite,add_comm]

lemma chi_mul {ψ : K → ℂ} (hψ : Psi ψ) (hg : V g) (hh : V h) :
    chi ψ (g*h) = chi ψ g * chi ψ h := by
  unfold chi
  rw [← hψ.add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_aa hh,mul_cc hg,MatAux.upper_adj hg.aa hh.aa i,MatAux.upper_adj hh.cc hg.cc i]
  ring

theorem phase_mul {ψ : K → ℂ} (hψ : Psi ψ) (hg : V g) (hh : V h) (x : X K n) :
    phase ψ (g*h) x = phase ψ g x * phase ψ h (x+B g) := by
  unfold phase
  rw [chi_mul hψ hg hh,mul_mul_mul_comm (chi ψ g) _ (chi ψ h),← hψ.add]
  congr 2
  rw [z_mul hg hh,B_mul hg hh,add_assoc,add_sub_assoc,sub_add_sub_comm,← Finset.sum_add_distrib]
  simp only [mul_ab hg hh, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring


lemma emb_left_a (d : D K n) (g : G K n) (i : I n) (j : J n) :
    (emb d * g) (a i) j = g (a i) j := by
  simp [mul_entry,emb,a,b,c,ite_mul]

lemma emb_left_c (d : D K n) (g : G K n) (i : I n) (j : J n) :
    (emb d * g) (c i) j = g (c i) j := by
  simp [mul_entry,emb,a,b,c,ite_mul]

lemma emb_left_b (d : D K n) (g : G K n) (i : W n) (j : J n) :
    (emb d * g) (b i) j = ∑ t, d i t * g (b t) j := by
  simp [mul_entry,emb,a,b,c]

lemma emb_right_a (d : D K n) (g : G K n) (i : J n) (j : I n) :
    (g * emb d) i (a j) = g i (a j) := by
  simp [mul_entry,emb,a,b,c,mul_ite]

lemma emb_right_c (d : D K n) (g : G K n) (i : J n) (j : I n) :
    (g * emb d) i (c j) = g i (c j) := by
  simp [mul_entry,emb,a,b,c,mul_ite]

lemma emb_right_b (d : D K n) (g : G K n) (i : J n) (j : W n) :
    (g * emb d) i (b j) = ∑ t, g i (b t) * d t j := by
  simp [mul_entry,emb,a,b,c]

theorem emb_one (K : Type) [Field K] (n : ℕ) : emb (1 : D K n) = 1 := by
  ext (i|i|i) (j|j|j) <;> simp [emb, Matrix.one_apply]

theorem emb_mul (d e : D K n) : emb (d*e) = emb d * emb e := by
  ext (i|i|i) (j|j|j) <;> simp [emb,Matrix.mul_apply,mul_ite]

variable {d : D K n}

theorem V_conj (hd : d.det ≠ 0) (hg : V g) : V (emb d * g * emb d⁻¹) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hij; rw [emb_right_a,emb_left_a]; exact hg.1 _ _ hij
  · intro i j hij; rw [emb_right_c,emb_left_c]; exact hg.2.1 _ _ hij
  · intro i j
    have hm := congrArg (fun m : D K n => m i j) (Matrix.mul_nonsing_inv d (isUnit_iff_ne_zero.mpr hd))
    simp only [Matrix.mul_apply,Matrix.one_apply] at hm
    simpa [emb_right_b,emb_left_b,hg.bb,mul_ite] using hm
  · intro i j; rw [emb_right_a,emb_left_c]; exact hg.ca _ _
  · intro i j; simp [emb_right_a,emb_left_b,emb_right_b,emb_left_c,hg.ba,hg.cb]

theorem B_conj (d : D K n) (g : G K n) :
    B (emb d * g * emb d⁻¹) = d.mulVec (B g) := by
  funext i
  rw [B,emb_right_c,emb_left_b]
  rfl

-- This identity is valid for arbitrary ψ and g. Keep the action hypotheses in the interface.
theorem phase_conj {ψ : K → ℂ} (hψ : Psi ψ) (hd : d.det ≠ 0) (hg : V g) (x : X K n) :
    phase ψ (emb d * g * emb d⁻¹) x = phase ψ g ((d⁻¹).mulVec x) ∧
    B (emb d * g * emb d⁻¹) = d.mulVec (B g) := by
  refine ⟨?_,B_conj _ _⟩
  simp only [phase,chi,z,emb_right_a,emb_right_c,emb_left_a,B_conj,emb_left_c,
    emb_right_b,Finset.sum_mul]
  congr 3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (d⁻¹).mulVec (x + d.mulVec (B g)) i = (d⁻¹).mulVec x i + B g i := by
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
    rfl
  rw [← h]
  simp [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

end
end Osc64
end

section
noncomputable section
namespace Osc64
open Filter Function ValuativeRel
open scoped Topology Classical

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]

theorem mem_A {f : X K n → E} :
    f ∈ A E K n ↔ IsLocallyConstant f ∧ HasCompactSupport f := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨v, u, ⟨hu,hc⟩,rfl⟩ := h
      exact ⟨hu.comp (fun z => z • v), hc.comp_left (g := fun z : ℂ => z • v) (zero_smul _ _)⟩
    | zero => exact ⟨IsLocallyConstant.zero, HasCompactSupport.zero⟩
    | add f g _ _ hf hg => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
    | smul z f _ hf =>
      exact ⟨hf.1.comp (fun v => z • v), hf.2.comp_left (g := fun v : E => z • v) (smul_zero _)⟩
  · rintro ⟨hf,hc⟩
    have : CompactSpace (tsupport f) := isCompact_iff_compactSpace.mp hc.isCompact
    let F := f ∘ (Subtype.val : tsupport f → X K n)
    have hfin : (Set.range F).Finite := (hf.comp_continuous continuous_subtype_val).range_finite
    let T := hfin.toFinset.erase 0
    let u (v : E) (x : X K n) : ℂ := if f x = v then 1 else 0
    have he : f = ∑ v ∈ T, fun x => u v x • v := by
      funext x
      rw [Finset.sum_apply]
      by_cases hx : f x = 0
      · rw [hx]
        symm
        apply Finset.sum_eq_zero
        intro v hv
        have hn := (Finset.mem_erase.mp hv).1
        simp [u,hx,Ne.symm hn]
      · have hmem : f x ∈ T :=
          Finset.mem_erase.mpr ⟨hx, hfin.mem_toFinset.mpr ⟨⟨x,subset_tsupport f hx⟩,rfl⟩⟩
        rw [Finset.sum_eq_single_of_mem (f x) hmem]
        · simp [u]
        · intro v _ hv; simp [u,Ne.symm hv]
    rw [he]
    apply Submodule.sum_mem
    intro v hv
    have hn := (Finset.mem_erase.mp hv).1
    refine Submodule.subset_span ⟨v, u v, ⟨hf.comp (fun w => if w = v then (1:ℂ) else 0), ?_⟩,rfl⟩
    apply HasCompactSupport.intro hc.isCompact
    intro x hx
    have hz : f x = 0 := by by_contra h; exact hx (subset_tsupport f h)
    simp [u,hz,Ne.symm hn]

namespace Boxes

def ball (n : ℕ) (r : (ValueGroupWithZero K)ˣ) : AddSubgroup (X K n) :=
  AddSubgroup.pi Set.univ (fun _ => (valuation K).ltAddSubgroup r)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem ball_mono {r s : (ValueGroupWithZero K)ˣ} (h : r ≤ s) : ball n r ≤ ball n s := by
  intro x hx i hi
  exact lt_of_lt_of_le (show valuation K (x i) < r.val from hx i hi) (show r.val ≤ s.val from h)

theorem ball_top (n : ℕ) (r : (ValueGroupWithZero K)ˣ) :
    IsCompact ((ball n r) : Set (X K n)) ∧ IsOpen ((ball n r) : Set (X K n)) := by
  let H := (valuation K).ltAddSubgroup r
  have ho : IsOpen (H : Set K) := H.isOpen_of_mem_nhds (g := 0)
    ((IsValuativeTopology.hasBasis_nhds_zero K).mem_of_mem (i := r) trivial)
  have hc : IsCompact (H : Set K) :=
    (IsNonarchimedeanLocalField.isCompact_closedBall K r).of_isClosed_subset
      (H.isClosed_of_isOpen ho) (fun x hx => (show valuation K x < r.val from hx).le)
  unfold ball
  rw [AddSubgroup.coe_pi]
  exact ⟨isCompact_univ_pi (fun _ => hc), isOpen_set_pi Set.finite_univ (fun _ _ => ho)⟩

theorem ball_basis {T : Set (X K n)} (hT : T ∈ 𝓝 0) :
    ∃ r : (ValueGroupWithZero K)ˣ, (ball n r : Set (X K n)) ⊆ T := by
  rw [nhds_pi] at hT
  obtain ⟨⟨s,r⟩,_,h⟩ := ((IsValuativeTopology.hasBasis_nhds_zero K).pi_self
    (ι := W n)).mem_iff.mp hT
  exact ⟨r, fun x hx => h (fun i _ => hx i (Set.mem_univ i))⟩
end Boxes

theorem box {T : Set (X K n)} (hT : T ∈ 𝓝 0) :
    ∃ L : AddSubgroup (X K n), (IsCompact (L : Set (X K n)) ∧ IsOpen (L : Set (X K n))) ∧
      (L : Set (X K n)) ⊆ T := by
  obtain ⟨r,hr⟩ := Boxes.ball_basis hT
  exact ⟨_,Boxes.ball_top n r,hr⟩

namespace Boxes

private theorem partition {T : Set (X K n)} (hT : IsCompact T)
    (r : X K n → (ValueGroupWithZero K)ˣ) :
    ∃ s : Finset (X K n), (∀ x ∈ s, x ∈ T) ∧
      (∀ y ∈ T, ∃ x ∈ s, y-x ∈ ball n (r x)) ∧
      (∀ y, ∀ x ∈ s, ∀ z ∈ s, y-x ∈ ball n (r x) → y-z ∈ ball n (r z) → x = z) := by
  let U (x : X K n) := {y | y-x ∈ ball n (r x)}
  have hopen (x : X K n) : IsOpen (U x) :=
    (ball_top n (r x)).2.preimage (continuous_id.sub continuous_const)
  obtain ⟨t,ht,hcover⟩ := hT.elim_nhds_subcover U
    (fun x _ => (hopen x).mem_nhds (show x-x ∈ ball n (r x) by simp))
  let covers (s : Finset (X K n)) := (∀ x ∈ s, x ∈ T) ∧ ∀ y ∈ T, ∃ x ∈ s, y ∈ U x
  have hex : ∃ m, ∃ s : Finset (X K n), s.card = m ∧ covers s := by
    refine ⟨t.card, t, rfl, ht, fun y hy => ?_⟩
    simpa only [Set.mem_iUnion, exists_prop] using hcover hy
  obtain ⟨s,hs,hst,hcov⟩ := Nat.find_spec hex
  have aux (y x z : X K n) (hx : x ∈ s) (hz : z ∈ s)
      (hyx : y-x ∈ ball n (r x)) (hyz : y-z ∈ ball n (r z)) (hr : r x ≤ r z) : x = z := by
    by_contra hne
    have hcov' : covers (s.erase x) := by
      refine ⟨fun i hi => hst i (Finset.mem_erase.mp hi).2, ?_⟩
      intro w hw
      obtain ⟨i,hi,hwi⟩ := hcov w hw
      by_cases hix : i = x
      · subst i
        refine ⟨z, Finset.mem_erase.mpr ⟨Ne.symm hne,hz⟩, ?_⟩
        have hwy := (ball n (r x)).sub_mem hwi hyx
        rw [sub_sub_sub_cancel_right] at hwy
        have h := (ball n (r z)).add_mem (ball_mono hr hwy) hyz
        rwa [sub_add_sub_cancel] at h
      exact ⟨i,Finset.mem_erase.mpr ⟨hix,hi⟩,hwi⟩
    have hmin : Nat.find hex ≤ (s.erase x).card := Nat.find_min' hex ⟨_,rfl,hcov'⟩
    rw [← hs] at hmin
    exact not_le.mpr (Finset.card_erase_lt_of_mem hx) hmin
  refine ⟨s,hst,hcov,?_⟩
  intro y x hx z hz hyx hyz
  rcases le_total (r x) (r z) with h|h
  · exact aux y x z hx hz hyx hyz h
  · exact (aux y z x hz hx hyz hyx h).symm

end Boxes

theorem atoms (f : X K n → E) (hf : f ∈ A E K n) (C : X K n → Set (X K n))
    (hc : ∀ x, C x ∈ nhds x) :
    f ∈ Submodule.span ℂ {h : X K n → E | ∃ x, f x ≠ 0 ∧ ∃ L : AddSubgroup (X K n),
      (IsCompact (L : Set (X K n)) ∧ IsOpen (L : Set (X K n))) ∧
      (∀ y, y-x ∈ L → y ∈ C x ∧ f y = f x) ∧ h = fun y => if y-x ∈ L then f x else 0} := by
  obtain ⟨hl,hs⟩ := mem_A.mp hf
  have hT : IsCompact (support f) :=
    hs.isCompact.of_isClosed_subset (hl.isOpen_fiber 0).isClosed_compl (subset_tsupport _)
  have he (x : X K n) :
      ∃ r : (ValueGroupWithZero K)ˣ, ∀ y, y-x ∈ Boxes.ball n r → y ∈ C x ∧ f y = f x := by
    have hnh : Tendsto (fun z : X K n => z+x) (𝓝 0) (𝓝 x) := by
      have hd : Continuous (fun z : X K n => z + x) := continuous_id.add continuous_const
      simpa only [zero_add] using hd.tendsto (0 : X K n)
    have hmem : {z : X K n | z+x ∈ C x ∧ f (z+x) = f x} ∈ 𝓝 0 :=
      hnh.eventually ((show ∀ᶠ y in 𝓝 x, y ∈ C x from hc x).and (hl.eventually_eq x))
    obtain ⟨r,hr⟩ := Boxes.ball_basis hmem
    refine ⟨r, fun y hy => ?_⟩
    simpa only [Set.mem_ofPred_eq, sub_add_cancel] using hr hy
  choose r hr using he
  obtain ⟨s,hs',hcov,hdis⟩ := Boxes.partition hT r
  let atom (x y : X K n) := if y-x ∈ Boxes.ball n (r x) then f x else 0
  have heq : f = ∑ x ∈ s, atom x := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : y ∈ support f
    · obtain ⟨x,hx,hyx⟩ := hcov y hy
      rw [Finset.sum_eq_single_of_mem x hx]
      · exact ((hr x y hyx).2).trans (ite_eq_left hyx).symm
      intro z hz hzx
      exact ite_eq_right (fun hyz => hzx (hdis y z hz x hx hyz hyx))
    · have hy0 := not_ne_iff.mp (show ¬ f y ≠ 0 from hy)
      rw [hy0]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      exact ite_eq_right (fun hyx => hs' x hx (((hr x y hyx).2.symm).trans hy0))
  conv_rhs => rw [heq]
  apply Submodule.sum_mem
  intro x hx
  exact Submodule.subset_span ⟨x,hs' x hx,_,Boxes.ball_top n (r x),hr x,rfl⟩

end Osc64
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure]

def vol (A : AddSubgroup X) : ℂ := (m.real (A : Set X) : ℂ)

theorem lat.pos {A : AddSubgroup X} (h : lat A) : 0 < m.real (A : Set X) :=
  ENNReal.toReal_pos (h.2.measure_pos m ⟨0,A.zero_mem⟩).ne' h.1.measure_lt_top.ne

theorem lat.nz {A : AddSubgroup X} (h : lat A) : vol m A ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (h.pos m).ne'

theorem lat.int_const {A : AddSubgroup X} (h : lat A) (c : ℂ) :
    (∫ _ in (A : Set X), c ∂m) = vol m A * c := by
  rw [setIntegral_const, Complex.real_smul]
  rfl

theorem int_translate (f : X → ℂ) {A : Set X} (ha : MeasurableSet A)
    (t : X) (ht : ∀ x : X, x + t ∈ A ↔ x ∈ A) :
    (∫ x in A, f (x+t) ∂m) = ∫ x in A, f x ∂m := by
  rw [← integral_indicator ha, ← integral_indicator ha, ← integral_add_right_eq_self (μ := m)
    (A.indicator f) t]
  congr 1
  funext x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((ht x).mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (ht x).mp hx)]

theorem lat.shift {A : AddSubgroup X} (ha : lat A) (f : X → ℂ) {t : X} (ht : t ∈ A) :
    (∫ x in (A : Set X), f (x+t) ∂m) = ∫ x in (A : Set X), f x ∂m :=
  int_translate m f ha.2.measurableSet t (fun x => A.add_mem_cancel_right ht)

theorem lat.kill {A : AddSubgroup X} (ha : lat A) (f : X → ℂ)
    (hf : ∀ x y, f (x+y) = f x * f y) {t : X} (ht : t ∈ A) (h : f t ≠ 1) :
    (∫ x in (A : Set X), f x ∂m) = 0 := by
  have e := ha.shift m f ht
  simp_rw [hf, integral_mul_const] at e
  exact (mul_eq_zero.mp (show (∫ x in (A : Set X), f x ∂m) * (f t - 1) = 0 by
    rw [mul_sub, e, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr h)

theorem swap_int {A C : Set X} (hA : IsCompact A) (hC : IsCompact C)
    (f : X → X → ℂ) (hf : Continuous (Function.uncurry f)) :
    (∫ x in A, ∫ y in C, f x y ∂m ∂m) = ∫ y in C, ∫ x in A, f x y ∂m ∂m := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (hA.prod hC)

theorem avg {A : Set X} (hA : IsCompact A) {C : AddSubgroup X} (hC : lat C)
    (h : ∀ x ∈ A, ∀ y ∈ C, x + y ∈ A) {f : X → ℂ} (hf : Continuous f) :
    (∫ x in A, ∫ y in (C : Set X), f (x+y) ∂m ∂m) =
      vol m C * ∫ x in A, f x ∂m := by
  rw [swap_int m hA hC.1 (fun x y => f (x+y)) (hf.comp continuous_add), ← hC.int_const m]
  apply setIntegral_congr_fun hC.2.measurableSet
  intro y hy
  apply int_translate m f hA.measurableSet
  intro x
  refine ⟨fun hx => ?_, fun hx => h _ hx _ hy⟩
  simpa using h _ hx _ (C.neg_mem hy)

theorem settled_of_window {f : X → ℂ} (hf : Continuous f)
    {B C : AddSubgroup X} (hB : lat B) (hC : lat C) (hCB : C ≤ B)
    (hwin : ∀ x ∉ B, (∫ y in (C : Set X), f (x+y) ∂m) = 0) :
    settled m f (∫ x in (B : Set X), f x ∂m) := by
  refine ⟨B,hB,?_⟩
  intro A hA hba hadd
  apply mul_left_cancel₀ (hC.nz m)
  rw [← avg m hA hC (fun x hx y hy => hadd x hx y (hCB hy)) hf,
    ← avg m hB.1 hC (fun _ hx _ hy => B.add_mem hx (hCB hy)) hf]
  let F := fun x => ∫ y in (C : Set X), f (x+y) ∂m
  have he : (B : Set X).indicator F = F := by
    funext x
    by_cases hx : x ∈ B
    · exact Set.indicator_of_mem hx F
    rw [Set.indicator_of_notMem hx]
    exact (hwin x hx).symm
  change (∫ x in A, F x ∂m) = ∫ x in (B : Set X), F x ∂m
  conv_lhs => rw [← he, setIntegral_indicator hB.2.measurableSet, Set.inter_eq_self_of_subset_right hba]

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory Filter Topology
open scoped Pointwise ComplexConjugate

section
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem count_top (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : SecondCountableTopology K := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  let := isUniformAddGroup_of_addCommGroup (G := K)
  let : (Valued.v (R := K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  open scoped Valued in
  have : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  infer_instance

theorem small_K {A : Set K} (ha : A ∈ 𝓝 (0 : K)) : ∃ C : AddSubgroup K, lat C ∧ (C : Set K) ⊆ A := by
  obtain ⟨r,hr,hs⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp ha
  let C := (ValuativeRel.valuation K).ltAddSubgroup (Units.mk0 r hr)
  have ho : IsOpen (C : Set K) :=
    C.isOpen_of_mem_nhds ((IsValuativeTopology.hasBasis_nhds_zero' K).mem_of_mem hr)
  exact ⟨C,⟨(IsNonarchimedeanLocalField.isCompact_closedBall K r).of_isClosed_subset
    (C.isClosed_of_isOpen ho) (fun x h => (show ValuativeRel.valuation K x < r from h).le), ho⟩,hs⟩

theorem small_L {A : Set (L K)} (ha : A ∈ 𝓝 (0 : L K)) :
    ∃ C : AddSubgroup (L K), lat C ∧ (C : Set (L K)) ⊆ A := by
  rw [nhds_prod_eq] at ha
  obtain ⟨U,hU,V,hV,h⟩ := Filter.mem_prod_iff.mp ha
  obtain ⟨C,hC,hCU⟩ := small_K hU
  obtain ⟨D,hD,hDV⟩ := small_K hV
  exact ⟨C.prod D,⟨hC.1.prod hD.1,hC.2.prod hD.2⟩,fun _ hx => h ⟨hCU hx.1,hDV hx.2⟩⟩

theorem psi_facts (p : ℕ) [Fact p.Prime] [CharP K p]
    (ψ : K → ℂ) (hc : Continuous ψ) (h0 : ψ 0 = 1) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) :
    IsLocallyConstant ψ ∧ ∀ x : K, ‖ψ x‖ = 1 ∧ ψ (-x) = conj (ψ x) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have he (x : K) : ψ x ^ p = 1 := by
    have h (n : ℕ) : ψ x ^ n = ψ (n • x) := by
      induction n with
      | zero => simp [h0]
      | succ n ih => rw [pow_succ, ih, succ_nsmul, ha]
    rw [h, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul, h0]
  have hf : (Set.range ψ).Finite := by
    apply (Polynomial.nthRootsFinset p (1 : ℂ)).finite_toSet.subset
    rintro _ ⟨x,rfl⟩
    exact (Polynomial.mem_nthRootsFinset hp 1).mpr (he x)
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h := (hf.sdiff (t := {ψ x})).isClosed.isOpen_compl
    filter_upwards [(h.preimage hc).mem_nhds (x := x) (by simp)] with y hy
    exact by_contradiction fun hne => hy ⟨Set.mem_range_self _,hne⟩
  · intro x
    have hn : ‖ψ x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp
      (by rw [← norm_pow, he, norm_one])
    refine ⟨hn, mul_left_cancel₀ (show ψ x ≠ 0 by exact norm_ne_zero_iff.mp (by rw [hn]; simp)) ?_⟩
    rw [← ha, add_neg_cancel, h0, Complex.mul_conj', hn]
    simp

end

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure]

theorem lat_of_volume {C A : AddSubgroup X} (hC : lat C) (hle : C ≤ A)
    (ha : vol m A ≠ 0) : lat A := by
  have hfin : m (A : Set X) ≠ ⊤ := by
    intro h
    exact ha (by simp [vol, Measure.real,h])
  have ho : IsOpen (A : Set X) :=
    A.isOpen_of_mem_nhds (mem_of_superset (hC.2.mem_nhds C.zero_mem) hle)
  obtain ⟨D,_,hD,h⟩ := ho.measurableSet.exists_isCompact_sdiff_lt hfin
    (hC.2.measure_pos m ⟨0,C.zero_mem⟩).ne'
  refine ⟨(hD.add hC.1).of_isClosed_subset (A.isClosed_of_isOpen ho) ?_,ho⟩
  intro x hx
  by_contra hn
  apply h.not_ge
  rw [← measure_preimage_add_right m (-x) (C : Set X)]
  apply measure_mono
  intro y hy
  change y + -x ∈ C at hy
  refine ⟨by simpa using A.add_mem (hle hy) hx, fun hd => ?_⟩
  exact hn ⟨y,hd,-(y + -x), C.neg_mem hy, by simp⟩

end Osc61
end
end

section
namespace Osc64
open Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {ψ : K → ℂ}

theorem psi_lc (hp : Continuous ψ) (hψ : Psi ψ) : IsLocallyConstant ψ := by
  have hcont : Continuous (fun x => ‖ψ x - 1‖) := (hp.sub continuous_const).norm
  have h0 : {x | ‖ψ x - 1‖ < (1:ℝ)} ∈ 𝓝 (0 : K) :=
    (isOpen_lt hcont continuous_const).mem_nhds (by simp [hψ.zero])
  obtain ⟨S,hS,hs⟩ := Osc61.small_K h0
  obtain ⟨x,hx,hmax⟩ := hS.1.exists_isMaxOn ⟨0,S.zero_mem⟩ hcont.continuousOn
  have hzero : ‖ψ x - 1‖ = 0 := by
    have h1 : ‖ψ x - 1‖ < 1 := hs hx
    have h2 := norm_sub_le (ψ x + 1) (ψ x - 1)
    rw [show ψ x + 1 - (ψ x - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at h2
    have h3 : ‖ψ (x+x) - 1‖ ≤ ‖ψ x - 1‖ := hmax (S.add_mem hx hx)
    rw [hψ.add,show ψ x * ψ x - 1 = (ψ x + 1) * (ψ x - 1) by ring,norm_mul] at h3
    by_contra h
    have hn := (norm_nonneg (ψ x - 1)).lt_of_ne (Ne.symm h)
    nlinarith
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have he : ∀ᶠ b in 𝓝 a, b-a ∈ S := by
    have ha : Tendsto (fun b => b - a) (𝓝 a) (𝓝 0) := by
      simpa using (show Continuous (fun b : K => b - a) from continuous_id.sub continuous_const).tendsto a
    exact ha.eventually (hS.2.mem_nhds S.zero_mem)
  filter_upwards [he] with b hb
  have h1 : ψ (b-a) = 1 :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ((hmax hb).trans_eq hzero) (norm_nonneg _)))
  exact (congrArg ψ (sub_add_cancel b a)).symm.trans (by rw [hψ.add,h1,one_mul])

end Osc64
end

section
noncomputable section
namespace Osc64
open MeasureTheory
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

open Filter
open scoped Topology
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {ψ : K → ℂ} {E : Type} [AddCommGroup E] [Module ℂ E]
variable {ρ : G K n → Module.End ℂ E}


structure Rep (ρ : G K n → Module.End ℂ E) : Prop where
  one : ρ 1 = 1
  mul : ∀ g h, g.det ≠ 0 → h.det ≠ 0 → ρ (g*h) = ρ g * ρ h
  lc : ∀ v : E, ∀ᶠ g in 𝓝 (1 : G K n), ρ g v = v

def twist (ψ : K → ℂ) (ρ : G K n → Module.End ℂ E) :
    (X K n → E) →ₗ[ℂ] (X K n → E ⧸ Z ψ ρ) where
  toFun f x := (Z ψ ρ).mkQ (ρ (shift x) (f x))
  map_add' f g := by ext; simp
  map_smul' c f := by funext x; simp

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma twist_apply (f : X K n → E) (x : X K n) :
    twist ψ ρ f x = (Z ψ ρ).mkQ (ρ (shift x) (f x)) := rfl

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma Rep.shift_add (hr : Rep ρ) (x y : X K n) (v : E) :
    ρ (shift (x+y)) v = ρ (shift x) (ρ (shift y) v) := by
  rw [← shift_mul, hr.mul _ _ (shift_det _) (shift_det _)]
  rfl

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma Rep.shift_cancel (hr : Rep ρ) (x : X K n) (v : E) :
    ρ (shift x) (ρ (shift (-x)) v) = v := by
  rw [← hr.shift_add,add_neg_cancel,shift_zero,hr.one]
  rfl

lemma Rep.shift_lc (hr : Rep ρ) (v : E) : IsLocallyConstant (fun x => ρ (shift x) v) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have he : Tendsto (fun y : X K n => shift (y-x)) (𝓝 x) (𝓝 (1 : G K n)) := by
    have h : Continuous (fun y : X K n => shift (y-x)) := shift_cont.comp (continuous_id.sub (continuous_const (y := x)))
    simpa [shift_zero] using h.tendsto x
  filter_upwards [he.eventually (hr.lc v)] with y hy

  calc
    _ = ρ (shift (x+(y-x))) v := by rw [add_sub_cancel]
    _ = _ := by rw [hr.shift_add,hy]

lemma shiftA (hr : Rep ρ) {f : X K n → E} (hf : f ∈ A E K n)
    {p : X K n → X K n} (hp : Continuous p) :
    (fun x => ρ (shift (p x)) (f x)) ∈ A E K n := by
  obtain ⟨hl,hc⟩ := mem_A.mp hf
  apply mem_A.mpr
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ht := (hr.shift_lc (f x)).comp_continuous hp
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hl x,
      (IsLocallyConstant.iff_eventually_eq _).mp ht x] with y h1 h2
    rw [h1]; exact h2
  · apply HasCompactSupport.intro hc.isCompact
    intro x hx
    have hz : f x = 0 := by by_contra h; exact hx (subset_tsupport f h)
    rw [hz,map_zero]

lemma postA {Y : Type} [AddCommGroup Y] [Module ℂ Y] (u : E →ₗ[ℂ] Y)
    {f : X K n → E} (hf : f ∈ A E K n) : (u ∘ f) ∈ A Y K n := by
  obtain ⟨hl,hc⟩ := mem_A.mp hf
  exact mem_A.mpr ⟨hl.comp u, hc.comp_left (map_zero u)⟩

lemma twistA (hr : Rep ρ) {f : X K n → E} (hf : f ∈ A E K n) :
    twist ψ ρ f ∈ A (E ⧸ Z ψ ρ) K n :=
  postA (Z ψ ρ).mkQ (shiftA hr hf continuous_id)

lemma twist_surj (hr : Rep ρ) (f : X K n → E ⧸ Z ψ ρ) (hf : f ∈ A (E ⧸ Z ψ ρ) K n) :
    ∃ h ∈ A E K n, twist ψ ρ h = f := by
  obtain ⟨s,hs⟩ := (Z ψ ρ).mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (Z ψ ρ).mkQ_surjective)
  refine ⟨_,shiftA hr (postA s hf) continuous_neg, ?_⟩
  funext x
  rw [twist_apply,hr.shift_cancel]
  exact DFunLike.congr_fun hs (f x)

lemma phase_lc (hp : Continuous ψ) (hψ : Psi ψ) (g : G K n) :
    IsLocallyConstant (phase ψ g) := by
  apply IsLocallyConstant.comp (g := fun t => chi ψ g * t)
  apply (psi_lc hp hψ).comp_continuous
  unfold B
  fun_prop

lemma translateA {f : X K n → E} (hf : f ∈ A E K n) (u : X K n) :
    (fun x => f (x+u)) ∈ A E K n := by
  obtain ⟨hl,hc⟩ := mem_A.mp hf
  exact mem_A.mpr ⟨hl.comp_continuous (continuous_id.add continuous_const),
    hc.comp_homeomorph (Homeomorph.addRight u)⟩

lemma relA (hp : Continuous ψ) (hψ : Psi ψ)
    {h : X K n → E} (hh : h ∈ A E K n) (g : G K n) :
    (fun x => (phase ψ g x)⁻¹ • ρ g (h (x+B g)) - h x) ∈ A E K n := by
  suffices (fun x => (phase ψ g x)⁻¹ • ρ g (h (x+B g))) ∈ A E K n from
    Submodule.sub_mem _ this hh
  obtain ⟨hl,hc⟩ := mem_A.mp (postA (ρ g) (translateA hh (B g)))
  apply mem_A.mpr
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hl x,
      (IsLocallyConstant.iff_eventually_eq _).mp (phase_lc hp hψ g) x] with y hy hxy
    rw [hxy]
    exact congrArg (fun w => (phase ψ g x)⁻¹ • w) hy
  · apply HasCompactSupport.intro hc.isCompact
    intro x hx
    have hz : ρ g (h (x+B g)) = 0 := by by_contra t; exact hx (subset_tsupport _ t)
    rw [hz,smul_zero]


end Osc64
end
end

section
noncomputable section
namespace Osc64
open MeasureTheory
open scoped Classical Topology ENNReal NNReal
variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]

def intLat (L : AddSubgroup Y) := IsCompact (L : Set Y) ∧ IsOpen (L : Set Y)

def intReps (L P : AddSubgroup Y) (s : Finset Y) :=
  (∀ y ∈ s, y ∈ L) ∧ (∀ x ∈ L, ∃! y : Y, y ∈ s ∧ x - y ∈ P)

lemma int_reps {L P : AddSubgroup Y} (hL : intLat L) (hP : intLat P) :
    ∃ s : Finset Y, intReps L P s := by
  let q : Y → Y ⧸ P := fun x => x
  let q' := fun x : L => q x
  have hf : IsLocallyConstant q' := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    refine ⟨(fun y : L => (y : Y) - x) ⁻¹' (P : Set Y),
      hP.2.preimage (continuous_subtype_val.sub continuous_const), ?_, ?_⟩
    · exact show (x : Y) - x ∈ P by simp
    · intro y hy
      exact QuotientAddGroup.eq_iff_sub_mem.mpr hy
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL.1
  have H : (L : Set Y).SurjOn q (Set.range q') := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x, x.2, rfl⟩
  obtain ⟨t, ht, hi, he⟩ := H.exists_subset_injOn_image_eq
  have hfin := Set.Finite.of_finite_image (show (q '' t).Finite by rw [he]; exact hf.range_finite) hi
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro y hy
    exact ht (hfin.mem_toFinset.mp hy)
  · intro x hx
    have hx' : q x ∈ q '' t := by rw [he]; exact ⟨⟨x,hx⟩,rfl⟩
    obtain ⟨y,hy,heq⟩ := hx'
    refine ⟨y, ⟨hfin.mem_toFinset.mpr hy, QuotientAddGroup.eq_iff_sub_mem.mp heq.symm⟩, ?_⟩
    rintro z ⟨hz,hz'⟩
    exact hi (hfin.mem_toFinset.mp hz) hy ((QuotientAddGroup.eq_iff_sub_mem.mpr hz').symm.trans heq.symm)

lemma int_inf {L P : AddSubgroup Y} (hL : intLat L) (hP : intLat P) : intLat (L ⊓ P) :=
  ⟨hL.1.inter hP.1, hL.2.inter hP.2⟩

variable [MeasurableSpace Y] [BorelSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

lemma int_measure (m : Measure Y) [m.IsAddHaarMeasure] {L P : AddSubgroup Y} (hP : intLat P)
    (hle : P ≤ L) {s : Finset Y} (hs : intReps L P s) :
    (m (L : Set Y)).toReal = s.card * (m (P : Set Y)).toReal := by
  let C := fun y : Y => (fun x => x - y) ⁻¹' (P : Set Y)
  have hback (x y : Y) (hy : y ∈ s) (hx : x ∈ C y) : x ∈ L := by
    change x - y ∈ P at hx
    simpa only [sub_add_cancel] using L.add_mem (hle hx) (hs.1 y hy)
  have he : (L : Set Y) = ⋃ y ∈ s, C y := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      obtain ⟨y,⟨hy,h⟩,_⟩ := hs.2 x hx
      exact ⟨y,hy,h⟩
    · rintro ⟨y,hy,hx⟩
      exact hback x y hy hx
  have hd : Set.PairwiseDisjoint (s : Set Y) C := by
    intro y hy z hz hne
    apply Set.disjoint_left.mpr
    intro x hxy hxz
    have hx : x ∈ L := hback x y hy hxy
    exact hne ((hs.2 x hx).unique ⟨hy,hxy⟩ ⟨hz,hxz⟩)
  have hm (y) : MeasurableSet (C y) :=
    (hP.2.preimage (continuous_id.sub continuous_const)).measurableSet
  have hv (y) : m (C y) = m (P : Set Y) := by
    simpa only [C, sub_eq_add_neg] using measure_preimage_add_right m (-y) (P : Set Y)
  rw [he, measure_biUnion_finset hd (fun i _ => hm i)]
  simp only [hv, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]

lemma int_ratio {L : AddSubgroup Y} (hL : intLat L) (e : Y ≃ₜ+ Y)
    {s t : Finset Y} (hs : intReps L (L ⊓ L.map e.toAddEquiv.toAddMonoidHom) s)
    (ht : intReps (L.map e.toAddEquiv.toAddMonoidHom) (L ⊓ L.map e.toAddEquiv.toAddMonoidHom) t) :
    (t.card : ℂ) = (s.card : ℂ) * ((addEquivAddHaarChar e : ℝ) : ℂ) := by
  let M := L.map e.toAddEquiv.toAddMonoidHom
  let P := L ⊓ M
  have hM : intLat M := ⟨hL.1.image e.continuous, e.toHomeomorph.isOpenMap _ hL.2⟩
  have hP : intLat P := int_inf hL hM
  let m : Measure Y := Measure.addHaar
  have hp : (m (P : Set Y)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hP.2.measure_pos m ⟨0,P.zero_mem⟩).ne' hP.1.measure_lt_top.ne).ne'
  have he := addEquivAddHaarChar_smul_preimage m (X := e '' (L : Set Y)) e
  rw [Set.preimage_image_eq _ e.injective, Measure.nnreal_smul_coe_apply] at he
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, int_measure m hP inf_le_left hs] at h
  change _ = (m (M : Set Y)).toReal at h
  rw [int_measure m hP inf_le_right ht, ← mul_assoc, mul_comm (addEquivAddHaarChar e : ℝ)] at h
  exact_mod_cast (mul_right_cancel₀ hp h.symm)

end Osc64
end
end

section
noncomputable section
namespace Osc64
open MeasureTheory
open scoped Classical Topology ENNReal NNReal
variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

def intBoxes (Y : Type) [AddCommGroup Y] [TopologicalSpace Y]
    (E : Type) [AddCommGroup E] [Module ℂ E] : Submodule ℂ (Y → E) :=
  Submodule.span ℂ {f | ∃ L : AddSubgroup Y, intLat L ∧ ∃ (a : Y) (v : E),
    f = fun x => if x - a ∈ L then v else 0}

lemma int_build (E : Type) [AddCommGroup E] [Module ℂ E]
    (L : AddSubgroup Y) (hL : intLat L) :
    ∃ T : (Y → E) →ₗ[ℂ] E,
      (∀ v, ∃ f ∈ intBoxes Y E, T f = v) ∧
      (∀ f ∈ intBoxes Y E, T f = 0 ↔ f ∈ Submodule.span ℂ {h : Y → E |
        ∃ f ∈ intBoxes Y E, ∃ a, h = fun x => f (x+a) - f x}) ∧
      ∀ (e : Y ≃ₜ+ Y) (u : E ≃ₗ[ℂ] E) (f : Y → E), f ∈ intBoxes Y E →
        T (fun x => u (f (e.symm x))) = ((addEquivAddHaarChar e : ℝ) : ℂ) • u (T f) := by
  let S : Set (AddSubgroup Y) := {L | intLat L}
  have hs : ∀ A ∈ S, ∀ B ∈ S, A ⊓ B ∈ S ∧ ∃ s : Finset Y, intReps A (A ⊓ B) s :=
    fun _ ha _ hb => ⟨int_inf ha hb, int_reps ha (int_inf ha hb)⟩
  obtain ⟨I, ⟨hsur, -, hker, happ⟩, -⟩ :=
    Conjectures.LanglandsBridges.CosetCoinvariantModulus Y E S L hL hs
  let C := intBoxes Y E
  obtain ⟨T,hT⟩ := LinearMap.exists_extend (show C →ₗ[ℂ] E from I)
  have ht (f : C) : T f.val = I f := DFunLike.congr_fun hT f
  refine ⟨T, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨f,hf⟩ := hsur v
    exact ⟨f.val, f.property, (ht f).trans hf⟩
  · intro f hf
    have hc : {h : Y → E | ∃ (g : C) (a : Y), h = fun x => g.val (x+a) - g.val x} =
        {h : Y → E | ∃ g ∈ C, ∃ a, h = fun x => g (x+a) - g x} := by
      ext h
      constructor
      · rintro ⟨g,a,he⟩
        exact ⟨g.val,g.property,a,he⟩
      · rintro ⟨g,hg,a,he⟩
        exact ⟨⟨g,hg⟩,a,he⟩
    rw [show T f = I ⟨f,hf⟩ from ht ⟨f,hf⟩, ← hc]
    exact hker _
  intro e u f hf
  have hg : ∀ N ∈ S, N.map e.toAddEquiv.toAddMonoidHom ∈ S := by
    intro N hN
    exact ⟨hN.1.image e.continuous, e.toHomeomorph.isOpenMap _ hN.2⟩
  let M := L.map e.toAddEquiv.toAddMonoidHom
  have hM : intLat M := hg L hL
  obtain ⟨s, hs⟩ := int_reps hL (int_inf hL hM)
  obtain ⟨t, ht'⟩ := int_reps hM (int_inf hL hM)
  obtain ⟨z,hz,he⟩ := happ e.toAddEquiv u hg s t hs ht' ⟨f,hf⟩
  have hn : (s.card : ℂ) ≠ 0 := by
    obtain ⟨y,⟨hy,_⟩,_⟩ := hs.2 0 L.zero_mem
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨y,hy⟩).ne'
  have hr := int_ratio hL e hs ht'
  rw [hr, mul_smul] at he
  have hh := smul_right_injective E hn he
  have hz' : z.val = fun x => u (f (e.symm x)) := hz
  rw [← hz', show T f = I ⟨f,hf⟩ from ht ⟨f,hf⟩]
  exact (ht z).trans hh

end Osc64
end
end

section
noncomputable section
namespace Osc64
open MeasureTheory
open scoped Classical Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]

lemma int_box_mem (L : AddSubgroup (X K n)) (hL : intLat L) (a : X K n) (v : E) :
    (fun x => if x - a ∈ L then v else 0) ∈ A E K n := by
  rw [mem_A]
  have hc : Continuous (fun x : X K n => x - a) := continuous_id.sub continuous_const
  constructor
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    by_cases hx : x - a ∈ L
    · filter_upwards [(hL.2.preimage hc).mem_nhds hx] with y hy
      rw [ite_eq_left hx, ite_eq_left (show y-a ∈ L from hy)]
    · filter_upwards [(hL.1.isClosed.isOpen_compl.preimage hc).mem_nhds hx] with y hy
      rw [ite_eq_right hx, ite_eq_right (show y-a ∉ L from hy)]
  · apply HasCompactSupport.intro (hL.1.image (show Continuous (fun x : X K n => x + a)
      from continuous_id.add continuous_const))
    intro x hx
    exact ite_eq_right (fun h => hx ⟨x-a,h,sub_add_cancel x a⟩)

lemma int_boxeq (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] :
    intBoxes (X K n) E = A E K n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨L,hL,a,v,rfl⟩
    exact int_box_mem L hL a v
  · intro f hf
    have h := atoms f hf (fun _ => Set.univ) (fun _ => Filter.univ_mem)
    refine (Submodule.span_mono ?_) h
    rintro y ⟨x,_,L,hL,_,hy⟩
    exact ⟨L,hL,x,f x,hy⟩

end Osc64
end
end

section
noncomputable section
namespace Osc64
open MeasureTheory
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

open Filter
open scoped Topology
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {ψ : K → ℂ} {E : Type} [AddCommGroup E] [Module ℂ E]
variable {ρ : G K n → Module.End ℂ E}


omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma Rep.prod (hr : Rep ρ) {g h : G K n} (hg : V g) (hh : V h) (v : E) :
    ρ (g*h) v = ρ g (ρ h v) := by
  rw [hr.mul _ _ (V_det hg) (V_det hh)]
  rfl

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma Rep.shift_left (hr : Rep ρ) (x : X K n) (v : E) :
    ρ (shift (-x)) (ρ (shift x) v) = v := by
  simpa using hr.shift_cancel (-x) v

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma pivot (hr : Rep ρ) (hψ : Psi ψ) {g : G K n} (hg : V g) (x : X K n) (v : E) :
    (Z ψ ρ).mkQ (ρ (shift x) (ρ g v)) =
      phase ψ g x • (Z ψ ρ).mkQ (ρ (shift (x + B g)) v) := by
  let y := x+B g
  let k := shift x * g * shift (-y)
  have hk : V k := V_mul (V_mul (shift_V _) hg) (shift_V _)
  have hb : B k = 0 := by
    rw [B_mul (V_mul (shift_V x) hg) (shift_V _), B_mul (shift_V x) hg,
      shift_B,shift_B]
    exact add_neg_cancel _
  have hp : chi ψ k * ψ (z k) = phase ψ g x := by
    rw [← phase_zero hb,phase_mul hψ (V_mul (shift_V x) hg) (shift_V _),
      phase_mul hψ (shift_V x) hg,shift_phase hψ,shift_phase hψ,shift_B,zero_add,
      one_mul,mul_one]
  have hq : ρ k (ρ (shift y) v) - (chi ψ k * ψ (z k)) • ρ (shift y) v ∈ Z ψ ρ :=
    Submodule.subset_span ⟨k,_,hk,hb,rfl⟩
  rw [hp, hr.prod (V_mul (shift_V x) hg) (shift_V _), hr.shift_left,
    hr.prod (shift_V x) hg] at hq
  rw [← map_smul,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hq

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma pivot_back (hr : Rep ρ) (hψ : Psi ψ) {g : G K n} (hg : V g) (hb : B g = 0)
    (x : X K n) (v : E) :
    ∃ (k : G K n) (w : E), V k ∧ B k = 0 ∧
      ρ (shift (-x)) (ρ g v - (chi ψ g * ψ (z g)) • v) =
        ρ k w - phase ψ k x • w := by
  let k := shift (-x) * g * shift x
  have hk : V k := V_mul (V_mul (shift_V _) hg) (shift_V _)
  have hb' : B k = 0 := by
    rw [B_mul (V_mul (shift_V (-x)) hg) (shift_V _), B_mul (shift_V (-x)) hg,
      shift_B,shift_B,hb,add_zero,neg_add_cancel]
  have hp : phase ψ k x = chi ψ g * ψ (z g) := by
    rw [phase_mul hψ (V_mul (shift_V (-x)) hg) (shift_V _),
      phase_mul hψ (shift_V (-x)) hg,shift_phase hψ,shift_phase hψ,shift_B,add_neg_cancel,
      one_mul,mul_one,phase_zero hb]
  refine ⟨k,ρ (shift (-x)) v,hk,hb',?_⟩
  rw [hp,map_sub,map_smul,hr.prod (V_mul (shift_V (-x)) hg) (shift_V _),hr.shift_cancel,
    hr.prod (shift_V (-x)) hg]

def Near (ψ : K → ℂ) (ρ : G K n → Module.End ℂ E) (x : X K n) (w : E) : Prop :=
  ∃ C ∈ 𝓝 x, ∀ L : AddSubgroup (X K n), intLat L →
    (∀ y, y-x ∈ L → y ∈ C) → (fun y => if y-x ∈ L then w else 0) ∈ Q ψ ρ

lemma near_generator (hp : Continuous ψ) (hψ : Psi ψ) {g : G K n} (hg : V g) (hb : B g = 0)
    (x : X K n) (v : E) : Near ψ ρ x (ρ g v - phase ψ g x • v) := by
  refine ⟨{y | phase ψ g y = phase ψ g x}, (phase_lc hp hψ g).eventually_eq x, ?_⟩
  intro L hL hsub
  let h := fun y => if y-x ∈ L then phase ψ g x • v else 0
  apply Submodule.subset_span
  refine ⟨g,h,hg,int_box_mem L hL _ _,?_⟩
  funext y
  rw [hb,add_zero]
  by_cases hy : y-x ∈ L
  · have he : phase ψ g y = phase ψ g x := hsub y hy
    simp only [h,he,hy,↓reduceIte,map_smul,inv_smul_smul₀ (phase_ne hψ g x)]
  · simp [h,hy]

lemma near_Z (hr : Rep ρ) (hp : Continuous ψ) (hψ : Psi ψ) (x : X K n)
    {w : E} (hw : w ∈ Z ψ ρ) : Near ψ ρ x (ρ (shift (-x)) w) := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,v,hg,hb,rfl⟩ := h
    obtain ⟨k,y,hk,hb',he⟩ := pivot_back hr hψ hg hb x v
    rw [he]
    exact near_generator hp hψ hk hb' x y
  | zero =>
    refine ⟨Set.univ,univ_mem,fun L _ _ => ?_⟩
    simp
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    obtain ⟨C,hC,h⟩ := hu
    obtain ⟨D,hD,k⟩ := hv
    refine ⟨C ∩ D,inter_mem hC hD,fun L hL hs => ?_⟩
    have he := Submodule.add_mem (Q ψ ρ) (h L hL (fun y hy => (hs y hy).1))
      (k L hL (fun y hy => (hs y hy).2))
    convert he using 1
    ext y
    by_cases hy : y-x ∈ L <;> simp [hy]
  | smul t v _ hv =>
    obtain ⟨C,hC,h⟩ := hv
    refine ⟨C,hC,fun L hL hs => ?_⟩
    convert Submodule.smul_mem (Q ψ ρ) t (h L hL hs) using 1
    ext y
    by_cases hy : y-x ∈ L <;> simp [hy]

theorem twist_ker (hr : Rep ρ) (hp : Continuous ψ) (hψ : Psi ψ)
    {f : X K n → E} (hf : f ∈ A E K n) (h : twist ψ ρ f = 0) : f ∈ Q ψ ρ := by
  have hl (x : X K n) : Near ψ ρ x (f x) := by
    have hz : ρ (shift x) (f x) ∈ Z ψ ρ :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrFun h x)
    simpa only [hr.shift_left] using near_Z hr hp hψ x hz
  unfold Near at hl
  choose C hC hL using hl
  refine Submodule.span_le.mpr ?_ (atoms f hf C hC)
  rintro _ ⟨x,_,L,h1,h2,rfl⟩
  exact hL x L h1 (fun y h => (h2 y h).1)

end Osc64
end
end

section
noncomputable section
namespace Osc64
open MeasureTheory
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

open Filter
open scoped Topology
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {ψ : K → ℂ} {E : Type} [AddCommGroup E] [Module ℂ E]
variable {ρ : G K n → Module.End ℂ E}


def shifts (K : Type) [Field K] [TopologicalSpace K] (n : ℕ) (E : Type)
    [AddCommGroup E] [Module ℂ E] :=
  Submodule.span ℂ {h : X K n → E | ∃ f ∈ A E K n, ∃ a, h = fun x => f (x+a)-f x}

lemma relationQ (ψ : K → ℂ) (ρ : G K n → Module.End ℂ E) (g : G K n)
    (hg : V g) (h : X K n → E) (hh : h ∈ A E K n) :
    (fun x => (phase ψ g x)⁻¹ • ρ g (h (x+B g)) - h x) ∈ Q ψ ρ :=
  Submodule.subset_span ⟨g,h,hg,hh,rfl⟩

lemma Q_A (hp : Continuous ψ) (hψ : Psi ψ) : Q ψ ρ ≤ A E K n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,h,_,hh,rfl⟩
  exact relA hp hψ hh g

lemma twist_rel (hr : Rep ρ) (hψ : Psi ψ) {g : G K n} (hg : V g) (h : X K n → E) :
    twist ψ ρ (fun x => (phase ψ g x)⁻¹ • ρ g (h (x+B g)) - h x) =
      fun x => twist ψ ρ h (x+B g) - twist ψ ρ h x := by
  funext x
  rw [twist_apply, map_sub, map_smul, map_sub, map_smul,pivot hr hψ hg,
    inv_smul_smul₀ (phase_ne hψ _ _)]
  rfl

lemma twist_map (hr : Rep ρ) (hψ : Psi ψ) :
    (Q ψ ρ).map (twist ψ ρ) = shifts K n (E ⧸ Z ψ ρ) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨g,h,hg,hh,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [twist_rel hr hψ hg]
    exact Submodule.subset_span ⟨twist ψ ρ h,twistA hr hh,B g,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,x,rfl⟩
    obtain ⟨h,hh,rfl⟩ := twist_surj hr f hf
    refine ⟨_,relationQ ψ ρ (shift x) (shift_V x) h hh,?_⟩
    rw [twist_rel hr hψ (shift_V _),shift_B]

theorem twist_iff (hr : Rep ρ) (hp : Continuous ψ) (hψ : Psi ψ)
    (f : X K n → E) (hf : f ∈ A E K n) :
    twist ψ ρ f ∈ shifts K n (E ⧸ Z ψ ρ) ↔ f ∈ Q ψ ρ := by
  rw [← twist_map hr hψ]
  constructor
  · rintro ⟨g,hg,he⟩
    have hm := Submodule.sub_mem _ hf (Q_A hp hψ hg)
    have hk := twist_ker hr hp hψ hm (by rw [map_sub,he,sub_self])
    exact (sub_add_cancel f g) ▸ Submodule.add_mem _ hk hg
  · intro h
    exact ⟨_,h,rfl⟩

end Osc64
end
end

section
namespace Osc64
noncomputable section

variable {K : Type} [Field K] {n : ℕ} {d : D K n}

theorem emb_det (hd : d.det ≠ 0) : (emb d).det ≠ 0 := by
  have h := congrArg Matrix.det (emb_mul d d⁻¹).symm
  rw [Matrix.det_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),emb_one,Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem emb_shift (hd : d.det ≠ 0) (x : X K n) :
    shift x * emb d = emb d * shift ((d⁻¹).mulVec x) := by
  have h₁ : wing x * emb d = wing x := by
    ext (i|i|i) (j|j|j) <;> simp [Matrix.mul_apply,wing,emb,mul_ite]
  have h₂ (y : X K n) : emb d * wing y = wing (d.mulVec y) := by
    ext (i|i|i) (j|j|j) <;>
      simp [Matrix.mul_apply,wing,emb,mul_ite,Matrix.mulVec,dotProduct,Finset.sum_ite_irrel]
  rw [shift,shift,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,h₁,h₂,
    Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]

variable {ψ : K → ℂ} {E : Type} [AddCommGroup E] [Module ℂ E]

lemma Z_emb_stable (hψ : Psi ψ) (ρ : G K n → Module.End ℂ E)
    (hm : ∀ g h : G K n, g.det ≠ 0 → h.det ≠ 0 → ρ (g*h) = ρ g * ρ h)
    (hd : d.det ≠ 0) : Z ψ ρ ≤ (Z ψ ρ).comap (ρ (emb d)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,v,hg,hb,rfl⟩
  let g' := emb d * g * emb d⁻¹
  have hg' : V g' := V_conj hd hg
  have hb' : B g' = 0 := by rw [B_conj,hb,Matrix.mulVec_zero]
  have hs : chi ψ g' * ψ (z g') = chi ψ g * ψ (z g) := by
    rw [← phase_zero hb', ← phase_zero hb, (phase_conj hψ hd hg _).1,Matrix.mulVec_zero]
  have ht : g' * emb d = emb d * g := by
    unfold g'
    rw [Matrix.mul_assoc, ← emb_mul,Matrix.nonsing_inv_mul d (isUnit_iff_ne_zero.mpr hd),
      emb_one,Matrix.mul_one]
  have hr : ρ (emb d) * ρ g = ρ g' * ρ (emb d) := by
    rw [← hm _ _ (emb_det hd) (V_det hg),← hm _ _ (V_det hg') (emb_det hd),ht]
  change ρ (emb d) (ρ g v - (chi ψ g * ψ (z g)) • v) ∈ Z ψ ρ
  rw [map_sub,map_smul]
  apply Submodule.subset_span
  refine ⟨g',ρ (emb d) v,hg',hb',?_⟩
  rw [hs]
  exact congrArg (· - _) (DFunLike.congr_fun hr v)

theorem descend (hψ : Psi ψ) (ρ : G K n → Module.End ℂ E)
    (hone : ρ 1 = 1)
    (hm : ∀ g h : G K n, g.det ≠ 0 → h.det ≠ 0 → ρ (g*h) = ρ g * ρ h)
    (hd : d.det ≠ 0) :
    ∃ u : (E ⧸ Z ψ ρ) ≃ₗ[ℂ] (E ⧸ Z ψ ρ),
      ∀ v, u ((Z ψ ρ).mkQ v) = (Z ψ ρ).mkQ (ρ (emb d) v) := by
  let F (e : D K n) (he : e.det ≠ 0) :=
    (Z ψ ρ).mapQ (Z ψ ρ) (ρ (emb e)) (Z_emb_stable hψ ρ hm he)
  have hF (e : D K n) (he : e.det ≠ 0) (v : E) :
      F e he ((Z ψ ρ).mkQ v) = (Z ψ ρ).mkQ (ρ (emb e) v) := rfl
  have back (e f : D K n) (he : e.det ≠ 0) (hf : f.det ≠ 0) (h : e*f = 1) :
      Function.LeftInverse (F e he) (F f hf) := by
    intro w
    obtain ⟨v,rfl⟩ := (Z ψ ρ).mkQ_surjective w
    rw [hF f hf,hF e he,← mul_apply_eq_comp,← hm _ _ (emb_det he) (emb_det hf),
      ← emb_mul,h,emb_one,hone]
    rfl
  have hi : (d⁻¹).det ≠ 0 := by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hd
  let u : (E ⧸ Z ψ ρ) ≃ₗ[ℂ] (E ⧸ Z ψ ρ) :=
    { F d hd with
      invFun := F d⁻¹ hi
      left_inv := back _ _ hi hd (Matrix.nonsing_inv_mul d (isUnit_iff_ne_zero.mpr hd))
      right_inv := back _ _ hd hi (Matrix.mul_nonsing_inv d (isUnit_iff_ne_zero.mpr hd)) }
  exact ⟨u,hF d hd⟩

end
end Osc64
end

section
noncomputable section
namespace Osc64
open MeasureTheory Matrix
open scoped NNReal ENNReal

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

private lemma char_invol (e : X K n ≃ₜ+ X K n) (he : ∀ x, e (e x) = x) :
    addEquivAddHaarChar e = 1 := by
  have h : e.trans e = ContinuousAddEquiv.refl _ := ContinuousAddEquiv.ext he
  have hm : addEquivAddHaarChar e * addEquivAddHaarChar e = 1 := by
    rw [← addEquivAddHaarChar_trans, h, addEquivAddHaarChar_refl]
  apply NNReal.coe_injective
  apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
  rw [← NNReal.coe_mul, hm, NNReal.coe_one, one_mul]

private lemma shear_char (i j : W n) (hij : i ≠ j) (c : K)
    (e : X K n ≃ₜ+ X K n) (he : ∀ x, e x = (transvection i j c).mulVec x) :
    addEquivAddHaarChar e = 1 := by
  let f : X K n → X K n := fun x l => if l = i then -x l else x l
  have hc : Continuous f := by
    apply continuous_pi
    intro l
    by_cases h : l = i
    · simpa [f,h] using (continuous_apply (A := fun _ : W n => K) l).neg
    · simpa [f,h] using (continuous_apply (A := fun _ : W n => K) l)
  have hf (x : X K n) : f (f x) = x := by
    funext l
    by_cases h : l = i <;> simp [f,h]
  let F : X K n ≃ₜ+ X K n :=
    { toFun := f
      invFun := f
      left_inv := hf
      right_inv := hf
      map_add' := by
        intro x y
        funext l
        by_cases h : l = i <;> simp [f,h,add_comm]
      continuous_toFun := hc
      continuous_invFun := hc }
  have he' (x : X K n) (l : W n) : e x l = x l + (if l = i then c * x j else 0) := by
    simp [he, transvection, add_mulVec, single_mulVec, Function.update_apply]
  have hcomp (x : X K n) : (e.trans F) ((e.trans F) x) = x := by
    change f (e (f (e x))) = x
    funext l
    by_cases h : l = i <;> simp [f,h,he',hij.symm]
  have ht := char_invol (e.trans F) hcomp
  rwa [addEquivAddHaarChar_trans, char_invol F hf, mul_one] at ht

private lemma prod_scale (w : W n → K) (hw : ∀ i, w i ≠ 0) (s : Finset (W n)) :
    (Osc61.nScale (∏ i ∈ s, w i) : ℝ≥0∞) = ∏ i ∈ s, (Osc61.nScale (w i) : ℝ≥0∞) := by
  induction s using Finset.induction_on with
  | empty => simp [Osc61.nScale_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Osc61.nScale_mul (hw i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hw j), ENNReal.coe_mul, ih]

private lemma diagonal_char (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
    (hc : IsCompact U) (hn : U.Nonempty) (w : W n → K) (hd : (diagonal w).det ≠ 0)
    (e : X K n ≃ₜ+ X K n) (he : ∀ x, e x = (diagonal w).mulVec x) :
    addEquivAddHaarChar e = Osc61.nScale (diagonal w).det := by
  rw [det_diagonal] at hd ⊢
  have hw (i) := Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i)
  let f (i : W n) := ContinuousAddEquiv.mulLeft (Units.mk0 (w i) (hw i))
  let ν : Measure (X K n) := Measure.pi fun _ => μ
  have hν : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  let S : Set (X K n) := Set.univ.pi fun _ => U
  have h1 : IsOpen S := isOpen_set_pi Set.finite_univ (fun _ _ => hu)
  have h2 : IsCompact S := isCompact_univ_pi (fun _ => hc)
  have h3 : S.Nonempty := ⟨fun _ => hn.choose, Set.mem_univ_pi.mpr fun _ => hn.choose_spec⟩
  have hp : e ⁻¹' S = Set.univ.pi (fun i => f i ⁻¹' U) := by
    ext x
    simp only [S, Set.mem_preimage, Set.mem_univ_pi, he, mulVec_diagonal]
    rfl
  apply ENNReal.coe_injective
  have hne : 0 < ν (e ⁻¹' S) := (h1.preimage e.continuous).measure_pos ν (h3.preimage e.surjective)
  have hlt : ν (e ⁻¹' S) < ⊤ := (e.toHomeomorph.isCompact_preimage.mpr h2).measure_lt_top
  apply (ENNReal.mul_left_inj hne.ne' hlt.ne).mp
  have hreg : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hνe := addEquivAddHaarChar_smul_preimage ν (X := S) e
  rw [Measure.nnreal_smul_coe_apply] at hνe
  rw [hνe, hp]
  unfold ν S
  rw [Measure.pi_pi, Measure.pi_pi, prod_scale w hw, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Osc61.nScale_eq (hw i)]
  exact (addEquivAddHaarChar_smul_preimage μ (X := U) (f i)).symm

def opEquiv (d : D K n) (hd : d.det ≠ 0) : X K n ≃ₜ+ X K n where
  toFun := d.mulVec
  invFun := d⁻¹.mulVec
  left_inv x := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  right_inv x := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  map_add' := d.mulVec_add
  continuous_toFun := continuous_const.matrix_mulVec continuous_id
  continuous_invFun := continuous_const.matrix_mulVec continuous_id

theorem matrix_abs (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
    (d : D K n) (hd : d.det ≠ 0) (e : X K n ≃ₜ+ X K n) (he : ∀ x, e x = d.mulVec x) :
    (addEquivAddHaarChar e : ℝ) = Osc61.absK μ U d.det := by
  rw [Osc61.absK_eq μ U hu hc hn hd]
  congr 1
  revert e
  apply diagonal_transvection_induction_of_det_ne_zero
    (fun m : D K n => ∀ e : X K n ≃ₜ+ X K n, (∀ x, e x = m.mulVec x) →
      addEquivAddHaarChar e = Osc61.nScale m.det) d hd
  · exact diagonal_char μ U hu hc hn
  · intro t e he
    rw [t.det, Osc61.nScale_one]
    exact shear_char t.i t.j t.hij t.c e he
  · intro a b ha hb ha' hb' e he
    have eq : e = (opEquiv b hb).trans (opEquiv a ha) := by
      apply ContinuousAddEquiv.ext
      intro x
      change e x = a.mulVec (b.mulVec x)
      rw [he, mulVec_mulVec]
    rw [eq, addEquivAddHaarChar_trans, hb' _ (fun _ => rfl), ha' _ (fun _ => rfl),
      det_mul, Osc61.nScale_mul ha hb, mul_comm]

end Osc64
end
end

section
noncomputable section
namespace Osc64
open MeasureTheory
open scoped Classical Topology

theorem integral {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U) (hc : IsCompact U)
    (hn : U.Nonempty) (n : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] :
    ∃ T : (X K n → E) →ₗ[ℂ] E,
      (∀ v, ∃ f ∈ A E K n, T f = v) ∧
      (∀ f ∈ A E K n, T f = 0 ↔ f ∈ Submodule.span ℂ {h : X K n → E |
        ∃ f ∈ A E K n, ∃ a, h = fun x => f (x+a)-f x}) ∧
      (∀ (d : D K n) (hd : d.det ≠ 0) (u : E ≃ₗ[ℂ] E) (f : X K n → E), f ∈ A E K n →
        T (fun x => u (f ((d⁻¹).mulVec x))) = (Osc61.absK μ U d.det : ℂ) • u (T f)) := by
  obtain ⟨L,hL,-⟩ := box (K := K) (n := n) (T := Set.univ) Filter.univ_mem
  have h := int_build E L hL
  rw [int_boxeq K n E] at h
  obtain ⟨T,hT,hker,he⟩ := h
  refine ⟨T,hT,hker,?_⟩
  intro d hd u f hf
  let e := opEquiv d hd
  rw [← matrix_abs μ U hu hc hn d hd e (fun _ => rfl)]
  exact he e u f hf

end Osc64
end
end

section
namespace Osc64
open MeasureTheory Filter Topology Matrix
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ}

theorem fix_on {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    (t : T) (f : Y → ℂ) (hl : IsLocallyConstant f)
    (hs : HasCompactSupport f) (v : T → Y → Y)
    (hc : Continuous (fun p : T × Y => v p.1 p.2)) (h : ∀ x, v t x = x) :
    ∀ᶠ a in 𝓝 t, ∀ x ∈ tsupport f, f (v a x) = f x := by
  apply IsCompact.eventually_forall_of_forall_eventually hs
  intro y _
  have hf := (IsLocallyConstant.iff_eventually_eq f).mp hl y
  have hv : Tendsto (fun p : T × Y => v p.1 p.2) (𝓝 (t,y)) (𝓝 y) := by
    simpa only [h] using hc.tendsto (t,y)
  filter_upwards [hv.eventually hf, (continuous_snd.tendsto (t,y)).eventually hf]
    with z h1 h2
  exact h1.trans h2.symm

theorem mat_fix {f : R K n} (hf : S f) :
    ∀ᶠ d in 𝓝 (1 : D K n), d.det ≠ 0 → ∀ x, f (d⁻¹ *ᵥ x) = f x := by
  have hfwd := fix_on (1 : D K n) f hf.1 hf.2 (fun d x => d *ᵥ x)
    (continuous_fst.matrix_mulVec continuous_snd) (fun _ => one_mulVec _)
  have hi : Tendsto (fun d : D K n => d⁻¹) (𝓝 1) (𝓝 1) := by
    have h : ContinuousAt Inv.inv (1 : D K n) :=
      continuousAt_matrix_inv _ (by
        rw [show (Ring.inverse : K → K) = Inv.inv from funext Ring.inverse_eq_inv]
        exact continuousAt_inv₀ (by simp))
    simpa using h.tendsto
  filter_upwards [hfwd,hi.eventually hfwd] with d h1 h2
  intro hd x
  by_cases h : f x = 0
  · by_cases h' : f (d⁻¹ *ᵥ x) = 0
    · exact h'.trans h.symm
    have he := h1 (d⁻¹ *ᵥ x) (subset_tsupport _ h')
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec] at he
    exact he.symm
  exact h2 x (subset_tsupport _ h)

theorem trans_fix {f : R K n} (hf : S f) :
    ∀ᶠ a in 𝓝 (0 : X K n), ∀ x, f (x+a) = f x := by
  have ht := fix_on (0 : X K n) f hf.1 hf.2 (fun a x => x+a)
    (continuous_snd.add continuous_fst) (fun x => add_zero x)
  have hm : Tendsto (fun a : X K n => -a) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun a : X K n => -a) from continuous_id.neg).tendsto 0
  filter_upwards [ht,hm.eventually ht] with a ha hb
  intro x
  by_cases h : f x = 0
  · by_cases h' : f (x+a) = 0
    · exact h'.trans h.symm
    have he := hb (x+a) (subset_tsupport _ h')
    rw [← sub_eq_add_neg, add_sub_cancel_right] at he
    exact he.symm
  exact ha x (subset_tsupport _ h)

theorem abs_fix [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]
    (U : Set K) (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty) :
    ∀ᶠ d in 𝓝 (1 : K), Osc61.absK μ U d = 1 := by
  have hs : ∀ᶠ d in 𝓝 (1 : K), ∀ x ∈ U, d * x ∈ U := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    exact (continuous_mul.tendsto (1,x)).eventually (hu.mem_nhds (by simpa using hx))
  have hi : Tendsto (fun d : K => d⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuousAt_inv₀ (one_ne_zero : (1 : K) ≠ 0)).tendsto
  filter_upwards [hs,hi.eventually hs,eventually_ne_nhds (one_ne_zero : (1:K) ≠ 0)] with d hd he hd0
  have h : (fun x => d*x) '' U = U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hd y hy
    · intro hx
      exact ⟨d⁻¹*x,he x hx,mul_inv_cancel_left₀ hd0 _⟩
  unfold Osc61.absK
  rw [h,div_self]
  exact (ENNReal.toReal_pos (hu.measure_pos μ hn).ne' (hc.measure_lt_top.ne)).ne'

end Osc64
end

section
namespace Osc64
open MeasureTheory Filter Topology Matrix
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} {ψ : K → ℂ}

theorem phase_joint (hψ : IsLocallyConstant ψ) :
    IsLocallyConstant (fun q : G K n × X K n => phase ψ q.1 q.2) := by
  have h1 : Continuous (fun q : G K n × X K n => ∑ i : Fin n,
      (q.1 (a i.castSucc) (a i.succ) - q.1 (c i.succ) (c i.castSucc))) :=
    continuous_finsetSum _ fun _ _ =>
      (continuous_fst.matrix_elem _ _).sub (continuous_fst.matrix_elem _ _)
  have h2 : Continuous (fun q : G K n × X K n =>
      z q.1 - ∑ i, q.1 (a (Fin.last n)) (b i) * (q.2 i + B q.1 i)) :=
    (continuous_fst.matrix_elem _ _).sub (continuous_finsetSum _ fun i _ =>
      (continuous_fst.matrix_elem _ _).mul
        (((continuous_apply i).comp continuous_snd).add (continuous_fst.matrix_elem _ _)))
  exact (hψ.comp_continuous h1).mul (hψ.comp_continuous h2)

theorem preserve_P (hψ : IsLocallyConstant ψ) (g : G K n) {f : R K n} (hf : S f) :
    S (P ψ g f) := by
  constructor
  · have h1 := (phase_joint (n := n) hψ).comp_continuous
      (show Continuous (fun x : X K n => (g,x)) from continuous_const.prodMk continuous_id)
    have h2 := hf.1.comp_continuous (show Continuous (fun x => x + B g) from
      continuous_id.add continuous_const)
    exact h1.mul h2
  · have hc : IsCompact (tsupport f) := hf.2
    apply HasCompactSupport.of_support_subset_isCompact
      (hc.image (show Continuous (fun x => x - B g) from continuous_id.sub continuous_const))
    intro x hx
    have hh : f (x+B g) ≠ 0 := right_ne_zero_of_mul (show phase ψ g x * f (x+B g) ≠ 0 from hx)
    exact ⟨x+B g,subset_tsupport _ hh,add_sub_cancel_right _ _⟩

theorem fix_P (hψ : IsLocallyConstant ψ) (hone : ∀ f : R K n, P ψ 1 f = f)
    {f : R K n} (hf : S f) :
    ∀ᶠ g in 𝓝 (1 : G K n), V g → P ψ g f = f := by
  have hB : Tendsto (B (n := n) (K := K)) (𝓝 1) (𝓝 0) := by
    have h1 : Continuous (B (n := n) (K := K)) :=
      continuous_pi fun _ => continuous_id.matrix_elem _ _
    have h0 : B (1 : G K n) = 0 := by ext; simp [B,b,c]
    simpa only [h0] using h1.tendsto 1
  have hphase : ∀ᶠ g in 𝓝 (1 : G K n), ∀ x ∈ tsupport f, phase ψ g x = 1 := by
    apply IsCompact.eventually_forall_of_forall_eventually hf.2
    intro x _
    have h1 : phase ψ (1 : G K n) x = 1 := by
      have hh := congrFun (hone (fun _ => 1)) x
      simpa only [P,mul_one] using hh
    have h := (IsLocallyConstant.iff_eventually_eq _).mp (phase_joint hψ) (1,x)
    exact h.mono fun _ hx => hx.trans h1
  filter_upwards [hB.eventually (trans_fix hf),hphase] with g hg hh
  intro _
  funext x
  unfold P
  rw [hg]
  by_cases hx : f x = 0
  · rw [hx,mul_zero]
  rw [hh x (subset_tsupport _ hx),one_mul]

theorem preserve_O (abs : K → ℝ) (μ₀ : K → ℂ) (d : D K n) (hd : d.det ≠ 0)
    {f : R K n} (hf : S f) : S (O abs μ₀ d f) := by
  constructor
  · exact (IsLocallyConstant.const _).mul
      (hf.1.comp_continuous (show Continuous (fun x => d⁻¹ *ᵥ x) from
        continuous_const.matrix_mulVec continuous_id))
  · have hc : IsCompact (tsupport f) := hf.2
    apply HasCompactSupport.of_support_subset_isCompact
      (hc.image (show Continuous (fun x => d *ᵥ x) from continuous_const.matrix_mulVec continuous_id))
    intro x hx
    have hh : f (d⁻¹ *ᵥ x) ≠ 0 :=
      right_ne_zero_of_mul (show μ₀ d.det * (Real.sqrt (abs d.det) : ℂ)⁻¹ * f (d⁻¹ *ᵥ x) ≠ 0 from hx)
    refine ⟨_,subset_tsupport _ hh,?_⟩
    change d *ᵥ d⁻¹ *ᵥ x = x
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]

end Osc64
end

section
namespace Osc64
open MeasureTheory Filter Topology Matrix
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

theorem smooth (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty) (ψ μ₀ : K → ℂ) (n : ℕ)
    (hp : Continuous ψ) (hψ : Psi ψ) (_hμ : ∀ x, x ≠ 0 → ‖μ₀ x‖ = 1)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → μ₀ (x*y) = μ₀ x * μ₀ y)
    (hl : ∀ᶠ x in 𝓝 (1 : K), μ₀ x = 1)
    (hconj : ∀ d : D K n, d.det ≠ 0 → ∀ g : G K n, V g → ∀ x,
      phase ψ (emb d * g * emb d⁻¹) x = phase ψ g (d⁻¹ *ᵥ x) ∧
      B (emb d * g * emb d⁻¹) = d *ᵥ B g)
    (hone : ∀ f : R K n, P ψ 1 f = f)
    (hprod : ∀ (g h : G K n), V g → V h → ∀ f, P ψ (g*h) f = P ψ g (P ψ h f)) :
    let abs := Osc61.absK μ U
    extendsV abs ψ μ₀ (O abs μ₀ (n := n)) ∧
      (∀ f : R K n, S f → P ψ 1 f = f ∧
        (∀ᶠ g in 𝓝 (1 : G K n), V g → P ψ g f = f) ∧
        ∀ g h : G K n, V g → V h → S (P ψ g f) ∧ P ψ (g*h) f = P ψ g (P ψ h f)) := by
  intro abs
  have := Osc61.count_top K
  have hlc := psi_lc hp hψ
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun f hf => ⟨hone f,fix_P hlc hone hf,
    fun g h hg hh => ⟨preserve_P hlc g hf,hprod g h hg hh f⟩⟩⟩
  · intro f hf
    have hd : Tendsto (fun d : D K n => d.det) (𝓝 1) (𝓝 1) := by
      simpa using (show Continuous (fun d : D K n => d.det) from
        continuous_id.matrix_det).tendsto 1
    have hfix : ∀ᶠ d in 𝓝 (1 : D K n), d.det ≠ 0 → O abs μ₀ d f = f := by
      filter_upwards [hd.eventually hl,hd.eventually (abs_fix μ U hu hc hn),mat_fix hf]
        with d h1 h2 h3
      intro hne
      funext x
      unfold O
      rw [h1, show abs d.det = 1 from h2,h3 hne x]
      simp
    exact ⟨hfix.self_of_nhds (by simp),hfix⟩
  · intro d e f hd he _
    funext x
    unfold O abs
    rw [det_mul, hm _ _ hd he, Osc61.absK_mul μ U hu hc hn hd he,
      Real.sqrt_mul (Osc61.absK_pos μ U hu hc hn hd).le, Complex.ofReal_mul,
      (Commute.all _ _).mul_inv,Matrix.mul_inv_rev, mulVec_mulVec]
    ring
  · intro d f h s hd hf _
    refine ⟨preserve_O abs μ₀ d hd hf,?_⟩
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,O,smul_eq_mul]
    ring
  · intro d f hd _
    refine ⟨fun _ => rfl,?_⟩
    intro g hg
    funext x
    obtain ⟨h1,h2⟩ := hconj d hd g hg x
    unfold P O
    rw [h1,h2,mulVec_add,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
    ring

end Osc64
end

section
namespace Osc64
open Matrix
open scoped Classical

private lemma diag_lev {K : Type} [Field K] {n : ℕ} (w : W n → K) :
    lev (diagonal w) := by
  intro i j
  by_cases hij : i = j
  · exact Or.inl (by rw [hij])
  · exact Or.inr (diagonal_apply_ne _ hij)

private lemma trans_diag {K : Type} [Field K] {n : ℕ} (i j : W n) (hij : i ≠ j) (u t : K)
    (w : W n → K) (hi : w i = 1) (hj : w j = t) :
    transvection i j u * diagonal w = diagonal w * transvection i j (u*t) := by
  ext x y
  rw [mul_diagonal, diagonal_mul, transvection, transvection]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases h : x = y
  · subst y
    by_cases hx : i = x
    · subst x; simp [hij.symm]
    · simp [hx]
  by_cases hx : i = x
  · subst x
    by_cases hy : j = y
    · subst y; simp [h,hi,hj]
    · simp [h,hy]
  · simp [h,hx]

theorem levi_normal {K : Type} [Field K] [Infinite K] {n : ℕ}
    (H : D K n → Prop) (h1 : H 1)
    (hm : ∀ d e, d.det ≠ 0 → e.det ≠ 0 → H d → H e → H (d*e))
    (hl : ∀ d, d.det ≠ 0 → lev d → H d)
    (hc : ∀ d e, d.det ≠ 0 → e.det ≠ 0 → H e → H (d*e*d⁻¹))
    (d : D K n) (hd : d.det ≠ 0) : H d := by
  refine diagonal_transvection_induction_of_det_ne_zero H d hd
    (fun w hw => hl _ hw (diag_lev w)) ?_ hm
  rintro ⟨i,j,hij,z⟩
  change H (transvection i j z)
  by_cases hz : z = 0
  · rw [hz, transvection_zero]; exact h1
  obtain ⟨t,_,ht⟩ := Set.infinite_univ.exists_notMem_finset ({0,1} : Finset K)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
  let w : W n → K := fun k => if k = j then t else 1
  have hw : (diagonal w).det ≠ 0 := by
    rw [det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    by_cases hk : k = j <;> simp [w,hk,ht.1]
  let u := z / (t-1)
  have hu : u*t + -u = z := by
    rw [show u*t + -u = u * (t-1) by ring]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr ht.2)
  have hi : (transvection i j u)⁻¹ = transvection i j (-u) :=
    Matrix.inv_eq_right_inv (by rw [transvection_mul_transvection_same i j hij]; simp)
  have hr := hc (transvection i j u) (diagonal w)
    (by rw [det_transvection_of_ne i j hij]; exact one_ne_zero) hw (hl _ hw (diag_lev _))
  rw [hi,trans_diag i j hij u t w (by simp [w,hij]) (by simp [w]),Matrix.mul_assoc,
    transvection_mul_transvection_same i j hij,hu] at hr
  have hw' : ((diagonal w)⁻¹).det ≠ 0 := by
    intro he
    have e := (diagonal w).det_nonsing_inv_mul_det (isUnit_iff_ne_zero.mpr hw)
    rw [he,zero_mul] at e
    exact zero_ne_one e
  have hh := hm (diagonal w)⁻¹ (diagonal w * transvection i j z) hw'
    (by rw [det_mul,det_transvection_of_ne i j hij,mul_one]; exact hw)
    (hl _ hw' (by rw [inv_diagonal]; exact diag_lev _)) hr
  rwa [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hw)] at hh

end Osc64
end

section
namespace Osc64

private theorem osc64_O_smul {K : Type} [Field K] {n : ℕ} (abs : K → ℝ) (μ₀ : K → ℂ)
    (d : D K n) (c : ℂ) (f : R K n) : O abs μ₀ d (c • f) = c • O abs μ₀ d f := by
  funext x
  simp only [O,Pi.smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

theorem exact_of_scalar {K : Type} [Field K] [Infinite K] [TopologicalSpace K]
    {n : ℕ} {abs : K → ℝ} {ψ μ₀ : K → ℂ} {L : D K n → R K n → R K n}
    (ho : extendsV abs ψ μ₀ (O abs μ₀ (n := n))) (hl : extendsV abs ψ μ₀ L)
    (h : ∀ d : D K n, d.det ≠ 0 → ∃ c : ℂ, ∀ f : R K n, S f → L d f = c • O abs μ₀ d f) :
    ∀ d f, d.det ≠ 0 → S f → L d f = O abs μ₀ d f := by
  let H : D K n → Prop := fun d => ∀ f : R K n, S f → L d f = O abs μ₀ d f
  have h1 : H 1 := fun f hf => (hl.1 f hf).1.trans (ho.1 f hf).1.symm
  have hmul (d e : D K n) (hd : d.det ≠ 0) (he : e.det ≠ 0) :
      (d*e).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd he
  have hmap (d : D K n) (hd : d.det ≠ 0) (f : R K n) (hf : S f) :
      S (L d f) := (hl.2.2.1 d f f 0 hd hf hf).1
  have hm (d e : D K n) (hd : d.det ≠ 0) (he : e.det ≠ 0) (hD : H d) (hE : H e) :
      H (d*e) := by
    intro f hf
    rw [hl.2.1 d e f hd he hf,ho.2.1 d e f hd he hf,hD _ (hmap e he f hf),hE f hf]
  have hlev (d : D K n) (hd : d.det ≠ 0) (hlev : lev d) : H d :=
    fun f hf => (hl.2.2.2 d f hd hf).1 hlev
  have hc (d e : D K n) (hd : d.det ≠ 0) (he : e.det ≠ 0) (hE : H e) :
      H (d*e*d⁻¹) := by
    intro f hf
    have hu := isUnit_iff_ne_zero.mpr hd
    have hdi : (d⁻¹).det ≠ 0 := by
      intro hz
      have heq := d.det_nonsing_inv_mul_det hu
      rw [hz,zero_mul] at heq
      exact zero_ne_one heq
    have hde := hmul d e hd he
    have hded := hmul _ d⁻¹ hde hdi
    obtain ⟨c,hc⟩ := h d hd
    let x := L d⁻¹ f
    have hx : S x := hmap _ hdi f hf
    have hdx : L d x = f := by
      unfold x
      rw [← hl.2.1 _ _ _ hd hdi hf,Matrix.mul_nonsing_inv d hu,(hl.1 f hf).1]
    have heq : O abs μ₀ (d*e*d⁻¹) (L d x) = L d (L e x) := by
      rw [hc _ hx,osc64_O_smul,← ho.2.1 _ _ _ hded hd hx,
        Matrix.nonsing_inv_mul_cancel_right d (d*e) hu,ho.2.1 _ _ _ hd he hx,
        hc _ (hmap e he x hx),hE x hx]
    rw [hdx] at heq
    rw [hl.2.1 _ _ _ hde hdi hf, hl.2.1 _ _ _ hd he hx]
    exact heq.symm
  exact fun d f hd hf => levi_normal H h1 hm hlev hc d hd f hf

end Osc64
end

section
namespace Osc64
noncomputable section
open scoped Classical Topology
open Filter
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} {abs : K → ℝ} {ψ μ₀ : K → ℂ}
    {L : D K n → R K n → R K n}

private lemma scalar_infinite (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Infinite K := by
  obtain ⟨z,hz,hz'⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation K)
  apply Infinite.of_injective (fun i : ℕ => z^i)
  intro i j he
  have hpos : 0 < ValuativeRel.valuation K z := zero_lt_iff.mpr (by simp [hz])
  apply (pow_right_strictAnti₀ hpos hz').injective
  simpa only [map_pow] using congrArg (ValuativeRel.valuation K) he

private lemma scalar_atom (x : X K n) (v : ℂ) (D : AddSubgroup (X K n))
    (hD : IsCompact (D : Set (X K n)) ∧ IsOpen (D : Set (X K n))) :
    S (fun y => if y-x ∈ D then v else 0) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have he : ∀ᶠ z in 𝓝 y, z-y ∈ D := by
      have h : Continuous (fun z : X K n => z-y) := continuous_id.sub continuous_const
      exact h.continuousAt.eventually (hD.2.eventually_mem (by simp))
    filter_upwards [he] with z hz
    have hiff : z-x ∈ D ↔ y-x ∈ D := by
      constructor
      · intro h
        simpa using D.sub_mem h hz
      · intro h
        simpa using D.add_mem hz h
    simp only [hiff]
  · apply HasCompactSupport.intro (hD.1.image (show Continuous (fun y : X K n => y+x) by fun_prop))
    intro y hy
    exact ite_eq_right fun h => hy ⟨y-x,h,sub_add_cancel _ _⟩

private lemma scalar_comm_zero (hp : Continuous ψ) (hψ : Psi ψ) (T : R K n → R K n)
    (ha : ∀ f g : R K n, ∀ c : ℂ, S f → S g → T (f+c • g) = T f + c • T g)
    (hc : ∀ f : R K n, S f → ∀ g, V g → T (P ψ g f) = P ψ g (T f))
    (f : R K n) (hf : S f) (h0 : f 0 = 0) : T f 0 = 0 := by
  have hs0 : S (0 : R K n) := mem_A.mp (Submodule.zero_mem _)
  have ht0 : T 0 = 0 := by
    have he := ha 0 0 1 hs0 hs0
    simp only [one_smul,add_zero] at he
    exact (add_left_cancel (he.symm.trans (add_zero _).symm))
  have hsmul (c : ℂ) (g : R K n) (hg : S g) : T (c • g) = c • T g := by
    simpa only [ht0,zero_add] using ha 0 g c hs0 hg
  have hex (x : X K n) : ∃ (i : W n) (t : K), f x ≠ 0 → ψ (-(t*x i)) ≠ 1 := by
    by_cases hx : x = 0
    · exact ⟨⟨0,by omega⟩,0,fun h => False.elim (h (hx.symm ▸ h0))⟩
    have hn : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i,hi⟩ := hn
    obtain ⟨u,hu⟩ := hψ.nontrivial
    exact ⟨i,(-u)/x i,fun _ => by rwa [div_mul_cancel₀ _ hi,neg_neg]⟩
  choose i t ht using hex
  let c (x y : X K n) := ψ (-(t x * y (i x)))
  let C (x : X K n) := {y | c x y = c x x}
  have hC (x : X K n) : C x ∈ 𝓝 x :=
    ((psi_lc hp hψ).comp_continuous (show Continuous (fun y : X K n => -(t x * y (i x))) by
      fun_prop)).eventually_eq x
  have hspan := atoms f (mem_A.mpr hf) C hC
  have aux : ∀ g ∈ Submodule.span ℂ {g : R K n | ∃ x, f x ≠ 0 ∧ ∃ D : AddSubgroup (X K n),
      (IsCompact (D : Set (X K n)) ∧ IsOpen (D : Set (X K n))) ∧
      (∀ y, y-x ∈ D → y ∈ C x ∧ f y = f x) ∧ g = fun y => if y-x ∈ D then f x else 0},
      g ∈ A ℂ K n ∧ T g 0 = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x,hfx,D,hD,hmem,he⟩ := hg
      have hs : S g := he.symm ▸ scalar_atom x (f x) D hD
      refine ⟨mem_A.mpr hs,?_⟩
      have heig : P ψ (modu (i x) (t x)) g = c x x • g := by
        funext y
        simp only [P,modu_B,add_zero,modu_phase hψ,Pi.smul_apply,smul_eq_mul]
        by_cases hy : y-x ∈ D
        · exact congrArg (fun z => z * g y) (show c x y = c x x from (hmem y hy).1)
        · simp [he,hy]
      have hh := hc g hs _ (modu_V (i x) (t x))
      rw [heig,hsmul _ _ hs] at hh
      have hv := congrFun hh (0 : X K n)
      simp only [P,modu_B,add_zero,modu_phase hψ,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        mul_zero,neg_zero,hψ.zero,one_mul] at hv
      exact (mul_eq_zero.mp (show (c x x-1) * T g 0 = 0 by
        rw [sub_mul,one_mul,hv,sub_self])).resolve_left (sub_ne_zero.mpr (ht x hfx))
    | zero => exact ⟨Submodule.zero_mem _,by simp [ht0]⟩
    | add g k _ _ ig ik =>
      refine ⟨Submodule.add_mem _ ig.1 ik.1,?_⟩
      have h := ha g k 1 (mem_A.mp ig.1) (mem_A.mp ik.1)
      simp only [one_smul] at h
      simp [h,ig.2,ik.2]
    | smul z g _ ig =>
      exact ⟨Submodule.smul_mem _ z ig.1,by simp [hsmul z g (mem_A.mp ig.1),ig.2]⟩
  exact (aux f hspan).2

private lemma scalar_comm (hp : Continuous ψ) (hψ : Psi ψ) (T : R K n → R K n)
    (ha : ∀ f g : R K n, ∀ c : ℂ, S f → S g → T (f+c • g) = T f + c • T g)
    (hc : ∀ f : R K n, S f → ∀ g, V g → T (P ψ g f) = P ψ g (T f))
    (hP : ∀ f : R K n, S f → ∀ g : G K n, V g → S (P ψ g f)) :
    ∃ c : ℂ, ∀ f : R K n, S f → T f = c • f := by
  obtain ⟨D,hD,_⟩ := box (K := K) (n := n) (T := Set.univ) univ_mem
  let v : R K n := fun y => if y - 0 ∈ D then 1 else 0
  have hs : S v := scalar_atom 0 1 D hD
  have hv : v 0 = 1 := by simp [v]
  have horig (f : R K n) (hf : S f) : T f 0 = T v 0 * f 0 := by
    have hsf : S (f + (-f 0) • v) :=
      mem_A.mp ((A ℂ K n).add_mem (mem_A.mpr hf) ((A ℂ K n).smul_mem _ (mem_A.mpr hs)))
    have hz := scalar_comm_zero hp hψ T ha hc _ hsf (by simp [hv])
    rw [ha _ _ _ hf hs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,← sub_eq_add_neg] at hz
    exact (sub_eq_zero.mp hz).trans (mul_comm _ _)
  refine ⟨T v 0,fun f hf => ?_⟩
  funext x
  have hh := horig _ (hP f hf _ (shift_V x))
  rw [hc f hf _ (shift_V x),shift_P hψ,shift_P hψ] at hh
  simpa only [zero_add,Pi.smul_apply,smul_eq_mul] using hh

theorem unique (hp : Continuous ψ) (hψ : Psi ψ)
    (ho : extendsV abs ψ μ₀ (O abs μ₀ (n := n)))
    (hP : ∀ f : R K n, S f → ∀ g : G K n, V g → S (P ψ g f))
    (hl : extendsV abs ψ μ₀ L) : ∀ d f, d.det ≠ 0 → S f → L d f = O abs μ₀ d f := by
  have : Infinite K := scalar_infinite K
  apply exact_of_scalar ho hl
  intro d hd
  have hu := isUnit_iff_ne_zero.mpr hd
  have hi : (d⁻¹).det ≠ 0 := by
    intro e
    have h := d.det_nonsing_inv_mul_det hu
    rw [e,zero_mul] at h
    exact zero_ne_one h
  have hii : (d⁻¹)⁻¹ = d := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul d hu)
  have hm (f : R K n) (hf : S f) : S (L d f) := (hl.2.2.1 d f f 0 hd hf hf).1
  let T : R K n → R K n := fun f => O abs μ₀ d⁻¹ (L d f)
  have ha : ∀ f g : R K n, ∀ c : ℂ, S f → S g → T (f+c • g) = T f + c • T g := by
    intro f g c hf hg
    unfold T
    rw [(hl.2.2.1 d f g c hd hf hg).2,
        (ho.2.2.1 d⁻¹ _ _ c hi (hm f hf) (hm g hg)).2]
  have hc : ∀ f : R K n, S f → ∀ g, V g → T (P ψ g f) = P ψ g (T f) := by
    intro f hf g hg
    unfold T
    rw [(hl.2.2.2 d f hd hf).2 g hg,
      (ho.2.2.2 d⁻¹ _ hi (hm f hf)).2 _ (V_conj hd hg),hii]
    have he : emb d⁻¹ * emb d = 1 := by
      rw [← emb_mul,Matrix.nonsing_inv_mul d hu,emb_one]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.one_mul, Matrix.mul_assoc,he,
      Matrix.mul_one]
  obtain ⟨c,he⟩ := scalar_comm hp hψ T ha hc hP
  refine ⟨c,fun f hf => ?_⟩
  have heq := congrArg (O abs μ₀ d) (he f hf)
  unfold T at heq
  rw [← ho.2.1 d d⁻¹ _ hd hi (hm f hf),Matrix.mul_nonsing_inv d hu,
    (ho.1 _ (hm f hf)).1] at heq
  rw [heq]
  funext x
  simp only [O,Pi.smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

end
end Osc64
end

section
noncomputable section
namespace Osc64
open MeasureTheory
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

open Filter
open scoped Topology
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {ψ : K → ℂ} {E : Type} [AddCommGroup E] [Module ℂ E]
variable {ρ : G K n → Module.End ℂ E}


omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma product_P (hψ : Psi ψ) (g h : G K n) (hg : V g) (hh : V h) (f : R K n) :
    P ψ (g*h) f = P ψ g (P ψ h f) := by
  funext x
  simp only [P,phase_mul hψ hg hh,B_mul hg hh,mul_assoc,add_assoc]

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma twist_emb (hr : Rep ρ) (d : D K n) (hd : d.det ≠ 0)
    (u : (E ⧸ Z ψ ρ) ≃ₗ[ℂ] (E ⧸ Z ψ ρ))
    (hu : ∀ v, u ((Z ψ ρ).mkQ v) = (Z ψ ρ).mkQ (ρ (emb d) v))
    (f : X K n → E) (s : ℂ) :
    twist ψ ρ (fun x => s • ρ (emb d) (f ((d⁻¹).mulVec x))) =
      s • (fun x => u (twist ψ ρ f ((d⁻¹).mulVec x))) := by
  funext x
  rw [Pi.smul_apply,twist_apply,map_smul,map_smul,twist_apply,hu]
  have he := hr.mul (shift x) (emb d) (shift_det _) (emb_det hd)
  rw [emb_shift hd,hr.mul _ _ (emb_det hd) (shift_det _)] at he
  exact congrArg (fun y : E => s • (Z ψ ρ).mkQ y)
    (DFunLike.congr_fun he.symm (f ((d⁻¹).mulVec x)))

lemma scale_sqrt (a : ℝ) (ha : 0 < a) (c : ℂ) :
    (c * (Real.sqrt a : ℂ)⁻¹) * a = c * Real.sqrt a := by
  rw [mul_assoc]
  congr 1
  have h : (Real.sqrt a : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ha).ne'
  have h' : (a : ℂ) = Real.sqrt a * (Real.sqrt a : ℂ) := by
    norm_cast
    exact (Real.mul_self_sqrt ha.le).symm
  rw [h',inv_mul_cancel_left₀ h]

theorem descent [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty) (μ₀ : K → ℂ)
    (hp : Continuous ψ) (hψ : Psi ψ) (ρ : G K n → Module.End ℂ E) (hr : Rep ρ) :
    let abs := Osc61.absK μ U
    ∃ T : (X K n → E) →ₗ[ℂ] (E ⧸ Z ψ ρ),
      (∀ v : E, ∃ f ∈ A E K n, T f = (Z ψ ρ).mkQ v) ∧
      (∀ f ∈ A E K n, (T f = 0 ↔ f ∈ Q ψ ρ)) ∧
      ∀ (d : D K n) (f : X K n → E) (v : E), (d.det ≠ 0 → f ∈ A E K n →
        T f = (Z ψ ρ).mkQ v →
        T (fun x => ((μ₀ d.det)⁻¹ * (Real.sqrt (abs d.det) : ℂ)⁻¹) •
          ρ (emb d) (f ((d⁻¹).mulVec x))) =
          ((μ₀ d.det)⁻¹ * (Real.sqrt (abs d.det) : ℂ)) • (Z ψ ρ).mkQ (ρ (emb d) v)) := by
  intro abs
  have := Osc61.count_top K
  obtain ⟨t,ht,hk,he⟩ := integral μ U hu hc hn n (E ⧸ Z ψ ρ)
  refine ⟨t.comp (twist ψ ρ),?_,?_,?_⟩
  · intro v
    obtain ⟨f,hf,h⟩ := ht ((Z ψ ρ).mkQ v)
    obtain ⟨g,hg,rfl⟩ := twist_surj hr f hf
    exact ⟨g,hg,h⟩
  · exact fun f hf => (hk _ (twistA hr hf)).trans (twist_iff hr hp hψ f hf)
  · intro d f v hd hf h
    obtain ⟨u,hep⟩ := descend hψ ρ hr.one hr.mul hd
    change t (twist ψ ρ f) = _ at h
    have hs : 0 < abs d.det := Osc61.absK_pos μ U hu hc hn hd
    rw [LinearMap.comp_apply,twist_emb hr d hd u hep, map_smul,
      he d hd u _ (twistA hr hf),h,hep,smul_smul]
    exact congrArg (fun c : ℂ => c • (Z ψ ρ).mkQ (ρ (emb d) v)) (scale_sqrt _ hs _)


end Osc64
end
end

theorem Conjectures.LanglandsBridges.EvenSplitOscillatorDescent : (by
  classical
  exact
    ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
      (μ : MeasureTheory.Measure K) [μ.IsAddHaarMeasure] (U : Set K),
      IsOpen U → IsCompact U → U.Nonempty →
      let abs := fun a : K => (μ ((fun x => a*x) '' U)).toReal / (μ U).toReal
      ∀ (ψ μ₀ : K → ℂ) (n : ℕ),
        (Continuous ψ → ψ 0 = 1 → (∃ x, ψ x ≠ 1) →
        (∀ x y, ψ (x+y) = ψ x * ψ y) →
        (∀ x : K, (x ≠ 0 → ‖μ₀ x‖ = 1)) →
        (∀ x y : K, (x ≠ 0 → y ≠ 0 → μ₀ (x*y) = μ₀ x * μ₀ y)) →
        (∀ᶠ x in nhds (1 : K), μ₀ x = 1) →
        let I := Fin (n+1)
        let W := Fin (2*(n+1))
        let X := W → K
        let J := I ⊕ (W ⊕ I)
        let a : I → J := Sum.inl
        let b : W → J := fun i => Sum.inr (Sum.inl i)
        let c : I → J := fun i => Sum.inr (Sum.inr i)
        let l := Fin.last n
        let G := Matrix J J K
        let D := Matrix W W K
        let V := fun g : G =>
          (∀ i j : I, (j ≤ i → g (a i) (a j) = if i = j then 1 else 0)) ∧
          (∀ i j : I, (i ≤ j → g (c i) (c j) = if i = j then 1 else 0)) ∧
          (∀ i j : W, g (b i) (b j) = if i = j then 1 else 0) ∧
          (∀ i j : I, g (c i) (a j) = 0) ∧
          (∀ i j, g (b i) (a j) = 0 ∧ g (c j) (b i) = 0)
        let B := fun (g : G) (i : W) => g (b i) (c l)
        let z := fun g : G => g (a l) (c l)
        let chi := fun g : G => ψ (∑ i : Fin n,
          (g (a i.castSucc) (a i.succ) - g (c i.succ) (c i.castSucc)))
        let phase := fun (g : G) (x : X) =>
          chi g * ψ (z g - ∑ i, g (a l) (b i) * (x i + B g i))
        let emb := fun d : D => Matrix.of fun i j : J =>
          match i,j with
          | Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) => d u v
          | _, _ => if i = j then 1 else 0
        let lev := fun d : D => ∀ i j : W,
          ((i.val < n+1 ↔ j.val < n+1) ∨ d i j = 0)
        let R := X → ℂ
        let S := fun f : R => IsLocallyConstant f ∧ HasCompactSupport f
        let P := fun (g : G) (f : R) (x : X) => phase g x * f (x + B g)
        let O := fun (d : D) (f : R) (x : X) =>
          μ₀ d.det * (Real.sqrt (abs d.det) : ℂ)⁻¹ * f ((d⁻¹).mulVec x)
        let extendsV := fun L : D → R → R =>
          (∀ f : R, (S f → L 1 f = f ∧
            (∀ᶠ d in nhds (1 : D), d.det ≠ 0 → L d f = f))) ∧
          (∀ (d e : D) (f : R), (d.det ≠ 0 → e.det ≠ 0 → S f →
            L (d*e) f = L d (L e f))) ∧
          (∀ (d : D) (f h : R) (s : ℂ), (d.det ≠ 0 → S f → S h →
            S (L d f) ∧ L d (f + s • h) = L d f + s • L d h)) ∧
          ∀ (d : D) (f : R), (d.det ≠ 0 → S f →
            (lev d → L d f = O d f) ∧
            ∀ g : G, (V g → L d (P g f) = P (emb d * g * emb (d⁻¹)) (L d f)))
        extendsV O ∧
        (∀ f : R, (S f → P 1 f = f ∧
          (∀ᶠ g in nhds (1 : G), V g → P g f = f) ∧
          ∀ g h : G, (V g → V h → S (P g f) ∧ P (g*h) f = P g (P h f)))) ∧
        (∀ L : D → R → R, (extendsV L → ∀ (d : D) (f : R),
          (d.det ≠ 0 → S f → L d f = O d f))) ∧
        ∀ (E : Type) [AddCommGroup E] [Module ℂ E] (ρ : G → Module.End ℂ E),
          (ρ 1 = 1 →
          (∀ g h : G, (g.det ≠ 0 → h.det ≠ 0 → ρ (g*h) = ρ g * ρ h)) →
          (∀ v : E, ∀ᶠ g in nhds (1 : G), ρ g v = v) →
          let A := Submodule.span ℂ {f : X → E | ∃ (v : E) (u : R), S u ∧
            f = fun x => u x • v}
          let Q := Submodule.span ℂ {f : X → E | ∃ (g : G) (h : X → E),
            V g ∧ h ∈ A ∧
            f = fun x => (phase g x)⁻¹ • ρ g (h (x+B g)) - h x}
          let Z := Submodule.span ℂ {u : E | ∃ (g : G) (v : E), V g ∧
            B g = 0 ∧ u = ρ g v - (chi g * ψ (z g)) • v}
          ∃ T : (X → E) →ₗ[ℂ] (E ⧸ Z),
            (∀ v : E, ∃ f ∈ A, T f = Z.mkQ v) ∧
            (∀ f ∈ A, (T f = 0 ↔ f ∈ Q)) ∧
            ∀ (d : D) (f : X → E) (v : E), (d.det ≠ 0 → f ∈ A → T f = Z.mkQ v →
              T (fun x => ((μ₀ d.det)⁻¹ * (Real.sqrt (abs d.det) : ℂ)⁻¹) •
                ρ (emb d) (f ((d⁻¹).mulVec x))) =
                ((μ₀ d.det)⁻¹ * (Real.sqrt (abs d.det) : ℂ)) • Z.mkQ (ρ (emb d) v))))) := by
  classical
  intro K _ _ _ _ _ _ μ _ U hu hc hn abs ψ μ₀ n hp h0 hne ha hμ hm hl
  intro I W X J a b c l G D V B z chi phase emb lev R S P O extendsV
  have HE : emb = Osc64.emb (K := K) (n := n) := by
    funext d; ext (i|i|i) (j|j|j) <;> rfl
  have HL : extendsV = Osc64.extendsV abs ψ μ₀ (n := n) := by
    funext L
    dsimp only [extendsV]
    rw [HE]
    rfl
  rw [HL]
  have hψ : Osc64.Psi ψ := ⟨h0,hne,ha⟩
  obtain ⟨ho,hP⟩ := Osc64.smooth μ U hu hc hn ψ μ₀ n hp hψ hμ hm hl
    (fun _ hd _ hg => Osc64.phase_conj hψ hd hg) (Osc64.one_P hψ) (Osc64.product_P hψ)
  refine ⟨ho,hP,?_,?_⟩
  · intro L hL
    exact Osc64.unique hp hψ ho
      (fun f hf g hg => ((hP f hf).2.2 g g hg hg).1) hL
  · intro E _ _ ρ hρ hmul hfix
    intro A Q Z; rw [HE]; exact Osc64.descent μ U hu hc hn μ₀ hp hψ ρ ⟨hρ,hmul,hfix⟩
