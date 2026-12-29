import Mathlib
import Conjectures.LanglandsBridges.CosetCoinvariantModulus

section
noncomputable section
namespace Jac65
open MeasureTheory
open scoped Classical

abbrev Mat (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Vec (K : Type) (n : ℕ) := Fin n → K

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module ℂ V]
  {m n : ℕ}

def absK [MeasurableSpace K] (μ : Measure K) (U : Set K) (a : K) :=
  (μ ((fun x => a*x) '' U)).toReal / (μ U).toReal

def lift (N : ℕ) (g : Mat K m) : Mat K (m+N) :=
  Matrix.of fun i j : Fin (m+N) =>
    if hi : i.val < m then
      if hj : j.val < m then g ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
    else if i = j then 1 else 0

def shear (i j : Fin n) (a : K) : Mat K n :=
  (1 : Mat K n) + Matrix.of (fun u v => if u = i ∧ v = j then a else 0)

structure Smooth [TopologicalSpace K] (ρ : Mat K n → Module.End ℂ V) : Prop where
  one : ρ 1 = 1
  mul : ∀ g h, g.det ≠ 0 → h.det ≠ 0 → ρ (g*h) = ρ g * ρ h
  fix : ∀ v : V, ∀ᶠ g in nhds (1 : Mat K n), ρ g v = v

structure Char [TopologicalSpace K] (ψ : K → ℂ) : Prop where
  cont : Continuous ψ
  zero : ψ 0 = 1
  add : ∀ x y : K, ψ (x+y) = ψ x * ψ y
  ne : ∃ x, ψ x ≠ 1

def rel (ψ : K → ℂ) (ρ : Mat K n → Module.End ℂ V) (P : ℕ → ℕ → Prop) (w : ℕ → ℕ → K) :=
  Submodule.span ℂ {v : V | ∃ (i j : Fin n) (a : K) (u : V), P i.val j.val ∧
    v = ρ (shear i j a) u - ψ (w i.val j.val * a) • u}

def jac (ψ : K → ℂ) (m : ℕ) (c : ℕ → K) (ρ : Mat K n → Module.End ℂ V) (l : ℕ) :=
  rel ψ ρ (fun i j => (m ≤ i ∧ i < j) ∨ (m ≤ i ∧ i < m+l ∧ j < m) ∨
    (i < m ∧ m+l+1 ≤ j))
    (fun i j => if m ≤ i ∧ i+1 = j then c (i-m) else 0)

def der (ψ : K → ℂ) (ρ : Mat K n → Module.End ℂ V) (s : ℕ) :=
  rel ψ ρ (fun i j => i < j ∧ n-s ≤ j)
    (fun i j => if n-s < j ∧ i+1 = j then 1 else 0)

def high (ψ : K → ℂ) (N : ℕ) (ρ : Mat K n → Module.End ℂ V) :=
  ∀ s : ℕ, N < s → s ≤ n → der ψ ρ s = ⊤

def dif {X : Type} (a : X → Module.End ℂ V) (χ : X → ℂ) :=
  Submodule.span ℂ {v : V | ∃ x u, v = a x u - χ x • u}

def suppRel {X : Type} (P : Submodule ℂ V) (a : X → Module.End ℂ V) :=
  P ⊔ dif a (fun _ => 1)

structure Action {X : Type} [AddCommGroup X] [TopologicalSpace X]
    (P : Submodule ℂ V) (a : X → Module.End ℂ V) : Prop where
  zero : a 0 = 1
  add : ∀ x y, a (x+y) = a x * a y
  fix : ∀ v : V, ∀ᶠ x in nhds (0 : X), a x v = v
  stab : ∀ x v, v ∈ P → a x v ∈ P

def AllChar (ψ : K → ℂ) (m : ℕ) (a : Vec K m → Module.End ℂ V) (P : Submodule ℂ V) :=
  ∀ t : Vec K m, t ≠ 0 → P ⊔ dif a (fun x => ψ (t ⬝ᵥ x)) = ⊤

end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module ℂ V]
  {m N : ℕ}

def Step (ψ : K → ℂ) (m N : ℕ) (c : ℕ → K)
    (ρ : Mat K (m+N) → Module.End ℂ V) (l : ℕ)
    [TopologicalSpace K] :=
  ∃ (P : Submodule ℂ V) (a b : Vec K m → Module.End ℂ V),
    Action P a ∧ Action P b ∧
    jac ψ m c ρ l = suppRel P a ∧ jac ψ m c ρ (l+1) = suppRel P b ∧
    (∀ y x v, (jac ψ m c ρ l).mkQ (b y (a x v)) =
      ψ (c l * (y ⬝ᵥ x)) • (jac ψ m c ρ l).mkQ (b y v)) ∧
    ∀ g : Mat K m, g.det ≠ 0 →
      (∃ F : (V ⧸ jac ψ m c ρ l) ≃ₗ[ℂ] (V ⧸ jac ψ m c ρ l),
        ∀ v, F ((jac ψ m c ρ l).mkQ v) = (jac ψ m c ρ l).mkQ (ρ (lift N g) v)) ∧
      (∀ y v, b y (ρ (lift N g) v) = ρ (lift N g) (b (g.transpose.mulVec y) v))

def Detect (K : Type) [Field K] [TopologicalSpace K] (V : Type)
    [AddCommGroup V] [Module ℂ V] (ψ : K → ℂ) : Prop :=
  ∀ (m : ℕ) (P : Submodule ℂ V) (a : Vec K m → Module.End ℂ V),
    Action P a → AllChar ψ m a P → suppRel P a = P

def BaseCase (ψ : K → ℂ) (m N : ℕ) (c : ℕ → K)
    (ρ : Mat K (m+N) → Module.End ℂ V) : Prop :=
  (∀ (i j : Fin (m+N)) (a : K) (v : V), i.val < m → j.val = m →
    (jac ψ m c ρ 0).mkQ (ρ (shear i j a) v) = (jac ψ m c ρ 0).mkQ v) ∧
  ∃ e : (V ⧸ jac ψ m c ρ 0) ≃ₗ[ℂ] (V ⧸ der ψ ρ N),
    ∀ (g : Mat K m) (v w : V), g.det ≠ 0 → e ((jac ψ m c ρ 0).mkQ v) = (der ψ ρ N).mkQ w →
      e ((jac ψ m c ρ 0).mkQ (ρ (lift N g) v)) = (der ψ ρ N).mkQ (ρ (lift N g) w)

end Jac65
end
end


section
noncomputable section
namespace Jac65
open scoped Classical
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module ℂ V]
  {l m n N : ℕ}

def Chars [TopologicalSpace K] (χ : Fin N → K → ℂ) :=
  ∀ i, χ i 1 = 1 ∧ (∀ a : K, a ≠ 0 → χ i a ≠ 0) ∧
    (∀ a b : K, a ≠ 0 → b ≠ 0 → χ i (a*b) = χ i a * χ i b) ∧
    (∀ᶠ a in nhds (1 : K), χ i a = 1)

def induced [TopologicalSpace K] (r : K → ℝ) (χ : Fin N → K → ℂ) (b : ℕ) (f : Mat K l → ℂ) :=
  let get := fun (g : Mat K l) (i j : ℕ) =>
    if hi : i < l then (if hj : j < l then g ⟨i,hi⟩ ⟨j,hj⟩ else 0) else 0
  let block := fun (g : Mat K l) (i : Fin N) =>
    let a := i.val*b
    if b = 1 then get g a a else
      get g a a * get g (a+1) (a+1) - get g a (a+1) * get g (a+1) a
  (∀ g : Mat K l, g.det = 0 → f g = 0) ∧
  (∀ᶠ u in nhds (1 : Mat K l), ∀ g, f (g*u) = f g) ∧
  ∀ p g : Mat K l, p.det ≠ 0 →
    (∀ i j : Fin l, j.val/b < i.val/b → p i j = 0) →
    f (p*g) = (∏ i : Fin N, χ i (block p i) *
      (Real.sqrt (r (block p i)) : ℂ) ^ ((b : ℤ) * ((N : ℤ) - 1 - 2 * (i.val : ℤ)))) * f g

def irr (r : K → ℝ) (χ : Fin N → K → ℂ) :=
  ∀ i j : Fin N, ∃ a : K, a ≠ 0 ∧ χ i a ≠ (r a : ℂ) * χ j a

def Rinv (A : Submodule ℂ (Mat K l → ℂ)) :=
  ∀ g : Mat K l, g.det ≠ 0 → ∀ f ∈ A, (fun x => f (x*g)) ∈ A

def model [TopologicalSpace K] (r : K → ℝ) (χ : Fin N → K → ℂ)
    (ρ : Mat K n → Module.End ℂ V) (b : ℕ) (ι : Mat K l → Mat K n)
    (P : Submodule ℂ V) (tw : Mat K l → ℂ) (full : Prop) :=
  ∃ (A : Submodule ℂ (Mat K l → ℂ)) (L : (Mat K l → ℂ) →ₗ[ℂ] (V ⧸ P)),
    (∀ f ∈ A, induced r χ b f) ∧
    (∀ v : V, ∃ f ∈ A, L f = P.mkQ v) ∧
    (∀ (g : Mat K l) (f : Mat K l → ℂ) (v : V),
      g.det ≠ 0 → f ∈ A → L f = P.mkQ v →
        (fun x => f (x*g)) ∈ A ∧ tw g • L (fun x => f (x*g)) = P.mkQ (ρ (ι g) v)) ∧
    (full → (∀ f, induced r χ b f → f ∈ A) ∧ Set.InjOn L (A : Set (Mat K l → ℂ)))

def relDer (ψ : K → ℂ) (s : ℕ) (A : Set (Mat K n → ℂ)) : Submodule ℂ (Mat K n → ℂ) :=
  Submodule.span ℂ {f | ∃ (i j : Fin n) (a : K) (u : Mat K n → ℂ),
    u ∈ A ∧ (i.val < j.val ∧ n-s ≤ j.val) ∧
    f = (fun x => u (x * shear i j a)) -
      ψ ((if n-s < j.val ∧ i.val+1 = j.val then 1 else 0) * a) • u}

def twist (r : K → ℝ) (N : ℕ) (g : Mat K N) : ℂ :=
  (Real.sqrt (r g.det) : ℂ) ^ ((N : ℤ) - 1)

def TopDerivative [TopologicalSpace K] (r : K → ℝ) (ψ : K → ℂ) (N : ℕ)
    (χ : Fin N → K → ℂ) :=
  let S := {f : Mat K (N+N) → ℂ | induced r χ 2 f}
  (∀ s, N < s → s ≤ N+N → ∀ f ∈ S, f ∈ relDer ψ s S) ∧
  ∃ D : (Mat K (N+N) → ℂ) →ₗ[ℂ] (Mat K N → ℂ),
    (∀ f ∈ S, induced r χ 1 (D f)) ∧
    (∀ y, induced r χ 1 y → ∃ f ∈ S, D f = y) ∧
    (∀ f ∈ S, D f = 0 ↔ f ∈ relDer ψ N S) ∧
    ∀ g : Mat K N, g.det ≠ 0 → ∀ f ∈ S,
      D (fun x => f (x * lift N g)) = twist r N g • (fun x => D f (x*g))

end Jac65
end
end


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
namespace Jac65
open MeasureTheory Filter Topology Osc61 ValuativeRel
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {m : ℕ} {ψ : K → ℂ}

theorem Char.lc (h : Char ψ) : IsLocallyConstant ψ :=
  Osc64.psi_lc h.cont ⟨h.zero,h.ne,h.add⟩

theorem Char.nz (h : Char ψ) (x : K) : ψ x ≠ 0 := by
  intro he
  have := h.add x (-x)
  rw [he,zero_mul,add_neg_cancel,h.zero] at this
  exact one_ne_zero this

theorem Char.times (h : Char ψ) {c : K} (hc : c ≠ 0) : Char (fun x => ψ (c*x)) := by
  obtain ⟨x,hx⟩ := h.ne
  exact ⟨h.cont.comp (continuous_const.mul continuous_id),by simpa using h.zero,
    fun x y => by rw [mul_add,h.add],x/c,by rwa [mul_div_cancel₀ x hc]⟩

theorem large (h : Char ψ) (x : Vec K m) {S : Set (Vec K m)} (hs : S ∈ 𝓝 0) :
    ∃ D : AddSubgroup (Vec K m), lat D ∧ x ∈ D ∧ ∀ z ∉ D, ∃ y ∈ S, ψ (z ⬝ᵥ y) ≠ 1 := by
  classical
  obtain ⟨a,ha⟩ := h.ne
  rw [nhds_pi] at hs
  obtain ⟨⟨_,r⟩,_,hr⟩ := ((IsValuativeTopology.hasBasis_nhds_zero K).pi_self
    (ι := Fin m)).mem_iff.mp hs
  let v := valuation K
  let b := 1 ⊔ (v a / r.val) ⊔ Finset.univ.sup (fun i => v (x i))
  have hb : 1 ≤ b := (le_sup_left : 1 ≤ 1 ⊔ (v a / r.val)).trans le_sup_left
  let B := v.leAddSubgroup b
  have ho : IsOpen (B : Set K) := by
    refine B.isOpen_of_mem_nhds ((IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mpr
      ⟨1,one_ne_zero,fun y hy => ?_⟩)
    exact (show v y < 1 from hy).le.trans hb
  have hc : IsCompact (B : Set K) := IsNonarchimedeanLocalField.isCompact_closedBall K b
  let D := AddSubgroup.pi Set.univ (fun _ : Fin m => B)
  have hD : lat D := by
    unfold lat D
    rw [AddSubgroup.coe_pi]
    exact ⟨isCompact_univ_pi (fun _ => hc),isOpen_set_pi Set.finite_univ (fun _ _ => ho)⟩
  refine ⟨D,hD,fun i _ => ?_,?_⟩
  · exact (Finset.le_sup (f := fun j => v (x j)) (Finset.mem_univ i)).trans
      (show Finset.univ.sup (fun j => v (x j)) ≤ b from le_sup_right)
  intro z hz
  change ¬∀ i ∈ (Set.univ : Set (Fin m)), v (z i) ≤ b at hz
  push Not at hz
  obtain ⟨i,_,hi⟩ := hz
  have hz0 : 0 < v (z i) := zero_lt_one.trans (hb.trans_lt hi)
  have hne : z i ≠ 0 := fun h' => by rw [h',map_zero] at hz0; exact lt_irrefl _ hz0
  refine ⟨Pi.single i (a/z i),hr ?_,?_⟩
  · intro j _
    change v ((Pi.single i (a/z i) : Vec K m) j) < r.val
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same,map_div₀,div_lt_iff₀ hz0,mul_comm]
      have hlt : v a / r.val < v (z i) :=
        lt_of_le_of_lt ((le_sup_right : v a / r.val ≤ 1 ⊔ _).trans le_sup_left) hi
      exact (div_lt_iff₀ (Units.zero_lt r)).mp hlt
    rw [Pi.single_eq_of_ne hj,map_zero]
    exact Units.zero_lt r
  · rwa [dotProduct_single,mul_div_cancel₀ _ hne]

theorem Char.sep (h : Char ψ) {x y : Vec K m} (hne : x ≠ y) :
    ∃ t : Vec K m, ψ (x ⬝ᵥ t) ≠ ψ (y ⬝ᵥ t) := by
  obtain ⟨a,ha⟩ := h.ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let t : Vec K m := Pi.single i (a / (x i - y i))
  have ht : x ⬝ᵥ t = a + y ⬝ᵥ t := by
    rw [← sub_eq_iff_eq_add,← sub_dotProduct]
    unfold t
    rw [dotProduct_single, Pi.sub_apply,mul_div_cancel₀ _ (sub_ne_zero.mpr hi)]
  refine ⟨t,?_⟩
  rw [ht,h.add]
  exact fun e => ha (mul_right_cancel₀ (h.nz _) (e.trans (one_mul _).symm))

variable {V : Type} [AddCommGroup V] [Module ℂ V]
 {P : Submodule ℂ V} {a : Vec K m → Module.End ℂ V}

theorem Action.lc (h : Action P a) (v : V) : IsLocallyConstant (fun x => a x v) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ht : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y : Vec K m => y - x) by fun_prop).tendsto x
  filter_upwards [ht.eventually (h.fix v)] with y hy
  change a y v = a x v
  calc
    _ = a ((y-x)+x) v := by rw [sub_add_cancel]
    _ = _ := by rw [add_comm (y-x),h.add,mul_apply_eq_comp,hy]

end Jac65
end
end


section
noncomputable section
namespace Jac65.Exact
open scoped Classical
open Finset
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def orb (S : Submonoid (Module.End ℂ V)) (x : V) := Set.range (fun s : S => s.val x)

def stab (S : Submonoid (Module.End ℂ V)) (B : Set V) : Prop :=
  ∀ s ∈ S, ∀ x ∈ B, s x ∈ B

lemma stab_orb (S : Submonoid (Module.End ℂ V)) (x : V) : stab S (orb S x) := by
  rintro s hs _ ⟨t,rfl⟩
  exact ⟨⟨s * t.val,S.mul_mem hs t.property⟩,rfl⟩

lemma mem_orb (S : Submonoid (Module.End ℂ V)) (x : V) : x ∈ orb S x := ⟨1,rfl⟩

lemma avg (S : Submonoid (Module.End ℂ V)) (hinj : ∀ s ∈ S, Function.Injective s)
    (B : Set V) (hfin : B.Finite) (hstab : stab S B) :
    ∃ L : Module.End ℂ V,
      (∀ s ∈ S, ∀ x ∈ B, L (s x) = L x ∧ s (L x) = L x) ∧
      (∀ x : V, (L x,(1:ℂ)) ∈ Submodule.span ℂ
        {p : V × ℂ | ∃ s ∈ S, p = (s x,1)}) ∧
      (∀ (A R : Submodule ℂ V), (∀ s ∈ S, ∀ f ∈ A, s f ∈ A ∧ s f - f ∈ R) →
        ∀ f ∈ A, L f ∈ A ∧ L f - f ∈ R) := by
  let := hfin.fintype
  let act (s : S) : B → B := fun x => ⟨s.val x.val,hstab _ s.property _ x.property⟩
  let T := Set.range act
  let : Fintype T := Fintype.ofFinite T
  let : Nonempty T := ⟨⟨act 1,Set.mem_range_self _⟩⟩
  choose rep hrep using (fun u : T => u.property)
  let r (u : T) : Module.End ℂ V := (rep u).val
  have he (u : T) (x : B) : r u x = (u.val x).val :=
    congrArg Subtype.val (congrFun (hrep u) x)
  have ha (s : S) : Function.Injective (act s) := by
    intro x y h
    exact Subtype.ext (hinj s.val s.property (congrArg Subtype.val h))
  let L := ∑ u : T, r u
  let c : ℂ := Fintype.card T
  have hn : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨c⁻¹ • L,?_,?_,?_⟩
  · intro g hg y hy
    let s : S := ⟨g,hg⟩
    let x : B := ⟨y,hy⟩
    let p : T → T := fun u => ⟨act (rep u * s),Set.mem_range_self _⟩
    let q : T → T := fun u => ⟨act (s * rep u),Set.mem_range_self _⟩
    have hp (u : T) : (p u).val = u.val ∘ act s := by
      rw [← hrep u]; rfl
    have hq (u : T) : (q u).val = act s ∘ u.val := by
      rw [← hrep u]; rfl
    have hpi : Function.Injective p := by
      intro u v h
      have h' := congrArg Subtype.val h
      change (p u).val = (p v).val at h'
      rw [hp,hp] at h'
      exact Subtype.ext (Function.Surjective.injective_comp_right
        (Finite.surjective_of_injective (ha s)) h')
    have hqi : Function.Injective q := by
      intro u v h
      have h' := congrArg Subtype.val h
      change (q u).val = (q v).val at h'
      rw [hq,hq] at h'
      exact Subtype.ext (funext fun b => ha s (congrFun h' b))
    let pe := Equiv.ofBijective p ⟨hpi,Finite.surjective_of_injective hpi⟩
    let qe := Equiv.ofBijective q ⟨hqi,Finite.surjective_of_injective hqi⟩
    simp only [LinearMap.smul_apply,map_smul,L,LinearMap.sum_apply,map_sum]
    constructor
    · congr 1
      refine Eq.trans ?_ (Equiv.sum_comp pe (fun u => r u y))
      apply sum_congr rfl
      intro u _
      exact (he (p u) x).symm
    · congr 1
      refine Eq.trans ?_ (Equiv.sum_comp qe (fun u => r u y))
      apply sum_congr rfl
      intro u _
      exact (he (q u) x).symm
  · intro x
    let W := Submodule.span ℂ {p : V × ℂ | ∃ s ∈ S, p = (s x,1)}
    have hm : (∑ u : T, (r u x,(1:ℂ))) ∈ W :=
      W.sum_mem fun u _ => Submodule.subset_span ⟨r u,(rep u).property,rfl⟩
    have heq : (∑ u : T, (r u x,(1:ℂ))) = (L x,c) := by
      apply Prod.ext
      · rw [Prod.fst_sum]; exact (LinearMap.sum_apply _ _ _).symm
      · rw [Prod.snd_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [heq] at hm
    have hh := W.smul_mem c⁻¹ hm
    change (c⁻¹ • L x,c⁻¹ * c) ∈ W at hh
    rwa [inv_mul_cancel₀ hn] at hh
  · intro A R h f hf
    have h' (u : T) := h (r u) (rep u).property f hf
    have hsum : L f = ∑ u : T, r u f := LinearMap.sum_apply _ _ _
    rw [LinearMap.smul_apply,hsum]
    refine ⟨A.smul_mem _ (A.sum_mem fun u _ => (h' u).1),?_⟩
    have hm := R.sum_mem (t := univ) (fun u _ => (h' u).2)
    rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ] at hm
    have hu := R.smul_mem c⁻¹ hm
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hn,one_smul] at hu
    exact hu

end Jac65.Exact
end
end


section
noncomputable section
namespace Jac65

variable {K : Type} [Field K] {l N : ℕ}

def IsPar (b : ℕ) (p : Mat K l) : Prop :=
  p.det ≠ 0 ∧ ∀ i j : Fin l, j.val/b < i.val/b → p i j = 0

def Uni (s : ℕ) (u : Mat K l) : Prop :=
  ∀ i j : Fin l, ¬ (i.val < j.val ∧ l-s ≤ j.val) → u i j = if i = j then 1 else 0

def uchar (ψ : K → ℂ) (s : ℕ) (u : Mat K l) : ℂ :=
  ψ (∑ i : Fin (l-1), if h : l-s ≤ i.val ∧ i.val+1 < l then
    u ⟨i.val,by omega⟩ ⟨i.val+1,h.2⟩ else 0)

def get (g : Mat K l) (i j : ℕ) :=
  if hi : i < l then (if hj : j < l then g ⟨i,hi⟩ ⟨j,hj⟩ else 0) else 0
def block (b : ℕ) (g : Mat K l) (i : Fin N) :=
  let t := i.val*b
  if b = 1 then get g t t else
    get g t t * get g (t+1) (t+1) - get g t (t+1) * get g (t+1) t
def multiplier (r : K → ℝ) (χ : Fin N → K → ℂ) (b : ℕ) (g : Mat K l) : ℂ :=
  ∏ i : Fin N, χ i (block b g i) *
    (Real.sqrt (r (block b g i)) : ℂ) ^ ((b : ℤ) * ((N : ℤ) - 1 - 2 * (i.val : ℤ)))

end Jac65
end
end


section
noncomputable section
namespace Jac65.Exact
open scoped Classical
open ValuativeRel Topology Filter

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}

abbrev Fn (K : Type) (n : ℕ) := Mat K n → ℂ

def bound (γ : ValueGroupWithZero K) (g : Mat K n) : Prop :=
  g.det = 1 ∧ ∀ i j, valuation K (g i j) ≤ γ ^ j.val

def T (ψ : K → ℂ) (s : ℕ) (u : Mat K n) : Module.End ℂ (Fn K n) where
  toFun f := fun x => (uchar ψ s u)⁻¹ * f (x*u)
  map_add' f g := by ext; simp [mul_add]
  map_smul' c f := by ext; simp [mul_left_comm]

def S (ψ : K → ℂ) (s : ℕ) (γ : ValueGroupWithZero K) (n : ℕ) :=
  Submonoid.closure {g : Module.End ℂ (Fn K n) | ∃ (i j : Fin n) (a : K),
    i.val < j.val ∧ n-s ≤ j.val ∧ valuation K a ≤ γ ∧ g = T ψ s (shear i j a)}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma bound_one {γ : ValueGroupWithZero K} (hγ : 1 ≤ γ) : bound γ (1 : Mat K n) := by
  refine ⟨Matrix.det_one,fun i j => ?_⟩
  by_cases hi : i = j
  · simpa [Matrix.one_apply,hi] using one_le_pow₀ (n := j.val) hγ
  · simp [hi]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma bound_mul {γ : ValueGroupWithZero K} (hγ : 1 ≤ γ) (g : Mat K n) (hg : bound γ g)
    (i j : Fin n) (a : K) (hij : i.val < j.val) (ha : valuation K a ≤ γ) :
    bound γ (g * shear i j a) := by
  have heq : shear i j a = Matrix.transvection i j a := by
    ext x y
    simp only [shear,Matrix.transvection,Matrix.add_apply,Matrix.of_apply,Matrix.single_apply]
    simp [eq_comm]
  rw [heq]
  refine ⟨by rw [Matrix.det_mul,Matrix.det_transvection_of_ne _ _ (by omega),hg.1,one_mul],?_⟩
  intro x y
  by_cases hy : y = j
  · subst y
    rw [Matrix.mul_transvection_apply_same]
    apply ((valuation K).map_add _ _).trans
    refine max_le (hg.2 x j) ?_
    rw [map_mul]
    refine (mul_le_mul' ha (hg.2 x i)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hγ hij
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hy]
    exact hg.2 x y

lemma compact_bound (γ : ValueGroupWithZero K) : IsCompact {g : Mat K n | bound γ g} := by
  let B : Set (Fin n → Fin n → K) := {x | ∀ i j, valuation K (x i j) ≤ γ ^ j.val}
  have hb : IsCompact B := by
    have hi : IsCompact {x : Fin n → K | ∀ j : Fin n, valuation K (x j) ≤ γ ^ j.val} :=
      isCompact_pi_infinite (s := fun j : Fin n => {x : K | valuation K x ≤ γ ^ j.val})
        fun j => IsNonarchimedeanLocalField.isCompact_closedBall K (γ ^ j.val)
    exact isCompact_pi_infinite
      (s := fun _ : Fin n => {x : Fin n → K | ∀ j : Fin n, valuation K (x j) ≤ γ ^ j.val})
      fun _ => hi
  have hc : Continuous (Matrix.of : (Fin n → Fin n → K) → Mat K n) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply j).comp (continuous_apply i)
  have hd : IsClosed {g : Mat K n | g.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hB' : IsCompact {g : Mat K n | ∀ i j, valuation K (g i j) ≤ γ ^ j.val} := by
    convert hb.image hc using 1
    ext g
    simp [B]
  exact hB'.inter_left hd

lemma finite_bound (ψ : K → ℂ) (hψ : Char ψ) (s : ℕ) (γ : ValueGroupWithZero K)
    (f : Fn K n) (hfix : ∀ᶠ u in 𝓝 (1 : Mat K n), ∀ g, f (g*u) = f g) :
    (Set.range fun u : {g : Mat K n // bound γ g} => T ψ s u.val f).Finite := by
  let B := {g : Mat K n // bound γ g}
  have : CompactSpace B := isCompact_iff_compactSpace.mp (compact_bound γ)
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  have hdet : IsUnit u.val.det := by rw [u.property.1]; exact isUnit_one
  have hcont : Continuous (fun v : B => u.val⁻¹ * v.val) := continuous_const.mul continuous_subtype_val
  have hsmall : Tendsto (fun v : B => u.val⁻¹ * v.val) (𝓝 u) (𝓝 1) := by
    simpa only [Matrix.nonsing_inv_mul _ hdet] using hcont.tendsto u
  have hchar : IsLocallyConstant (fun v : B => uchar ψ s v.val) := by
    unfold uchar
    apply hψ.lc.comp_continuous
    apply continuous_finsetSum
    intro i _
    split
    · exact (show Continuous (fun v : B => v.val) from continuous_subtype_val).matrix_elem _ _
    · exact continuous_const
  filter_upwards [hsmall.eventually hfix, hchar.eventually_eq u] with v hv hch
  funext x
  change (uchar ψ s v.val)⁻¹ * f (x*v.val) = (uchar ψ s u.val)⁻¹ * f (x*u.val)
  have he := hv (x*u.val)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc x,Matrix.mul_nonsing_inv _ hdet,Matrix.mul_one] at he
  rw [he,hch]

end Jac65.Exact
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {n s : ℕ} {u v : Mat K n}

theorem Uni.one (K : Type) [Field K] (n s : ℕ) : Uni s (1 : Mat K n) :=
  fun _ _ _ => Matrix.one_apply

theorem Uni.shear (s : ℕ) (i j : Fin n) (a : K) (hij : i.val < j.val)
    (hj : n-s ≤ j.val) : Uni s (Jac65.shear i j a) := by
  intro p q hpq
  have h : ¬(p = i ∧ q = j) := by rintro ⟨rfl,rfl⟩; exact hpq ⟨hij,hj⟩
  simp [Jac65.shear,Matrix.one_apply,h]

theorem Uni.diag (hu : Uni s u) (i : Fin n) : u i i = 1 := by
  rw [hu i i (by omega),ite_eq_left rfl]

theorem Uni.det (hu : Uni s u) : u.det ≠ 0 := by
  have ht : u.IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [hu i j (by omega),ite_eq_right (by omega)]
  simp [Matrix.det_of_isUpperTriangular ht,hu.diag]

theorem Uni.mul (hu : Uni s u) (hv : Uni s v) : Uni s (u*v) := by
  intro i j h
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [hu.diag,one_mul,hv i j h]
  · intro k _ hk
    by_cases hik : i.val < k.val ∧ n-s ≤ k.val
    · rw [hv k j (by omega),ite_eq_right (by omega),mul_zero]
    rw [hu i k hik,ite_eq_right (Ne.symm hk),zero_mul]

theorem Uni.adj (hu : Uni s u) (hv : Uni s v) (i j : Fin n) (h : i.val+1 = j.val) :
    (u*v) i j = u i j + v i j := by
  have he (k : Fin n) : u i k * v k j =
      (if k=j then u i j else 0) + (if k=i then v i j else 0) := by
    by_cases hk : k = i
    · subst k
      simp [hu.diag,show i ≠ j by omega]
    by_cases hj : k = j
    · subst k
      simp [hv.diag,hk]
    rw [ite_eq_right hj,ite_eq_right hk,add_zero]
    by_cases hi : i.val < k.val
    · rw [hv k j (by omega),ite_eq_right hj,mul_zero]
    rw [hu i k (by omega),ite_eq_right (Ne.symm hk),zero_mul]
  simp only [Matrix.mul_apply,he,Finset.sum_add_distrib]
  simp

theorem uchar_shear (ψ : K → ℂ) (s : ℕ) (i j : Fin n) (a : K) :
    uchar ψ s (Jac65.shear i j a) =
      ψ ((if n-s < j.val ∧ i.val+1 = j.val then 1 else 0) * a) := by
  unfold uchar
  congr 1
  by_cases h : n-s < j.val ∧ i.val+1 = j.val
  · let t : Fin (n-1) := ⟨i.val,by omega⟩
    rw [ite_eq_left h,one_mul,Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · simp only [t,Jac65.shear,Matrix.add_apply,Matrix.of_apply,Matrix.one_apply,Fin.ext_iff]
      split_ifs <;> first | omega | solve | simp_all
    · intro k _ hk
      have hne : k.val ≠ i.val := fun h => hk (Fin.ext h)
      simp only [Jac65.shear,Matrix.add_apply,Matrix.of_apply,Matrix.one_apply,Fin.ext_iff]
      split_ifs <;> first | omega | solve | simp_all
  rw [ite_eq_right h,zero_mul]
  apply Finset.sum_eq_zero
  intro k _
  simp only [Jac65.shear,Matrix.add_apply,Matrix.of_apply,Matrix.one_apply,Fin.ext_iff]
  split_ifs <;> first | omega | solve | simp_all

variable [TopologicalSpace K]

theorem uchar_one (ψ : K → ℂ) (hψ : Char ψ) (s n : ℕ) : uchar ψ s (1:Mat K n) = 1 := by
  simp [uchar,Fin.ext_iff,hψ.zero]

theorem uchar_mul (ψ : K → ℂ) (hψ : Char ψ) (hu : Uni s u) (hv : Uni s v) :
    uchar ψ s (u*v) = uchar ψ s u * uchar ψ s v := by
  unfold uchar
  rw [← hψ.add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact hu.adj hv _ _ rfl
  · simp

end Jac65
end
end


section
noncomputable section
namespace Jac65.Exact
open scoped Classical
open ValuativeRel Topology Filter
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} {ψ : K → ℂ} {γ : ValueGroupWithZero K} {s : ℕ}

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
lemma T_mul (hψ : Char ψ) {u v : Mat K n} (hu : Uni s u) (hv : Uni s v) :
    T ψ s u * T ψ s v = T ψ s (u*v) := by
  ext f x
  simp only [mul_apply_eq_comp,T,LinearMap.coe_mk, AddHom.coe_mk,
    uchar_mul ψ hψ hu hv,mul_inv, mul_assoc]

omit [IsNonarchimedeanLocalField K] in
lemma repr (hψ : Char ψ) (hγ : 1 ≤ γ) {g : Module.End ℂ (Fn K n)} (hg : g ∈ S ψ s γ n) :
    ∃ u : Mat K n, bound γ u ∧ Uni s u ∧ g = T ψ s u := by
  unfold S at hg
  induction hg using Submonoid.closure_induction_right with
  | one =>
    refine ⟨1,bound_one hγ,Uni.one K n s,?_⟩
    ext f x
    change f x = (uchar ψ s (1:Mat K n))⁻¹ * f (x*1)
    rw [uchar_one ψ hψ,inv_one,one_mul,Matrix.mul_one]
  | mul_right x _ y hy ih =>
    obtain ⟨u,hb,hu,rfl⟩ := ih
    obtain ⟨i,j,a,hij,hj,ha,rfl⟩ := hy
    have hv := Uni.shear s i j a hij hj
    exact ⟨_,bound_mul hγ u hb i j a hij ha,hu.mul hv,T_mul hψ hu hv⟩

lemma inj (hψ : Char ψ) (hγ : 1 ≤ γ) : ∀ g ∈ S ψ s γ n, Function.Injective g := by
  intro g hg
  obtain ⟨u,_,hu,rfl⟩ := repr hψ hγ hg
  intro v w h
  funext x
  have h' := congrFun h (x*u⁻¹)
  change (uchar ψ s u)⁻¹ * v (x*u⁻¹*u) = (uchar ψ s u)⁻¹ * w (x*u⁻¹*u) at h'
  rw [Matrix.nonsing_inv_mul_cancel_right u x (isUnit_iff_ne_zero.mpr hu.det)] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hψ.nz _)) h'

lemma finite_orb (hψ : Char ψ) (hγ : 1 ≤ γ) (f : Fn K n)
    (hfix : ∀ᶠ u in 𝓝 (1 : Mat K n), ∀ g, f (g*u) = f g) :
    (orb (S ψ s γ n) f).Finite := by
  apply (finite_bound ψ hψ s γ f hfix).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨u,hb,_,he⟩ := repr hψ hγ g.property
  exact ⟨⟨u,hb⟩,by simp only [he]⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma delta_mem (A : Submodule ℂ (Fn K n)) (f : Fn K n) (hf : f ∈ A)
    (i j : Fin n) (a : K) (hi : i.val < j.val) (hj : n-s ≤ j.val) :
    (fun x => f (x * shear i j a)) - uchar ψ s (shear i j a) • f ∈ relDer ψ s A := by
  unfold relDer
  apply Submodule.subset_span
  refine ⟨i,j,a,f,hf,⟨hi,hj⟩,?_⟩
  rw [uchar_shear]

private lemma mod_smul {V : Type} [AddCommGroup V] [Module ℂ V] (R : Submodule ℂ V)
    (u v : V) (z : ℂ) (hz : z ≠ 0) (h : u - z • v ∈ R) : z⁻¹ • u - v ∈ R := by
  have hh := R.smul_mem z⁻¹ h
  rwa [smul_sub,smul_smul,inv_mul_cancel₀ hz,one_smul] at hh

lemma sta (hψ : Char ψ) (A : Submodule ℂ (Fn K n)) (hr : Rinv A) :
    ∀ g ∈ S ψ s γ n, ∀ f ∈ A, g f ∈ A ∧ g f - f ∈ relDer ψ s A := by
  intro g hg
  unfold S at hg
  induction hg using Submonoid.closure_induction with
  | one => intro f hf; exact ⟨hf,by simp⟩
  | mul x y _ _ hx hy =>
    intro f hf
    have h := hx _ (hy f hf).1
    refine ⟨h.1,?_⟩
    rw [mul_apply_eq_comp,← sub_add_sub_cancel (x (y f)) (y f) f]
    exact Submodule.add_mem _ h.2 (hy f hf).2
  | mem g hg =>
    rintro f hf
    obtain ⟨i,j,a,hij,hj,ha,rfl⟩ := hg
    let u := shear i j a
    let z := uchar ψ s u
    have hz : z ≠ 0 := hψ.nz _
    have he : T ψ s u f = z⁻¹ • (fun x => f (x*u)) := rfl
    rw [he]
    refine ⟨A.smul_mem _ (hr u (Uni.shear s i j a hij hj).det f hf),?_⟩
    have hm : (fun x => f (x*u)) - z • f ∈ relDer ψ s A :=
      delta_mem A f hf i j a hij hj
    exact mod_smul _ _ _ z hz hm

def affineOrb (ψ : K → ℂ) (s : ℕ) (f : Fn K n) :=
  Submodule.span ℂ {p : Fn K n × ℂ | ∃ u, Uni s u ∧ p = ((fun x => (uchar ψ s u)⁻¹ * f (x*u)),1)}

omit [IsNonarchimedeanLocalField K] in
lemma affine_le (hψ : Char ψ) (hγ : 1 ≤ γ) (f : Fn K n) :
    Submodule.span ℂ {p : Fn K n × ℂ | ∃ g ∈ S ψ s γ n, p = (g f,1)} ≤ affineOrb ψ s f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨u,_,hu,rfl⟩ := repr hψ hγ hg
  exact Submodule.subset_span ⟨u,hu,rfl⟩

theorem avg_shear (ψ : K → ℂ) (hψ : Char ψ) {n : ℕ} (s : ℕ) (γ : ValueGroupWithZero K)
    (hγ : 1 ≤ γ) (A : Submodule ℂ (Mat K n → ℂ)) (hr : Rinv A) (f : Mat K n → ℂ)
    (hf : f ∈ A) (hfix : ∀ᶠ u in nhds (1 : Mat K n), ∀ g, f (g*u)=f g) :
    ∃ y ∈ A, y - f ∈ relDer ψ s A ∧
      (y,(1:ℂ)) ∈ Submodule.span ℂ {p : (Mat K n → ℂ) × ℂ |
        ∃ u, Uni s u ∧ p = ((fun x => (uchar ψ s u)⁻¹ * f (x*u)),1)} ∧
      ∀ (i j : Fin n) (a : K), i.val < j.val → n-s ≤ j.val → valuation K a ≤ γ →
        (fun x => y (x * shear i j a)) =
          ψ ((if n-s < j.val ∧ i.val+1 = j.val then 1 else 0) * a) • y := by
  obtain ⟨L,hL,hA,hR⟩ := avg (S ψ s γ n) (inj hψ hγ) _ (finite_orb hψ hγ f hfix) (stab_orb _ f)
  have hy := hR A _ (sta hψ A hr) f hf
  refine ⟨L f,hy.1,hy.2,affine_le hψ hγ f (hA f),?_⟩
  intro i j a hij hj ha
  have hu : T ψ s (shear i j a) ∈ S ψ s γ n :=
    Submonoid.subset_closure ⟨i,j,a,hij,hj,ha,rfl⟩
  have he := (hL _ hu f (mem_orb _ _)).2
  change (uchar ψ s (shear i j a))⁻¹ • (fun x => L f (x*shear i j a)) = L f at he
  rw [← uchar_shear ψ s i j a]
  exact (inv_smul_eq_iff₀ (show uchar ψ s (shear i j a) ≠ 0 from hψ.nz _)).mp he

end Jac65.Exact
end
end


section
noncomputable section
namespace Jac65
namespace Exact
open scoped Classical
open ValuativeRel Topology Filter
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ} {ψ : K → ℂ} {γ : ValueGroupWithZero K} {s : ℕ}

def Kills (S : Submonoid (Module.End ℂ (Fn K n))) (f : Fn K n) :=
  ∃ B : Set (Fn K n), B.Finite ∧ stab S B ∧
    ∀ L : Module.End ℂ (Fn K n), (∀ g ∈ S, ∀ u ∈ B, L (g u) = L u) → L f = 0

private lemma kill_gen (hψ : Char ψ) (hγ : 1 ≤ γ)
    (i j : Fin n) (a : K) (hi : i.val < j.val) (hj : n-s ≤ j.val)
    (ha : valuation K a ≤ γ) (f : Fn K n)
    (hfix : ∀ᶠ u in 𝓝 (1 : Mat K n), ∀ g, f (g*u) = f g) :
    Kills (S ψ s γ n) ((fun x => f (x * shear i j a)) -
      ψ ((if n-s < j.val ∧ i.val+1 = j.val then 1 else 0) * a) • f) := by
  refine ⟨_,finite_orb hψ hγ f hfix,stab_orb (S ψ s γ n) f,?_⟩
  intro L hL
  have hu : T ψ s (shear i j a) ∈ S ψ s γ n :=
    Submonoid.subset_closure ⟨i,j,a,hi,hj,ha,rfl⟩
  have he := hL _ hu f (mem_orb _ _)
  let z := uchar ψ s (shear i j a)
  have hz : z ≠ 0 := hψ.nz _
  change L (z⁻¹ • (fun x => f (x * shear i j a))) = L f at he
  rw [map_smul] at he
  rw [← uchar_shear ψ s i j a,map_sub,map_smul,sub_eq_zero]
  exact (inv_smul_eq_iff₀ hz).mp he

lemma kill_all (ψ : K → ℂ) (hψ : Char ψ) (s : ℕ) (B : Set (Fn K n))
    (hfix : ∀ f ∈ B, ∀ᶠ u in 𝓝 (1 : Mat K n), ∀ g, f (g*u)=f g)
    (f : Fn K n) (h : f ∈ relDer ψ s B) :
    ∃ γ : ValueGroupWithZero K, ∀ δ, 1 ≤ δ → γ ≤ δ → Kills (S ψ s δ n) f := by
  unfold relDer at h
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,j,a,g,hg,⟨hi,hj⟩,rfl⟩ := hf
    exact ⟨valuation K a, fun _ hδ ha => kill_gen hψ hδ i j a hi hj ha g (hfix _ hg)⟩
  | zero =>
    refine ⟨1, fun _ _ _ => ⟨∅,Set.finite_empty,?_,fun _ _ => map_zero _⟩⟩
    exact fun _ _ _ h => h.elim
  | add f g _ _ ih ig =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ig
    refine ⟨a ⊔ b,?_⟩
    intro δ hδ he
    obtain ⟨C,hC,hcs,hc⟩ := ha δ hδ (le_sup_left.trans he)
    obtain ⟨D,hD,hds,hd⟩ := hb δ hδ (le_sup_right.trans he)
    refine ⟨C ∪ D,hC.union hD,?_,?_⟩
    · intro g hg v hv
      exact hv.imp (hcs g hg v) (hds g hg v)
    · intro L hL
      rw [map_add,hc L (fun g hg u hu => hL g hg u (.inl hu)),
        hd L (fun g hg u hu => hL g hg u (.inr hu)),zero_add]
  | smul z f _ ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a,fun δ hδ he => ?_⟩
    obtain ⟨C,hC,hcs,hc⟩ := ha δ hδ he
    exact ⟨C,hC,hcs,fun L hL => by rw [map_smul,hc L hL,smul_zero]⟩

lemma kill_avg (ψ : K → ℂ) (hψ : Char ψ) (s : ℕ) (B : Set (Fn K n))
    (hfix : ∀ f ∈ B, ∀ᶠ u in 𝓝 (1 : Mat K n), ∀ g, f (g*u)=f g)
    (f : Fn K n) (h : f ∈ relDer ψ s B) :
    (0,(1:ℂ)) ∈ affineOrb ψ s f ∧
      ∀ A : Submodule ℂ (Fn K n), Rinv A → f ∈ A → f ∈ relDer ψ s A := by
  obtain ⟨γ,hγ⟩ := kill_all ψ hψ s B hfix f h
  let δ := 1 ⊔ γ
  have hδ : 1 ≤ δ := le_sup_left
  obtain ⟨C,hC,hcs,hc⟩ := hγ δ hδ le_sup_right
  obtain ⟨L,hL,ha,hr⟩ := avg (S ψ s δ n) (inj hψ hδ) C hC hcs
  have hz := hc L (fun g hg u hu => (hL g hg u hu).1)
  constructor
  · rw [← hz]
    exact affine_le hψ hδ f (ha f)
  · intro A hin hf
    have hm := (hr A _ (sta hψ A hin) f hf).2
    rw [hz,zero_sub] at hm
    exact neg_mem_iff.mp hm

theorem avg_zero (ψ : K → ℂ) (hψ : Char ψ) {n : ℕ} (s : ℕ) (B : Set (Mat K n → ℂ))
    (hfix : ∀ f ∈ B, ∀ᶠ u in nhds (1 : Mat K n), ∀ g, f (g*u)=f g)
    (f : Mat K n → ℂ) (h : f ∈ relDer ψ s B) :
    (0,(1:ℂ)) ∈ Submodule.span ℂ {p : (Mat K n → ℂ) × ℂ |
      ∃ u, Uni s u ∧ p = ((fun x => (uchar ψ s u)⁻¹ * f (x*u)),1)} :=
  (kill_avg ψ hψ s B hfix f h).1

end Exact

theorem exact_der {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ψ : K → ℂ) (hψ : Char ψ) {N : ℕ}
    (r : K → ℝ) (χ : Fin N → K → ℂ) (A : Submodule ℂ (Mat K (N+N) → ℂ))
    (_ha : ∀ f ∈ A, induced r χ 2 f) (hr : Rinv A) (s : ℕ) (_hs : s ≤ N+N)
    (f : Mat K (N+N) → ℂ) (hf : f ∈ A)
    (h : f ∈ relDer ψ s {g | induced r χ 2 g}) : f ∈ relDer ψ s A :=
  (Exact.kill_avg ψ hψ s {g | induced r χ 2 g} (fun _ hg => hg.2.1) f h).2 A hr hf

end Jac65
end
end


section
noncomputable section
namespace Jac65

variable {K : Type} [Field K] {m N : ℕ}

def row (i : Fin (m+N)) (y : Vec K m) : Mat K (m+N) :=
  1 + Matrix.of (fun u v => if u = i then (if h : v.val < m then y ⟨v.val,h⟩ else 0) else 0)

def col (i : Fin (m+N)) (x : Vec K m) : Mat K (m+N) := (row i x).transpose

end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {m N : ℕ}

lemma lift_one (K : Type) [Field K] (m N : ℕ) : lift N (1 : Mat K m) = 1 := by
  ext i j
  simp only [lift,Matrix.of_apply,Matrix.one_apply,Fin.ext_iff]
  split_ifs <;> first | rfl | solve | exfalso; omega

lemma lift_both (N : ℕ) (g : Mat K m) (i j : Fin m) :
    lift N g (i.castAdd N) (j.castAdd N) = g i j := by simp [lift]

lemma lift_low (g : Mat K m) {i : Fin (m+N)} (hi : m ≤ i.val) (j : Fin (m+N)) :
    lift N g i j = if i = j then 1 else 0 := by simp [lift,hi.not_gt]

lemma lift_right (g : Mat K m) (i : Fin (m+N)) {j : Fin (m+N)} (hj : m ≤ j.val) :
    lift N g i j = if i = j then 1 else 0 := by
  by_cases h : i.val < m
  · have hne : i ≠ j := fun he => hj.not_gt (he ▸ h)
    simp [lift,h,hj.not_gt,hne]
  exact lift_low g (not_lt.mp h) _

lemma lift_mul (N : ℕ) (g h : Mat K m) : lift N (g*h) = lift N g * lift N h := by
  ext i j
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · let u : Fin m := ⟨i.val,hi⟩
      let v : Fin m := ⟨j.val,hj⟩
      change lift N (g*h) (u.castAdd N) (v.castAdd N) = (lift N g * lift N h) (u.castAdd N) (v.castAdd N)
      have hz (t : Fin N) : lift N g (u.castAdd N) (t.natAdd m) = 0 := by
        simp [lift,show ¬ m + t.val < m by omega]
      rw [lift_both,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_add]
      simp only [lift_both,hz,zero_mul,Finset.sum_const_zero,add_zero]
    have hj' := not_lt.mp hj
    simp [Matrix.mul_apply,lift_right h _ hj',mul_ite,lift_right _ _ hj']
  have hi' := not_lt.mp hi
  simp [Matrix.mul_apply,lift_low _ hi',ite_mul]

lemma lift_det (N : ℕ) {g : Mat K m} (hg : g.det ≠ 0) : (lift N g).det ≠ 0 := by
  have h := congrArg Matrix.det (lift_mul N g g⁻¹).symm
  rw [Matrix.det_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),lift_one,Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

lemma lift_tr (N : ℕ) (g : Mat K m) : (lift N g).transpose = lift N g.transpose := by
  ext i j
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · simp [lift,hi,hj]
    rw [Matrix.transpose_apply,lift_low _ (not_lt.mp hj),lift_right _ _ (not_lt.mp hj)]
    exact if_congr eq_comm rfl rfl
  rw [Matrix.transpose_apply,lift_right _ _ (not_lt.mp hi),lift_low _ (not_lt.mp hi)]
  exact if_congr eq_comm rfl rfl

lemma gl_row (g : Mat K m) (i : Fin (m+N)) (hi : m ≤ i.val) (x : Vec K m) :
    row i x * lift N g = lift N g * row i (g.transpose.mulVec x) := by
  let L (y : Vec K m) : Vec K (m+N) := fun t => if h : t.val < m then y ⟨t.val,h⟩ else 0
  have h (v : Fin (m+N)) :
      (∑ t, L x t * lift N g t v) = L (g.transpose.mulVec x) v := by
    by_cases hv : v.val < m
    · let j : Fin m := ⟨v.val,hv⟩
      change (∑ t, L x t * lift N g t (j.castAdd N)) = L (g.transpose.mulVec x) (j.castAdd N)
      rw [Fin.sum_univ_add]
      simp [L,lift_both,Matrix.mulVec,dotProduct,mul_comm]
    simp [lift_right _ _ (not_lt.mp hv),mul_ite,L,hv]
  unfold row
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
  congr 1
  ext u v
  simp only [Matrix.mul_apply,Matrix.of_apply]
  change (∑ t, (if u = i then L x t else 0) * lift N g t v) =
    ∑ t, lift N g u t * (if t = i then L (g.transpose.mulVec x) v else 0)
  simp [ite_mul,mul_ite,Finset.sum_ite_irrel,h,lift_right _ _ hi]

lemma gl_col (g : Mat K m) (i : Fin (m+N)) (hi : m ≤ i.val) (x : Vec K m) :
    lift N g * col i x = col i (g.mulVec x) * lift N g := by
  simpa [col,Matrix.transpose_mul,lift_tr] using
    congrArg Matrix.transpose (gl_row g.transpose i hi x)
end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module ℂ V]
  {n N : ℕ}

theorem map_rel_der (ψ : K → ℂ) (s : ℕ)
    (ρ : Mat K n → Module.End ℂ V)
    (A : Submodule ℂ (Mat K n → ℂ)) (L : (Mat K n → ℂ) →ₗ[ℂ] V)
    (hs : ∀ v, ∃ f ∈ A, L f = v)
    (hr : ∀ g : Mat K n, g.det ≠ 0 → ∀ f ∈ A,
      (fun x => f (x*g)) ∈ A ∧ L (fun x => f (x*g)) = ρ g (L f)) :
    relDer ψ s A ≤ A ∧ (relDer ψ s A).map L = der ψ ρ s := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,a,u,hu,h,rfl⟩
    exact A.sub_mem (hr _ (Uni.shear s i j a h.1 h.2).det u hu).1 (A.smul_mem _ hu)
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,a,u,hu,h,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap,map_sub,map_smul,
      (hr _ (Uni.shear s i j a h.1 h.2).det u hu).2]
    exact Submodule.subset_span ⟨i,j,a,L u,h,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,a,v,h,rfl⟩
    obtain ⟨u,hu,rfl⟩ := hs v
    refine Submodule.mem_map.mpr ⟨_,Submodule.subset_span ⟨i,j,a,u,hu,h,rfl⟩,?_⟩
    rw [map_sub,map_smul,(hr _ (Uni.shear s i j a h.1 h.2).det u hu).2]

theorem desc_lin {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (A : Submodule ℂ X) (D : X →ₗ[ℂ] Y) (q : X →ₗ[ℂ] V)
    (hk : ∀ x ∈ A, D x = 0 → q x = 0) :
    ∃ L : Y →ₗ[ℂ] V, ∀ x ∈ A, L (D x) = q x := by
  let T := D.domRestrict A
  have h : LinearMap.ker T ≤ LinearMap.ker (q.domRestrict A) :=
    fun x hx => hk x x.property hx
  let L := (LinearMap.ker T).liftQ (q.domRestrict A) h
  obtain ⟨M,hM⟩ := (L.comp T.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨M,?_⟩
  intro x hx
  let v : A := ⟨x,hx⟩
  change (M.comp T.range.subtype) (T.quotKerEquivRange (Submodule.Quotient.mk v)) = q x
  rw [hM,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

theorem desc_model {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (A W : Submodule ℂ X) (D : X →ₗ[ℂ] Y) (L : X →ₗ[ℂ] V) (P : Submodule ℂ V)
    (hw : W ≤ A) (hP : W.map L = P) (hk : ∀ x ∈ A, D x = 0 ↔ x ∈ W) :
    ∃ M : Y →ₗ[ℂ] (V ⧸ P), (∀ x ∈ A, M (D x) = P.mkQ (L x)) ∧
      ∀ y ∈ A.map D, ∀ v, M y = P.mkQ v → ∃ x ∈ A, D x = y ∧ L x = v := by
  obtain ⟨M,hM⟩ := desc_lin A D (P.mkQ.comp L) (by
    intro x hx h
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,←hP]
    exact Submodule.mem_map.mpr ⟨x,(hk x hx).mp h,rfl⟩)
  refine ⟨M,hM,?_⟩
  rintro _ ⟨x,hx,rfl⟩ v hv
  rw [hM x hx,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.eq,←hP] at hv
  obtain ⟨z,hz,he⟩ := Submodule.mem_map.mp hv
  refine ⟨x-z,A.sub_mem hx (hw hz),?_,?_⟩
  · rw [map_sub,(hk z (hw hz)).mpr hz,sub_zero]
  rw [map_sub,he,sub_sub_cancel]

theorem unpack [TopologicalSpace K] (r : K → ℝ) (χ : Fin N → K → ℂ)
    (ρ : Mat K n → Module.End ℂ V) (full : Prop)
    (hm : model r χ ρ 2 id ⊥ (fun _ => 1) full) :
    ∃ (A : Submodule ℂ (Mat K n → ℂ)) (L : (Mat K n → ℂ) →ₗ[ℂ] V),
      (∀ f ∈ A, induced r χ 2 f) ∧ (∀ v, ∃ f ∈ A, L f = v) ∧
      (∀ g : Mat K n, g.det ≠ 0 → ∀ f ∈ A,
        (fun x => f (x*g)) ∈ A ∧ L (fun x => f (x*g)) = ρ g (L f)) ∧
      (full → (∀ f, induced r χ 2 f → f ∈ A) ∧ Set.InjOn L (A : Set _)) := by
  obtain ⟨A,L,ha,hs,hr,hf⟩ := hm
  let e := (⊥ : Submodule ℂ V).quotEquivOfEqBot rfl
  have he (v : V) : e ((⊥ : Submodule ℂ V).mkQ v) = v := rfl
  let M := e.toLinearMap.comp L
  have he' (f) : L f = (⊥ : Submodule ℂ V).mkQ (M f) := e.injective (he _).symm
  refine ⟨A,M,ha,?_,?_,?_⟩
  · intro v
    obtain ⟨f,hf,h⟩ := hs v
    exact ⟨f,hf,(congrArg e h).trans (he v)⟩
  · intro g hg f h
    obtain ⟨ha',hb⟩ := hr g f (M f) hg h (he' f)
    rw [one_smul] at hb
    exact ⟨ha',(congrArg e hb).trans (he _)⟩
  · exact fun h => ⟨(hf h).1,fun _ hx _ hy hxy => (hf h).2 hx hy (e.injective hxy)⟩

end Jac65
end
end


section
noncomputable section
namespace Jac65
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ}

theorem model_der (ψ : K → ℂ) (hψ : Char ψ) (r : K → ℝ)
    (hr : ∀ x, x ≠ 0 → 0 < r x)
    (χ : Fin N → K → ℂ) (ρ : Mat K (N+N) → Module.End ℂ V) (full : Prop)
    (hm : model r χ ρ 2 id ⊥ (fun _ => 1) full) (ht : TopDerivative r ψ N χ) :
    high ψ N ρ ∧ model r χ ρ 1 (lift N) (der ψ ρ N) (twist r N) full := by
  obtain ⟨A,L,ha,hs,he,hf⟩ := unpack r χ ρ full hm
  have hr' : Rinv A := fun g hg f h => (he g hg f h).1
  have hm' := fun s => map_rel_der ψ s ρ A L hs he
  obtain ⟨htop,D,hd,hds,hdk,hde⟩ := ht
  constructor
  · intro s hn hn'
    rw [←(hm' s).2]
    apply Submodule.eq_top_iff'.mpr
    intro v
    obtain ⟨f,hf,hv⟩ := hs v
    exact Submodule.mem_map.mpr ⟨f,exact_der ψ hψ r χ A ha hr' s hn' f hf
      (htop s hn hn' f (ha f hf)),hv⟩
  have hk (x : Mat K (N+N) → ℂ) (hx : x ∈ A) : D x = 0 ↔ x ∈ relDer ψ N (A : Set (Mat K (N+N) → ℂ)) := by
    rw [hdk x (ha x hx)]
    refine ⟨exact_der ψ hψ r χ A ha hr' N (by omega) x hx,?_⟩
    have hle : relDer ψ N (A : Set (Mat K (N+N) → ℂ)) ≤ relDer ψ N {g | induced r χ 2 g} := by
      apply Submodule.span_mono
      rintro _ ⟨i,j,a,u,hu,h,rfl⟩
      exact ⟨i,j,a,u,ha u hu,h,rfl⟩
    exact fun h => hle h
  obtain ⟨M,hM,hv⟩ := desc_model A _ D L _ (hm' N).1 (hm' N).2 hk
  refine ⟨A.map D,M,?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hd x (ha x hx)
  · intro v
    obtain ⟨x,hx,rfl⟩ := hs v
    exact ⟨D x,Submodule.mem_map.mpr ⟨x,hx,rfl⟩,hM x hx⟩
  · intro g y v hg hy hyv
    obtain ⟨x,hx,rfl,rfl⟩ := hv y hy v hyv
    obtain ⟨hx',he'⟩ := he _ (lift_det N hg) x hx
    have ht' : twist r N g ≠ 0 :=
      zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hr _ hg)).ne')
    constructor
    · apply (A.map D).smul_mem_iff ht' |>.mp
      rw [←hde g hg x (ha x hx)]
      exact Submodule.mem_map.mpr ⟨_,hx',rfl⟩
    rw [←map_smul,←hde g hg x (ha x hx), hM _ hx',he']
  · intro hfull
    obtain ⟨hall,hinj⟩ := hf hfull
    constructor
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := hds y hy
      exact Submodule.mem_map.mpr ⟨x,hall x hx,rfl⟩
    intro y hy y' hy' hey
    obtain ⟨v,hv'⟩ := (der ψ ρ N).mkQ_surjective (M y)
    obtain ⟨x,hx,hxy,hxv⟩ := hv y hy v hv'.symm
    obtain ⟨z,hz,hzy,hzv⟩ := hv y' hy' v (hey.symm.trans hv'.symm)
    exact hxy.symm.trans ((congrArg D (hinj hx hz (hxv.trans hzv.symm))).trans hzy)

end Jac65
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}

abbrev F (K : Type) (n : ℕ) := Mat K n → ℂ

def rt (g : Mat K n) : Module.End ℂ (F K n) where
  toFun f x := f (x*g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def space [TopologicalSpace K] (r : K → ℝ) (χ : Fin N → K → ℂ) : Submodule ℂ (F K N) := {
  carrier := {f | induced r χ 1 f}
  zero_mem' := ⟨fun _ _ => rfl,Eventually.of_forall fun _ _ => rfl,fun _ _ _ _ => (mul_zero _).symm⟩, add_mem' := by
    intro f g hf hg
    refine ⟨fun d hd => by simp [hf.1 d hd,hg.1 d hd],?_,?_⟩
    · filter_upwards [hf.2.1,hg.2.1] with u hu gu
      intro x; simp [hu,gu]
    · intro p x hp hu
      simp only [Pi.add_apply,hf.2.2 p x hp hu,hg.2.2 p x hp hu,mul_add]
  smul_mem' := by
    intro c f hf
    refine ⟨fun d hd => by simp [hf.1 d hd],?_,?_⟩
    · filter_upwards [hf.2.1] with u hu
      intro x; simp [hu]
    · intro p x hp hu
      simp only [Pi.smul_apply,smul_eq_mul,hf.2.2 p x hp hu,mul_left_comm c]
}

def Swap [TopologicalSpace K] (r : K → ℝ) (χ χ' : Fin N → K → ℂ) : Prop :=
  ∃ T : Module.End ℂ (F K N),
    (space r χ).map T = space r χ' ∧ Set.InjOn T (space r χ : Set _) ∧
    ∀ g : Mat K N, g.det ≠ 0 → ∀ f ∈ space r χ, T (rt g f) = rt g (T f)

def Swaps [TopologicalSpace K] (r : K → ℝ) (N : ℕ) : Prop :=
  ∀ χ : Fin N → K → ℂ, Chars χ → irr r χ → ∀ i j : Fin N, i.val+1 = j.val →
    (∀ x, x ≠ 0 → χ i x = χ j x) ∨ Swap r χ (χ ∘ Equiv.swap i j)

def Simple [TopologicalSpace K] (r : K → ℝ) (χ : Fin N → K → ℂ) : Prop :=
  ∀ A : Submodule ℂ (F K N), A ≠ ⊥ → Rinv A → A ≤ space r χ → space r χ ≤ A

abbrev Tail (j : Fin (n+1)) := {i : Fin n // j.val ≤ i.val}
abbrev Fiber (K : Type) {n : ℕ} (j : Fin (n+1)) := Tail j → K

def cell (j : Fin (n+1)) (H : Mat K n) (t : Fiber K j) : Mat K (n+1) :=
  Matrix.of (j.insertNth (Fin.snoc (fun _ : Fin n => (0:K)) 1)
    (fun i => Fin.snoc (H i) (if h : j.val ≤ i.val then t ⟨i,h⟩ else 0)))

def unip (v : Vec K n) : Mat K (n+1) :=
  Matrix.of (Fin.snoc (fun i => Fin.snoc ((1 : Mat K n) i) (v i))
    (Fin.snoc (fun _ : Fin n => (0:K)) 1))

def tor (n : ℕ) (a : K) : Mat K (n+1) :=
  Matrix.diagonal (Fin.snoc (fun _ : Fin n => (1:K)) a)

def wt (r : K → ℝ) (n : ℕ) (η : K → ℂ) (a : K) : ℂ :=
  η a * (Real.sqrt (r a) : ℂ) ^ (-(n:ℤ))

def stage [TopologicalSpace K] (r : K → ℝ) (χ : Fin (n+1) → K → ℂ)
    (m : ℕ) : Submodule ℂ (F K (n+1)) := {
  carrier := {f | f ∈ space r χ ∧ ∀ j : Fin (n+1), m ≤ j.val →
    ∀ H : Mat K n, H.det ≠ 0 → ∀ t, f (cell j H t) = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ _ _ => rfl⟩, add_mem' := fun h g => ⟨Submodule.add_mem _ h.1 g.1,fun j hj H hH t => by
    simp [h.2 j hj H hH t,g.2 j hj H hH t]⟩
  smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1,fun j hj H hH t => by
    simp [h.2 j hj H hH t]⟩
}

def udiff [TopologicalSpace K] (r : K → ℝ) (χ : Fin (n+1) → K → ℂ) :=
  Submodule.span ℂ {h : F K (n+1) | ∃ v : Vec K n, ∃ f ∈ space r χ, h = rt (unip v) f - f}

def tdiff [TopologicalSpace K] (r : K → ℝ) (χ : Fin (n+1) → K → ℂ) (η : K → ℂ) :=
  Submodule.span ℂ {h : F K (n+1) | ∃ a : K, a ≠ 0 ∧ ∃ f ∈ space r χ,
    h = rt (tor n a) f - wt r n η a • f}

def integral [MeasurableSpace K] (μ : Measure K) (r : K → ℝ)
    (j : Fin (n+1)) (f : F K (n+1)) (H : Mat K n) : ℂ :=
  (Real.sqrt (r H.det) : ℂ)⁻¹ *
    ∫ t : Fiber K j, f (cell j H t) ∂Measure.pi (fun _ => μ)


end Jac65.PS
end
end


section
noncomputable section
namespace Jac65
open MeasureTheory Filter Topology Osc61
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K]
  [BorelSpace K] {m : ℕ} {ψ : K → ℂ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {P : Submodule ℂ V} {a : Vec K m → Module.End ℂ V}

variable (μ : Measure (Vec K m)) [μ.IsAddHaarMeasure] (φ : V →ₗ[ℂ] ℂ)

def freq (ψ : K → ℂ) (a : Vec K m → Module.End ℂ V)
    (D : AddSubgroup (Vec K m)) (t : Vec K m) : V →ₗ[ℂ] ℂ := by
  classical
  by_cases h : (∀ v, Continuous (fun x => φ (a x v))) ∧ Continuous ψ ∧ lat D
  · have hi (v : V) : IntegrableOn (fun x => ψ (-(t ⬝ᵥ x)) * φ (a x v))
        (D : Set (Vec K m)) μ := by
      apply ContinuousOn.integrableOn_compact h.2.2.1
      exact ((h.2.1.comp (show Continuous (fun x => -(t ⬝ᵥ x)) by unfold dotProduct; fun_prop)).mul
        (h.1 v)).continuousOn
    exact {
      toFun := fun v => ∫ x in (D : Set (Vec K m)), ψ (-(t ⬝ᵥ x)) * φ (a x v) ∂μ
      map_add' := fun v w => by
        simp only [map_add,mul_add]
        exact integral_add (hi v) (hi w)
      map_smul' := fun c v => by
        simp only [map_smul,RingHom.id_apply,mul_smul_comm]
        exact integral_smul _ _
    }
  exact 0

theorem freq_apply (h : Char ψ) (ha : Action P a)
    {D : AddSubgroup (Vec K m)} (hD : lat D) (t : Vec K m) (v : V) :
    freq μ φ ψ a D t v =
      ∫ x in (D : Set (Vec K m)), ψ (-(t ⬝ᵥ x)) * φ (a x v) ∂μ := by
  unfold freq
  rw [dite_eq_left ⟨fun w => ((ha.lc w).comp φ).continuous,h.cont,hD⟩]
  rfl

theorem freq_shift (h : Char ψ) (ha : Action P a)
    {D : AddSubgroup (Vec K m)} (hD : lat D) (t y : Vec K m) (v : V) (hy : y ∈ D) :
    freq μ φ ψ a D t (a y v) = ψ (t ⬝ᵥ y) * freq μ φ ψ a D t v := by
  rw [freq_apply μ φ h ha hD, freq_apply μ φ h ha hD,← hD.shift μ (fun x => ψ (-(t ⬝ᵥ x)) * φ (a x v)) hy,
    ← integral_const_mul]
  congr 1
  funext x
  rw [ha.add,mul_apply_eq_comp,dotProduct_add,← mul_assoc,← h.add]
  rw [show t ⬝ᵥ y + -(t ⬝ᵥ x + t ⬝ᵥ y) = -(t ⬝ᵥ x) by ring]

def van (ψ : K → ℂ) (a : Vec K m → Module.End ℂ V) (v : V) (s : Set (Vec K m)) :=
  ∃ C : AddSubgroup (Vec K m), lat C ∧ ∀ D, lat D → C ≤ D →
    ∀ t ∈ s, freq μ φ ψ a D t v = 0

theorem van_sup (h : Char ψ) (ha : Action P a) (hz : ∀ w ∈ P, φ w = 0)
    (t : Vec K m) (v : V) (hv : v ∈ P ⊔ dif a (fun x => ψ (t ⬝ᵥ x))) :
    ∃ s ∈ 𝓝 t, van μ φ ψ a v s := by
  obtain ⟨C,hC,-⟩ := large h (0 : Vec K m) (S := Set.univ) univ_mem
  have hs (w : V) (hw : w ∈ P) (D : AddSubgroup (Vec K m)) (hD : lat D) (u : Vec K m) :
      freq μ φ ψ a D u w = 0 := by
    rw [freq_apply μ φ h ha hD]
    simp [fun x => hz _ (ha.stab x w hw)]
  obtain ⟨p,hp,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  suffices ∃ s ∈ 𝓝 t, van μ φ ψ a w s by
    obtain ⟨s,hs',B,hB,hv⟩ := this
    exact ⟨s,hs', B,hB,fun D hD hBD u hu => by rw [map_add,hs p hp D hD u,hv D hD hBD u hu, add_zero]⟩
  clear hv
  induction hw using Submodule.span_induction with
  | zero => exact ⟨Set.univ,univ_mem,C,hC,fun _ _ _ _ _ => map_zero _⟩
  | add v w _ _ hv hw =>
    obtain ⟨s,hs,B,hB,hv⟩ := hv
    obtain ⟨r,hr,A,hA,hw⟩ := hw
    refine ⟨s ∩ r,inter_mem hs hr,B ⊔ A,hB.sup hA,?_⟩
    intro D hD hle u hu
    rw [map_add,hv D hD (le_sup_left.trans hle) u hu.1,hw D hD (le_sup_right.trans hle) u hu.2,
      zero_add]
  | smul c v _ hv =>
    obtain ⟨s,hs,B,hB,hv⟩ := hv
    refine ⟨s,hs,B,hB,?_⟩
    intro D hD hle u hu
    rw [map_smul,hv D hD hle u hu,smul_zero]
  | mem v hv =>
    obtain ⟨y,u,rfl⟩ := hv
    obtain ⟨D,hD,hy,-⟩ := large h y (S := Set.univ) univ_mem
    have ht : IsLocallyConstant (fun z : Vec K m => ψ (z ⬝ᵥ y)) :=
      h.lc.comp_continuous (show Continuous (fun z => z ⬝ᵥ y) by unfold dotProduct; fun_prop)
    refine ⟨{z | ψ (z ⬝ᵥ y) = ψ (t ⬝ᵥ y)}, ht.eventually_eq t,D,hD,?_⟩
    intro B hB hle z hz
    change ψ (z ⬝ᵥ y) = ψ (t ⬝ᵥ y) at hz
    rw [map_sub,map_smul,freq_shift μ φ h ha hB z y u (hle hy),hz,smul_eq_mul,sub_self]

theorem van_all (h : Char ψ) (ha : Action P a) (hz : ∀ w ∈ P, φ w = 0)
    (v : V) (hv : ∀ t : Vec K m, v ∈ P ⊔ dif a (fun x => ψ (t ⬝ᵥ x)))
    (T : Set (Vec K m)) (hT : IsCompact T) : van μ φ ψ a v T := by
  obtain ⟨C,hC,-⟩ := large h (0 : Vec K m) (S := Set.univ) univ_mem
  refine hT.induction_on (p := van μ φ ψ a v) ⟨C,hC,by simp⟩ ?_ ?_ ?_
  · rintro S T hst ⟨D,hD,hv⟩
    exact ⟨D,hD,fun A hA ha t ht => hv A hA ha t (hst ht)⟩
  · rintro S T ⟨D,hD,hd⟩ ⟨E,hE,he⟩
    refine ⟨D ⊔ E,hD.sup hE,fun A hA hle t ht => ?_⟩
    exact ht.elim (hd A hA (le_sup_left.trans hle) t) (he A hA (le_sup_right.trans hle) t)
  · intro t _
    obtain ⟨S,hS,he⟩ := van_sup μ φ h ha hz t v (hv t)
    exact ⟨S,mem_nhdsWithin_of_mem_nhds hS,he⟩

end Jac65
end
end


section
noncomputable section
namespace Jac65
open MeasureTheory Filter Topology Osc61
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K]
  [BorelSpace K] {m : ℕ} {ψ : K → ℂ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {P : Submodule ℂ V} {a : Vec K m → Module.End ℂ V}

theorem dual_small (h : Char ψ) {S : Set (Vec K m)} (hs : S ∈ 𝓝 0) :
    ∃ T : AddSubgroup (Vec K m), lat T ∧ ∀ x ∉ S, ∃ y ∈ T, ψ (x ⬝ᵥ y) ≠ 1 := by
  classical
  obtain ⟨a,ha⟩ := h.ne
  rw [nhds_pi] at hs
  obtain ⟨⟨_,r⟩,_,hr⟩ := ((IsValuativeTopology.hasBasis_nhds_zero K).pi_self
    (ι := Fin m)).mem_iff.mp hs
  let v := ValuativeRel.valuation K
  let b := 1 ⊔ (v a / r.val)
  let B := v.leAddSubgroup b
  have ho : IsOpen (B : Set K) := by
    refine B.isOpen_of_mem_nhds ((IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mpr
      ⟨1,one_ne_zero,fun y hy => ?_⟩)
    exact (show v y < 1 from hy).le.trans le_sup_left
  have hc : IsCompact (B : Set K) := IsNonarchimedeanLocalField.isCompact_closedBall K b
  let D := AddSubgroup.pi Set.univ (fun _ : Fin m => B)
  have hD : lat D := by
    unfold lat D
    rw [AddSubgroup.coe_pi]
    exact ⟨isCompact_univ_pi (fun _ => hc),isOpen_set_pi Set.finite_univ (fun _ _ => ho)⟩
  refine ⟨D,hD,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, r.val ≤ v (x i) := by
    by_contra! h'
    exact hx (hr fun i _ => h' i)
  have hne : x i ≠ 0 := fun h' => by rw [h',map_zero] at hi; exact (Units.zero_lt r).not_ge hi
  refine ⟨Pi.single i (a/x i),?_,?_⟩
  · intro j _
    change v ((Pi.single i (a/x i) : Vec K m) j) ≤ b
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same,map_div₀]
      exact (div_le_div_of_nonneg_left (zero_le) (Units.zero_lt r) hi).trans le_sup_right
    rw [Pi.single_eq_of_ne hj,map_zero]
    exact zero_le
  · rwa [dotProduct_single,mul_div_cancel₀ _ hne]

theorem spectrum (h : Char ψ) (ha : Action P a)
    (v : V) (hv : ∀ t : Vec K m, v ∈ P ⊔ dif a (fun x => ψ (t ⬝ᵥ x))) : v ∈ P := by
  classical
  by_contra hvP
  have hv' : P.mkQ v ≠ 0 := fun he => hvP ((Submodule.Quotient.mk_eq_zero P).mp he)
  obtain ⟨φ',hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv'
  let φ := φ'.comp P.mkQ
  have hz (w) (hw : w ∈ P) : φ w = 0 := by
    change φ' (P.mkQ w) = 0
    rw [show P.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero P).mpr hw,map_zero]
  let E := Vec K m
  let μ : Measure (Vec K m) := Measure.addHaar
  obtain ⟨T,hT,hsep⟩ := dual_small (h.times (neg_ne_zero.mpr one_ne_zero))
    (S := {x | a x v = v}) (ha.fix v)
  obtain ⟨D,hD,hvan⟩ := van_all μ φ h ha hz v hv _ hT.1
  let F := fun (t x : Vec K m) => ψ (-(t ⬝ᵥ x)) * φ (a x v)
  have he : (∫ t in (T : Set E), ∫ x in (D : Set E), F t x ∂μ ∂μ) = 0 := by
    have hzero (t) (ht : t ∈ T) : (∫ x in (D : Set E), F t x ∂μ) = 0 :=
      (freq_apply μ φ h ha hD t v).symm.trans (hvan _ hD le_rfl t ht)
    exact (setIntegral_congr_fun (μ := μ) (f := fun t => ∫ x in (D : Set E), F t x ∂μ)
      (g := fun _ => (0:ℂ)) hT.2.measurableSet (fun t ht => hzero t ht)).trans (by simp)
  have hc : Continuous (fun p : Vec K m × Vec K m => -(p.1 ⬝ᵥ p.2)) := by
    unfold dotProduct
    fun_prop
  have hF : Continuous (Function.uncurry F) :=
    (h.cont.comp hc).mul (((ha.lc v).comp φ).continuous.comp continuous_snd)
  rw [swap_int μ hT.1 hD.1 F hF] at he
  let R := {x : Vec K m | ∀ t ∈ T, ψ (-(t ⬝ᵥ x)) = 1}
  have hr0 : (0 : Vec K m) ∈ R := fun t _ => by simp [h.zero]
  have hr : IsOpen R := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have ho := IsLocallyConstant.iff_isOpen_fiber.mp (h.lc.comp_continuous hc) 1
    obtain ⟨U,W,-,hw,htu,hxw,hs⟩ := generalized_tube_lemma hT.1
      (isCompact_singleton (x := x)) ho (by
        rintro ⟨t,y⟩ ⟨ht,hy⟩
        change y = x at hy
        subst y
        exact hx t ht)
    exact ⟨W,fun y hy t ht => hs (show (t,y) ∈ U ×ˢ W from ⟨htu ht,hy⟩),hw,hxw rfl⟩
  have hR (x : Vec K m) (hx : x ∈ R) : a x v = v := by
    by_contra hne
    obtain ⟨y,hy,hxy⟩ := hsep x hne
    rw [neg_one_mul,dotProduct_comm] at hxy
    exact hxy (hx y hy)
  have eq (x : Vec K m) : (∫ t in (T : Set E), F t x ∂μ) =
      R.indicator (fun _ => vol μ T * φ v) x := by
    unfold F
    rw [integral_mul_const]
    by_cases hx : x ∈ R
    · rw [Set.indicator_of_mem hx,hR _ hx]
      have H : (∫ t in (T : Set E), ψ (-(t ⬝ᵥ x)) ∂μ) = vol μ T := by
        rw [setIntegral_congr_fun hT.2.measurableSet (g := fun _ => 1) hx,hT.int_const μ,mul_one]
      rw [H]
    rw [Set.indicator_of_notMem hx]
    change ¬∀ t ∈ T, ψ (-(t ⬝ᵥ x)) = 1 at hx
    push Not at hx
    obtain ⟨t,ht,hx⟩ := hx
    have H := hT.kill μ (fun y => ψ (-(y ⬝ᵥ x))) (by
      intro y z
      rw [add_dotProduct,neg_add,h.add]) ht hx
    rw [H,zero_mul]
  simp_rw [eq] at he
  rw [setIntegral_indicator hr.measurableSet, setIntegral_const,Complex.real_smul] at he
  have hm : 0 < μ.real ((D : Set E) ∩ R) := ENNReal.toReal_pos
    ((hD.2.inter hr).measure_pos μ ⟨0,D.zero_mem,hr0⟩).ne'
      ((measure_mono Set.inter_subset_left).trans_lt hD.1.measure_lt_top).ne
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') (mul_ne_zero (hT.nz μ) hφ)) he

theorem detect (V : Type) [AddCommGroup V] [Module ℂ V] (h : Char ψ) :
    Detect K V ψ := by
  intro m P a ha hall
  apply le_antisymm _ le_sup_left
  intro v hv
  apply spectrum h ha
  intro t
  by_cases ht : t = 0
  · subst t
    simpa only [zero_dotProduct,h.zero] using hv
  rw [hall t ht]
  exact Submodule.mem_top

end Jac65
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
namespace Jac65
open Filter Function ValuativeRel
open scoped Topology Classical

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]

namespace Boxes

def ball (n : ℕ) (r : (ValueGroupWithZero K)ˣ) : AddSubgroup (Vec K n) :=
  AddSubgroup.pi Set.univ (fun _ => (valuation K).ltAddSubgroup r)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem ball_mono {r s : (ValueGroupWithZero K)ˣ} (h : r ≤ s) : ball n r ≤ ball n s := by
  intro x hx i hi
  exact lt_of_lt_of_le (show valuation K (x i) < r.val from hx i hi) (show r.val ≤ s.val from h)

theorem ball_top (n : ℕ) (r : (ValueGroupWithZero K)ˣ) :
    IsCompact ((ball n r) : Set (Vec K n)) ∧ IsOpen ((ball n r) : Set (Vec K n)) := by
  let H := (valuation K).ltAddSubgroup r
  have ho : IsOpen (H : Set K) := H.isOpen_of_mem_nhds (g := 0)
    ((IsValuativeTopology.hasBasis_nhds_zero K).mem_of_mem (i := r) trivial)
  have hc : IsCompact (H : Set K) :=
    (IsNonarchimedeanLocalField.isCompact_closedBall K r).of_isClosed_subset
      (H.isClosed_of_isOpen ho) (fun x hx => (show valuation K x < r.val from hx).le)
  unfold ball
  rw [AddSubgroup.coe_pi]
  exact ⟨isCompact_univ_pi (fun _ => hc), isOpen_set_pi Set.finite_univ (fun _ _ => ho)⟩

theorem ball_basis {T : Set (Vec K n)} (hT : T ∈ 𝓝 0) :
    ∃ r : (ValueGroupWithZero K)ˣ, (ball n r : Set (Vec K n)) ⊆ T := by
  rw [nhds_pi] at hT
  obtain ⟨⟨s,r⟩,_,h⟩ := ((IsValuativeTopology.hasBasis_nhds_zero K).pi_self
    (ι := Fin n)).mem_iff.mp hT
  exact ⟨r, fun x hx => h (fun i _ => hx i (Set.mem_univ i))⟩
end Boxes

theorem box {T : Set (Vec K n)} (hT : T ∈ 𝓝 0) :
    ∃ L : AddSubgroup (Vec K n), (IsCompact (L : Set (Vec K n)) ∧ IsOpen (L : Set (Vec K n))) ∧
      (L : Set (Vec K n)) ⊆ T := by
  obtain ⟨r,hr⟩ := Boxes.ball_basis hT
  exact ⟨_,Boxes.ball_top n r,hr⟩

namespace Boxes

private theorem partition {T : Set (Vec K n)} (hT : IsCompact T)
    (r : Vec K n → (ValueGroupWithZero K)ˣ) :
    ∃ s : Finset (Vec K n), (∀ x ∈ s, x ∈ T) ∧
      (∀ y ∈ T, ∃ x ∈ s, y-x ∈ ball n (r x)) ∧
      (∀ y, ∀ x ∈ s, ∀ z ∈ s, y-x ∈ ball n (r x) → y-z ∈ ball n (r z) → x = z) := by
  let U (x : Vec K n) := {y | y-x ∈ ball n (r x)}
  have hopen (x : Vec K n) : IsOpen (U x) :=
    (ball_top n (r x)).2.preimage (continuous_id.sub continuous_const)
  obtain ⟨t,ht,hcover⟩ := hT.elim_nhds_subcover U
    (fun x _ => (hopen x).mem_nhds (show x-x ∈ ball n (r x) by simp))
  let covers (s : Finset (Vec K n)) := (∀ x ∈ s, x ∈ T) ∧ ∀ y ∈ T, ∃ x ∈ s, y ∈ U x
  have hex : ∃ m, ∃ s : Finset (Vec K n), s.card = m ∧ covers s := by
    refine ⟨t.card, t, rfl, ht, fun y hy => ?_⟩
    simpa only [Set.mem_iUnion, exists_prop] using hcover hy
  obtain ⟨s,hs,hst,hcov⟩ := Nat.find_spec hex
  have aux (y x z : Vec K n) (hx : x ∈ s) (hz : z ∈ s)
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

theorem atoms (f : Vec K n → E) (hf : IsLocallyConstant f ∧ HasCompactSupport f) (C : Vec K n → Set (Vec K n))
    (hc : ∀ x, C x ∈ nhds x) :
    f ∈ Submodule.span ℂ {h : Vec K n → E | ∃ x, f x ≠ 0 ∧ ∃ L : AddSubgroup (Vec K n),
      (IsCompact (L : Set (Vec K n)) ∧ IsOpen (L : Set (Vec K n))) ∧
      (∀ y, y-x ∈ L → y ∈ C x ∧ f y = f x) ∧ h = fun y => if y-x ∈ L then f x else 0} := by
  obtain ⟨hl,hs⟩ := hf
  have hT : IsCompact (support f) :=
    hs.isCompact.of_isClosed_subset (hl.isOpen_fiber 0).isClosed_compl (subset_tsupport _)
  have he (x : Vec K n) :
      ∃ r : (ValueGroupWithZero K)ˣ, ∀ y, y-x ∈ Boxes.ball n r → y ∈ C x ∧ f y = f x := by
    have hnh : Tendsto (fun z : Vec K n => z+x) (𝓝 0) (𝓝 x) := by
      have hd : Continuous (fun z : Vec K n => z + x) := continuous_id.add continuous_const
      simpa only [zero_add] using hd.tendsto (0 : Vec K n)
    have hmem : {z : Vec K n | z+x ∈ C x ∧ f (z+x) = f x} ∈ 𝓝 0 :=
      hnh.eventually ((show ∀ᶠ y in 𝓝 x, y ∈ C x from hc x).and (hl.eventually_eq x))
    obtain ⟨r,hr⟩ := Boxes.ball_basis hmem
    refine ⟨r, fun y hy => ?_⟩
    simpa only [Set.mem_ofPred_eq, sub_add_cancel] using hr hy
  choose r hr using he
  obtain ⟨s,hs',hcov,hdis⟩ := Boxes.partition hT r
  let atom (x y : Vec K n) := if y-x ∈ Boxes.ball n (r x) then f x else 0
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

open Osc64 in
omit [Module ℂ E] in
lemma int_box_mem (L : AddSubgroup (Vec K n)) (hL : intLat L) (a : Vec K n) (v : E) :
    IsLocallyConstant (fun x => if x - a ∈ L then v else 0) ∧
    HasCompactSupport (fun x => if x - a ∈ L then v else 0) := by
  have hc : Continuous (fun x : Vec K n => x - a) := continuous_id.sub continuous_const
  constructor
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    by_cases hx : x - a ∈ L
    · filter_upwards [(hL.2.preimage hc).mem_nhds hx] with y hy
      rw [ite_eq_left hx, ite_eq_left (show y-a ∈ L from hy)]
    · filter_upwards [(hL.1.isClosed.isOpen_compl.preimage hc).mem_nhds hx] with y hy
      rw [ite_eq_right hx, ite_eq_right (show y-a ∉ L from hy)]
  · apply HasCompactSupport.intro (hL.1.image (show Continuous (fun x : Vec K n => x + a)
      from continuous_id.add continuous_const))
    intro x hx
    exact ite_eq_right (fun h => hx ⟨x-a,h,sub_add_cancel x a⟩)

open Osc64 in
theorem mem_boxes (f : Vec K n → E) :
    f ∈ intBoxes (Vec K n) E ↔ IsLocallyConstant f ∧ HasCompactSupport f := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨L,hL,a,v,rfl⟩ := h
      exact int_box_mem L hL a v
    | zero => exact ⟨IsLocallyConstant.zero, HasCompactSupport.zero⟩
    | add f g _ _ hf hg => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
    | smul z f _ hf =>
      exact ⟨hf.1.comp (fun v => z • v), hf.2.comp_left (g := fun v : E => z • v) (smul_zero _)⟩
  · intro hf
    have h := atoms f hf (fun _ => Set.univ) (fun _ => Filter.univ_mem)
    refine (Submodule.span_mono ?_) h
    rintro y ⟨x,_,L,hL,_,hy⟩
    exact ⟨L,hL,x,f x,hy⟩

end Jac65
end
end
