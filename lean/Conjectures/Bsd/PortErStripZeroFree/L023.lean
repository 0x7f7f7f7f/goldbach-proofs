import Conjectures.Bsd.PortErStripZeroFree.L004
import Conjectures.Bsd.PortErStripZeroFree.L019

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- ChargedBits/LargeMatrices.lean
section
noncomputable section
namespace GaussianFoundations
open NumberField IsDedekindDomain Filter Nat
variable (K : Type) [Field K] [NumberField K]

abbrev Spot := Option (HeightOneSpectrum (𝓞 K))

variable {K} {ι κ μ : ℕ → Type}

def Spot.abs : Spot K → K → ℝ
  | some p, x => NumberField.HeightOneSpectrum.adicAbv K p x
  | none, x => house x ^ Module.finrank ℚ K

namespace Spot
variable (v : Spot K) (x y : K)

theorem abs_nonneg : 0 ≤ v.abs x := by cases v; exacts [pow_nonneg (house_nonneg x) _, AbsoluteValue.nonneg _ _]
@[simp] theorem abs_zero : v.abs 0 = 0 := by cases v <;> simp [abs, house, Module.finrank_pos.ne']
@[simp] theorem abs_one : v.abs 1 = 1 := by cases v <;> simp [abs, house]
@[simp] theorem abs_neg : v.abs (-x) = v.abs x := by cases v <;> simp [abs, house]

theorem abs_mul_le : v.abs (x * y) ≤ v.abs x * v.abs y := by
  cases v
  · simp only [abs, ← mul_pow]; exact pow_le_pow_left₀ (house_nonneg _) (house_mul_le x y) _
  · simp [abs]

theorem abs_sum_le {α : Type} (s : Finset α) (x : α → K) {c d : ℝ} (hs : s.card ≤ Real.exp c) (h : ∀ a ∈ s, v.abs (x a) ≤ Real.exp d) :
    v.abs (∑ a ∈ s, x a) ≤ Real.exp (Finsupp.single none (Module.finrank ℚ K : ℝ) v * c + d) := by
  cases v with
  | some p =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, Finsupp.single_eq_of_ne, zero_mul, zero_add]
    exact Finset.sum_induction _ (fun x => abs (some p) x ≤ Real.exp d)
      (fun a b ha hb => (NumberField.HeightOneSpectrum.adicAbv_add_le_max K p a b).trans (max_le ha hb)) (by simp [Real.exp_nonneg]) h
  | none =>
    obtain rfl | ne := s.eq_empty_or_nonempty
    · simp [Real.exp_nonneg]
    obtain ⟨a, ha, m⟩ := s.exists_max_image (fun a => house (x a)) ne
    have : house (∑ a ∈ s, x a) ≤ Real.exp c * house (x a) :=
      (house_sum_le_sum_house ..).trans ((s.sum_le_card_nsmul _ _ m).trans (by rw [nsmul_eq_mul]; gcongr; exact house_nonneg _))
    refine (pow_le_pow_left₀ (house_nonneg _) this _).trans ?_
    rw [mul_pow, Real.exp_add, Finsupp.single_eq_same, Real.exp_nat_mul]; gcongr; exact h a ha

end Spot

def Admissible (a : ∀ n, Matrix (ι n) (κ n) K) : Prop := ∃ D : Spot K →₀ ℝ, ∀ v n i j, Spot.abs v (a n i j) ≤ Real.exp (D v * n !)

def SizeLe (a : ∀ n, Matrix (ι n) (κ n) K) (D : Spot K →₀ ℝ) : Prop :=
  ∀ v, ∀ c > D v, ∀ᶠ n in atTop, ∀ i j, Spot.abs v (a n i j) ≤ Real.exp (c * n !)

namespace Admissible
variable {a b : ∀ n, Matrix (ι n) (κ n) K}

theorem of_zero_one (h : ∀ n i j, a n i j = 0 ∨ a n i j = 1) : Admissible a :=
  ⟨0, fun v n i j => by obtain h | h := h n i j <;> simp [h]⟩

theorem neg (h : Admissible a) : Admissible (-a) := by simpa [Admissible] using h

theorem add (ha : Admissible a) (hb : Admissible b) : Admissible (a + b) := by
  obtain ⟨⟨D, hD⟩, E, hE⟩ := And.intro ha hb
  refine ⟨.single none (Module.finrank ℚ K) + D ⊔ E, fun v n i j => ?_⟩
  have : (1 : ℝ) ≤ n ! := mod_cast n.factorial_pos
  simpa [add_mul] using v.abs_sum_le .univ ![a n i j, b n i j] (c := n !) (d := (D ⊔ E) v * n !)
    (by simp; linarith [Real.add_one_le_exp n !])
    (by simpa using ⟨(hD v n i j).trans (by gcongr; simp), (hE v n i j).trans (by gcongr; simp)⟩)

theorem mul [∀ n, Fintype (κ n)] {b : ∀ n, Matrix (κ n) (μ n) K} (ha : Admissible a) (hb : Admissible b) (c : ℝ)
    (h : ∀ n, Fintype.card (κ n) ≤ Real.exp (c * n !)) : Admissible fun n => a n * b n := by
  obtain ⟨⟨D, hD⟩, E, hE⟩ := And.intro ha hb
  refine ⟨c • .single none (Module.finrank ℚ K) + (D + E), fun v n i j => ?_⟩
  refine (v.abs_sum_le .univ _ (h n) (d := D v * n ! + E v * n !) fun k _ => (v.abs_mul_le _ _).trans ?_).trans (le_of_eq ?_)
  · rw [Real.exp_add]; exact mul_le_mul (hD ..) (hE ..) (v.abs_nonneg _) (Real.exp_nonneg _)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring_nf

end Admissible

variable (K)

def Large : Subring (∀ n, Matrix (Fin n !) (Fin n !) K) :=
  { carrier := {a | Admissible a}
    zero_mem' := .of_zero_one (by simp)
    one_mem' := .of_zero_one fun n i j => by rw [Pi.one_apply, Matrix.one_apply]; split <;> simp
    neg_mem' := .neg, add_mem' := .add
    mul_mem' ha hb := ha.mul hb 1 fun n => by simp; linarith [Real.add_one_le_exp n !] }

structure LargeMatrices (L : Lin) [Sited L] [Degrees L] extends PrimeDivisors L (Spot K) where
  site : Site
  act : Large K →+* AddMonoid.End L.M
  graph : Large K → L.Sub (Unit ⊕ Unit)
  mem_graph (a x) : x ∈ graph a ↔ act a (x (.inl ())) = x (.inr ())
  on_graph (a) : On {site} (graph a)
  bdl_graph (a) : Bdl (graph a)
  act_congr {a b : Large K} : (∀ᶠ n in atTop, a.1 n = b.1 n) → act a = act b
  deg_graph {a : Large K} {D : Spot K →₀ ℝ} : SizeLe a.1 D →
    deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ div D) (graph a) = 0

end GaussianFoundations
end
end

-- ChargedBits/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Equiv MeasureTheory
variable {β : Type}

structure IsGate (I : Set β) (γ : Perm (β → Bool)) : Prop where
  writes (x) : ∀ b ∉ I, γ x b = x b
  reads (x y) : (∀ b ∈ I, x b = y b) → ∀ b ∈ I, γ x b = γ y b

structure Charges (L : Lin) [World L] [Fintype β] (site : β → Site) (C : ℝ) where
  gate : Perm (β → Bool) → Emb L L
  gate_one {ι : Type} [Finite ι] (X : L.Sub ι) : gate 1 X = X
  gate_mul {ι : Type} [Finite ι] (γ δ) (X : L.Sub ι) : gate (γ * δ) X = gate γ (gate δ X)
  isBundle_gate {ι : Type} [Finite ι] (γ) {X : L.Sub ι} : Bdl X → Bdl (gate γ X)
  height_gate {ι : Type} [Finite ι] (γ) {X : L.Sub ι} : Bdl X → ht (gate γ X) = ht X
  gate_fix {ι : Type} [Finite ι] {I γ} {X : L.Sub ι} : IsGate I γ → On (site '' I)ᶜ X → gate γ X = X
  on_gate {ι : Type} [Finite ι] {I γ S} {X : L.Sub ι} : IsGate I γ → site '' I ⊆ S → On S X → On S (gate γ X)
  q : (β → ℝ) → Flag (L.Sub Unit)
  on_q (ξ t) : On (site '' Function.support ξ) (q ξ t)
  isBundle_family (ξ t) : Bdl (q ξ t)
  ht_q (ξ t) : ht (q ξ t) = 0
  mean_q (ξ) : (q ξ).mean = 0
  pair_q (ξ η) : (q ξ).pair (q η) = ∑ b, ξ b * η b
  integrable_q (ξ) : Integrable (fun x => x ^ 4) (q ξ).law
  fourth_q (ξ) : ∫ x, x ^ 4 ∂(q ξ).law ≤ C * (∑ b, ξ b ^ 2) ^ 2
  gate_q {I γ ξ} (t) : IsGate I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → gate γ (q ξ t) = q ξ t
  move_q {γ : Perm (β → Bool)} (σ : Perm β) (ξ t) : (∀ x, γ x = x ∘ σ) → gate γ (q ξ t) = q (ξ ∘ σ) t

class ChargedBitModelsExist : Prop where
  out (K : Type) [Field K] [NumberField K] : ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L) (C : ℝ),
    ∀ (β : Type) [Fintype β] (site : β → Site), site.Injective → Nonempty (Charges L site C)

class ChargedBitModelsWithSwapsExist : Prop where
  out (K : Type) [Field K] [NumberField K] : ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L) (C : ℝ),
    (∀ (β : Type) [Fintype β] (site : β → Site), site.Injective → Nonempty (Charges L site C)) ∧
      ∀ P : Class L, (∀ G : L.Sub (Unit ⊕ Unit), Bdl G ∧ ht G = 0 → P G) → P.HasSwaps

end GaussianFoundations
end
end

-- ChargedBits/InitialAction.lean
section
noncomputable section
namespace GaussianFoundations
open Equiv MeasureTheory Filter

def IsMorphism {L : Lin} [Ranked L] [Degrees L] (a : AddMonoid.End L.M) (D : L.Div) : Prop :=
  ∃ G : L.Sub (Unit ⊕ Unit), (∀ x, x ∈ G ↔ a (x (.inl ())) = x (.inr ())) ∧ Bdl G ∧ 0 ≤ deg (Sum.elim (fun _ => 0) fun _ => D) G

structure FirstWorld (K : Type) [Field K] [NumberField K] (L : Lin) [Ranked L] [Degrees L] extends PrimeDivisors L (Spot K) where
  mat : Site → Large K →+* AddMonoid.End L.M
  mat_congr (s) {a b : Large K} : (∀ᶠ n in atTop, a.1 n = b.1 n) → mat s a = mat s b
  mat_morphism (s) {a : Large K} {D} : SizeLe a.1 D → IsMorphism (mat s a) (Finsupp.linearCombination ℝ div D)
  mat_mat {s t} (a b) : s ≠ t → Commute (mat s a) (mat t b)
  index : Perm Site → AddMonoid.End L.M
  index_one : index 1 = 1
  index_mul {I : Finset Site} {σ τ : Perm Site} : (∀ s ∉ I, σ s = s) → (∀ s ∉ I, τ s = s) → index (σ * τ) = index σ * index τ
  index_morphism {I : Finset Site} {σ : Perm Site} : (∀ s ∉ I, σ s = s) → IsMorphism (index σ) 0
  index_mat {I : Finset Site} {σ : Perm Site} (s a) : (∀ s ∉ I, σ s = s) → index σ * mat s a = mat (σ s) a * index σ
  gate : Perm (Site → Bool) → AddMonoid.End L.M
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  isMorphismGate {I : Finset Site} {γ} : IsGate ↑I γ → IsMorphism (gate γ) 0
  commuteGateMatrix {I : Finset Site} {γ} (s a) : IsGate ↑I γ → Commute (gate γ) (mat s a)
  commuteGateIndex {I : Finset Site} {γ} {σ : Perm Site} : IsGate ↑I γ → (∀ s ∉ I, σ s = s) → Commute (gate γ) (index σ)
  q : (Site →₀ ℝ) → Flag (L.Sub Unit)
  neutral_q (ξ t) : Bdl (q ξ t) ∧ ht (q ξ t) = 0
  pair_q : ∃ c > (0 : ℝ), ∀ ξ η, (q ξ).pair (q η) = c * ξ.sum fun s x => x * η s
  integrable_q (s) : Integrable (fun x => x ^ 4) (q (.single s 1)).law
  mat_q (s a ξ t) : ∀ x ∈ q ξ t, (fun i => mat s a (x i)) ∈ q ξ t
  index_q {I : Finset Site} {σ : Perm Site} (ξ t) : (∀ s ∉ I, σ s = s) → ∀ x ∈ q ξ t, (fun i => index σ (x i)) ∈ q ξ t
  gate_q {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) →
    ∀ x ∈ q ξ t, (fun i => gate γ (x i)) ∈ q ξ t
  move_q {I : Finset Site} {σ : Perm Site} {γ : Perm (Site → Bool)} {ξ η : Site →₀ ℝ} (t) : (∀ s ∉ I, σ s = s) → (∀ x, γ x = x ∘ σ) →
    (∀ s, η s = ξ (σ s)) → ∀ x ∈ q ξ t, (fun i => gate γ (x i)) ∈ q η t

class FirstChargedBitModelsExist : Prop where
  out (K : Type) [Field K] [NumberField K] : ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L), Nonempty (FirstWorld K L)

end GaussianFoundations
end
end

-- Theta/BlockMatrices.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Lin.Sub
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L) {ι κ : Type}

abbrev Big (K κ ι : Type) := ∀ n : ℕ, Matrix (κ × Fin n !) (ι × Fin n !) K

def index {m N : ℕ} (i : Fin m × Fin N) : ℕ := i.1 * N + i.2

open Classical in
def block (a : Big K κ ι) (k : κ) (i : ι) : Large K :=
  if h : (fun n => (a n).submatrix (k, ·) (i, ·)) ∈ Large K then ⟨_, h⟩ else 0

theorem block_val {a : Big K κ ι} (h : Admissible a) (k i n p q) : (block a k i).1 n p q = a n (k, p) (i, q) := by
  unfold block; split_ifs with e
  exacts [rfl, (e (h.imp fun _ h v n _ _ => h v n _ _)).elim]

variable [Fintype ι] [Fintype κ] {a : Big K κ ι}

def op (a : Big K κ ι) : (ι → L.M) →+ (κ → L.M) :=
  .mk' (fun x k => ∑ i, 𝓜.act (block a k i) (x i)) fun x y => by ext; simp [Finset.sum_add_distrib]

theorem op_apply (x k) : op 𝓜 a x k = ∑ i, 𝓜.act (block a k i) (x i) := rfl

def plot (a : Big K κ ι) : L.Sub (ι ⊕ κ) :=
  (inter fun p : κ × ι => (𝓜.graph (block a p.1 p.2)).comap (.pull (Sum.map (fun _ => p.2) fun _ => p))).map
    (.pair .fst (.of fun x k => ∑ i, x (.inr (k, i))))

def image (a : Big K κ ι) (X : L.Sub ι) : L.Sub κ := (plot 𝓜 a ⊓ X.comap .fst).map .snd
def preimage (a : Big K κ ι) (Y : L.Sub κ) : L.Sub ι := (plot 𝓜 a ⊓ Y.comap .snd).map .fst

variable {𝓜}

@[simp] theorem mem_plot {x} : x ∈ plot 𝓜 a ↔ op 𝓜 a (fun i => x (.inl i)) = fun k => x (.inr k) := by
  constructor
  · rintro ⟨y, h, rfl⟩
    replace h := mem_inter.1 h
    ext k; simp_all [𝓜.mem_graph, op_apply]
  · refine fun h => ⟨Sum.elim (fun i => x (.inl i)) fun p => 𝓜.act (block a p.1 p.2) (x (.inl p.2)), by simp [𝓜.mem_graph], ?_⟩
    ext (i | k)
    · simp
    · simpa [op_apply] using congrFun h k

@[simp] theorem mem_image {X : L.Sub ι} {y} : y ∈ image 𝓜 a X ↔ ∃ x ∈ X, op 𝓜 a x = y :=
  ⟨by rintro ⟨x, h, rfl⟩; exact ⟨_, h.2, by simpa using h.1⟩, fun ⟨x, h, e⟩ => ⟨Sum.elim x y, by simpa using ⟨e, h⟩, by simp⟩⟩

@[simp] theorem mem_preimage {Y : L.Sub κ} {x} : x ∈ preimage 𝓜 a Y ↔ op 𝓜 a x ∈ Y :=
  ⟨by rintro ⟨x, h, rfl⟩; simp_all, fun h => ⟨Sum.elim x (op 𝓜 a x), by simpa using h, by simp⟩⟩

variable {P : Class L} (h : ∀ a, P (𝓜.graph a))
include h

theorem class_plot : P (plot 𝓜 a) := P.map (P.inter fun _ => P.comap (h _))
theorem class_image {X : L.Sub ι} (hX : P X) : P (image 𝓜 a X) := P.map (P.inf (class_plot h) (P.comap hX))
theorem class_preimage {Y : L.Sub κ} (hY : P Y) : P (preimage 𝓜 a Y) := P.map (P.inf (class_plot h) (P.comap hY))

end GaussianFoundations.Theta
end
end

-- Theta/MatrixAction.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Lin.Sub
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  {a a' : Big K κ ι} {b : Big K μ κ}

theorem admissible_mul (hb : Admissible b) (ha : Admissible a) : Admissible fun n => b n * a n :=
  hb.mul ha (Fintype.card κ) fun n => by simp; linarith [Real.add_one_le_exp (Fintype.card κ * n !)]

theorem op_mul (hb : Admissible b) (ha : Admissible a) (x) : op 𝓜 (fun n => b n * a n) x = op 𝓜 b (op 𝓜 a x) := by
  have e j i : block (fun n => b n * a n) j i = ∑ k, block b j k * block a k i := by
    ext n p q
    simp [block_val (admissible_mul hb ha), block_val ha, block_val hb, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  ext j
  simp only [op_apply, e, map_sum, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => AddMonoidHom.finsetSum_apply ..

theorem op_add (ha : Admissible a) (ha' : Admissible a') (x) : op 𝓜 (a + a') x = op 𝓜 a x + op 𝓜 a' x := by
  have e k i : block (a + a') k i = block a k i + block a' k i := by
    ext n p q; simp [block_val (ha.add ha'), block_val ha, block_val ha']
  ext k
  simp only [op_apply, e, map_add, Pi.add_apply, ← Finset.sum_add_distrib]; rfl

theorem act_mem {Y : L.Sub Unit} (h : On {𝓜.site}ᶜ Y) (a : Large K) {x : L.M} (hx : (fun _ => x) ∈ Y) : (fun _ => 𝓜.act a x) ∈ Y := by
  let f : Mat ((Unit ⊕ Unit) × Unit) Unit := .pull fun _ => (.inl (), ())
  have e : ((𝓜.graph a).tens Y).map f = Y := by
    refine eq_of_le_of_rk_le (map_le_iff.2 fun y hy => by simpa [f] using (mem_tens.1 hy).2 (.inl ())) ?_
    rw [rk_map_eq, Tensor.rk_tens (𝓜.on_graph a) h, ← rk_map_eq (f := .fst) (X := 𝓜.graph a), show (𝓜.graph a).map .fst = ⊤ from ?_]
    · simp
    · exact top_unique fun y _ => ⟨Sum.elim y fun _ => 𝓜.act a (y ()), by simp [𝓜.mem_graph], by simp⟩
    · intro y hy z; simp_all [𝓜.mem_graph, funext_iff]
    · intro y hy z; have := (mem_tens.1 hy).1 (); simp_all [f, 𝓜.mem_graph, funext_iff]
  obtain ⟨y, hy, z⟩ := e.ge hx
  have g := (𝓜.mem_graph _ _).1 ((mem_tens.1 hy).1 ())
  rw [show x = y (.inl (), ()) by simpa [f] using (congrFun z ()).symm, g]
  exact (mem_tens.1 hy).2 (.inr ())

theorem op_mem {Y : L.Sub Unit} (h : On {𝓜.site}ᶜ Y) (a : Big K κ ι) {x} (hx : x ∈ Y.pow ι) : op 𝓜 a x ∈ Y.pow κ :=
  mem_pow.2 fun k => by
    convert sum_mem (t := .univ) fun i _ => act_mem h (block a k i) (mem_pow.1 hx i); simp [op_apply]

end GaussianFoundations.Theta
end
end

-- Theta/MarkedLine/Admissible.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Jet
open Polynomial Finset NumberField
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {σ τ : Type} {n k l : σ → ℕ} {f g : σ → K} {p q : σ → K[X]}

def Short (n k : σ → ℕ) : Prop := ∃ C : ℕ, ∀ s, k s ≤ C * (n s)!

namespace Short

theorem comp (h : Short n k) (e : τ → σ) : Short (fun t => n (e t)) fun t => k (e t) := h.imp fun _ h _ => h _
theorem mono (h : Short n k) (e : ∀ s, l s ≤ k s) : Short n l := h.imp fun _ h s => (e s).trans (h s)
theorem blocks (m : ℕ) : Short n fun s => m * (n s)! := ⟨m, fun _ => le_rfl⟩
theorem block : Short n fun s => (n s)! := ⟨1, by simp⟩
theorem const (m : ℕ) : Short n fun _ => m := ⟨m, fun _ => Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)⟩
theorem add : Short n k → Short n l → Short n fun s => k s + l s :=
  fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, fun s => by linarith [h s, h' s]⟩
theorem succ (h : Short n k) : Short n fun s => k s + 1 := h.add (const 1)
theorem sub (h : Short n k) : Short n fun s => k s - l s := h.mono fun _ => Nat.sub_le ..

end Short

def Tame (n : σ → ℕ) (f : σ → K) : Prop := ∃ D : Spot K →₀ ℝ, ∀ v s, Spot.abs v (f s) ≤ Real.exp (D v * (n s)!)

theorem finite_one_lt_abs (c : K) : {v : Spot K | 1 < v.abs c}.Finite := by
  refine (((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 K) c).image some).insert none).subset ?_
  rintro (_ | p) h
  · simp
  refine .inr ⟨p, ?_, rfl⟩
  have : 1 < HeightOneSpectrum.adicAbv K p c := h
  rw [HeightOneSpectrum.adicAbv_def] at this
  exact not_le.1 fun e => this.not_ge (mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal p)).2 e)

namespace Tame

theorem comp (h : Tame n f) (e : τ → σ) : Tame (fun t => n (e t)) fun t => f (e t) := h.imp fun _ h _ _ => h _ _
theorem congr (h : Tame n f) (e : ∀ s, g s = f s) : Tame n g := funext e ▸ h

theorem pow (c : K) (h : Short n k) : Tame n fun s => c ^ k s := by
  obtain ⟨C, h⟩ := h
  refine ⟨.ofSupportFinite (fun v => C * max (Spot.abs v c - 1) 0) ((finite_one_lt_abs c).subset fun v h => by simp_all), fun v s => ?_⟩
  have e (j : ℕ) : v.abs (c ^ j) ≤ Real.exp (max (v.abs c - 1) 0) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      refine (v.abs_mul_le ..).trans (mul_le_mul ih ?_ (v.abs_nonneg _) (by positivity))
      linarith [Real.add_one_le_exp (max (v.abs c - 1) 0), le_max_left (v.abs c - 1) 0]
  refine (e _).trans ?_
  rw [← Real.exp_nat_mul, Finsupp.ofSupportFinite_coe, mul_right_comm]; gcongr; exact mod_cast h s

theorem const (c : K) : Tame n fun _ => c := (pow c (.const 1)).congr (by simp)

theorem mul : Tame n f → Tame n g → Tame n fun s => f s * g s := fun ⟨D, h⟩ ⟨E, h'⟩ => ⟨D + E, fun v s => by
  rw [Finsupp.add_apply, add_mul, Real.exp_add]
  exact (v.abs_mul_le ..).trans (mul_le_mul (h ..) (h' ..) (v.abs_nonneg _) (Real.exp_nonneg _))⟩

theorem ite {P : σ → Prop} [DecidablePred P] : Tame n f → Tame n g → Tame n fun s => if P s then f s else g s :=
  fun ⟨D, h⟩ ⟨E, h'⟩ => ⟨D ⊔ E, fun v s => by
    dsimp only; split; exacts [(h v s).trans (by gcongr; simp), (h' v s).trans (by gcongr; simp)]⟩

theorem long_sum {f : σ → ℕ → K} (hl : Short n l) (hk : ∀ s, k s ≤ 2 ^ l s)
    (h : Tame (fun x : Σ s, Fin (k s) => n x.1) fun x => f x.1 x.2) : Tame n fun s => ∑ j ∈ range (k s), f s j := by
  obtain ⟨⟨C, hl⟩, D, h⟩ := And.intro hl h
  refine ⟨(C : ℝ) • .single none (Module.finrank ℚ K) + D, fun v s => ?_⟩
  refine (v.abs_sum_le _ _ (c := C * (n s)!) (d := D v * (n s)!) ?_ fun j hj => h v ⟨s, j, mem_range.1 hj⟩).trans (le_of_eq ?_)
  · calc (#(range (k s)) : ℝ) ≤ 2 ^ l s := by rw [card_range]; exact mod_cast hk s
      _ ≤ Real.exp 1 ^ l s := by gcongr; linarith [Real.add_one_le_exp 1]
      _ ≤ _ := by rw [Real.exp_one_pow]; gcongr; exact mod_cast hl s
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring_nf

theorem sum {f : σ → ℕ → K} (hk : Short n k)
    (h : ∀ {τ : Type} (e : τ → σ) j, Short (fun t => n (e t)) j → Tame (fun t => n (e t)) fun t => f (e t) (j t)) :
    Tame n fun s => ∑ j ∈ range (k s), f s j :=
  long_sum hk (fun _ => Nat.lt_two_pow_self.le) (h _ _ ((hk.comp _).mono fun x => x.2.2.le))

theorem add (hf : Tame n f) (hg : Tame n g) : Tame n fun s => f s + g s :=
  (sum (f := fun s j => if j = 0 then f s else g s) (.const 2) fun e _ _ => (hf.comp e).ite (hg.comp e)).congr (by simp [sum_range_succ])

theorem choose (h : Short n k) : Tame n fun s => ((k s).choose (l s) : K) :=
  (long_sum (f := fun _ _ => (1 : K)) h (fun s => Nat.choose_le_two_pow (k s) (l s)) (const 1)).congr (by simp)

end Tame

structure TamePoly (n : σ → ℕ) (p : σ → K[X]) : Prop where
  short : Short n fun s => (p s).natDegree
  tame : Tame (fun x : σ × ℕ => n x.1) fun x => (p x.1).coeff x.2

def part (t : Finset ℕ) : K[X] →ₗ[K] K[X] := ∑ i ∈ t, monomial i ∘ₗ lcoeff K i

omit [NumberField K] in
@[simp] theorem coeff_part (t) (p : K[X]) (i) : (part t p).coeff i = if i ∈ t then p.coeff i else 0 := by simp [part, Finsupp.single_apply, eq_comm]

namespace TamePoly

theorem comp (h : TamePoly n p) (e : τ → σ) : TamePoly (fun t => n (e t)) fun t => p (e t) := ⟨h.1.comp e, h.2.comp (Prod.map e id)⟩
theorem congr (h : TamePoly n p) (e : ∀ s, q s = p s) : TamePoly n q := funext e ▸ h
theorem coeff (h : TamePoly n p) : Tame n fun s => (p s).coeff (k s) := h.2.comp fun s => (s, k s)

theorem of_coeff (hk : Short n k) (hp : ∀ s, (p s).natDegree ≤ k s)
    (h : ∀ {τ : Type} (e : τ → σ) j, Short (fun t => n (e t)) j → Tame (fun t => n (e t)) fun t => (p (e t)).coeff (j t)) : TamePoly n p := by
  refine ⟨hk.mono hp, (h Prod.fst (fun x => min x.2 (k x.1 + 1)) ((hk.comp _).succ.mono fun _ => min_le_right ..)).congr fun x => ?_⟩
  obtain e | e := le_total x.2 (k x.1 + 1)
  · rw [min_eq_left e]
  · have := hp x.1
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem monomial (hk : Short n k) (h : Tame n f) : TamePoly n fun s => monomial (k s) (f s) :=
  of_coeff hk (fun _ => natDegree_monomial_le _) fun e _ _ => ((h.comp e).ite (.const 0)).congr fun _ => coeff_monomial_apply

theorem C (h : Tame n f) : TamePoly n fun s => C (f s) := monomial (.const 0) h

theorem add (hp : TamePoly n p) (hq : TamePoly n q) : TamePoly n fun s => p s + q s :=
  ⟨(hp.1.add hq.1).mono fun _ => (natDegree_add_le ..).trans (by simp), (hp.2.add hq.2).congr (by simp)⟩

theorem mul (hp : TamePoly n p) (hq : TamePoly n q) : TamePoly n fun s => p s * q s :=
  of_coeff (hp.1.add hq.1) (fun _ => natDegree_mul_le) fun e j hj => by
    simp only [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact .sum hj.succ fun e' _ _ => ((hp.comp e).comp e').coeff.mul ((hq.comp e).comp e').coeff

theorem neg (hp : TamePoly n p) : TamePoly n fun s => -p s := ((C (.const (-1))).mul hp).congr (by simp)

theorem sum {p : σ → ℕ → K[X]} (hk : Short n k)
    (h : ∀ {τ : Type} (e : τ → σ) j, Short (fun t => n (e t)) j → TamePoly (fun t => n (e t)) fun t => p (e t) (j t)) :
    TamePoly n fun s => ∑ j ∈ range (k s), p s j := by
  obtain ⟨C, hC⟩ := (h (τ := Σ s, Fin (k s)) _ _ ((hk.comp _).mono fun x => x.2.2.le)).1
  refine of_coeff (.blocks C) (fun s => natDegree_sum_le_of_forall_le _ _ fun j hj => hC ⟨s, j, mem_range.1 hj⟩) fun e i _ => ?_
  simp only [finsetSum_coeff]
  exact .sum (hk.comp e) fun e' j hj => (h _ j hj).coeff

theorem choose (h : Short n k) : TamePoly n fun s => ((k s).choose (l s) : K[X]) := (C (.choose (l := l) h)).congr (by simp)

theorem pow (G : K[X]) (h : Short n k) : TamePoly n fun s => G ^ k s := by
  induction G using Polynomial.induction_on' generalizing σ with
  | add G H hG hH =>
    simp only [add_pow]
    exact sum h.succ fun e j hj => ((hG hj).mul (hH (h.comp e).sub)).mul (choose (h.comp e))
  | monomial i c =>
    simp only [monomial_pow]
    exact monomial (h.elim fun C h => ⟨i * C, fun s => by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (h s)⟩) (.pow c h)

theorem const (G : K[X]) : TamePoly n fun _ => G := (pow G (.const 1)).congr (by simp)

theorem subst (hp : TamePoly n p) (G : K[X]) : TamePoly n fun s => (p s).comp G := by
  simp only [Polynomial.comp, eval₂_eq_sum_range]
  exact sum hp.1.succ fun e j hj => (C (hp.comp e).coeff).mul (pow G hj)

theorem deriv (hk : Short n k) (hp : TamePoly n p) : TamePoly n fun s => hasseDeriv (k s) (p s) :=
  of_coeff hp.1.sub (fun _ => natDegree_hasseDeriv_le ..) fun e j hj => by
    simp only [hasseDeriv_coeff]; exact (Tame.choose (hj.add (hk.comp e))).mul (hp.comp e).coeff

theorem part {t : σ → Finset ℕ} (hp : TamePoly n p) : TamePoly n fun s => part (t s) (p s) :=
  ⟨hp.1.mono fun s => natDegree_le_iff_coeff_eq_zero.2 fun i h => by simp [coeff_eq_zero_of_natDegree_lt h],
    (hp.2.ite (.const 0)).congr fun _ => coeff_part ..⟩

end TamePoly

variable (K) in
def polys : Subring (ℕ → K[X]) :=
  { carrier := {p | TamePoly (fun n => n) p}
    zero_mem' := .const 0
    one_mem' := .const 1
    neg_mem' := .neg, add_mem' := .add
    mul_mem' := .mul }

variable (K) in
def Polys : Type := polys K

instance : CommRing (Polys K) := inferInstanceAs (CommRing (polys K))

def Polys.val (Q : Polys K) : ℕ → K[X] := Subtype.val Q

def Polys.mk (p : ℕ → K[X]) (h : TamePoly (fun n => n) p) : Polys K := ⟨p, h⟩

theorem Polys.ext {Q R : Polys K} (h : ∀ n, Q.val n = R.val n) : Q = R := Subtype.ext (funext h)
@[simp] theorem Polys.mk_val (p h) : (mk p h : Polys K).val = p := rfl
@[simp] theorem Polys.add_val (Q R : Polys K) (n) : (Q + R).val n = Q.val n + R.val n := rfl
@[simp] theorem Polys.mul_val (Q R : Polys K) (n) : (Q * R).val n = Q.val n * R.val n := rfl

def Polys.level (n : ℕ) : Polys K →+* K[X] := ⟨⟨⟨(·.val n), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

def pw : K[X] →* Polys K where
  toFun G := ⟨fun n => G ^ n !, .pow G .block⟩
  map_one' := Subtype.ext (funext fun _ => one_pow _)
  map_mul' _ _ := Subtype.ext (funext fun _ => mul_pow ..)

@[simp] theorem factorialPower_val (G : K[X]) (n) : (pw G).val n = G ^ n ! := rfl

theorem isCoprime_factorialPower {G H : K[X]} (h : IsCoprime G H) : IsCoprime (pw G) (pw H) := by
  suffices ∀ x y : K[X], x + y = 1 → IsCoprime (pw x) (pw y) by
    obtain ⟨u, v, h⟩ := h
    replace := this _ _ h
    rw [map_mul, map_mul] at this; exact this.of_mul_left_right.of_mul_right_right
  intro x y h
  refine ⟨.mk (fun n => ∑ j ∈ range (n ! + 1), x ^ j * y ^ ((n)! - j) * (n ! + n !).choose (n ! + j)) ?_,
    .mk (fun n => ∑ j ∈ range n !, x ^ j * y ^ ((n)! - j) * (n ! + n !).choose j) ?_, Polys.ext fun n => ?_⟩
  · exact .sum Short.block.succ fun e j hj => ((TamePoly.pow x hj).mul (.pow y Short.block.sub)).mul (.choose (.add .block .block))
  · exact .sum .block fun e j hj => ((TamePoly.pow x hj).mul (.pow y Short.block.sub)).mul (.choose (.add .block .block))
  have e := add_pow x y (n ! + n !)
  rw [h, one_pow, add_assoc, sum_range_add, add_comm] at e
  refine Eq.trans ?_ e.symm
  simp only [Polys.add_val, Polys.mul_val, Polys.mk_val, factorialPower_val, sum_mul]
  refine congrArg₂ (fun p q : K[X] => p + q) ?_ ?_ <;> refine sum_congr rfl fun j hj => ?_
  · rw [Nat.add_sub_add_left]; ring
  · rw [Nat.add_sub_assoc (mem_range.1 hj).le]; ring

variable (K) in
def ops : Subring (ℕ → Module.End K K[X]) :=
  { carrier := {A | ∀ {σ : Type} {n : σ → ℕ} {p}, TamePoly n p → TamePoly n fun s => A (n s) (p s)}
    zero_mem' _ := .const 0
    one_mem' h := h
    neg_mem' a _ _ _ h := (a h).neg, add_mem' a b _ _ _ h := (a h).add (b h)
    mul_mem' a b _ _ _ h := a (b h) }

variable (K) in
def Ops : Type := ops K

instance : Ring (Ops K) := inferInstanceAs (Ring (ops K))

def Ops.val (A : Ops K) : ℕ → Module.End K K[X] := Subtype.val A

@[simp] theorem Ops.one_val (n p) : (1 : Ops K).val n p = p := rfl
@[simp] theorem Ops.add_val (A B : Ops K) (n p) : (A + B).val n p = A.val n p + B.val n p := rfl
@[simp] theorem Ops.mul_val (A B : Ops K) (n p) : (A * B).val n p = A.val n (B.val n p) := rfl

theorem TamePoly.op (h : TamePoly n p) (A : Ops K) : TamePoly n fun s => A.val (n s) (p s) := A.2 h

def times : Polys K →+* Ops K where
  toFun Q := ⟨fun n => .mulLeft K (Q.val n), fun {_ n _} h => (TamePoly.comp Q.2 n).mul h⟩
  map_one' := Subtype.ext (funext fun _ => LinearMap.ext one_mul)
  map_zero' := Subtype.ext (funext fun _ => LinearMap.ext zero_mul)
  map_mul' _ _ := Subtype.ext (funext fun _ => LinearMap.ext (mul_assoc _ _))
  map_add' _ _ := Subtype.ext (funext fun _ => LinearMap.ext (add_mul _ _))

def aff (a c : K) : Ops K := ⟨fun _ => (aeval (C a + C c * X)).toLinearMap, fun h => h.subst (C a + C c * X)⟩

def proj (j : ℕ) : Ops K := ⟨fun n => part (Ico (j * n !) (j * n ! + n !)), fun h => h.part⟩

@[simp] theorem times_val (Q : Polys K) (n p) : (times Q).val n p = Q.val n * p := rfl
@[simp] theorem aff_val (a c : K) (n p) : (aff a c).val n p = p.comp (C a + C c * X) := rfl
theorem ops_ext {A B : Ops K} (h : ∀ n p, A.val n p = B.val n p) : A = B := Subtype.ext (funext fun n => LinearMap.ext (h n))

end GaussianFoundations.Theta.Jet
end
end

-- Cube/InfinitelyManySites/AdmissibleCoefficients.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open NumberField IsDedekindDomain Filter GaussianFoundations.Cost Matrix
open scoped Nat

variable {K s β : Type} [Field K] [Fintype s] [DecidableEq s] [Fintype β] [DecidableEq β]

def onSite (x : s) (a : Matrix β β K) : Matrix (s → β) (s → β) K :=
  .of fun i j => if Function.update i x (j x) = j then a (i x) (j x) else 0

variable (K β) in
def moveIndex (σ : s → s) : Matrix (s → β) (s → β) K := .of fun i j => if i ∘ σ = j then 1 else 0

theorem onSite_mulVec (x : s) (a : Matrix β β K) (f i) :
    (onSite x a *ᵥ f) i = ∑ b, a (i x) b * f (Function.update i x b) :=
  (Fintype.sum_of_injective _ (Function.update_injective i x) _ _
    (fun j h => by simp [onSite, show _ ≠ j from fun e => h ⟨j x, e⟩]) (by simp [onSite])).symm

theorem moveIndex_mulVec (σ : s → s) (f i) : (moveIndex K β σ *ᵥ f) i = f (i ∘ σ) := by
  simp [moveIndex, mulVec, dotProduct]

private theorem ext' {a b : Matrix β β K} (h : ∀ f i, (a *ᵥ f) i = (b *ᵥ f) i) : a = b :=
  ext_iff_mulVec.2 fun f => funext (h f)

theorem onSite_one (x : s) : onSite x (1 : Matrix β β K) = 1 := ext' (by simp [onSite_mulVec, Matrix.one_apply])
theorem onSite_add (x : s) (a b : Matrix β β K) : onSite x (a + b) = onSite x a + onSite x b :=
  ext' (by simp [onSite_mulVec, add_mulVec, add_mul, Finset.sum_add_distrib])
theorem onSite_mul (x : s) (a b : Matrix β β K) : onSite x (a * b) = onSite x a * onSite x b := ext' fun f i => by
  simp only [← mulVec_mulVec, onSite_mulVec, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem onSite_comm {x y : s} (h : x ≠ y) (a b : Matrix β β K) : onSite x a * onSite y b = onSite y b * onSite x a :=
  ext' fun f i => by
    simp only [← mulVec_mulVec, onSite_mulVec, Function.update_of_ne h, Function.update_of_ne h.symm,
      Function.update_comm h, Finset.mul_sum, mul_left_comm (a _ _)]
    exact Finset.sum_comm
theorem moveIndex_id : moveIndex K β (id : s → s) = 1 := ext' (by simp [moveIndex_mulVec])
theorem moveIndex_comp (σ τ : s → s) : moveIndex K β (σ ∘ τ) = moveIndex K β σ * moveIndex K β τ :=
  ext' fun f i => by simp only [← mulVec_mulVec, moveIndex_mulVec]; rfl
theorem moveIndex_onSite (σ : Equiv.Perm s) (x : s) (a : Matrix β β K) :
    moveIndex K β σ * onSite x a = onSite (σ x) a * moveIndex K β σ := ext' fun f i => by
  simp only [← mulVec_mulVec, moveIndex_mulVec, onSite_mulVec, Function.update_comp_eq_of_injective _ σ.injective]; rfl

variable [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

def outside : Subring K :=
  { carrier := {x | ∀ p ∉ S, HeightOneSpectrum.adicAbv K p x ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by simp, add_mem' h h' p m := (HeightOneSpectrum.isNonarchimedean_adicAbv K p _ _).trans (max_le (h p m) (h' p m))
    mul_mem' h h' p m := by rw [map_mul]; exact (mul_le_of_le_one_left (by positivity) (h p m)).trans (h' p m) }

variable (s) in
def Adm : Subring (∀ n, Matrix (s → Fin n !) (s → Fin n !) K) :=
  { carrier := {a | Admissible a ∧ ∀ n i j, a n i j ∈ outside S}
    zero_mem' := ⟨.of_zero_one (by simp), by simp⟩
    one_mem' := ⟨.of_zero_one fun n i j => by rw [Pi.one_apply, Matrix.one_apply]; split <;> simp,
      fun n i j => by rw [Pi.one_apply, Matrix.one_apply]; split <;> simp⟩
    neg_mem' h := ⟨h.1.neg, fun n i j => neg_mem (h.2 n i j)⟩, add_mem' h h' := ⟨h.1.add h'.1, fun n i j => add_mem (h.2 n i j) (h'.2 n i j)⟩
    mul_mem' h h' := ⟨h.1.mul h'.1 (Fintype.card s) fun n => by
        rw [Real.exp_nat_mul]; simp; gcongr; linarith [Real.add_one_le_exp n !],
      fun n i j => sum_mem fun k _ => mul_mem (h.2 n i k) (h'.2 n k j)⟩ }

variable (s) in
def coeffs : Coeffs K (Adm s S) where
  U := hyperfilter ℕ
  N := Nat.factorial
  tendsto := factorial_tendsto_atTop.mono_left Nat.hyperfilter_le_atTop
  I n := s → Fin n !
  card := ⟨Fintype.card s, .of_forall fun n => by simpa using Nat.one_le_pow _ _ n.factorial_pos⟩
  val a := a.1
  val_one := .of_forall fun _ => rfl
  val_add _ _ := .of_forall fun _ => rfl
  val_mul _ _ := .of_forall fun _ => rfl

def places : (K →+* ℂ) ⊕ S → AbsoluteValue K ℝ := Sum.elim place fun p => HeightOneSpectrum.adicAbv K p.1

theorem one_le_prod {x : K} (h : x ∈ outside S) (h0 : x ≠ 0) : 1 ≤ ∏ p, places S p x := by
  classical
  rw [← prod_abs_eq_one h0, Fintype.prod_sum_type]
  refine mul_le_mul (le_of_eq ?_) ?_ (finprod_nonneg fun _ => by positivity) (by positivity)
  · rw [← Finset.prod_fiberwise (.univ : Finset (K →+* ℂ)) InfinitePlace.mk]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
    exact Finset.prod_congr (by congr!) fun τ m => by rw [← (Finset.mem_filter.1 m).2]; rfl
  have e p : FinitePlace.equivHeightOneSpectrum.symm p x = HeightOneSpectrum.adicAbv K p x := by
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]
  have f := Set.Finite.preimage (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn
    (FinitePlace.hasFiniteMulSupport h0)
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    finprod_eq_prod_of_mulSupport_subset (s := S ∪ f.toFinset) _ fun p hp => by simp_all]
  simp only [e, places, Sum.elim_inr]
  rw [Finset.prod_coe_sort S fun p => HeightOneSpectrum.adicAbv K p x]
  exact Finset.prod_le_prod_of_subset_of_le_one₀ Finset.subset_union_left (fun _ _ => by positivity) fun p _ => h p

open Classical in
def part (p : (K →+* ℂ) ⊕ S) : (Spot K → ℝ) →ₗ[ℝ] ℝ :=
  p.elim (fun _ => (Module.finrank ℚ K : ℝ)⁻¹ • .proj none) fun p => .proj (some p.1)

theorem small {a : Adm s S} {D : Spot K →₀ ℝ} (h : SizeLe a.1 D) (p) :
    (coeffs s S).Small (places S p) a (part S p D) := fun b hb => by
  refine Nat.hyperfilter_le_atTop ?_
  obtain τ | p := p; swap; exact h (some p.1) b hb
  have pos := Module.finrank_pos (R := ℚ) (M := K)
  refine (h none (Module.finrank ℚ K * b) ((inv_mul_lt_iff₀ (by positivity)).1 hb)).mono fun n h i j => ?_
  have h := h i j
  rw [mul_assoc, Real.exp_nat_mul] at h
  exact (norm_embedding_le_house _ τ).trans (le_of_pow_le_pow_left₀ pos.ne' (Real.exp_nonneg _) h)

theorem covers : (coeffs s S).Covers (places S) where
  nonempty := inferInstance
  bounded p a := let ⟨D, h⟩ := a.2.1
    ⟨_, small S (D := D) (fun v c l => .of_forall fun n i j => (h v n i j).trans (by gcongr)) p⟩
  integral := ⟨outside S, fun _ => one_le_prod S, fun a => .of_forall a.2.2⟩

theorem eventually_onSite (a : Large K) : ∀ᶠ S in atTop, ∀ (s : Type) [Fintype s] [DecidableEq s] (x : s),
    (fun n => onSite x (a.1 n)) ∈ Adm s S := by
  obtain ⟨D, h⟩ := a.2
  filter_upwards [eventually_ge_atTop D.support.eraseNone] with S hS s _ _ x
  refine ⟨⟨D, fun v n i j => ?_⟩, fun n i j p m => ?_⟩ <;> simp only [onSite, of_apply] <;> split
  exacts [h .., by simp [Real.exp_nonneg], (h (some p) ..).trans (by
    simp [show D (some p) = 0 by simpa using mt (@hS p) m]), by simp]

theorem sizeLe_onSite {a : Large K} {D} (h : SizeLe a.1 D) (x : s) : SizeLe (fun n => onSite x (a.1 n)) D :=
  fun v c l => (h v c l).mono fun n h i j => by simp only [onSite, of_apply]; split <;> simp [h, Real.exp_nonneg]

theorem sizeLe_moveIndex (σ : s → s) : SizeLe (fun n => moveIndex K (Fin n !) σ) 0 :=
  fun v c (l : 0 < c) => .of_forall fun n i j => by simp only [moveIndex, of_apply]; split <;> simp <;> positivity

def index (σ : s → s) : Adm s S := ⟨fun n => moveIndex K (Fin n !) σ,
  .of_zero_one fun n i j => by simp only [moveIndex, of_apply]; split <;> simp,
  fun n i j => by simp only [moveIndex, of_apply]; split <;> simp⟩

variable (K) in
def finsuppDivisors : Divisors where
  P := Spot K
  group := LinearMap.range Finsupp.lcoeFun
  sup_mem := by rintro _ _ ⟨D, rfl⟩ ⟨E, rfl⟩; exact ⟨D ⊔ E, rfl⟩
  degree := Finsupp.linearCombination ℝ (fun _ => 1) ∘ₗ
    (LinearEquiv.ofInjective Finsupp.lcoeFun DFunLike.coe_injective).symm.toLinearMap
  degree_nonneg D h := by
    obtain ⟨D, rfl⟩ := (LinearEquiv.ofInjective Finsupp.lcoeFun DFunLike.coe_injective).surjective D
    simpa [Finsupp.linearCombination_apply] using Finsupp.sum_nonneg (f := D) (h₁ := fun _ x => x) fun p _ => h p

def divisor : (Spot K →₀ ℝ) ≃ₗ[ℝ] (finsuppDivisors K).group := .ofInjective Finsupp.lcoeFun DFunLike.coe_injective

theorem degree_divisor (D : Spot K →₀ ℝ) : (finsuppDivisors K).degree (divisor D) = D.sum fun _ x => x :=
  (congrArg (Finsupp.linearCombination ℝ fun _ => (1 : ℝ)) (divisor.symm_apply_apply D)).trans
    (by simp [Finsupp.linearCombination_apply])

theorem sum_part {D : Spot K →₀ ℝ} (h : D.support.eraseNone ⊆ S) : ∑ p, part S p D = D.sum fun _ x => x := by
  rw [D.sum_of_support_subset (s := S.insertNone) (fun p m => Finset.mem_insertNone.2 fun q e =>
    h (by simp_all)) _ (by simp)]
  simp [part, Embeddings.card, Module.finrank_pos.ne', Finset.sum_attach S fun p => D (some p)]

end GaussianFoundations.Cube
end
end

-- Cube/Volumes/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology GaussianFoundations.Cost

variable {K A s : Type} [Field K] [Ring A] [DecidableEq s]

variable (A s) in
def locals : Subring (Lam A s) := Subring.closure {x | ∃ a g h e, x = term a (loc g h) e}

variable (A s) in
def shorts : Subring (Lam A s) := Subring.closure {x | ∃ γ e, x = term 1 γ e}

def Full {ι κ : Type} [Fintype κ] (m : Matrix ι κ (Lam A s)) : Prop :=
  ∃ a : Matrix κ ι (Lam A s), (∀ k i, a k i ∈ locals A s) ∧ (∀ i, (m * a) i i = 1) ∧
    ∀ i j, i ≠ j → (m * a) i j = 0

structure IsVolume (O O' : Subring (Lam A s)) (vol : MatFun (Lam A s)) : Prop where
  one : vol (1 : Matrix Unit Unit (Lam A s)) = 0
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (f : Matrix ι' ι (Lam A s))
    (m : Matrix ι κ (Lam A s)) : Fintype.card ι' = Fintype.card ι → (∀ i j, f i j ∈ O) → Full m →
    Full (f * m) → vol (f * m) ≤ vol m
  right {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ (Lam A s))
    (a : Matrix κ κ' (Lam A s)) : (∀ i j, a i j ∈ O') → Full m → Full (m * a) → vol (m * a) ≤ vol m
  tri {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (x : Matrix ι κ' (Lam A s)) (b : Matrix ι' κ' (Lam A s)) :
    Full a → Full b → Full (fromBlocks a x 0 b) → vol a + vol b ≤ vol (fromBlocks a x 0 b)
  add {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (b : Matrix ι' κ' (Lam A s)) : Full a → Full b →
    vol (fromBlocks a 0 0 b) = vol a + vol b
  rows {ι κ : Type} [Fintype ι] [Fintype κ] (d : ι → ℝ) (m : Matrix ι κ (Lam A s)) : Full m →
    vol (.of fun i k => shift A s (d i) * m i k) = vol m - ∑ i, d i

variable (s) in
structure Volumes (Φ : Coeffs K A) {P : Type} [Fintype P] (v : P → AbsoluteValue K ℝ)
    (C D : ℝ) where
  vol : MatFun (Lam A s)
  volAt : P → ℝ → MatFun (Lam A s)
  isVolume : IsVolume (Φ.int s (zero K) 1) (Φ.intLoc s (zero K) 1) vol
  isVolumeAt (p : P) (ε : ℝ) : 0 < ε → IsVolume (Φ.int s (v p) ε) (Φ.intLoc s (v p) ε) (volAt p ε)
  tail (x : s) (a : ℝ) : 0 ≤ a → vol (mergeRow A {x} a) ≤ C * Real.exp (-a)
  euclid (Z : Finset s) : ∫ a in Set.Ioi 0, vol (mergeRow A Z a) = D * Z.card
  le_mean {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) (ε : ℝ) : 0 < ε →
    Full m → Fintype.card P * vol m ≤ ∑ p, volAt p ε m
  short {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) (p : P) (ε : ℝ) : 0 < ε →
    Full m → (∀ i k, m i k ∈ shorts A s) → volAt p ε m = vol m
  tendsto {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) (p : P) : Full m →
    Tendsto (fun ε => volAt p ε m) (𝓝[>] 0) (𝓝 (vol m))

variable (K) in
def HasVolumes : Prop :=
  ∀ (U : Ultrafilter ℕ) (N : ℕ → ℕ), ∃ C D : ℝ, 0 < D ∧
    ∀ (A : Type) [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s]
      (P : Type) [Fintype P] (v : P → AbsoluteValue K ℝ), Φ.U = U → Φ.N = N → Φ.Covers v →
      (∃ l : ℕ, Fintype.card s = 4 ^ l) → Nonempty (Volumes s Φ v C D)

end GaussianFoundations.Cube
end
end

-- Cube/Volumes/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix GaussianFoundations.Cost

variable {K A s : Type} [Field K] [Ring A] [DecidableEq s]

@[simp] theorem term_mul (a b : A) (γ δ : Gam s) (e f : ℝ) :
    term a γ e * term b δ f = term (a * b) (γ * δ) (e + f) := by simp [term]

@[simp] theorem term_one : (term 1 1 0 : Lam A s) = 1 := rfl
@[simp] theorem shift_zero : shift A s 0 = 1 := rfl
theorem shift_add (e f : ℝ) : shift A s (e + f) = shift A s e * shift A s f := by simp [shift]
@[simp] theorem shift_mul_term (a : A) (γ : Gam s) (e f : ℝ) :
    shift A s e * term a γ f = term a γ (e + f) := by simp [shift]
@[simp] theorem loc_one : (loc 1 1 : Gam s) = 1 := rfl
theorem loc_inv (g h : Equiv.Perm (s → Bool)) : (loc g h)⁻¹ = loc g⁻¹ h⁻¹ := rfl
@[simp] theorem swap_empty : swap (∅ : Finset s) = 1 := rfl

theorem swap_mul (Z Z' : Finset s) : swap Z * swap Z' = swap (symmDiff Z Z') := by
  have e (Z : Finset s) (x) : swapPerm Z x =
    (fun i => if i ∈ Z then x.2 i else x.1 i, fun i => if i ∈ Z then x.1 i else x.2 i) := rfl
  ext x i <;> by_cases h : i ∈ Z <;> by_cases h' : i ∈ Z' <;>
    simp [Cost.swap, e, Finset.mem_symmDiff, h, h']

theorem induction {p : Lam A s → Prop} (x : Lam A s) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (term : ∀ a γ e, p (term a γ e)) : p x :=
  MonoidAlgebra.induction_linear x zero add fun m a => term a m.1 m.2.toAdd

theorem shift_comm (e : ℝ) (x : Lam A s) : x * shift A s e = shift A s e * x := by
  induction x using induction <;> simp_all [add_mul, mul_add, shift, add_comm]

def magnusAuxiliaryRingMap (t : ℝ) : Lam A s →+* Lam A s :=
  MonoidAlgebra.mapDomainRingHom A ((MonoidHom.id _).prodMap (AddMonoidHom.mulLeft t).toMultiplicative)

@[simp] theorem magnification_term (t : ℝ) (a : A) (γ : Gam s) (e : ℝ) : magnusAuxiliaryRingMap t (term a γ e) = term a γ (t * e) := by
  simp [magnusAuxiliaryRingMap, term]

@[simp] theorem magnification_shift (t e : ℝ) : magnusAuxiliaryRingMap t (shift A s e) = shift A s (t * e) := magnification_term ..

@[simp] theorem mergeRow_map_magnification (t a : ℝ) (Z : Finset s) :
    (mergeRow A Z a).map (magnusAuxiliaryRingMap t) = mergeRow A Z (t * a) :=
  Matrix.ext fun _ b => by cases b <;> simp [mergeRow]

variable {Φ : Coeffs K A} {v : AbsoluteValue K ℝ} {ε : ℝ}

theorem small_mono {a : A} {b b' : ℝ} (h : Φ.Small v a b) (hb : b ≤ b') : Φ.Small v a b' :=
  fun c hc => h c (hb.trans_lt hc)

theorem small_one {b : ℝ} (hb : 0 ≤ b) : Φ.Small v 1 b := fun c hc => by
  filter_upwards [Φ.val_one] with n h i j
  refine le_trans ?_ (Real.one_le_exp (mul_nonneg (hb.trans hc.le) (Nat.cast_nonneg _)))
  rw [h, Matrix.one_apply]; split_ifs <;> simp

theorem small_zero (a : A) {b : ℝ} (hb : 0 ≤ b) : Φ.Small (zero K) a b := fun c hc =>
  .of_forall fun n i j => by
    refine le_trans ?_ (Real.one_le_exp (mul_nonneg (hb.trans hc.le) (Nat.cast_nonneg _)))
    by_cases h : Φ.val a n i j = 0 <;> simp [Cost.zero, h]

theorem bounded_zero (Φ : Coeffs K A) : Φ.Bounded (zero K) := fun a => ⟨0, small_zero a le_rfl⟩

theorem small_zero_mul {a : A} {b t : ℝ} (h : Φ.Small (zero K) a b) (ht : 0 ≤ t) :
    Φ.Small (zero K) a (t * b) := by
  rcases le_or_gt 0 b with hb | hb
  · exact small_zero a (by positivity)
  intro c _
  filter_upwards [h (b / 2) (by linarith), Φ.tendsto.eventually_gt_atTop 0] with n h hn i j
  by_cases e : Φ.val a n i j = 0
  · simp [e, Real.exp_nonneg]
  have h1 : 0 ≤ b / 2 * Φ.N n := by simpa [Cost.zero, e] using h i j
  have : (0 : ℝ) < Φ.N n := by positivity
  nlinarith

structure Orders (O O' : Subring (Lam A s)) : Prop where
  le : O' ≤ O
  gate (γ : Gam s) : term 1 γ 0 ∈ O
  loc (g h) : term 1 (loc g h) 0 ∈ O'
  shift {e : ℝ} : 0 ≤ e → shift A s e ∈ O'
  bounded {x} : x ∈ locals A s → ∀ᶠ e in atTop, Cost.shift A s e * x ∈ O'

theorem orders (hv : Φ.Bounded v) (hε : 0 < ε) : Orders (Φ.int s v ε) (Φ.intLoc s v ε) where
  le := Subring.closure_mono fun _ ⟨a, _, _, e, h⟩ => ⟨a, _, e, h⟩
  gate γ := Subring.subset_closure ⟨1, γ, 0, small_one (by simp), rfl⟩
  loc g h := Subring.subset_closure ⟨1, g, h, 0, small_one (by simp), rfl⟩
  shift {e} he := Subring.subset_closure ⟨1, 1, 1, e, small_one (by positivity), rfl⟩
  bounded {x} hx := by
    have key (a g h f) : ∀ᶠ e in atTop, shift A s e * term a (loc g h) f ∈ Φ.intLoc s v ε := by
      obtain ⟨b, hb⟩ := hv a
      filter_upwards [eventually_ge_atTop (b * ε - f)] with e he
      exact Subring.subset_closure ⟨a, g, h, e + f,
        small_mono hb ((le_div_iff₀ hε).2 (by linarith)), by simp⟩
    induction hx using Subring.closure_induction with
    | mem x h => obtain ⟨a, g, h, f, rfl⟩ := h; exact key ..
    | zero => simp
    | one => exact key 1 1 1 0
    | add x y _ _ h h' => filter_upwards [h, h'] with e h h'; rw [mul_add]; exact add_mem h h'
    | neg x _ h => simpa using h
    | mul x y _ _ h h' =>
      obtain ⟨f, hf⟩ := h'.exists
      filter_upwards [(tendsto_atTop_add_const_right _ (-f) tendsto_id).eventually h] with e he
      have := mul_mem he hf
      rwa [← mul_assoc, shift_comm, ← mul_assoc, ← shift_add, id, add_add_neg_cancel'_right, mul_assoc] at this

theorem magnification_mem_int {t ε' : ℝ} (h : ∀ a e, Φ.Small v a (e / ε) → Φ.Small v a (t * e / ε'))
    {x : Lam A s} (hx : x ∈ Φ.int s v ε) : magnusAuxiliaryRingMap t x ∈ Φ.int s v ε' :=
  (Subring.closure_le (t := (Φ.int s v ε').comap (magnusAuxiliaryRingMap t))).2 (by
    rintro _ ⟨a, γ, e, ha, rfl⟩; exact Subring.subset_closure (R := Lam A s) ⟨a, γ, _, h a e ha, by simp⟩) hx

theorem magnification_mem_intLoc {t ε' : ℝ} (h : ∀ a e, Φ.Small v a (e / ε) → Φ.Small v a (t * e / ε'))
    {x : Lam A s} (hx : x ∈ Φ.intLoc s v ε) : magnusAuxiliaryRingMap t x ∈ Φ.intLoc s v ε' :=
  (Subring.closure_le (t := (Φ.intLoc s v ε').comap (magnusAuxiliaryRingMap t))).2 (by
    rintro _ ⟨a, g, g', e, ha, rfl⟩
    exact Subring.subset_closure (R := Lam A s) ⟨a, g, g', _, h a e ha, by simp⟩) hx

variable (Φ s v) in
def sized (b : ℝ) : AddSubgroup (Lam A s) :=
  AddSubgroup.closure {x | ∃ a γ e, Φ.Small v a b ∧ x = term a γ e}

theorem magnification_mem_sized (t : ℝ) {b : ℝ} {x : Lam A s} (hx : x ∈ sized s Φ v b) : magnusAuxiliaryRingMap t x ∈ sized s Φ v b := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h => obtain ⟨a, γ, e, h, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨a, γ, t * e, h, by simp⟩
  | zero => simp
  | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
  | neg x _ h => simpa using h

theorem eventually_sized (hv : Φ.Bounded v) (x : Lam A s) : ∀ᶠ b in atTop, x ∈ sized s Φ v b := by
  induction x using induction with
  | zero => simp
  | add x y h h' => filter_upwards [h, h'] with b using add_mem
  | term a γ e =>
    obtain ⟨b, hb⟩ := hv a
    filter_upwards [eventually_ge_atTop b] with c h
    exact AddSubgroup.subset_closure ⟨a, γ, e, small_mono hb h, rfl⟩

theorem short_sized {x : Lam A s} (hx : x ∈ shorts A s) : x ∈ sized s Φ v 0 := by
  refine AddSubgroup.closure_mono (fun y hy => ?_) (Subring.mem_closure_iff.1 hx)
  obtain ⟨γ, e, h⟩ : ∃ γ e, y = term 1 γ e := by
    induction hy using Submonoid.closure_induction with
    | mem y h => exact h
    | one => exact ⟨1, 0, rfl⟩
    | mul y z _ _ h h' => obtain ⟨γ, e, rfl⟩ := h; obtain ⟨δ, f, rfl⟩ := h'; exact ⟨γ * δ, e + f, by simp⟩
  exact ⟨1, γ, e, small_one le_rfl, h⟩

variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem full_iff [DecidableEq ι] {m : Matrix ι κ (Lam A s)} :
    Full m ↔ ∃ a : Matrix κ ι (Lam A s), (∀ k i, a k i ∈ locals A s) ∧ m * a = 1 :=
  exists_congr fun a => and_congr_right fun _ => ⟨fun ⟨h, h'⟩ => Matrix.ext fun i j => by
    by_cases e : i = j <;> simp [e, h, h', Matrix.one_apply], fun h => by simp +contextual [h]⟩

theorem full_one : Full (1 : Matrix Unit Unit (Lam A s)) := full_iff.2 ⟨1, by simp, by simp⟩

theorem full_add {m : Matrix ι κ (Lam A s)} {m' : Matrix ι' κ' (Lam A s)} (h : Full m) (h' : Full m') :
    Full (fromBlocks m 0 0 m') := by
  classical
  obtain ⟨a, ha, e⟩ := full_iff.1 h
  obtain ⟨a', ha', e'⟩ := full_iff.1 h'
  exact full_iff.2 ⟨fromBlocks a 0 0 a', by simp [ha, ha'], by simp [fromBlocks_multiply, e, e']⟩

theorem full_sum [DecidableEq ι'] {m : ι' → Matrix ι κ (Lam A s)} (h : ∀ i, Full (m i)) :
    Full (blockDiagonal m) := by
  classical
  choose a ha e using fun i => full_iff.1 (h i)
  refine full_iff.2 ⟨blockDiagonal a, fun k i => ?_, ?_⟩
  · rw [blockDiagonal_apply]; split_ifs <;> simp [ha]
  · simp only [← blockDiagonal_mul, e]; exact blockDiagonal_one

theorem full_mergeRow (Z : Finset s) (a : ℝ) : Full (mergeRow A Z a) :=
  ⟨.of fun b _ => if b then 0 else 1, by simp, by simp [Matrix.mul_apply, mergeRow], by simp⟩

variable [Fintype s]

instance : Fintype (Gam s) := Fintype.ofFinite _

variable (A s) in
def allGates : Matrix Unit (Gam s) (Lam A s) := .of fun _ γ => term 1 γ 0

theorem exists_sum (x : Lam A s) :
    ∃ a : Gam s → Lam A s, (∀ γ, a γ ∈ locals A s) ∧ ∑ γ, term 1 γ 0 * a γ = x := by
  classical
  induction x using induction with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y h h' =>
    obtain ⟨a, ha, rfl⟩ := h; obtain ⟨b, hb, rfl⟩ := h'
    exact ⟨a + b, fun γ => add_mem (ha γ) (hb γ), by simp [mul_add, Finset.sum_add_distrib]⟩
  | term a γ e =>
    refine ⟨fun δ => if δ = γ then term a 1 e else 0, fun δ => ?_, by simp⟩
    dsimp; split_ifs
    exacts [Subring.subset_closure ⟨a, 1, 1, e, rfl⟩, zero_mem _]

structure Between [DecidableEq ι] (O : Subring (Lam A s)) (e : ℝ) (m : Matrix ι κ (Lam A s)) : Prop where
  lower : ∃ a : Matrix κ ι (Lam A s), (∀ k i, a k i ∈ O) ∧ m * a = diagonal fun _ => shift A s e
  upper : ∃ a : Matrix (Gam s × ι) κ (Lam A s), (∀ k i, a k i ∈ O) ∧
    ∀ i k, ∑ γ, term 1 γ (-e) * a (γ, i) k = m i k

theorem Orders.between [DecidableEq ι] {O O' : Subring (Lam A s)} (H : Orders O O')
    {m : Matrix ι κ (Lam A s)} (h : Full m) : ∃ e, Between O' e m := by
  obtain ⟨a, ha, h⟩ := full_iff.1 h
  choose b hb hm using fun i k => exists_sum (m i k)
  have h1 : ∀ᶠ e in atTop, ∀ k i, Cost.shift A s e * a k i ∈ O' := by
    simp only [eventually_all]; exact fun k i => H.bounded (ha k i)
  have h2 : ∀ᶠ e in atTop, ∀ i k γ, Cost.shift A s e * b i k γ ∈ O' := by
    simp only [eventually_all]; exact fun i k γ => H.bounded (hb i k γ)
  obtain ⟨e, h1, h2⟩ := (h1.and h2).exists
  refine ⟨e, ⟨a * diagonal fun _ : ι => Cost.shift A s e, by simpa [shift_comm] using h1,
    by rw [← Matrix.mul_assoc, h, Matrix.one_mul]⟩,
    .of fun p k => Cost.shift A s e * b p.2 k p.1, fun _ _ => h2 .., fun i k => ?_⟩
  simp [← mul_assoc, Cost.shift, hm]

theorem Between.magnusAuxiliaryRingMap [DecidableEq ι] {O O' : Subring (Lam A s)} {e t : ℝ} {m : Matrix ι κ (Lam A s)}
    (h : Between O e m) (hO : ∀ x ∈ O, magnusAuxiliaryRingMap t x ∈ O') : Between O' (t * e) (m.map (magnusAuxiliaryRingMap t)) := by
  obtain ⟨⟨a, ha, h⟩, b, hb, h'⟩ := h
  exact ⟨⟨a.map (CubeVolumes.magnusAuxiliaryRingMap t), fun _ _ => hO _ (ha ..), by rw [← Matrix.map_mul, h]; simp⟩,
    b.map (CubeVolumes.magnusAuxiliaryRingMap t), fun _ _ => hO _ (hb ..), fun i k => by simp [← h']⟩

end GaussianFoundations.Cube.CubeVolumes
end
end

-- Cube/Volumes/Rank.lean
section
noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix GaussianFoundations.Cost

variable {Λ : Type} [Ring Λ] {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

variable (Λ) in
structure Mx where
  {ι κ : Type}
  [i : Fintype ι]
  [k : Fintype κ]
  m : Matrix ι κ Λ

instance fgx471_1 : FoundationFieldType (@Mx.i) := @Mx.i
instance fgx471_2 : FoundationFieldType (@Mx.k) := @Mx.k

variable (Λ) in
def Cls := Quot fun a b : Mx Λ => ∃ (e : a.ι ≃ b.ι) (f : a.κ ≃ b.κ), ∀ i k, a.m i k = b.m (e i) (f k)

def cls (m : Matrix ι κ Λ) : Cls Λ := Quot.mk _ ⟨m⟩

theorem cls_eq {m : Matrix ι κ Λ} {m' : Matrix ι' κ' Λ} (e : ι ≃ ι') (f : κ ≃ κ')
    (h : ∀ i k, m i k = m' (e i) (f k)) : cls m = cls m' := Quot.sound ⟨e, f, h⟩

theorem Cls.ind {p : Cls Λ → Prop} (h : ∀ a : Mx Λ, p (cls a.m)) (x) : p x :=
  Quot.ind h x

instance : Zero (Cls Λ) := ⟨cls (0 : Matrix Empty Empty Λ)⟩

instance : Add (Cls Λ) := ⟨Quot.lift₂ (fun a b => cls (fromBlocks a.m 0 0 b.m))
  (fun a b c ⟨e, f, h⟩ => cls_eq (.sumCongr (.refl _) e) (.sumCongr (.refl _) f) (by simp [h]))
  fun a b c ⟨e, f, h⟩ => cls_eq (.sumCongr e (.refl _)) (.sumCongr f (.refl _)) (by simp [h])⟩

theorem cls_add (m : Matrix ι κ Λ) (m' : Matrix ι' κ' Λ) : cls (fromBlocks m 0 0 m') = cls m + cls m' := rfl

instance : AddCommMonoid (Cls Λ) :=
  { add_assoc a b c := by
      induction a using Cls.ind; induction b using Cls.ind; induction c using Cls.ind; simp only [← cls_add]
      exact cls_eq (.sumAssoc ..) (.sumAssoc ..) (by simp), add_comm a b := by
      induction a using Cls.ind; induction b using Cls.ind; simp only [← cls_add]
      exact cls_eq (.sumComm ..) (.sumComm ..) (by simp)
    zero_add a := by
      induction a using Cls.ind; exact (cls_add _ _).symm.trans (cls_eq (.emptySum ..) (.emptySum ..) (by simp)), add_zero a := by
      induction a using Cls.ind; exact (cls_add _ _).symm.trans (cls_eq (.sumEmpty ..) (.sumEmpty ..) (by simp))
    nsmul := nsmulRec }

theorem cls_sum [d : DecidableEq ι'] (m : ι' → Matrix ι κ Λ) : cls (blockDiagonal m) = ∑ i, cls (m i) := by
  revert d m
  refine Fintype.induction_empty_option (P := fun n _ => ∀ [DecidableEq n] (m : n → Matrix ι κ Λ),
    cls (blockDiagonal m) = ∑ i, cls (m i)) ?_ ?_ ?_ ι'
  · intro α β _ e h _ m
    classical
    let _ := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← h]
    exact (cls_eq (.prodCongr (.refl _) e) (.prodCongr (.refl _) e) (by simp [blockDiagonal_apply])).symm
  · intro _ m
    rw [Fintype.sum_empty]
    exact cls_eq (.equivOfIsEmpty ..) (.equivOfIsEmpty ..) (by simp)
  · intro α _ h _ m
    classical
    rw [Fintype.sum_option, ← h, ← cls_add]
    exact (cls_eq (((Equiv.refl _).sumCongr (.prodComm ..)).trans (optionProdEquiv.symm.trans (.prodComm ..)))
      (((Equiv.refl _).sumCongr (.prodComm ..)).trans (optionProdEquiv.symm.trans (.prodComm ..)))
      (by simp [blockDiagonal_apply])).symm

structure Mono (O O' : Subring Λ) (r : MatFun Λ) : Prop where
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (f : Matrix ι' ι Λ) (m : Matrix ι κ Λ) :
    (∀ i j, f i j ∈ O) → r (f * m) ≤ r m
  right {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ Λ) (a : Matrix κ κ' Λ) :
    (∀ i j, a i j ∈ O') → r (m * a) ≤ r m

@[simp] theorem one_apply_mem [DecidableEq ι] (O : Subring Λ) (i j : ι) : (1 : Matrix ι ι Λ) i j ∈ O := by
  rw [Matrix.one_apply]; split_ifs <;> simp

namespace Mono
variable {O O' : Subring Λ} {r : MatFun Λ} (h : Mono O O' r)
include h

theorem le_of_cols {m : Matrix ι κ Λ} {m' : Matrix ι κ' Λ}
    (H : ∀ k, ∃ k', ∃ x ∈ O', ∀ i, m i k = m' i k' * x) : r m ≤ r m' := by
  classical
  choose f x hx e using H
  convert h.right m' (.of fun k' k => if k' = f k then x k else 0) fun _ _ => by simp [ite_mem, hx]
  exact Matrix.ext (by simp [Matrix.mul_apply, e])

theorem le {m : Matrix ι κ Λ} {m' : Matrix ι' κ' Λ} (e : ι → ι') (f : κ → κ')
    (H : ∀ i k, m i k = m' (e i) (f k)) : r m ≤ r m' := by
  classical
  exact (h.le_of_cols fun k => ⟨f k, 1, one_mem _, by simp [Matrix.mul_apply, Matrix.one_apply, H]⟩).trans
    (h.left ((1 : Matrix ι' ι' Λ).submatrix e id) m' (by simp))

theorem eq {m : Matrix ι κ Λ} {m' : Matrix ι' κ' Λ} (e : ι ≃ ι') (f : κ ≃ κ')
    (H : ∀ i k, m i k = m' (e i) (f k)) : r m = r m' :=
  (h.le e f H).antisymm (h.le e.symm f.symm (by simp [H]))

def lift : Cls Λ → ℝ := Quot.lift (fun a => r a.m) fun _ _ ⟨e, f, H⟩ => h.eq e f H

@[simp] theorem lift_cls (m : Matrix ι κ Λ) : h.lift (cls m) = r m := rfl

end Mono

variable {A s : Type} [Ring A] [DecidableEq s]

structure IsRank (O O' : Subring (Lam A s)) (r : MatFun (Lam A s)) : Prop extends Mono O O' r where
  orders : Orders O O'
  one : r (1 : Matrix Unit Unit (Lam A s)) = 1
  nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) : 0 ≤ r m
  add {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (b : Matrix ι' κ' (Lam A s)) : r (fromBlocks a 0 0 b) = r a + r b
  tri {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (x : Matrix ι κ' (Lam A s)) (b : Matrix ι' κ' (Lam A s)) :
    r a + r b ≤ r (fromBlocks a x 0 b)
  smul {ι κ : Type} [Fintype ι] [Fintype κ] (e : ℝ) (m : Matrix ι κ (Lam A s)) :
    r (shift A s e • m) = Real.exp (-e) * r m

variable (A) in
def gates (S : Finset (Gam s)) : Matrix Unit S (Lam A s) := .of fun _ γ => term 1 γ.1 0

namespace IsRank
variable {O O' : Subring (Lam A s)} {r : MatFun (Lam A s)} (h : IsRank O O' r)
include h

theorem sum [DecidableEq ι'] (m : ι' → Matrix ι κ (Lam A s)) : r (blockDiagonal m) = ∑ i, r (m i) := by
  let R : Cls (Lam A s) →+ ℝ := .mk' h.lift fun a b => by induction a using Cls.ind; induction b using Cls.ind; exact h.add ..
  exact (congrArg R (cls_sum m)).trans (map_sum ..)

theorem zero : r (0 : Matrix ι κ (Lam A s)) = 0 := by
  have := h.sum fun _ : Fin 2 => (0 : Matrix ι κ (Lam A s))
  have := this ▸ h.le (m' := (0 : Matrix ι κ (Lam A s))) Prod.fst Prod.fst (by simp [blockDiagonal_apply])
  simp at this; linarith [h.nonneg (0 : Matrix ι κ (Lam A s))]

theorem frobenius (f : Matrix ι' ι (Lam A s)) (m : Matrix ι κ (Lam A s)) (a : Matrix κ κ' (Lam A s))
    (hf : ∀ i j, f i j ∈ O) (ha : ∀ i j, a i j ∈ O') : r (m * a) - r (f * (m * a)) ≤ r m - r (f * m) := by
  classical
  have := (h.left (fromBlocks (1 : Matrix ι ι (Lam A s)) 0 f (-1 : Matrix ι' ι' (Lam A s))) _ (by simp [hf])).trans
    (h.right (fromBlocks m 0 0 (f * (m * a)))
      (fromBlocks a (1 : Matrix κ κ (Lam A s)) (1 : Matrix κ' κ' (Lam A s)) 0) (by simp [ha]))
  simp [fromBlocks_multiply, h.add] at this
  linarith [h.tri (m * a) m (f * m)]

theorem sum_shifts [DecidableEq ι] (w : Matrix Unit κ (Lam A s)) (d : ι → ℝ) (e : κ' ≃ κ × ι)
    {m : Matrix ι κ' (Lam A s)} (H : ∀ i k, m i k = if i = (e k).2 then shift A s (d i) * w () (e k).1 else 0) :
    r m = ∑ i, Real.exp (-d i) * r w := by
  simp only [← h.smul, ← h.sum]
  exact h.eq (Equiv.punitProd ι).symm e (by simp [H, blockDiagonal_apply])

theorem diagonal [DecidableEq ι] (d : ι → ℝ) : r (diagonal fun i => shift A s (d i)) = ∑ i, Real.exp (-d i) := by
  rw [h.sum_shifts (1 : Matrix Unit Unit (Lam A s)) d (Equiv.punitProd ι).symm (by simp [diagonal_apply])]
  simp [h.one]

theorem one_le_mergeRow (Z : Finset s) (a : ℝ) : 1 ≤ r (mergeRow A Z a) :=
  h.one ▸ h.le id (fun _ => false) (by simp [mergeRow])

theorem antitone_mergeRow (Z : Finset s) : Antitone fun a => r (mergeRow A Z a) := fun a b l =>
  h.le_of_cols <| Bool.forall_bool.2 ⟨⟨false, 1, one_mem _, by simp [mergeRow]⟩,
    true, _, h.orders.shift (sub_nonneg.2 l), by simp [mergeRow, shift]⟩

variable [Fintype s]

theorem bounds [DecidableEq ι] {e : ℝ} {m : Matrix ι κ (Lam A s)} (H : Between O' e m) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    r m ∈ Set.Icc (Fintype.card ι * Real.exp (-e)) (Fintype.card ι * (Real.exp e * r (allGates A s))) ∧
    r m - r (.of fun i k => shift A s (d i) * m i k) ∈ Set.Icc (Real.exp (-e) * ∑ i, (1 - Real.exp (-d i)))
      (Real.exp e * r (allGates A s) * ∑ i, (1 - Real.exp (-d i))) := by
  obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := H
  let G : Matrix ι (Gam s × ι) (Lam A s) := .of fun i k => if i = k.2 then term 1 k.1 (-e) else 0
  let f := Matrix.diagonal fun i => shift A s (d i)
  have hf (i j) : f i j ∈ O := by simp [f, diagonal_apply, ite_mem, h.orders.le (h.orders.shift (hd i))]
  have eG : G * b = m := Matrix.ext (by simp [G, Matrix.mul_apply, Fintype.sum_prod_type, eb])
  have ef : (.of fun i k => shift A s (d i) * m i k) = f * m := Matrix.ext (by simp [f])
  have r1 : r G = _ := h.sum_shifts (allGates A s) (fun _ => -e) (.refl _) (by simp [G, allGates])
  have r2 : r (f * G) = _ := h.sum_shifts (allGates A s) (fun i => d i + -e) (.refl _) (by simp [G, f, allGates])
  have h1 := h.right m a ha
  have h2 := h.right G b hb
  have h3 := h.frobenius f m a hf ha
  have h4 := h.frobenius f G b hf hb
  rw [ea] at h1 h3; rw [eG, r1] at h2 h4
  rw [ef]
  refine ⟨⟨by simpa [h.diagonal] using h1, by simpa using h2⟩, le_of_eq_of_le ?_ h3, h4.trans_eq ?_⟩
  · simp only [f, diagonal_mul_diagonal, ← shift_add, h.diagonal]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [neg_add, Real.exp_add]; ring
  · rw [r2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [neg_add, Real.exp_add, neg_neg]; ring

theorem gates_mono {S T : Finset (Gam s)} (H : S ⊆ T) : r (gates A S) ≤ r (gates A T) :=
  h.le id (fun γ => ⟨γ, H γ.2⟩) fun _ _ => rfl

theorem gates_image (γ : Gam s) (S : Finset (Gam s)) : r (gates A (S.image (γ * ·))) ≤ r (gates A S) := by
  refine (h.le_of_cols fun ⟨δ, hδ⟩ => ?_).trans
    (h.left (.of fun _ _ : Unit => term 1 γ 0) (gates A S) fun _ _ => h.orders.gate γ)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hδ
  exact ⟨⟨x, hx⟩, 1, one_mem _, by simp [gates, Matrix.mul_apply]⟩

theorem one_le_rank_gate (γ : Gam s) : 1 ≤ r (.of fun _ _ : Unit => term 1 γ 0) :=
  le_trans (h.one ▸ h.le id id (by simp [Matrix.mul_apply]))
    (h.left (.of fun _ _ : Unit => term 1 γ⁻¹ 0) _ fun _ _ => h.orders.gate _)

theorem row_union (w : Matrix Unit κ (Lam A s)) (w' : Matrix Unit κ' (Lam A s)) (x : Matrix Unit Unit (Lam A s))
    (k k') (H : w () k = x () ()) (H' : w' () k' = x () ()) : r (fromCols w w') + r x ≤ r w + r w' := by
  classical
  let f : Matrix Unit (Unit ⊕ Unit) (Lam A s) := .of fun _ _ => 1
  let a : Matrix (κ ⊕ κ') Unit (Lam A s) :=
    fromRows (.of fun l _ => if l = k then 1 else 0) (.of fun l _ => if l = k' then -1 else 0)
  have h1 := h.frobenius f (fromBlocks w 0 0 w') a (by simp [f]) (by simp [a, ite_mem])
  rw [show fromBlocks w 0 0 w' * a = fromRows x (-x) from Matrix.ext (by simp [a, Matrix.mul_apply, H, H']),
    show f * fromRows x (-x) = 0 from Matrix.ext (by simp [f, Matrix.mul_apply]),
    show f * fromBlocks w 0 0 w' = fromCols w w' from Matrix.ext (by simp [f, Matrix.mul_apply]), h.zero, h.add] at h1
  linarith [h.le (m := x) (m' := fromRows x (-x)) .inl id fun _ _ => rfl]

theorem gates_union {S T : Finset (Gam s)} (γ : Gam s) (hS : γ ∈ S) (hT : γ ∈ T) :
    r (gates A (S ∪ T)) + 1 ≤ r (gates A S) + r (gates A T) := by
  refine (add_le_add (h.le_of_cols fun ⟨δ, hδ⟩ => ?_) (h.one_le_rank_gate γ)).trans
    (h.row_union (gates A S) (gates A T) _ ⟨γ, hS⟩ ⟨γ, hT⟩ rfl rfl)
  rcases Finset.mem_union.1 hδ with H | H
  · exact ⟨.inl ⟨δ, H⟩, 1, one_mem _, by simp [gates]⟩
  · exact ⟨.inr ⟨δ, H⟩, 1, one_mem _, by simp [gates]⟩

end IsRank

variable (A s) in
theorem allGates_le [Fintype s] : ∃ n : ℝ, ∀ {O O' : Subring (Lam A s)} {r : MatFun (Lam A s)} {δ : ℝ},
    IsRank O O' r → (∀ x, r (mergeRow A {x} 0) ≤ 1 + δ) → r (allGates A s) ≤ 1 + n * δ := by
  let P (S : Finset (Gam s)) := ∃ n : ℝ, ∀ {O O' : Subring (Lam A s)} {r : MatFun (Lam A s)} {δ : ℝ},
    IsRank O O' r → (∀ x, r (mergeRow A {x} 0) ≤ 1 + δ) → r (gates A S) ≤ 1 + n * δ
  have union {S T U} (γ) (hS : γ ∈ S) (hT : γ ∈ T) (hU : U ⊆ S ∪ T) : P S → P T → P U :=
    fun ⟨n, a⟩ ⟨n', b⟩ => ⟨n + n', fun h H => by linarith [a h H, b h H, h.gates_union γ hS hT, h.gates_mono hU]⟩
  have image {S} (γ) : P S → P (S.image (γ * ·)) := fun ⟨n, a⟩ => ⟨n, fun h H => (h.gates_image γ S).trans (a h H)⟩
  have mul {γ δ} (a : P {γ, 1}) (b : P {δ, 1}) : P {γ * δ, 1} :=
    union (S := {γ, 1}) (T := {γ * δ, γ}) γ (by simp) (by simp) (by grind) a
      (by simpa only [Finset.image_insert, Finset.image_singleton, mul_one] using image γ b)
  have locs (g g') : P {loc g g', 1} := ⟨0, fun h _ => by
    rw [zero_mul, add_zero, ← h.one]
    refine h.le_of_cols fun ⟨γ, hγ⟩ => ⟨(), term 1 γ 0, ?_, by simp [gates]⟩
    obtain rfl | rfl : γ = loc g g' ∨ γ = 1 := by simpa using hγ
    exacts [h.orders.loc .., one_mem _]⟩
  have swaps (Z) : P {Cost.swap Z, 1} := by
    induction Z using Finset.induction with
    | empty => exact locs 1 1
    | insert x Z hx ih =>
      rw [show insert x Z = symmDiff {x} Z by ext; simp [Finset.mem_symmDiff]; grind, ← swap_mul]
      refine mul ⟨1, fun h H => le_trans (h.le_of_cols fun ⟨γ, hγ⟩ => ?_) (by simpa using H x)⟩ ih
      obtain rfl | rfl : γ = Cost.swap {x} ∨ γ = 1 := by simpa using hγ
      exacts [⟨true, 1, one_mem _, by simp [gates, mergeRow]⟩, ⟨false, 1, one_mem _, by simp [gates, mergeRow]⟩]
  have each (γ : Gam s) : P {γ, 1} := by
    obtain ⟨γ, hγ⟩ := γ
    induction hγ using Subgroup.closure_induction with
    | mem γ h => obtain ⟨g, g', rfl⟩ | ⟨Z, rfl⟩ := h; exacts [locs g g', swaps Z]
    | one => exact locs 1 1
    | mul γ δ h h' a b => exact mul (γ := ⟨γ, h⟩) (δ := ⟨δ, h'⟩) a b
    | inv γ h a =>
      have := image (⟨γ, h⟩ : Gam s)⁻¹ a
      rwa [Finset.image_insert, Finset.image_singleton, mul_one, inv_mul_cancel, Finset.pair_comm] at this
  have all (S) : P (insert 1 S) := by
    induction S using Finset.induction with
    | empty => simpa using each 1
    | insert γ S _ ih => exact union 1 (by simp) (by simp) (by grind) (each γ) ih
  exact (all .univ).imp fun n a _ _ r _ h H =>
    (h.le (m' := gates A (insert 1 .univ)) id (fun γ => ⟨γ, by simp⟩) fun _ _ => rfl).trans (a h H)

end GaussianFoundations.Cube.CubeVolumes
end
end

-- Cube/RankSpaces/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Cube.Space
open Matrix
variable {Λ : Type} [Ring Λ] {ι ι' κ κ' μ μ' Ω : Type}

section Act
variable {V : Type} [AddCommGroup V] [Module Λ V] [Fintype κ] [Fintype κ']

def act (m : Matrix ι κ Λ) : (κ → V) →+ (ι → V) where
  toFun x i := ∑ k, m i k • x k
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [Finset.sum_add_distrib]

theorem act_apply (m : Matrix ι κ Λ) (x : κ → V) (i : ι) : act m x i = ∑ k, m i k • x k := rfl

@[simp] theorem act_mul (m : Matrix ι κ Λ) (a : Matrix κ κ' Λ) (x : κ' → V) : act (m * a) x = act m (act a x) := by
  ext; simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm
@[simp] theorem act_one [DecidableEq κ] (x : κ → V) : act (1 : Matrix κ κ Λ) x = x := by
  ext; simp [act_apply, Matrix.one_apply]
@[simp] theorem act_zero (x : κ → V) : act (0 : Matrix ι κ Λ) x = 0 := by ext; simp [act_apply]
@[simp] theorem act_add (m n : Matrix ι κ Λ) (x : κ → V) : act (m + n) x = act m x + act n x := by
  ext; simp [act_apply, add_smul, Finset.sum_add_distrib]
@[simp] theorem act_smul (z : Λ) (m : Matrix ι κ Λ) (x : κ → V) : act (z • m) x = z • act m x := by
  ext; simp [act_apply, mul_smul, Finset.smul_sum]
theorem act_central {z : Λ} (h : ∀ x, z * x = x * z) (m : Matrix ι κ Λ) (x : κ → V) : act m (z • x) = z • act m x := by
  ext; simp [act_apply, smul_smul, Finset.smul_sum, h]
@[simp] theorem act_fromRows (m : Matrix ι κ Λ) (n : Matrix ι' κ Λ) (x : κ → V) :
    act (fromRows m n) x = Sum.elim (act m x) (act n x) := by ext (i | i) <;> rfl
@[simp] theorem act_fromCols (m : Matrix ι κ Λ) (n : Matrix ι κ' Λ) (x : κ ⊕ κ' → V) :
    act (fromCols m n) x = act m (x ∘ .inl) + act n (x ∘ .inr) := by ext; simp [act_apply]
@[simp] theorem act_fromBlocks (a : Matrix ι κ Λ) (b : Matrix ι κ' Λ) (c : Matrix ι' κ Λ) (d : Matrix ι' κ' Λ) (x : κ ⊕ κ' → V) :
    act (fromBlocks a b c d) x = Sum.elim (act a (x ∘ .inl) + act b (x ∘ .inr)) (act c (x ∘ .inl) + act d (x ∘ .inr)) := by
  ext (i | i) <;> simp [act_apply]

@[simp] theorem map_act_one [DecidableEq κ] (X : AddSubgroup (κ → V)) : X.map (act (1 : Matrix κ κ Λ)) = X := by ext; simp
@[simp] theorem comap_act_one [DecidableEq κ] (X : AddSubgroup (κ → V)) : X.comap (act (1 : Matrix κ κ Λ)) = X := by ext; simp

@[simp] theorem elim_eq_zero {x : ι → V} {y : ι' → V} : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by simp [funext_iff]

def directSumSubgroup (X : AddSubgroup (ι → V)) (Y : AddSubgroup (ι' → V)) : AddSubgroup (ι ⊕ ι' → V) :=
  { carrier := {x | x ∘ .inl ∈ X ∧ x ∘ .inr ∈ Y}
    zero_mem' := ⟨X.zero_mem, Y.zero_mem⟩, add_mem' h h' := ⟨X.add_mem h.1 h'.1, Y.add_mem h.2 h'.2⟩
    neg_mem' h := ⟨X.neg_mem h.1, Y.neg_mem h.2⟩ }

@[simp] theorem mem_directSumSubgroup {X : AddSubgroup (ι → V)} {Y : AddSubgroup (ι' → V)} {x} :
    x ∈ directSumSubgroup X Y ↔ x ∘ .inl ∈ X ∧ x ∘ .inr ∈ Y := .rfl

end Act

def Univ (Λ : Type) [Ring Λ] : Type := ∀ N : Σ n, Submodule Λ (Fin n → Λ), (Fin N.1 → Λ) ⧸ N.2

instance : AddCommGroup (Univ Λ) := Pi.addCommGroup
instance : Module Λ (Univ Λ) := Pi.module ..

structure Order (Λ : Type) [Ring Λ] where
  O : Subring Λ
  Z : Submonoid Λ
  mem : ∀ z ∈ Z, z ∈ O
  comm : ∀ z ∈ Z, ∀ x, z * x = x * z

namespace Order
variable (o : Order Λ)

def unit : AddSubgroup (Univ Λ) :=
  { carrier := {x | ∀ N, ∃ a : Fin N.1 → Λ, (∀ i, a i ∈ o.O) ∧ N.2.mkQ a = x N}
    zero_mem' N := ⟨0, fun _ => zero_mem _, rfl⟩, add_mem' h h' N := by
      obtain ⟨a, ha, e⟩ := h N; obtain ⟨b, hb, e'⟩ := h' N
      exact ⟨a + b, fun i => add_mem (ha i) (hb i), by rw [map_add, e, e']; rfl⟩
    neg_mem' h N := by
      obtain ⟨a, ha, e⟩ := h N
      exact ⟨-a, fun i => neg_mem (ha i), by rw [map_neg, e]; rfl⟩ }

theorem smul_mem {c : Λ} (hc : c ∈ o.O) {x : Univ Λ} (h : x ∈ o.unit) : c • x ∈ o.unit := fun N => by
  obtain ⟨a, ha, e⟩ := h N
  exact ⟨c • a, fun i => mul_mem hc (ha i), by rw [map_smul, e]; rfl⟩

variable [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype μ']

theorem generic (s : Matrix μ κ Λ) : ∃ x : κ → Univ Λ, (∀ k, x k ∈ o.unit) ∧ act s x = 0 ∧
    ∀ {ι κ' : Type} [Fintype κ'] (q : Matrix ι κ Λ) (q' : Matrix ι κ' Λ) (y : κ' → Univ Λ), (∀ k, y k ∈ o.unit) →
      act q x = act q' y → ∃ (a : Matrix κ' κ Λ) (b : Matrix ι μ Λ), (∀ i j, a i j ∈ o.O) ∧ q = q' * a + b * s := by
  classical
  let e : (κ → Λ) ≃ₗ[Λ] (Fin (Fintype.card κ) → Λ) := LinearEquiv.funCongrLeft Λ Λ (Fintype.equivFin κ).symm
  let N : Σ n, Submodule Λ (Fin n → Λ) := ⟨_, (Submodule.span Λ (Set.range fun m => s m)).map e.toLinearMap⟩
  let T : (κ → Λ) →ₗ[Λ] Univ Λ :=
    LinearMap.single Λ (fun N : Σ n, Submodule Λ (Fin n → Λ) => (Fin N.1 → Λ) ⧸ N.2) N ∘ₗ N.2.mkQ ∘ₗ e.toLinearMap
  let P : Univ Λ →ₗ[Λ] (Fin N.1 → Λ) ⧸ N.2 := LinearMap.proj N
  let Q : (κ → Λ) →ₗ[Λ] (Fin N.1 → Λ) ⧸ N.2 := N.2.mkQ ∘ₗ e.toLinearMap
  have hP c : P (T c) = Q c := Pi.single_eq_same (M := fun N : Σ n, Submodule Λ (Fin n → Λ) => (Fin N.1 → Λ) ⧸ N.2) N _
  have hT c N' (h : N' ≠ N) : T c N' = 0 :=
    Pi.single_eq_of_ne (M := fun N : Σ n, Submodule Λ (Fin n → Λ) => (Fin N.1 → Λ) ⧸ N.2) h _
  have hQ c : Q c = 0 ↔ c ∈ Submodule.span Λ (Set.range fun m => s m) :=
    (Submodule.Quotient.mk_eq_zero _).trans (by simp [N, Submodule.mem_map_equiv])
  have hx {ι : Type} (q : Matrix ι κ Λ) i : act q (fun k => T (Pi.single k 1)) i = T (q i) := by
    simp only [act_apply, ← map_smul, ← map_sum]; congr 1; ext; simp [Pi.single_apply]
  refine ⟨fun k => T (Pi.single k 1), fun k N' => ?_, funext fun m => ?_, fun q q' y hy h => ?_⟩
  · obtain rfl | h := eq_or_ne N' N
    · refine ⟨e (Pi.single k 1), fun i => ?_, (hP _).symm⟩
      change (Pi.single k 1 : κ → Λ) _ ∈ _
      rw [Pi.single_apply]; split <;> simp
    · exact ⟨0, fun _ => zero_mem _, (hT _ _ h).symm⟩
  · rw [hx]; funext N'
    obtain rfl | h := eq_or_ne N' N
    · exact (hP _).trans ((hQ _).2 (Submodule.subset_span ⟨m, rfl⟩))
    · exact hT _ _ h
  have ha k : ∃ a : κ → Λ, (∀ i, a i ∈ o.O) ∧ Q a = P (y k) := by
    obtain ⟨a, ha, h⟩ := hy k N
    exact ⟨e.symm a, fun i => ha _, Eq.trans (congrArg N.2.mkQ (e.apply_symm_apply a)) h⟩
  choose a ha ea using ha
  have hb i : Q (q i - ∑ k, q' i k • a k) = 0 := by
    rw [map_sub, ← hP, ← hx, h]; simp [act_apply, ea]
  simp only [hQ, Submodule.mem_span_range_iff_exists_fun] at hb
  choose b hb using hb
  refine ⟨.of a, .of b, ha, Matrix.ext fun i k => ?_⟩
  have := congrFun (hb i) k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this
  simp [Matrix.mul_apply, this]

def cut (p : Matrix ι κ Λ) (s : Matrix μ κ Λ) : AddSubgroup (ι → Univ Λ) :=
  (AddSubgroup.pi .univ (fun _ => o.unit) ⊓ (act s).ker).map (act p)

def span (m : Matrix ι κ Λ) : AddSubgroup (ι → Univ Λ) := o.cut m (0 : Matrix Empty κ Λ)

def Thick (X : AddSubgroup (ι → Univ Λ)) : Prop := ∃ z ∈ o.Z, ∀ y : ι → Univ Λ, (∀ i, y i ∈ o.unit) → z • y ∈ X

def Open (m : Matrix ι κ Λ) : Prop := o.Thick (o.span m)

variable {o} {p m : Matrix ι κ Λ} {s : Matrix μ κ Λ} {p' : Matrix ι' κ' Λ} {s' : Matrix μ' κ' Λ}
  {X X' : AddSubgroup (ι → Univ Λ)} {Y : AddSubgroup (ι' → Univ Λ)}

theorem mem_cut {y} : y ∈ o.cut p s ↔ ∃ x : κ → Univ Λ, (∀ k, x k ∈ o.unit) ∧ act s x = 0 ∧ act p x = y := by
  simp [cut, AddSubgroup.mem_pi, and_assoc]

theorem mem_span {y} : y ∈ o.span m ↔ ∃ x : κ → Univ Λ, (∀ k, x k ∈ o.unit) ∧ act m x = y := by simp [span, mem_cut]

theorem directSum_cut_eq_cut_fromBlocks : directSumSubgroup (o.cut p s) (o.cut p' s') = o.cut (fromBlocks p 0 0 p') (fromBlocks s 0 0 s') := by
  ext y; simp only [mem_directSumSubgroup, mem_cut]; constructor
  · rintro ⟨⟨x, h⟩, x', h'⟩; exact ⟨Sum.elim x x', by simp [h, h']⟩
  · rintro ⟨x, h, e, rfl⟩; simp at e; exact ⟨⟨x ∘ .inl, by simp [h, e]⟩, x ∘ .inr, by simp [h, e]⟩

theorem cut_map [Fintype ι] (f : Matrix ι' ι Λ) : (o.cut p s).map (act f) = o.cut (f * p) s := by
  rw [cut, cut, AddSubgroup.map_map]; congr 1; exact AddMonoidHom.ext fun x => by simp

theorem cut_push [Fintype ι] (f : Matrix ι' ι Λ) :
    (o.cut p s).map (act f) ⊔ o.cut p' s' = o.cut (fromCols (f * p) p') (fromBlocks s 0 0 s') := by
  ext y; simp only [cut_map, AddSubgroup.mem_sup, mem_cut]; constructor
  · rintro ⟨_, ⟨x, h, e, rfl⟩, _, ⟨x', h', e', rfl⟩, rfl⟩; exact ⟨Sum.elim x x', by simp [h, h', e, e']⟩
  · rintro ⟨x, h, e, rfl⟩; simp at e
    exact ⟨_, ⟨x ∘ .inl, fun _ => h _, e.1, rfl⟩, _, ⟨x ∘ .inr, fun _ => h _, e.2, rfl⟩, by simp⟩

theorem cut_pull [Fintype ι] [Fintype ι'] (f : Matrix ι' ι Λ) : o.cut p s ⊓ (o.cut p' s').comap (act f) =
    o.cut (fromCols p 0) (fromRows (fromCols (f * p) p') (fromBlocks s 0 0 s')) := by
  ext y; simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, mem_cut]; constructor
  · rintro ⟨⟨x, h⟩, x', h'⟩; exact ⟨Sum.elim x (-x'), by simp [h, h']⟩
  · rintro ⟨x, h, e, rfl⟩; simp at e
    exact ⟨⟨x ∘ .inl, by simp [h, e]⟩, -(x ∘ .inr), by simp [h, e, neg_eq_of_add_eq_zero_left e.1]⟩

theorem Thick.mono (h : o.Thick X) (l : X ≤ X') : o.Thick X' := h.imp fun _ h => ⟨h.1, fun y hy => l (h.2 y hy)⟩

theorem Thick.both (h : o.Thick X) (h' : o.Thick Y) : ∃ z ∈ o.Z, (∀ y : ι → Univ Λ, (∀ i, y i ∈ o.unit) → z • y ∈ X) ∧
    ∀ y : ι' → Univ Λ, (∀ i, y i ∈ o.unit) → z • y ∈ Y := by
  obtain ⟨z, hz, h⟩ := h; obtain ⟨z', hz', h'⟩ := h'
  refine ⟨z * z', mul_mem hz hz', fun y hy => ?_, fun y hy => ?_⟩
  · rw [mul_smul]; exact h _ fun i => o.smul_mem (o.mem _ hz') (hy i)
  · rw [o.comm z hz, mul_smul]; exact h' _ fun i => o.smul_mem (o.mem _ hz) (hy i)

theorem Thick.inf (h : o.Thick X) (h' : o.Thick X') : o.Thick (X ⊓ X') :=
  (h.both h').imp fun _ h => ⟨h.1, fun y hy => ⟨h.2.1 y hy, h.2.2 y hy⟩⟩

theorem Thick.thick_directSum (h : o.Thick X) (h' : o.Thick Y) : o.Thick (directSumSubgroup X Y) :=
  (h.both h').imp fun _ h => ⟨h.1, fun y hy => ⟨h.2.1 (y ∘ .inl) fun _ => hy _, h.2.2 (y ∘ .inr) fun _ => hy _⟩⟩

theorem Thick.comap [Fintype ι] (h : o.Thick Y) {f : Matrix ι' ι Λ} (hf : ∃ z ∈ o.Z, ∀ i j, z * f i j ∈ o.O) :
    o.Thick (Y.comap (act f)) := by
  obtain ⟨z, hz, h⟩ := h; obtain ⟨z', hz', hf⟩ := hf
  refine ⟨z * z', mul_mem hz hz', fun y hy => ?_⟩
  rw [AddSubgroup.mem_comap, act_central (o.comm _ (mul_mem hz hz')), mul_smul, ← act_smul]
  exact h _ fun i => sum_mem fun k _ => o.smul_mem (hf i k) (hy k)

theorem open_iff [Fintype ι] [DecidableEq ι] :
    o.Open m ↔ ∃ z ∈ o.Z, ∃ a : Matrix κ ι Λ, (∀ i j, a i j ∈ o.O) ∧ m * a = z • 1 := by
  refine exists_congr fun z => and_congr_right fun hz => ⟨fun h => ?_, fun ⟨a, ha, e⟩ y hy => ?_⟩
  · obtain ⟨x, hx, -, g⟩ := o.generic (0 : Matrix Empty ι Λ)
    obtain ⟨y, hy, e⟩ := mem_span.1 (h x hx)
    obtain ⟨a, b, ha, e⟩ := g (z • 1) m y hy (by simp [e])
    exact ⟨a, ha, by simp [e]⟩
  · exact mem_span.2 ⟨act a y, fun i => sum_mem fun k _ => o.smul_mem (ha i k) (hy k), by rw [← act_mul, e]; simp⟩

theorem Open.diag (h : o.Open s) (h' : o.Open s') : o.Open (fromBlocks s 0 0 s') :=
  (Thick.thick_directSum h h').mono fun y hy => by
    simp only [mem_directSumSubgroup, mem_span] at hy ⊢
    obtain ⟨⟨x, h⟩, x', h'⟩ := hy; exact ⟨Sum.elim x x', by simp [h, h']⟩

theorem open_empty : o.Open (0 : Matrix Empty κ Λ) := ⟨1, one_mem _, fun y _ => by rw [Subsingleton.elim (_ • y) 0]; exact zero_mem _⟩

end Order
end GaussianFoundations.Cube.Space
end
end

-- Cube/RankSpaces/DefinableLattices.lean
section
noncomputable section
namespace GaussianFoundations.Cube.Space
end GaussianFoundations.Cube.Space
section
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.Space
open Matrix Space.Order
variable {Λ : Type} [Ring Λ] {ι ι' κ κ' μ μ' Ω : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype μ']

namespace GaussianFoundations.Cube.Space.Order
end GaussianFoundations.Cube.Space.Order
section
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.Space GaussianFoundations.Cube.Space.Order
variable {o : Order Λ} {p m : Matrix ι κ Λ} {s : Matrix μ κ Λ} {p' : Matrix ι' κ' Λ} {s' : Matrix μ' κ' Λ}

theorem GaussianFoundations.Cube.Space.Order.open_rows : o.Open (fromRows p s) ↔ o.Thick (o.cut p s) ∧ o.Thick (o.cut s p) := by
  refine ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, hz, fun y hy => ?_⟩, z, hz, fun y hy => ?_⟩, fun h => (h.1.thick_directSum h.2).mono fun y hy => ?_⟩
  · obtain ⟨x, hx, e⟩ := mem_span.1 (h (Sum.elim y 0) (by simp [hy]))
    exact mem_cut.2 ⟨x, hx, by simpa [funext_iff, and_comm] using e⟩
  · obtain ⟨x, hx, e⟩ := mem_span.1 (h (Sum.elim 0 y) (by simp [hy]))
    exact mem_cut.2 ⟨x, hx, by simpa [funext_iff] using e⟩
  · simp only [mem_directSumSubgroup, mem_cut] at hy
    obtain ⟨⟨x, h⟩, x', h'⟩ := hy
    exact mem_span.2 ⟨x + x', fun k => add_mem (h.1 k) (h'.1 k), by rw [act_fromRows]; simp [h, h']⟩

theorem GaussianFoundations.Cube.Space.Order.Thick.open (h : o.Thick (o.cut s p)) : o.Open s :=
  h.mono fun _ hy => mem_span.2 ((mem_cut.1 hy).imp fun _ h => ⟨h.1, h.2.2⟩)

theorem GaussianFoundations.Cube.Space.Order.Open.of_mul {a : Matrix κ κ' Λ} (ha : ∀ i j, a i j ∈ o.O) (h : o.Open (m * a)) : o.Open m :=
  Thick.mono h fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_span.1 hy
    exact mem_span.2 ⟨act a x, fun i => sum_mem fun k _ => o.smul_mem (ha i k) (hx k), by simp⟩

theorem GaussianFoundations.Cube.Space.Order.Open.reindex (h : o.Open m) (e : ι' ≃ ι) (e' : κ' ≃ κ) : o.Open (m.submatrix e e') := by
  obtain ⟨z, hz, h⟩ := h
  refine ⟨z, hz, fun y hy => ?_⟩
  obtain ⟨x, hx, h⟩ := mem_span.1 (h (y ∘ e.symm) fun _ => hy _)
  exact mem_span.2 ⟨x ∘ e', fun _ => hx _, funext fun i => by simpa [act_apply, ← e'.sum_comp] using congrFun h (e i)⟩

theorem GaussianFoundations.Cube.Space.Order.thick_push (h : o.Thick (o.cut s p)) (h' : o.Thick (o.cut s' p')) (f : Matrix ι' ι Λ) :
    o.Thick (o.cut (fromBlocks s 0 0 s') (fromCols (f * p) p')) :=
  (h.thick_directSum h').mono fun y hy => by
    simp only [mem_directSumSubgroup, mem_cut] at hy ⊢
    obtain ⟨⟨x, h⟩, x', h'⟩ := hy; exact ⟨Sum.elim x x', by simp [h, h']⟩

theorem GaussianFoundations.Cube.Space.Order.thick_pull (h : o.Thick (o.cut s p)) (h' : o.Thick (o.cut s' p')) (t : o.Thick (o.cut p' s')) (f : Matrix ι' ι Λ) :
    o.Thick (o.cut (fromRows (fromCols (f * p) p') (fromBlocks s 0 0 s')) (fromCols p 0)) :=
  (t.thick_directSum (h.thick_directSum h')).mono fun y hy => by
    simp only [mem_directSumSubgroup, mem_cut] at hy ⊢
    obtain ⟨⟨w, g⟩, ⟨x, h⟩, x', h'⟩ := hy
    exact ⟨Sum.elim x (w + x'), by simp [h, h', g, add_mem]⟩

end

def GaussianFoundations.Cube.Space.Def (o : Ω → Order Λ) (S : Subring Λ) (X : Ω → AddSubgroup (ι → Univ Λ)) : Prop :=
  ∃ (μ κ : Type) (_ : Fintype μ) (_ : Fintype κ) (p : Matrix ι κ Λ) (s : Matrix μ κ Λ),
    (∀ i j, p i j ∈ S) ∧ (∀ i j, s i j ∈ S) ∧ ∀ ω, (o ω).Thick ((o ω).cut s p) ∧ X ω = (o ω).cut p s

namespace GaussianFoundations.Cube.Space.Def
end GaussianFoundations.Cube.Space.Def
section
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.Space GaussianFoundations.Cube.Space.Def
variable {o : Ω → Order Λ} {S : Subring Λ} {X X' : Ω → AddSubgroup (ι → Univ Λ)} {Y : Ω → AddSubgroup (ι' → Univ Λ)}
  {f : Matrix ι' ι Λ}

theorem GaussianFoundations.Cube.Space.Def.span (hf : ∀ i j, f i j ∈ S) : Def o S fun ω => (o ω).span f :=
  ⟨Empty, ι, inferInstance, inferInstance, f, 0, hf, by simp, fun ω =>
    ⟨⟨1, one_mem _, fun y _ => by rw [Subsingleton.elim (_ • y) 0]; exact zero_mem _⟩, rfl⟩⟩

theorem GaussianFoundations.Cube.Space.Def.bot : Def o S fun _ => (⊥ : AddSubgroup (ι → Univ Λ)) := by
  convert span (o := o) (S := S) (f := (0 : Matrix ι Empty Λ)) (by simp); ext; simp [mem_span, eq_comm]

theorem GaussianFoundations.Cube.Space.Def.push (h : Def o S X) (h' : Def o S Y) (hf : ∀ i j, f i j ∈ S) : Def o S fun ω => (X ω).map (act f) ⊔ Y ω := by
  obtain ⟨μ, κ, _, _, p, s, hp, hs, h⟩ := h; obtain ⟨μ', κ', _, _, p', s', hp', hs', h'⟩ := h'
  have : ∀ i j, (f * p) i j ∈ S := fun i j => sum_mem fun k _ => mul_mem (hf _ _) (hp _ _)
  exact ⟨_, _, inferInstance, inferInstance, fromCols (f * p) p', fromBlocks s 0 0 s', by simp [this, hp'], by simp [hs, hs'],
    fun ω => ⟨thick_push (h ω).1 (h' ω).1 f, by rw [← cut_push, ← (h ω).2, ← (h' ω).2]⟩⟩

theorem GaussianFoundations.Cube.Space.Def.pull (h : Def o S X) (h' : Def o S Y) (t : ∀ ω, (o ω).Thick (Y ω)) (hf : ∀ i j, f i j ∈ S) :
    Def o S fun ω => X ω ⊓ (Y ω).comap (act f) := by
  obtain ⟨μ, κ, _, _, p, s, hp, hs, h⟩ := h; obtain ⟨μ', κ', _, _, p', s', hp', hs', h'⟩ := h'
  have : ∀ i j, (f * p) i j ∈ S := fun i j => sum_mem fun k _ => mul_mem (hf _ _) (hp _ _)
  exact ⟨_, _, inferInstance, inferInstance, fromCols p 0, fromRows (fromCols (f * p) p') (fromBlocks s 0 0 s'), by simp [hp],
    by simp [this, hp', hs, hs'],
    fun ω => ⟨thick_pull (h ω).1 (h' ω).1 ((h' ω).2 ▸ t ω) f, by rw [← cut_pull, ← (h ω).2, ← (h' ω).2]⟩⟩

theorem GaussianFoundations.Cube.Space.Def.one_mem [DecidableEq ι] (i j : ι) : (1 : Matrix ι ι Λ) i j ∈ S := by rw [Matrix.one_apply]; split <;> simp

theorem GaussianFoundations.Cube.Space.Def.map (h : Def o S X) (hf : ∀ i j, f i j ∈ S) : Def o S fun ω => (X ω).map (act f) := by simpa using h.push bot hf
theorem GaussianFoundations.Cube.Space.Def.sup (h : Def o S X) (h' : Def o S X') : Def o S fun ω => X ω ⊔ X' ω := by classical simpa using h.push h' one_mem
theorem GaussianFoundations.Cube.Space.Def.inf (h : Def o S X) (h' : Def o S X') (t : ∀ ω, (o ω).Thick (X' ω)) : Def o S fun ω => X ω ⊓ X' ω := by
  classical simpa using h.pull h' t one_mem

theorem GaussianFoundations.Cube.Space.Def.finsetSup {α : Type*} (t : Finset α) {X : α → Ω → AddSubgroup (ι → Univ Λ)} (h : ∀ a, Def o S (X a)) :
    Def o S fun ω => t.sup fun a => X a ω := by
  induction t using Finset.cons_induction with
  | empty => exact bot
  | cons a t _ ih => simpa using (h a).sup ih

theorem GaussianFoundations.Cube.Space.Def.one (h : Def o S X) (ω : Ω) : Def (fun _ : Unit => o ω) ⊤ fun _ => X ω := by
  obtain ⟨μ, κ, i, j, p, s, -, -, h⟩ := h; exact ⟨μ, κ, i, j, p, s, by simp, by simp, fun _ => h ω⟩

end

structure GaussianFoundations.Cube.Space.Order.IsLat (o : Order Λ) (X : AddSubgroup (ι → Univ Λ)) : Prop where
  df : Def (fun _ : Unit => o) ⊤ fun _ => X
  thick : o.Thick X

namespace GaussianFoundations.Cube.Space.Order.IsLat
end GaussianFoundations.Cube.Space.Order.IsLat
section
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.Space GaussianFoundations.Cube.Space.Order GaussianFoundations.Cube.Space.Order.IsLat
variable {o : Order Λ} {X X' : AddSubgroup (ι → Univ Λ)} {Y : AddSubgroup (ι' → Univ Λ)} {f : Matrix ι' ι Λ}

theorem GaussianFoundations.Cube.Space.Order.IsLat.span (h : o.Open f) : o.IsLat (o.span f) := ⟨.span (by simp), h⟩
theorem GaussianFoundations.Cube.Space.Order.IsLat.push (h : o.IsLat X) (h' : o.IsLat Y) (f : Matrix ι' ι Λ) : o.IsLat (X.map (act f) ⊔ Y) :=
  ⟨h.df.push h'.df (by simp), h'.thick.mono le_sup_right⟩
theorem GaussianFoundations.Cube.Space.Order.IsLat.pull (h : o.IsLat X) (h' : o.IsLat Y) (hf : ∃ z ∈ o.Z, ∀ i j, z * f i j ∈ o.O) : o.IsLat (X ⊓ Y.comap (act f)) :=
  ⟨h.df.pull h'.df (fun _ => h'.thick) (by simp), h.thick.inf (h'.thick.comap hf)⟩
theorem GaussianFoundations.Cube.Space.Order.IsLat.sup (h : o.IsLat X) (h' : o.IsLat X') : o.IsLat (X ⊔ X') := ⟨h.df.sup h'.df, h'.thick.mono le_sup_right⟩
theorem GaussianFoundations.Cube.Space.Order.IsLat.inf (h : o.IsLat X) (h' : o.IsLat X') : o.IsLat (X ⊓ X') := ⟨h.df.inf h'.df fun _ => h'.thick, h.thick.inf h'.thick⟩

theorem GaussianFoundations.Cube.Space.Order.IsLat.isLat_directSum (h : o.IsLat X) (h' : o.IsLat Y) : o.IsLat (directSumSubgroup X Y) := by
  classical
  refine ⟨?_, h.thick.thick_directSum h'.thick⟩
  convert (h.df.map (f := fromRows (1 : Matrix ι ι Λ) (0 : Matrix ι' ι Λ)) (by simp)).sup
    (h'.df.map (f := fromRows (0 : Matrix ι ι' Λ) (1 : Matrix ι' ι' Λ)) (by simp))
  ext x; simp only [mem_directSumSubgroup, AddSubgroup.mem_sup, AddSubgroup.mem_map]; constructor
  · exact fun h => ⟨_, ⟨_, h.1, rfl⟩, _, ⟨_, h.2, rfl⟩, by ext (i | i) <;> simp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; simpa [Function.comp_def] using ⟨hx, hy⟩

theorem GaussianFoundations.Cube.Space.Order.IsLat.form (h : o.IsLat X) : ∃ (μ κ : Type) (_ : Fintype μ) (_ : Fintype κ) (p : Matrix ι κ Λ) (s : Matrix μ κ Λ),
    o.Open (fromRows p s) ∧ X = o.cut p s := by
  obtain ⟨μ, κ, i, j, p, s, -, -, g⟩ := h.df
  have e : X = _ := (g ()).2
  exact ⟨μ, κ, i, j, p, s, open_rows.2 ⟨e ▸ h.thick, (g ()).1⟩, e⟩

end

structure GaussianFoundations.Cube.Space.Measure (o : Order Λ) where
  fn ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] : Matrix ι κ Λ → ℝ
  right {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ Λ) (a : Matrix κ κ' Λ) :
    (∀ i j, a i j ∈ o.O) → o.Open m → o.Open (m * a) → fn (m * a) ≤ fn m
  perm {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (m : Matrix ι κ Λ) (e : ι' ≃ ι) :
    o.Open m → o.Open (m.submatrix e id) → fn (m.submatrix e id) ≤ fn m
  shear {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ] (m : Matrix ι κ Λ) (n : Matrix μ κ Λ) (b : Matrix ι μ Λ) :
    o.Open (fromRows m n) → o.Open (fromRows (m + b * n) n) → fn (fromRows (m + b * n) n) ≤ fn (fromRows m n)
  tri {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ Λ) (x : Matrix ι κ' Λ)
    (b : Matrix ι' κ' Λ) : o.Open a → o.Open b → o.Open (fromBlocks a x 0 b) → fn a + fn b ≤ fn (fromBlocks a x 0 b)
  add {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ Λ) (b : Matrix ι' κ' Λ) :
    o.Open a → o.Open b → fn (fromBlocks a 0 0 b) = fn a + fn b

namespace GaussianFoundations.Cube.Space.Measure
end GaussianFoundations.Cube.Space.Measure
section
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.Space GaussianFoundations.Cube.Space.Measure
variable {o : Order Λ} (v : Measure o) {p m : Matrix ι κ Λ} {s : Matrix μ κ Λ} {s' : Matrix μ' κ' Λ}

theorem GaussianFoundations.Cube.Space.Measure.congr {m' : Matrix ι' κ' Λ} (h : o.Open m) (e : ι' ≃ ι) (e' : κ' ≃ κ) (he : ∀ i k, m' i k = m (e i) (e' k)) :
    o.Open m' ∧ v.fn m' = v.fn m := by
  classical
  have key {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {m : Matrix ι κ Λ} (h : o.Open m)
      (e : ι' ≃ ι) (e' : κ' ≃ κ) : v.fn (m.submatrix e e') ≤ v.fn m := by
    have h1 := v.perm m e h (h.reindex e (.refl _))
    have h2 := v.right (m.submatrix e id) ((1 : Matrix κ κ Λ).submatrix id e') (fun i j => Def.one_mem i (e' j)) (h.reindex e (.refl _))
    rw [show m.submatrix e id * (1 : Matrix κ κ Λ).submatrix id e' = m.submatrix e e' by ext; simp [Matrix.mul_apply, Matrix.one_apply]] at h2
    exact (h2 (h.reindex e e')).trans h1
  obtain rfl : m' = m.submatrix e e' := Matrix.ext he
  exact ⟨h.reindex e e', (key h e e').antisymm (by simpa using key (h.reindex e e') e.symm e'.symm)⟩

theorem GaussianFoundations.Cube.Space.Measure.split {a : Matrix ι κ Λ} {b : Matrix ι' κ' Λ} {x : Matrix ι κ' Λ} (ha : o.Open a) (hb : o.Open b)
    (h : o.Open (fromBlocks a x 0 b)) (u : Matrix κ κ' Λ) (w : Matrix ι ι' Λ) (hu : ∀ i j, u i j ∈ o.O) (e : x = a * u + w * b) :
    v.fn (fromBlocks a x 0 b) = v.fn a + v.fn b := by
  classical
  refine le_antisymm ?_ (v.tri a x b ha hb h)
  have o1 : o.Open (fromBlocks a (a * u) 0 b) :=
    .of_mul (a := fromBlocks (1 : Matrix κ κ Λ) (-u) 0 1) (by simp [Def.one_mem, hu]) (by simpa [fromBlocks_multiply] using ha.diag hb)
  have h1 := v.right (fromBlocks a 0 0 b) (fromBlocks (1 : Matrix κ κ Λ) u 0 1) (by simp [Def.one_mem, hu]) (ha.diag hb)
  have h2 := v.shear (fromCols a (a * u)) (fromCols 0 b) w
  rw [show fromCols a (a * u) + w * fromCols 0 b = fromCols a x by ext i (k | k) <;> simp [e, Matrix.mul_apply]] at h2
  simp only [fromRows_fromCols_eq_fromBlocks] at h2
  simp [fromBlocks_multiply, v.add a b ha hb] at h1
  exact (h2 o1 h).trans (h1 o1)

theorem GaussianFoundations.Cube.Space.Measure.form_mono {p' : Matrix ι κ' Λ} (h : o.Open (fromRows p s)) (h' : o.Open (fromRows p' s')) (l : o.cut p s ≤ o.cut p' s') :
    v.fn (fromRows p s) - v.fn s ≤ v.fn (fromRows p' s') - v.fn s' := by
  obtain ⟨x, hx, e, g⟩ := o.generic s
  obtain ⟨y, hy, e1, e2⟩ := mem_cut.1 (l (mem_cut.2 ⟨x, hx, e, rfl⟩))
  obtain ⟨a, b, ha, e⟩ := g (fromRows p 0) (fromRows p' s') y hy (by simp [e1, e2])
  have o3 : o.Open (fromBlocks (fromRows p' s') (fromRows p 0) 0 s) := (Thick.thick_directSum h' (open_rows.1 h).2).mono fun y hy => by
    obtain ⟨x, h, e⟩ := mem_span.1 hy.1; obtain ⟨x', h'⟩ := mem_cut.1 hy.2
    exact mem_span.2 ⟨Sum.elim x x', by simp [h, h'], by rw [act_fromBlocks, Sum.elim_comp_inl, e]; simp [h']⟩
  obtain ⟨o4, e4⟩ := v.congr (m' := fromBlocks (fromRows p s) (fromRows p' 0) 0 s') o3
    ((Equiv.sumAssoc ..).trans <| ((Equiv.refl _).sumCongr (.sumComm ..)).trans (Equiv.sumAssoc ..).symm) (.sumComm ..)
    (by rintro ((i | i) | i) (k | k) <;> rfl)
  linarith [v.split h' (open_rows.1 h).2.open o3 a b ha e, v.tri _ _ _ h (open_rows.1 h').2.open o4]

def GaussianFoundations.Cube.Space.Measure.vol (X : AddSubgroup (ι → Univ Λ)) : ℝ :=
  sSup {r | ∃ (μ κ : Type) (_ : Fintype μ) (_ : Fintype κ) (p : Matrix ι κ Λ) (s : Matrix μ κ Λ),
    o.Open (fromRows p s) ∧ X = o.cut p s ∧ r = v.fn (fromRows p s) - v.fn s}

theorem GaussianFoundations.Cube.Space.Measure.vol_cut (h : o.Open (fromRows p s)) : v.vol (o.cut p s) = v.fn (fromRows p s) - v.fn s := by
  unfold vol; apply IsGreatest.csSup_eq; constructor
  · exact ⟨μ, κ, inferInstance, inferInstance, p, s, h, rfl, rfl⟩
  · rintro _ ⟨μ', κ', _, _, p', s', h', e, rfl⟩; exact v.form_mono h' h e.ge

variable {X X' : AddSubgroup (ι → Univ Λ)} {Y : AddSubgroup (ι' → Univ Λ)}

theorem GaussianFoundations.Cube.Space.Measure.vol_mono (hX : o.IsLat X) (hY : o.IsLat X') (l : X ≤ X') : v.vol X ≤ v.vol X' := by
  obtain ⟨μ, κ, _, _, p, s, h, rfl⟩ := hX.form; obtain ⟨μ', κ', _, _, p', s', h', rfl⟩ := hY.form
  rw [v.vol_cut h, v.vol_cut h']; exact v.form_mono h h' l

theorem GaussianFoundations.Cube.Space.Order.open_push {p' : Matrix ι' κ' Λ} (h : o.Thick (o.cut s p)) (h' : o.Open (fromRows p' s'))
    (f : Matrix ι' ι Λ) : o.Open (fromRows (fromCols (f * p) p') (fromBlocks s 0 0 s')) :=
  open_rows.2 ⟨(open_rows.1 h').1.mono (by rw [← cut_push]; exact le_sup_right), thick_push h (open_rows.1 h').2 f⟩

theorem GaussianFoundations.Cube.Space.Measure.vol_exact (hX : o.IsLat X) (hY : o.IsLat Y) (f : Matrix ι' ι Λ) (t : o.Thick (X ⊓ Y.comap (act f))) :
    v.vol (X.map (act f) ⊔ Y) + v.vol (X ⊓ Y.comap (act f)) = v.vol X + v.vol Y := by
  obtain ⟨μ, κ, _, _, p, s, h, rfl⟩ := hX.form; obtain ⟨μ', κ', _, _, p', s', h', rfl⟩ := hY.form
  have g := open_rows.1 h; have g' := open_rows.1 h'
  rw [cut_pull] at t
  have o1 := open_rows.2 ⟨t, thick_pull g.2 g'.2 g'.1 f⟩
  rw [cut_push, cut_pull, v.vol_cut h, v.vol_cut h', v.vol_cut o1, v.vol_cut (open_push g.2 h' f), v.add _ _ g.2.open g'.2.open]
  obtain ⟨o2, e⟩ := v.congr (m' := fromBlocks (fromRows p' s') (fromRows (f * p) 0) 0 (fromRows p s)) o1
    ⟨Sum.elim (Sum.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inr)) (Sum.elim .inl (.inr ∘ .inr ∘ .inl)),
      Sum.elim (.inr ∘ .inl) (Sum.elim (.inl ∘ .inl) (Sum.elim (.inr ∘ .inr) (.inl ∘ .inr))),
      by rintro ((_ | _) | _ | _) <;> rfl, by rintro (_ | _ | _ | _) <;> rfl⟩ (.sumComm ..)
    (by rintro ((_ | _) | _ | _) (k | k) <;> rfl)
  linarith [v.split h' h o2 0 (fromBlocks f 0 0 0) (by simp) (by simp [fromBlocks_mul_fromRows])]

theorem GaussianFoundations.Cube.Space.Measure.vol_modular (h : o.IsLat X) (h' : o.IsLat X') : v.vol (X ⊔ X') + v.vol (X ⊓ X') = v.vol X + v.vol X' := by
  classical simpa using v.vol_exact h h' 1 (by simpa using (h.inf h').thick)

theorem GaussianFoundations.Cube.Space.Measure.vol_directSum_eq_add (hX : o.IsLat X) (hY : o.IsLat Y) : v.vol (directSumSubgroup X Y) = v.vol X + v.vol Y := by
  obtain ⟨μ, κ, _, _, p, s, h, rfl⟩ := hX.form; obtain ⟨μ', κ', _, _, p', s', h', rfl⟩ := hY.form
  obtain ⟨o1, e⟩ := v.congr (m' := fromRows (fromBlocks p 0 0 p') (fromBlocks s 0 0 s')) (h.diag h') (.sumSumSumComm ..) (.refl _)
    (by rintro ((_ | _) | _ | _) (k | k) <;> rfl)
  rw [directSum_cut_eq_cut_fromBlocks, v.vol_cut h, v.vol_cut h', v.vol_cut o1, e, v.add _ _ h h', v.add _ _ (open_rows.1 h).2.open (open_rows.1 h').2.open]
  ring

theorem GaussianFoundations.Cube.Space.Measure.vol_span (h : o.Open m) : v.vol (o.span m) = v.fn m := by
  classical
  obtain ⟨o1, e⟩ := v.congr (m' := fromRows m (0 : Matrix Empty κ Λ)) h (.sumEmpty ..) (.refl _) (by simp)
  have z {κ κ' : Type} [Fintype κ] [Fintype κ'] : v.fn (0 : Matrix Empty κ' Λ) ≤ v.fn (0 : Matrix Empty κ Λ) := by
    simpa using v.right (0 : Matrix Empty κ Λ) (0 : Matrix κ κ' Λ) (by simp) open_empty (by simpa using open_empty)
  have a := v.add (0 : Matrix Empty κ Λ) (0 : Matrix Empty κ Λ) open_empty open_empty
  rw [(v.congr (m := (0 : Matrix Empty (κ ⊕ κ) Λ)) open_empty (.sumEmpty ..) (.refl _) (by simp)).2] at a
  rw [span, v.vol_cut o1, e]; linarith [@z κ (κ ⊕ κ) _ _, @z (κ ⊕ κ) κ _ _]

end
end
end
end

-- Cube/Centre/LocalModules.lean
section
noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Matrix GaussianFoundations.Cost CubeVolumes Space.Order
variable {K A s P : Type} [Field K] [Ring A] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ}
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

structure Model (G : Volumes s Φ v C D) where
  w : AbsoluteValue K ℝ
  ε : ℝ
  bounded : Φ.Bounded w
  pos : 0 < ε
  fn : MatFun (Lam A s)
  is : IsVolume (Φ.int s w ε) (Φ.intLoc s w ε) fn
  short {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) : Full m → (∀ i k, m i k ∈ shorts A s) → fn m = G.vol m

structure Spot (Φ : Coeffs K A) where
  w : AbsoluteValue K ℝ
  ε : ℝ
  bounded : Φ.Bounded w
  pos : 0 < ε

variable (s) in
def Spot.order (ω : Spot Φ) : Order (Lam A s) where
  O := Φ.intLoc s ω.w ω.ε
  Z :=
    { carrier := {z | ∃ e ≥ 0, shift A s e = z}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by rintro _ _ ⟨e, h, rfl⟩ ⟨e', h', rfl⟩; exact ⟨e + e', by positivity, shift_add ..⟩ }
  mem := by rintro _ ⟨e, h, rfl⟩; exact (orders ω.bounded ω.pos).shift h
  comm := by rintro _ ⟨e, h, rfl⟩ x; exact (shift_comm ..).symm

theorem shift_local (e : ℝ) : shift A s e ∈ locals A s := Subring.subset_closure ⟨1, 1, 1, e, by simp [shift]⟩
theorem term_short (γ : Gam s) (e : ℝ) : term 1 γ e ∈ shorts A s := Subring.subset_closure ⟨γ, e, rfl⟩

theorem Spot.clear (ω : Spot Φ) {a : Matrix ι κ (Lam A s)} (h : ∀ i j, a i j ∈ locals A s) :
    ∃ z ∈ (ω.order s).Z, ∀ i j, z * a i j ∈ (ω.order s).O := by
  obtain ⟨e, h0, h⟩ := ((eventually_ge_atTop 0).and
    (eventually_all.2 fun i => eventually_all.2 fun j => (orders ω.bounded ω.pos).bounded (h i j))).exists
  exact ⟨_, ⟨e, h0, rfl⟩, h⟩

theorem Spot.open_iff (ω : Spot Φ) {m : Matrix ι κ (Lam A s)} : (ω.order s).Open m ↔ Full m := by
  classical
  rw [Order.open_iff, full_iff]; constructor
  · rintro ⟨_, ⟨e, -, rfl⟩, a, ha, h⟩
    refine ⟨shift A s (-e) • a, fun k i => mul_mem (shift_local _) (Subring.closure_mono ?_ (ha k i)), ?_⟩
    · rintro _ ⟨a, g, h, e, -, rfl⟩; exact ⟨a, g, h, e, rfl⟩
    · rw [show m * shift A s (-e) • a = shift A s (-e) • (m * a) from Matrix.ext fun i j => by
        simp [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, shift_comm (-e) (m i _)], h, smul_smul, ← shift_add]; simp
  · rintro ⟨a, ha, h⟩
    obtain ⟨z, hz, ha⟩ := ω.clear ha
    exact ⟨z, hz, z • a, ha, h ▸ Matrix.ext fun i j => by simp [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, (ω.order s).comm z hz (m i _)]⟩

theorem full_rows {m : Matrix ι κ (Lam A s)} (h : Full m) (d : ι → ℝ) : Full (.of fun i k => shift A s (d i) * m i k) := by
  obtain ⟨a, ha, h1, h0⟩ := h
  have e i j : (of (fun i k => shift A s (d i) * m i k) * of fun k j => a k j * shift A s (-d j)) i j =
      shift A s (d i) * (m * a) i j * shift A s (-d j) := by simp [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact ⟨.of fun k j => a k j * shift A s (-d j), fun k j => mul_mem (ha k j) (shift_local _),
    fun i => by rw [e, h1]; simp [← shift_add], fun i j h => by rw [e, h0 i j h]; simp⟩

namespace Model
variable {G : Volumes s Φ v C D} (ω : Model G)

abbrev spot : Spot Φ := ⟨ω.w, ω.ε, ω.bounded, ω.pos⟩

variable (G) in
def base : Model G := ⟨zero K, 1, bounded_zero Φ, one_pos, G.vol, G.isVolume, fun _ _ _ => rfl⟩

theorem eventually_int (x : Lam A s) : ∀ᶠ e in atTop, shift A s e * x ∈ Φ.int s ω.w ω.ε := by
  induction x using CubeVolumes.induction with
  | zero => simp
  | add x y h h' => filter_upwards [h, h'] with e h h' using mul_add (shift A s e) x y ▸ add_mem h h'
  | term a γ e =>
    have o := orders (s := s) ω.bounded ω.pos
    filter_upwards [o.bounded (Subring.subset_closure ⟨a, 1, 1, e, rfl⟩)] with e h
    simpa using mul_mem (o.le h) (o.gate γ)

def measure : Measure (ω.spot.order s) where
  fn := ω.fn
  right m a h := by simpa only [Spot.open_iff] using ω.is.right m a h
  tri a x b := by simpa only [Spot.open_iff] using ω.is.tri a x b
  add a b := by simpa only [Spot.open_iff] using ω.is.add a b
  perm {ι _ _} _ _ _ m e := by
    classical
    have := ω.is.left ((1 : Matrix ι ι (Lam A s)).submatrix e id) m (Fintype.card_congr e) fun i j => Def.one_mem (e i) j
    rw [show (1 : Matrix ι ι (Lam A s)).submatrix e id * m = m.submatrix e id from Matrix.ext (by simp [Matrix.mul_apply, Matrix.one_apply])] at this
    simpa only [Spot.open_iff] using this
  shear {ι μ κ} _ _ _ m n b h h' := by
    classical
    rw [Spot.open_iff] at h h'
    obtain ⟨e, he⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => ω.eventually_int (b i j)).exists
    let d : ι ⊕ μ → ℝ := Sum.elim (fun _ => e) 0
    have k : fromBlocks (1 : Matrix ι ι (Lam A s)) (shift A s e • b) 0 (1 : Matrix μ μ (Lam A s)) * of (fun i k => shift A s (d i) * fromRows m n i k) =
        of fun i k => shift A s (d i) * fromRows (m + b * n) n i k :=
      Matrix.ext (by simp [d, Matrix.mul_apply, Matrix.one_apply, mul_add, Finset.mul_sum, mul_assoc])
    have := ω.is.left _ _ rfl (by simp [Def.one_mem, he]) (full_rows h d) (k ▸ full_rows h' d)
    rw [k, ω.is.rows d _ h, ω.is.rows d _ h'] at this; linarith

variable {X : AddSubgroup (ι → Univ (Lam A s))}

theorem open_mul {o : Order (Lam A s)} {p : Matrix ι κ (Lam A s)} {t : Matrix μ κ (Lam A s)} (h : o.Open (fromRows p t))
    {f : Matrix ι ι (Lam A s)} (h' : o.Thick (o.cut (f * p) t)) : o.Open (fromRows (f * p) t) :=
  open_rows.2 ⟨h', (open_rows.1 h).2.mono fun y hy => mem_cut.2 ((mem_cut.1 hy).imp fun x h => by simp [h])⟩

theorem vol_map_le (hX : (ω.spot.order s).IsLat X) {f : Matrix ι ι (Lam A s)} (hf : ∀ i j, f i j ∈ Φ.int s ω.w ω.ε)
    (h' : (ω.spot.order s).Thick (X.map (act f))) : ω.measure.vol (X.map (act f)) ≤ ω.measure.vol X := by
  classical
  obtain ⟨μ, κ, _, _, p, t, h, rfl⟩ := hX.form
  rw [cut_map] at h' ⊢; rw [Measure.vol_cut _ h, Measure.vol_cut _ (open_mul h h')]
  have := ω.is.left (fromBlocks f 0 0 (1 : Matrix μ μ (Lam A s))) (fromRows p t) rfl (by simp [hf, Def.one_mem]) (ω.spot.open_iff.1 h)
  simp [fromBlocks_mul_fromRows] at this
  exact sub_le_sub_right (this (ω.spot.open_iff.1 (open_mul h h'))) _

theorem vol_shift [DecidableEq ι] (hX : (ω.spot.order s).IsLat X) (e : ℝ)
    (h' : (ω.spot.order s).Thick (X.map (act (shift A s e • (1 : Matrix ι ι (Lam A s)))))) :
    ω.measure.vol (X.map (act (shift A s e • (1 : Matrix ι ι (Lam A s))))) = ω.measure.vol X - Fintype.card ι * e := by
  obtain ⟨μ, κ, _, _, p, t, h, rfl⟩ := hX.form
  rw [cut_map] at h' ⊢; rw [Measure.vol_cut _ h, Measure.vol_cut _ (open_mul h h')]
  have := ω.is.rows (Sum.elim (fun _ => e) 0) _ (ω.spot.open_iff.1 h)
  rw [show of _ = fromRows (shift A s e • (1 : Matrix ι ι (Lam A s)) * p) t from Matrix.ext (by simp)] at this
  simp only [measure]; rw [this]; simp; ring

theorem vol_short {X : Spot Φ → AddSubgroup (ι → Univ (Lam A s))} (h : Def (Spot.order s) (shorts A s) X)
    (th : ∀ ω : Spot Φ, (ω.order s).Thick (X ω)) : ω.measure.vol (X ω.spot) = (base G).measure.vol (X (base G).spot) := by
  obtain ⟨μ, κ, _, _, p, t, hp, ht, h⟩ := h
  have k (ω : Model G) : ω.measure.vol (X ω.spot) = G.vol (fromRows p t) - G.vol t := by
    have o := open_rows.2 ⟨(h ω.spot).2 ▸ th ω.spot, (h ω.spot).1⟩
    rw [(h _).2, Measure.vol_cut _ o, ← ω.short _ (ω.spot.open_iff.1 o) (by simp [hp, ht]),
      ← ω.short _ (ω.spot.open_iff.1 (h _).1.open) ht]; rfl
  rw [k, k]

end Model
end GaussianFoundations.Cube.Space
end
end

-- Cube/RankSpaces/RankLattices.lean
section
noncomputable section
namespace GaussianFoundations.Cube.Space
open Matrix Space.Order

theorem exists_quotient {β : Type} [Lattice β] [BoundedOrder β] (r : β → ℝ) (h0 : r ⊥ = 0) (hm : Monotone r)
    (hr : ∀ a b, r (a ⊔ b) + r (a ⊓ b) = r a + r b) :
    ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : RankLattice α) (φ : SupBotHom β α), ∀ a, rk (φ a) = r a := by
  let le (a b : β) := r (a ⊔ b) ≤ r b
  have of_le {a b} (h : a ≤ b) : le a b := hm (by order)
  have rle {a b} (h : le a b) : r a ≤ r b := (hm le_sup_left).trans h
  have sub {a b c d : β} (h : c ≤ a ⊔ b) (h' : d ≤ a ⊓ b) : r c + r d ≤ r a + r b := by linarith [hm h, hm h', hr a b]
  have tr {a b c} (h : le a b) (h' : le b c) : le a c := by
    have := @sub (a ⊔ b) (b ⊔ c) (a ⊔ c) b (by order) (by order); simp only [le] at *; linarith
  have sl {a b c} (h : le a c) (h' : le b c) : le (a ⊔ b) c := by
    have := @sub (a ⊔ c) (b ⊔ c) (a ⊔ b ⊔ c) c (by order) (by order); simp only [le] at *; linarith
  have li {a b c} (h : le a b) (h' : le a c) : le a (b ⊓ c) := by
    have := hr (a ⊓ b) (a ⊓ c); rw [← inf_inf_distrib_left] at this
    simp only [le] at *; linarith [hr a b, hr a c, hr a (b ⊓ c), hm (show a ⊓ b ⊔ a ⊓ c ≤ a by order)]
  let s : Setoid β := ⟨fun a b => le a b ∧ le b a, fun _ => ⟨of_le le_rfl, of_le le_rfl⟩, .symm, fun h h' => ⟨tr h.1 h'.1, tr h'.2 h.2⟩⟩
  have out a : le (Quotient.mk s a).out a ∧ le a (Quotient.mk s a).out := Quotient.mk_out (s := s) a
  have rout a : r (Quotient.mk s a).out = r a := (rle (out a).1).antisymm (rle (out a).2)
  let L : Lattice (Quotient s) :=
    { le x y := le x.out y.out
      lt x y := le x.out y.out ∧ ¬ le y.out x.out
      le_refl _ := of_le le_rfl
      le_trans _ _ _ := tr
      le_antisymm _ _ h h' := Quotient.out_equiv_out.1 ⟨h, h'⟩
      sup x y := ⟦x.out ⊔ y.out⟧
      inf x y := ⟦x.out ⊓ y.out⟧
      le_sup_left _ _ := tr (of_le le_sup_left) (out _).2
      le_sup_right _ _ := tr (of_le le_sup_right) (out _).2
      sup_le _ _ _ h h' := tr (out _).1 (sl h h')
      inf_le_left _ _ := tr (out _).1 (of_le inf_le_left)
      inf_le_right _ _ := tr (out _).1 (of_le inf_le_right)
      le_inf _ _ _ h h' := tr (li h h') (out _).2 }
  let _ : LE (Quotient s) := L.toLE
  let B : BoundedOrder (Quotient s) :=
    { top := ⟦⊤⟧, bot := ⟦⊥⟧, le_top _ := tr (of_le le_top) (out _).2, bot_le _ := tr (out _).1 (of_le bot_le) }
  refine ⟨Quotient s, L, B, ⟨fun x => r x.out, (rout _).trans h0, fun x y => ?_, fun x y h => ?_⟩,
    ⟨⟨Quotient.mk s, fun a b => Quotient.sound ⟨?_, ?_⟩⟩, rfl⟩, rout⟩
  · exact (congrArg₂ (· + ·) (rout _) (rout _)).trans (hr ..)
  · have h1 : r (x.out ⊔ y.out) ≤ r y.out := h.1
    have h2 : ¬ r (y.out ⊔ x.out) ≤ r x.out := h.2
    rw [sup_comm] at h2; exact (not_le.1 h2).trans_le h1
  · exact sl (tr (out a).2 (of_le le_sup_left)) (tr (out b).2 (of_le le_sup_right))
  · exact sl (tr (out a).1 (of_le le_sup_left)) (tr (out b).1 (of_le le_sup_right))

variable {Λ : Type} [Ring Λ]

theorem exists_rankLattice (O : Subring Λ) (r : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι κ Λ → ℝ)
    (left : ∀ {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (f : Matrix ι' ι Λ) (m : Matrix ι κ Λ), r (f * m) ≤ r m)
    (right : ∀ {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ Λ) (a : Matrix κ κ' Λ),
      (∀ i j, a i j ∈ O) → r (m * a) ≤ r m)
    (tri : ∀ {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ Λ) (x : Matrix ι κ' Λ)
      (b : Matrix ι' κ' Λ), r a + r b ≤ r (fromBlocks a x 0 b))
    (add : ∀ {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : Matrix ι κ Λ) (b : Matrix ι' κ' Λ),
      r (fromBlocks a 0 0 b) = r a + r b) {τ : Type} [Fintype τ] (t : τ → Λ) :
    ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : RankLattice α) (φ : Λ → α), ∀ (κ : Type) [Fintype κ] (m : κ → Λ),
      (∀ k, ∃ j, ∃ a ∈ O, m k = t j * a) → rk (Finset.univ.sup fun k => φ (m k)) = r (.of fun (_ : Unit) k => m k) := by
  classical
  let o : Order Λ := ⟨O, O.toSubmonoid ⊓ Submonoid.center Λ, fun _ h => h.1, fun _ h x => (Submonoid.mem_center_iff.1 h.2 x).symm⟩
  have th {ι : Type} (X : AddSubgroup (ι → Univ Λ)) : o.Thick X :=
    ⟨0, ⟨O.zero_mem, Submonoid.mem_center_iff.2 (by simp)⟩, by simp⟩
  let v : Measure o :=
    { fn := r
      right m a h _ _ := right m a h
      perm {ι _ _} _ _ _ m e _ _ := by
        convert left ((1 : Matrix ι ι Λ).submatrix e id) m; ext; simp [Matrix.mul_apply, Matrix.one_apply]
      shear {ι μ _} _ _ _ m n b _ _ := by
        simpa [fromBlocks_mul_fromRows] using left (fromBlocks (1 : Matrix ι ι Λ) b 0 (1 : Matrix μ μ Λ)) (fromRows m n)
      tri a x b _ _ _ := tri a x b
      add a b _ _ := add a b }
  let row {κ : Type} [Fintype κ] (m : κ → Λ) := o.span (.of fun (_ : Unit) k => m k)
  have lat {κ : Type} [Fintype κ] (m : κ → Λ) : o.IsLat (row m) := .span (th _)
  have rle {κ : Type} [Fintype κ] (m : κ → Λ) k a (h : a ∈ O) : row (fun _ : Unit => m k * a) ≤ row m := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_span.1 hy
    refine mem_span.2 ⟨Pi.single k (a • x ()), fun j => ?_, by ext; simp [act_apply, Pi.single_apply, mul_smul]⟩
    rw [Pi.single_apply]; split; exacts [o.smul_mem h (hx _), zero_mem _]
  let β : Sublattice (AddSubgroup (Unit → Univ Λ)) := ⟨{X | o.IsLat X ∧ X ≤ row t},
    fun _ h _ h' => ⟨h.1.sup h'.1, sup_le h.2 h'.2⟩, fun _ h _ h' => ⟨h.1.inf h'.1, inf_le_left.trans h.2⟩⟩
  let _ : BoundedOrder β :=
    { top := ⟨row t, lat t, le_rfl⟩, bot := ⟨⊥, ⟨.bot, th _⟩, bot_le⟩, le_top X := X.2.2, bot_le X := bot_le (a := X.1) }
  have h0 : v.vol (⊥ : AddSubgroup (Unit → Univ Λ)) = 0 := by
    rw [show ⊥ = o.span (0 : Matrix Unit Empty Λ) by ext; simp [mem_span, eq_comm], v.vol_span (th _)]
    have z {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] : r (0 : Matrix ι' κ' Λ) ≤ r (0 : Matrix ι κ Λ) := by
      simpa using (left (0 : Matrix ι' ι Λ) _).trans (right (0 : Matrix ι κ Λ) (0 : Matrix κ κ' Λ) (by simp))
    have := add (0 : Matrix Unit Empty Λ) (0 : Matrix Unit Empty Λ)
    rw [fromBlocks_zero, z.antisymm (z (ι' := Unit) (κ' := Empty))] at this
    change r _ = 0; linarith
  obtain ⟨α, i1, i2, i3, φ, hφ⟩ := exists_quotient (fun X : β => v.vol X.1) h0 (fun X Y h => v.vol_mono X.2.1 Y.2.1 h)
    fun X Y => v.vol_modular X.2.1 Y.2.1
  let ψ (x : Λ) : β := ⟨row (fun _ : Unit => x) ⊓ row t, (lat _).inf (lat _), inf_le_right⟩
  refine ⟨α, i1, i2, i3, fun x => φ (ψ x), fun κ _ m hm => ?_⟩
  have e k : (ψ (m k)).1 = row fun _ : Unit => m k := inf_eq_left.2 <| by obtain ⟨j, a, h, e⟩ := hm k; exact e ▸ rle t j a h
  refine ((congrArg rk (map_finset_sup φ .univ fun k => ψ (m k)).symm).trans (hφ _)).trans (.trans ?_ (v.vol_span (th _)))
  rw [Finset.apply_sup_eq_sup_comp (fun X : β => X.1) (fun _ _ => rfl) rfl]; simp only [Function.comp_def, e]
  congr 1
  refine le_antisymm (Finset.sup_le fun k _ => by simpa using rle m k 1 O.one_mem) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_span.1 hy
  rw [show act _ x = ∑ k, fun _ : Unit => m k • x k by ext; simp [act_apply]]
  exact sum_mem fun k h => Finset.le_sup (f := fun k => row fun _ : Unit => m k) h
    (mem_span.2 ⟨fun _ => x k, fun _ => hx k, by ext; simp [act_apply]⟩)

end GaussianFoundations.Cube.Space
end
end

-- Cube/Volumes/ConvexDuality.lean
section
noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Topology Set

section Gauge
variable {M : Type*} [AddCommMonoid M]

structure Below (c₀ c : M → ℝ) : Prop where
  add (a b) : c (a + b) ≤ c a + c b
  smul (n : ℕ) (a) : c (n • a) = n * c a
  rule (a b t) : (∀ z, c₀ (a + z) ≤ c₀ (b + z) + t) → c a ≤ c b + t

theorem Below.deriv {c₀ c : M → ℝ} (h : Below c₀ c) (h0 : ∀ a z, c₀ z ≤ c₀ (a + z)) (m : M) :
    ∃ c', Below c₀ c' ∧ (∀ a, c' (a + m) = c' a + c m) ∧
      ∀ b t, (∀ a, c (a + b) = c a + t) → ∀ a, c' (a + b) = c' a + t := by
  have ex (a) : ∃ x, Tendsto (fun n : ℕ => c (a + n • m) - n * c m) atTop (𝓝 x) := by
    refine ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => ?_) ⟨0, ?_⟩⟩
    · have := h.add (a + n • m) m
      rw [succ_nsmul, ← add_assoc]; push_cast; linarith
    · rintro _ ⟨n, rfl⟩
      have := h.rule (n • m) (a + n • m) 0 fun z => by simpa [add_assoc] using h0 a (n • m + z)
      rw [h.smul] at this; dsimp; linarith
  choose c' hc using ex
  refine ⟨c', ⟨fun a b => ?_, fun k a => ?_, fun a b t ht => ?_⟩, fun a => ?_, fun b t ht a => ?_⟩
  · refine le_of_tendsto_of_tendsto' ((hc _).comp (tendsto_id.atTop_add_atTop tendsto_id))
      ((hc a).add (hc b)) fun n => ?_
    have := h.add (a + n • m) (b + n • m)
    simp only [Function.comp, id, add_nsmul, Nat.cast_add]
    rw [add_add_add_comm]; linarith
  · rcases k.eq_zero_or_pos with rfl | hk
    · have := hc 0
      simpa [h.smul, eq_comm] using this
    refine tendsto_nhds_unique ((hc _).comp (tendsto_id.const_mul_atTop' hk))
      (((hc a).const_mul (k : ℝ)).congr fun n => ?_)
    simp only [Function.comp, id, mul_smul, ← smul_add, h.smul, Nat.cast_mul]; ring
  · refine le_of_tendsto_of_tendsto' (hc a) ((hc b).add_const t) fun n => ?_
    have := h.rule (a + n • m) (b + n • m) t fun z => by simpa [add_assoc] using ht (n • m + z)
    linarith
  · refine tendsto_nhds_unique (hc _)
      ((((hc a).comp (tendsto_add_atTop_nat 1)).add_const (c m)).congr fun n => ?_)
    simp only [Function.comp, succ_nsmul', add_assoc]; push_cast; ring
  · refine tendsto_nhds_unique (hc _) (((hc a).add_const t).congr fun n => ?_)
    rw [add_right_comm a, ht]; ring

theorem exists_additive (c : M → ℝ) (hadd : ∀ a b, c (a + b) ≤ c a + c b)
    (hsmul : ∀ (n : ℕ) a, c (n • a) = n * c a) (h0 : ∀ a z, c z ≤ c (a + z)) (m : M) :
    ∃ r : M →+ ℝ, r m = c m ∧ ∀ a b t, (∀ z, c (a + z) ≤ c (b + z) + t) → r a ≤ r b + t := by
  classical
  have z {r} (h : Below c r) : r 0 = 0 := by simpa using h.smul 0 0
  have fin (S : Finset M) : ∃ r, Below c r ∧ (∀ a, r (a + m) = r a + c m) ∧
      ∀ b ∈ S, ∃ t, ∀ a, r (a + b) = r a + t := by
    induction S using Finset.induction with
    | empty =>
      obtain ⟨r, h, e, -⟩ := Below.deriv ⟨hadd, hsmul, fun a b t h => by simpa using h 0⟩ h0 m
      exact ⟨r, h, e, by simp⟩
    | insert b S _ ih =>
      obtain ⟨r, h, e, l⟩ := ih
      obtain ⟨r', h', e', l'⟩ := h.deriv h0 b
      exact ⟨r', h', l' _ _ e, (Finset.forall_mem_insert ..).2
        ⟨⟨_, e'⟩, fun b hb => (l b hb).imp fun t => l' b t⟩⟩
  choose r h e l using fin
  let U : Ultrafilter (Finset M) := .of atTop
  have ex (a) : ∃ x, Tendsto (r · a) U (𝓝 x) := by
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := 0) (b := c a)).ultrafilter_le_nhds' (U.map (r · a))
      (Ultrafilter.mem_map.2 <| univ_mem' fun S => ⟨by simpa [z (h S)] using (h S).rule 0 a 0 (by simpa using h0 a),
        by simpa [z (h S)] using (h S).rule a 0 (c a) fun y => by simpa [add_comm] using hadd a y⟩)
    exact ⟨x, hx⟩
  choose R hR using ex
  refine ⟨.mk' R fun a b => ?_, ?_, fun a b t ht =>
    le_of_tendsto_of_tendsto' (hR a) ((hR b).add_const t) fun S => (h S).rule a b t ht⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hR _) ((hR a).add (hR b)) ?_
    filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop {b})] with S hS
    obtain ⟨t, ht⟩ := l S b (by simpa using hS)
    have : r S b = t := by simpa [z (h S)] using ht 0
    rw [ht, this]
  · exact tendsto_nhds_unique (hR m) (tendsto_const_nhds.congr fun S => by
      simpa [z (h S)] using (e S 0).symm)

end Gauge

section Minimax
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

set_option maxHeartbeats 4600000 in
theorem minimax {V : Set E} (hV : IsCompact V) (hc : Convex ℝ V) (hne : V.Nonempty) {I : Type*}
    (f : I → E → ℝ) (hf : ∀ i, Continuous (f i))
    (ha : ∀ i x y (t : ℝ), f i ((1 - t) • x + t • y) = (1 - t) * f i x + t * f i y)
    (hadd : ∀ i j, ∃ k, ∀ x ∈ V, f k x = f i x + f j x) (h : ∀ i, ∃ x ∈ V, 0 ≤ f i x) :
    ∃ x ∈ V, ∀ i, 0 ≤ f i x := by
  let N : AddSubmonoid (E → ℝ) :=
    { carrier := {g | g = 0 ∨ ∃ k, ∀ x ∈ V, f k x = g x}
      zero_mem' := .inl rfl, add_mem' := by
        rintro g g' (rfl | ⟨i, hi⟩) hg'
        · simpa using hg'
        rcases hg' with rfl | ⟨j, hj⟩
        · exact .inr ⟨i, by simpa using hi⟩
        exact .inr ((hadd i j).imp fun k hk x hx => by simp [hk, hi, hj, hx]) }
  have real (S : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) : ∃ x ∈ V, 0 ≤ ∑ i ∈ S, w i * f i x := by
    have (t : ℝ) : ∃ x ∈ V, 0 ≤ (∑ i ∈ S, ⌊w i * t⌋₊ • f i) x := by
      rcases N.sum_mem (t := S) fun i _ =>
        N.nsmul_mem (x := f i) (.inr ⟨i, fun _ _ => rfl⟩) ⌊w i * t⌋₊ with e | ⟨k, e⟩
      · rw [e]; exact hne.imp fun x hx => ⟨hx, le_rfl⟩
      · obtain ⟨x, hx, h⟩ := h k
        exact ⟨x, hx, e x hx ▸ h⟩
    choose x hx h0 using this
    let U : Ultrafilter ℝ := .of atTop
    obtain ⟨y, hy, l⟩ := hV.ultrafilter_le_nhds' (U.map x) (Ultrafilter.mem_map.2 (univ_mem' hx))
    refine ⟨y, hy, ge_of_tendsto (tendsto_finsetSum S fun i _ =>
      ((tendsto_nat_floor_mul_div_atTop (hw i)).mono_left (Ultrafilter.of_le _)).mul
        (((hf i).tendsto y).comp l)) ?_⟩
    filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop (0 : ℝ))] with t ht
    simpa [Finset.sum_div, div_mul_eq_mul_div] using div_nonneg (h0 t) ht
  suffices (V ∩ ⋂ i, {x | 0 ≤ f i x}).Nonempty by simpa [Set.Nonempty] using this
  refine hV.inter_iInter_nonempty _ (fun i => isClosed_le continuous_const (hf i)) fun S => ?_
  obtain ⟨x, hx, hm⟩ := hV.exists_isMinOn hne (f := fun x => ∑ i ∈ S, max (-f i x) 0 ^ 2) (by fun_prop)
  obtain ⟨y, hy, h0⟩ := real S (fun i => max (-f i x) 0) fun i => le_max_right _ _
  set Q := ∑ i ∈ S, max (-f i x) 0 ^ 2 with hQ
  have key (t : ℝ) (ht : t ∈ Ioo 0 1) : (2 - t) * Q ≤ t * ∑ i ∈ S, f i y ^ 2 := by
    have h1 : Q ≤ _ := hm (hc hx hy (sub_nonneg.2 ht.2.le) ht.1.le (by ring))
    have h2 : ∑ i ∈ S, max (-f i ((1 - t) • x + t • y)) 0 ^ 2 ≤ ∑ i ∈ S, ((1 - t) ^ 2 *
        max (-f i x) 0 ^ 2 - 2 * (t * (1 - t)) * (max (-f i x) 0 * f i y) + t ^ 2 * f i y ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have : -f i ((1 - t) • x + t • y) ≤ (1 - t) * max (-f i x) 0 - t * f i y := by
        rw [ha]; nlinarith [le_max_left (-f i x) 0, ht.2]
      have := pow_le_pow_left₀ (le_max_right _ 0) (max_le (this.trans (le_abs_self _)) (abs_nonneg _)) 2
      rw [sq_abs] at this; linarith
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hQ] at h2
    have := mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.2 ht.2.le)) h0
    exact le_of_mul_le_mul_left (by beta_reduce at h1; linarith) ht.1
  have : (2 - 0) * Q ≤ 0 * ∑ i ∈ S, f i y ^ 2 :=
    le_on_closure key (by fun_prop) (by fun_prop) (x := 0) (by simp)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (max (-f i x) 0)).1
    (le_antisymm (by linarith : Q ≤ 0) (by positivity))
  exact ⟨x, hx, by simpa using this⟩

end Minimax

theorem eq_of_mean {P : Type*} [Fintype P] {y : P → ℝ} {a : ℝ} (h : ∀ p, y p ≤ a)
    (h' : Fintype.card P * a ≤ ∑ p, y p) (p : P) : y p = a :=
  (Finset.sum_eq_sum_iff_of_le (s := .univ) fun p _ => h p).1
    ((Finset.sum_le_sum fun p _ => h p).antisymm (by simpa using h')) p (Finset.mem_univ p)

theorem exists_extreme {E I : Type*} [TopologicalSpace E] [T2Space E] (P : Type*) [Fintype P]
    {V : Set E} (hV : IsCompact V) (hne : V.Nonempty) (f : I → E → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ x ∈ V, ∀ y : P → E, (∀ p, y p ∈ V) → (∀ i, Fintype.card P * f i x ≤ ∑ p, f i (y p)) →
      ∀ p i, f i (y p) = f i x := by
  let S : Set (Set E) := {F | F.Nonempty ∧ IsCompact F ∧ ∀ x ∈ F, ∀ y : P → E, (∀ p, y p ∈ V) →
    (∀ i, Fintype.card P * f i x ≤ ∑ p, f i (y p)) → ∀ p, y p ∈ F}
  obtain ⟨F, hFV, hF⟩ := zorn_superset_nonempty S (fun c hc ch ⟨F, hF⟩ => by
    have : Nonempty c := ⟨⟨F, hF⟩⟩
    refine ⟨⋂₀ c, ⟨?_, ?_, fun x hx y hy h p G hG => (hc hG).2.2 x (hx G hG) y hy h p⟩,
      fun _ => sInter_subset_of_mem⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun a ha b hb => (ch.total ha hb).elim (fun h => ⟨a, ha, subset_rfl, h⟩) fun h => ⟨b, hb, h, subset_rfl⟩)
        (fun G h => (hc h).1) (fun G h => (hc h).2.1) fun G h => (hc h).2.1.isClosed
    · exact (hc hF).2.1.of_isClosed_subset (isClosed_sInter fun G h => (hc h).2.1.isClosed)
        (sInter_subset_of_mem hF)) V ⟨hne, hV, fun _ _ _ h _ => h⟩
  obtain ⟨⟨x, hx⟩, hc, face⟩ := hF.prop
  have const (i) : ∀ a ∈ F, ∀ b ∈ F, f i a = f i b := by
    obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn ⟨x, hx⟩ (hf i).continuousOn
    have : F ⊆ F ∩ {a | f i a = f i z} := hF.2 ⟨⟨z, hz, rfl⟩,
      hc.inter_right (isClosed_eq (hf i) continuous_const), fun a ha y hy h p =>
        ⟨face a ha.1 y hy h p, eq_of_mean (y := fun p => f i (y p))
          (fun p => hm (face a ha.1 y hy h p)) (ha.2 ▸ h i) p⟩⟩ inter_subset_left
    exact fun a ha b hb => (this ha).2.trans (this hb).2.symm
  exact ⟨x, hFV hx, fun y hy h p i => const i _ (face x hx y hy h p) _ hx⟩

end GaussianFoundations.Cube.CubeVolumes
end
end

-- SlidingFunctions/RationalRelations/Automorphisms.lean
section
namespace GaussianFoundations.SlidingFunctions.Relations

theorem exists_extension (F : Subfield ℂ) (e : F ≃+* F) : ∃ τ : ℂ ≃+* ℂ, ∀ x : F, τ x = e x := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis F ℂ
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ b
  let a := b.1.aevalEquiv
  let f := a.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s e).trans a.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ f, fun x => (IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ f (algebraMap F _ x)).trans ?_⟩
  have : f (algebraMap F _ x) = algebraMap F _ (e x) := by simp [f, ← a.commutes (e x)]
  rw [this]; rfl

theorem exists_automorphism {E : Subfield ℂ} [Algebra.IsAlgebraic ℚ E] (φ : E →+* ℂ) : ∃ τ : ℂ ≃+* ℂ, ∀ x : E, τ x = φ x := by
  let A := algebraicClosure ℚ ℂ
  have : IsAlgClosed A := (algebraicClosure.isAlgClosure ℚ ℂ).1
  let r (ψ : E →+* ℂ) : E →+* A := ψ.codRestrict A fun x => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom ψ.toRatAlgHom)
  let _ := (r E.subtype).toAlgebra
  have : Algebra.IsAlgebraic E A := .tower_top (K := ℚ) E
  obtain ⟨g, h⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (E := A) (r φ).toRatAlgHom
  obtain ⟨τ, t⟩ := exists_extension A.toSubfield (.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g))
  exact ⟨τ, fun x => (t (r E.subtype x)).trans congr(($h x).1)⟩

theorem exists_automorphism_root {z z' : ℂ} (h : z' ∈ (minpoly ℚ z).aroots ℂ) : ∃ τ : ℂ ≃+* ℂ, τ z = z' := by
  have i : IsIntegral ℚ z := by by_contra n; simp [minpoly.eq_zero n] at h
  let E := IntermediateField.adjoin ℚ {z}
  have : Algebra.IsAlgebraic ℚ E.toSubfield := IntermediateField.isAlgebraic_adjoin_simple i
  obtain ⟨τ, t⟩ := exists_automorphism (E := E.toSubfield) ((IntermediateField.algHomAdjoinIntegralEquiv ℚ i).symm ⟨z', h⟩).toRingHom
  exact ⟨τ, (t (IntermediateField.AdjoinSimple.gen ℚ z)).trans (IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ i _)⟩

end GaussianFoundations.SlidingFunctions.Relations
end

