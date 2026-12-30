import Conjectures.Bsd.PortErStripZeroFree.L023

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Cube/RingAction.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Lin.Sub

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {ι κ μ : Type}

def act [Fintype κ] (f : Matrix ι κ R) : (κ → M) →+ (ι → M) :=
  .mk' (fun x i => ∑ k, f i k • x k) fun x y => by ext; simp [Finset.sum_add_distrib]

theorem act_apply [Fintype κ] (f : Matrix ι κ R) (x : κ → M) (i) : act f x i = ∑ k, f i k • x k := rfl

@[simp] theorem act_mul [Fintype κ] [Fintype μ] (f : Matrix ι κ R) (g : Matrix κ μ R) (x : μ → M) :
    act (f * g) x = act f (act g x) := by
  ext; simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
@[simp] theorem act_one [Fintype κ] [DecidableEq κ] (x : κ → M) : act (1 : Matrix κ κ R) x = x := by
  ext; simp [act_apply, Matrix.one_apply]
@[simp] theorem act_zero [Fintype κ] (x : κ → M) : act (0 : Matrix ι κ R) x = 0 := by ext; simp [act_apply]
@[simp] theorem act_neg [Fintype κ] (f : Matrix ι κ R) (x : κ → M) : act (-f) x = -act f x := by
  ext; simp [act_apply]
@[simp] theorem act_fromRows [Fintype κ] (f : Matrix ι κ R) (g : Matrix μ κ R) (x : κ → M) :
    act (f.fromRows g) x = Sum.elim (act f x) (act g x) := by ext (i | i) <;> rfl
@[simp] theorem act_fromCols [Fintype κ] [Fintype μ] (f : Matrix ι κ R) (g : Matrix ι μ R) (x : κ ⊕ μ → M) :
    act (f.fromCols g) x = act f (fun k => x (.inl k)) + act g fun k => x (.inr k) := by
  ext; simp [act_apply]

variable (R) in
def ofMat (f : Mat κ ι) : Matrix ι κ R := .of fun i k => f.row i k

@[simp] theorem act_ofMat [Fintype κ] (f : Mat κ ι) (x : κ → M) : act (ofMat R f) x = f.app x := by
  ext; simp [act_apply, ofMat, Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
    Int.cast_smul_eq_zsmul]

variable (R) in
class Acts (L : Lin) [Module R L.M] : Prop where
  graph (r : R) : ∃ X : L.Sub (Unit ⊕ Unit), ∀ x, x ∈ X ↔ r • x (.inl ()) = x (.inr ())

variable {L : Lin} [Module R L.M] [Acts R L] [Fintype ι] [Fintype κ] [Fintype μ]

theorem exists_graph (f : Matrix ι κ R) :
    ∃ X : L.Sub (κ ⊕ ι), ∀ x, x ∈ X ↔ (act f fun k => x (.inl k)) = fun i => x (.inr i) := by
  choose G hG using Acts.graph (R := R) (L := L)
  refine ⟨(inter fun p : ι × κ => (G (f p.1 p.2)).comap
    (.pull (Sum.elim (fun _ => .inl p.2) fun _ => .inr p) : Mat (κ ⊕ ι × κ) _)).map
      (.pair .fst (.of fun x i => ∑ k, x (.inr (i, k)))), fun x => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨y, h, rfl⟩; ext; simp_all [act_apply]
  · exact ⟨Sum.elim (fun k => x (.inl k)) fun p => f p.1 p.2 • x (.inl p.2), by simp [hG],
      by simpa [funext_iff, act_apply] using h⟩

def image (f : Matrix ι κ R) (X : L.Sub κ) : L.Sub ι := ⟨X.group.map (act f), by
  obtain ⟨G, hG⟩ := exists_graph (L := L) f
  convert ((G ⊓ X.comap .fst).map .snd).isSub; ext y
  exact ⟨fun ⟨x, h, e⟩ => ⟨Sum.elim x y, by simpa [hG, e] using h, by simp⟩, by aesop⟩⟩

def preimage (f : Matrix ι κ R) (X : L.Sub ι) : L.Sub κ := ⟨X.group.comap (act f), by
  obtain ⟨G, hG⟩ := exists_graph (L := L) f
  convert ((G ⊓ X.comap .snd).map .fst).isSub; ext y
  exact ⟨fun h => ⟨Sum.elim y (act f y), by simpa [hG] using h, by simp⟩, by aesop⟩⟩

abbrev kernel (f : Matrix ι κ R) : L.Sub κ := preimage f ⊥

@[simp] theorem mem_image {f : Matrix ι κ R} {X : L.Sub κ} {y} : y ∈ image f X ↔ ∃ x ∈ X, act f x = y := .rfl
@[simp] theorem mem_preimage {f : Matrix ι κ R} {X : L.Sub ι} {x} : x ∈ preimage f X ↔ act f x ∈ X := .rfl

theorem image_image (f : Matrix ι κ R) (g : Matrix κ μ R) (X : L.Sub μ) :
    image f (image g X) = image (f * g) X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem image_one [DecidableEq κ] (X : L.Sub κ) : image (1 : Matrix κ κ R) X = X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem image_ofMat (f : Mat κ ι) (X : L.Sub κ) : image (ofMat R f) X = X.map f := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem preimage_ofMat (f : Mat κ ι) (X : L.Sub ι) : preimage (ofMat R f) X = X.comap f := by apply GaussianFoundations.Lin.Sub.ext; intro; simp

def const (c : κ → L.Sub Unit) : L.Sub κ := inter fun k => (c k).comap (.pull fun _ => k)

@[simp] theorem mem_const {c : κ → L.Sub Unit} {x} : x ∈ const c ↔ ∀ k, (fun _ => x k) ∈ c k := by simp [const]

theorem rk_kernel_add_image [Ranked L] (f : Matrix ι κ R) (X : L.Sub κ) :
    rk (X ⊓ kernel f) + rk (image f X) = rk X := by
  classical
  have h := rk_exact .snd (image ((1 : Matrix κ κ R).fromRows f) X)
  rw [← rk_map_eq (f := .fst) (X := _ ⊓ _), ← rk_map_eq (f := .fst) (X := image _ _)] at h
  · convert h using 3 <;> (apply GaussianFoundations.Lin.Sub.ext; intro) <;> aesop
  all_goals aesop

end GaussianFoundations.Cube
end
end

-- Cube/Height/Gauge.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology Classical
open scoped ENNReal

variable {R : Type} [Ring R] {ι κ μ : Type}

theorem sh_add (a b : ℝ) : sh R (a + b) = sh R a * sh R b := by simp [sh]
@[simp] theorem sh_zero : sh R 0 = 1 := rfl
theorem sh_comm (e : ℝ) (x : RealShiftAlgebra R) : sh R e * x = x * sh R e := by
  induction x using AddMonoidAlgebra.induction_linear <;> simp_all [sh, mul_add, add_mul, add_comm]

class IsOrder (O : Subring (RealShiftAlgebra R)) : Prop where
  sh_mem {e : ℝ} : 0 ≤ e → sh R e ∈ O
  bounded (x : RealShiftAlgebra R) : ∃ e, sh R e * x ∈ O

abbrev Row (R : Type) [Ring R] (κ : Type) := κ → RealShiftAlgebra R

def upL (e : ℝ) : Row R κ →ₗ[RealShiftAlgebra R] Row R κ where
  toFun x := sh R (-e) • x
  map_add' := smul_add _
  map_smul' a x := by simp [smul_smul, sh_comm]

theorem upL_apply (e : ℝ) (x : Row R κ) : upL e x = sh R (-e) • x := rfl

def Rows (R : Type) [Ring R] (κ : Type) := {s : Set (Row R κ) // s.Finite}

instance : SemilatticeSup (Rows R κ) := Subtype.semilatticeSup fun _ _ => Set.Finite.union
instance : OrderBot (Rows R κ) := Subtype.orderBot Set.finite_empty

namespace Rows
theorem ext {m n : Rows R κ} (h : m.1 = n.1) : m = n := Subtype.ext h
@[simp] theorem sup_val (m n : Rows R κ) : (m ⊔ n).1 = m.1 ∪ n.1 := rfl
@[simp] theorem bot_val : (⊥ : Rows R κ).1 = ∅ := rfl
def map (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (m : Rows R ι) : Rows R κ := ⟨φ '' m.1, m.2.image _⟩
@[simp] theorem map_val (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (m : Rows R ι) : (m.map φ).1 = φ '' m.1 := rfl
def of [Finite ι] (f : ι → Row R κ) : Rows R κ := ⟨Set.range f, Set.finite_range f⟩
@[simp] theorem of_val [Finite ι] (f : ι → Row R κ) : (of f).1 = Set.range f := rfl
theorem map_of [Finite μ] (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (f : μ → Row R ι) :
    (of f).map φ = of fun i => φ (f i) := by apply Rows.ext; ext; simp
@[simp] theorem map_sup (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (m n : Rows R ι) :
    (m ⊔ n).map φ = m.map φ ⊔ n.map φ := ext (Set.image_union ..)
theorem map_map (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (ψ : Row R κ →ₗ[RealShiftAlgebra R] Row R μ) (m : Rows R ι) :
    (m.map φ).map ψ = m.map (ψ ∘ₗ φ) := ext (Set.image_image ..)
end Rows

def up (e : ℝ) (m : Rows R κ) : Rows R κ := m.map (upL e)

@[simp] theorem up_sup (e : ℝ) (m n : Rows R κ) : up e (m ⊔ n) = up e m ⊔ up e n := m.map_sup ..
@[simp] theorem up_zero (m : Rows R κ) : up 0 m = m := by apply Rows.ext; ext; simp [up, upL_apply]
@[simp] theorem up_up (a b : ℝ) (m : Rows R κ) : up a (up b m) = up (a + b) m := by
  simp only [up, Rows.map_map]; congr 1
  exact LinearMap.ext fun x => by simp [upL_apply, smul_smul, ← sh_add, add_comm]
@[simp] theorem map_up (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (e : ℝ) (m : Rows R ι) :
    (up e m).map φ = up e (m.map φ) := by
  simp only [up, Rows.map_map]; congr 1; exact LinearMap.ext fun x => by simp [upL_apply]

def RowsInSpan (O : Subring (RealShiftAlgebra R)) (m n : Rows R κ) : Prop := m.1 ⊆ Submodule.span O n.1

def Dom (m n : Rows R κ) : Prop := m.1 ⊆ Submodule.span (RealShiftAlgebra R) n.1

variable {O : Subring (RealShiftAlgebra R)} {m m' n n' k : Rows R κ}

theorem RowsInSpan.of_le (h : m ≤ n) : RowsInSpan O m n := fun _ hx => Submodule.subset_span (h hx)
@[simp] theorem RowsInSpan.rfl : RowsInSpan O m m := .of_le le_rfl
theorem RowsInSpan.trans (h : RowsInSpan O m n) (h' : RowsInSpan O n k) : RowsInSpan O m k := fun _ hx => Submodule.span_le.2 h' (h hx)
@[simp] theorem RowsInSpan.sup_iff : RowsInSpan O (m ⊔ m') n ↔ RowsInSpan O m n ∧ RowsInSpan O m' n := Set.union_subset_iff
theorem RowsInSpan.sup (h : RowsInSpan O m n) (h' : RowsInSpan O m' n) : RowsInSpan O (m ⊔ m') n := RowsInSpan.sup_iff.2 ⟨h, h'⟩
theorem RowsInSpan.inl (h : RowsInSpan O m n) : RowsInSpan O m (n ⊔ n') := h.trans (.of_le le_sup_left)
theorem RowsInSpan.inr (h : RowsInSpan O m n') : RowsInSpan O m (n ⊔ n') := h.trans (.of_le le_sup_right)
theorem RowsInSpan.sup_sup (h : RowsInSpan O m n) (h' : RowsInSpan O m' n') : RowsInSpan O (m ⊔ m') (n ⊔ n') := h.inl.sup h'.inr
theorem RowsInSpan.map (h : RowsInSpan O m n) (φ : Row R κ →ₗ[RealShiftAlgebra R] Row R ι) : RowsInSpan O (m.map φ) (n.map φ) := by
  rintro _ ⟨x, hx, e⟩
  exact e ▸ Submodule.apply_mem_span_image_of_mem_span (φ.restrictScalars O) (h hx)
theorem RowsInSpan.up (h : RowsInSpan O m n) (e : ℝ) : RowsInSpan O (up e m) (up e n) := h.map _

theorem RowsInSpan.dom (h : RowsInSpan O m n) : Dom m n := fun _ hx => Submodule.span_subset_span O _ _ (h hx)
theorem Dom.of_le (h : m ≤ n) : Dom m n := fun _ hx => Submodule.subset_span (h hx)
@[simp] theorem Dom.rfl : Dom m m := .of_le le_rfl
theorem Dom.trans (h : Dom m n) (h' : Dom n k) : Dom m k := fun _ hx => Submodule.span_le.2 h' (h hx)
theorem Dom.sup (h : Dom m n) (h' : Dom m' n) : Dom (m ⊔ m') n := Set.union_subset h h'
theorem Dom.inl (h : Dom m n) : Dom m (n ⊔ n') := h.trans (.of_le le_sup_left)
theorem Dom.inr (h : Dom m n') : Dom m (n ⊔ n') := h.trans (.of_le le_sup_right)
theorem up_subset {N : Submodule (RealShiftAlgebra R) (Row R κ)} (h : m.1 ⊆ N) (e : ℝ) : (up e m).1 ⊆ N := by
  rintro _ ⟨x, hx, rfl⟩; exact N.smul_mem _ (h hx)
theorem Dom.up (h : Dom m n) (e : ℝ) : Dom (up e m) n := up_subset h e
theorem dom_up (e : ℝ) : Dom m (up e m) := by simpa using (Dom.rfl (m := up e m)).up (-e)
theorem Dom.map (h : Dom m n) (φ : Row R κ →ₗ[RealShiftAlgebra R] Row R ι) : Dom (m.map φ) (n.map φ) := by
  rintro _ ⟨x, hx, e⟩; exact e ▸ Submodule.apply_mem_span_image_of_mem_span φ (h hx)

section
variable [IsOrder O]

theorem up_le_up {a b : ℝ} (h : a ≤ b) : RowsInSpan O (up a m) (up b m) := by
  rintro _ ⟨x, hx, rfl⟩
  convert Submodule.smul_mem (Submodule.span O (up b m).1) ⟨sh R (b - a), IsOrder.sh_mem (by linarith)⟩
    (Submodule.subset_span ⟨x, hx, rfl⟩) using 1
  simp [upL_apply, Subring.smul_def, smul_smul, ← sh_add, show b - a + -b = -a by ring]

theorem le_up {e : ℝ} (h : 0 ≤ e) : RowsInSpan O m (up e m) := by simpa using up_le_up (O := O) (m := m) h

variable (O) in
theorem Dom.eventually (h : Dom m n) : ∀ᶠ e in atTop, RowsInSpan O m (Cube.up e n) := by
  refine (m.2.eventually_all (p := fun x e => x ∈ Submodule.span O (Cube.up e n).1)).2 fun x hx => ?_
  obtain ⟨r, a, y, e⟩ := Submodule.mem_span_set'.1 (h hx)
  choose b hb using fun i => IsOrder.bounded (O := O) (a i)
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop (b i)] with c hc
  refine e ▸ sum_mem fun i _ => ?_
  convert Submodule.smul_mem _ (⟨_, hb i⟩ : O) (up_le_up (O := O) (m := n) (hc i) ⟨_, (y i).2, Eq.refl _⟩) using 1
  simp [upL_apply, Subring.smul_def, smul_smul, sh_comm (b i) (a i), mul_assoc, ← sh_add]

end

abbrev GaugeFun (R : Type) [Ring R] (κ : Type) := Rows R κ → Rows R κ → ℝ≥0∞

structure IsGauge (O : Subring (RealShiftAlgebra R)) (F : GaugeFun R κ) : Prop where
  zero {m n : Rows R κ} : RowsInSpan O m n → F m n = 0
  chain (m m' n : Rows R κ) : F (m ⊔ m') n = F m n + F m' (n ⊔ m)
  anti (m n n' : Rows R κ) : F m (n ⊔ n') ≤ F m n

def cut (F : GaugeFun R κ) (N : Submodule (RealShiftAlgebra R) (Row R κ)) : GaugeFun R κ :=
  fun m n => ⨅ k : {k : Rows R κ // k.1 ⊆ N}, F m (n ⊔ k)

theorem cut_le (F : GaugeFun R κ) {N : Submodule (RealShiftAlgebra R) (Row R κ)} (h : k.1 ⊆ N) :
    cut F N m n ≤ F m (n ⊔ k) := iInf_le_of_le ⟨k, h⟩ le_rfl

theorem le_cut {F : GaugeFun R κ} {N : Submodule (RealShiftAlgebra R) (Row R κ)} {x}
    (h : ∀ k : Rows R κ, k.1 ⊆ N → x ≤ F m (n ⊔ k)) : x ≤ cut F N m n := le_iInf fun k => h k k.2

def Flat (F : GaugeFun R κ) : Prop := ∀ e m n, F (up e m) (up e n) = F m n

theorem Flat.of_le {F : GaugeFun R κ} (h : ∀ e m n, F (up e m) (up e n) ≤ F m n) : Flat F :=
  fun e m n => (h e m n).antisymm (by simpa using h (-e) (up e m) (up e n))

theorem Flat.cut {F : GaugeFun R κ} (h : Flat F) (N) : Flat (cut F N) :=
  .of_le fun e m n => le_cut fun k hk => (cut_le F (up_subset hk e)).trans (by rw [← up_sup, h])

namespace IsGauge
variable {F G : GaugeFun R κ} (h : IsGauge O F)
include h

theorem split (l : RowsInSpan O m k) (n) : F k n = F m n + F k (n ⊔ m) := by
  rw [← h.chain, sup_comm, h.chain, h.zero l.inr, add_zero]

theorem mono (l : RowsInSpan O m m') (l' : RowsInSpan O n' n) : F m n ≤ F m' n' :=
  calc F m n ≤ F (n' ⊔ m') n := by rw [h.split l.inr]; exact le_self_add
    _ ≤ F m' n' := by rw [h.chain, h.zero l', zero_add, sup_comm]; exact h.anti ..

theorem congr (l : RowsInSpan O m m') (l₁ : RowsInSpan O m' m) (l' : RowsInSpan O n n') (l₂ : RowsInSpan O n' n) : F m n = F m' n' :=
  (h.mono l l₂).antisymm (h.mono l₁ l')

theorem tower (l : RowsInSpan O n m) (l' : RowsInSpan O m k) : F k n = F m n + F k m := by
  rw [h.split l', h.congr (m := k) .rfl .rfl (l.sup .rfl) RowsInSpan.rfl.inr]

theorem count (h' : IsGauge O G) (le : G ≤ F) (l : RowsInSpan O m k) (e : F k n ≤ G k n) (f : G k n ≠ ⊤) :
    F m n = G m n ∧ F k (n ⊔ m) = G k (n ⊔ m) := by
  rw [h.split l] at e; rw [h'.split l] at e f
  rw [ENNReal.add_ne_top] at f
  exact ⟨le_antisymm (ENNReal.le_of_add_le_add_right f.2 ((add_le_add le_rfl (le _ _)).trans e)) (le _ _),
    le_antisymm (ENNReal.le_of_add_le_add_left f.1 ((add_le_add (le _ _) le_rfl).trans e)) (le _ _)⟩

theorem map (φ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) : IsGauge O fun m n => F (m.map φ) (n.map φ) :=
  ⟨fun l => h.zero (l.map φ), by simp [h.chain], by simp [h.anti]⟩

theorem cut (N : Submodule (RealShiftAlgebra R) (Row R κ)) : IsGauge O (cut F N) where
  zero l := le_zero_iff.1 ((cut_le F (k := ⊥) (by simp)).trans (h.zero l.inl).le)
  anti m n n' := iInf_mono fun k => h.mono .rfl (.of_le (by order))
  chain m m' n := by
    unfold Cube.cut
    rw [ENNReal.iInf_add_iInf]
    · simp only [h.chain, sup_right_comm n m]
    exact fun i j => ⟨⟨i.1 ⊔ j.1, Set.union_subset i.2 j.2⟩, add_le_add (h.mono .rfl (.of_le (by dsimp; order))) (h.mono .rfl (.of_le (by dsimp; order)))⟩

theorem cut_congr {N : Submodule (RealShiftAlgebra R) (Row R κ)} {φ ψ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ}
    (e : ∀ x, φ x - ψ x ∈ N) (m n : Rows R ι) :
    Cube.cut F N (m.map φ) (n.map φ) ≤ Cube.cut F N (m.map ψ) (n.map ψ) := by
  refine le_cut fun k hk => ?_
  have key (φ ψ : Row R ι →ₗ[RealShiftAlgebra R] Row R κ) (m : Rows R ι) : RowsInSpan O (m.map φ) (m.map (φ - ψ) ⊔ m.map ψ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← sub_add_cancel (φ x) (ψ x)]
    exact add_mem (Submodule.subset_span (.inl ⟨x, hx, rfl⟩)) (Submodule.subset_span (.inr ⟨x, hx, rfl⟩))
  refine (cut_le F (k := k ⊔ m.map (φ - ψ) ⊔ n.map (ψ - φ)) ?_).trans ((h.mono (key φ ψ m) .rfl).trans ?_)
  · rintro _ ((hx | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩)
    exacts [hk hx, e x, by simpa using neg_mem (e x)]
  rw [h.chain, h.zero (.of_le (by order)), zero_add]
  exact h.mono .rfl (((key ψ φ n).trans (.of_le (by order))).sup (.of_le (by order)))

variable [IsOrder O]

theorem antitone_up (m n g : Rows R κ) : Antitone fun b => F m (n ⊔ up b g) :=
  fun _ _ l => h.mono .rfl (RowsInSpan.rfl.sup_sup (up_le_up l))

theorem tendsto_cut (m n g : Rows R κ) :
    Tendsto (fun b => F m (n ⊔ up b g)) atTop (𝓝 (Cube.cut F (.span _ g.1) m n)) := by
  convert tendsto_atTop_iInf (h.antitone_up m n g)
  refine le_antisymm (le_iInf fun b => cut_le F (Dom.rfl.up b)) (le_cut fun k (hk : Dom k g) => ?_)
  obtain ⟨b, hb⟩ := (hk.eventually O).exists
  exact iInf_le_of_le b (h.mono .rfl (RowsInSpan.rfl.sup_sup hb))

theorem rank_eq (fl : Flat F) {r : ℝ} (hr : ∀ e, 0 ≤ e → F (up e n) n = .ofReal (e * r))
    (d : Dom k n) (d' : Dom n k) {e : ℝ} (he : 0 ≤ e) : F (up e k) k = .ofReal (e * r) := by
  obtain ⟨a, ha⟩ := (d'.eventually O).exists
  obtain ⟨b, hb, b0⟩ := (((d.up a).eventually O).and (eventually_ge_atTop 0)).exists
  have fin : F (up a k) n ≠ ⊤ := ne_top_of_le_ne_top (by simp [hr b b0]) (h.mono hb .rfl)
  have t := (h.tower ha (le_up he)).symm.trans (h.tower (le_up he) (ha.up e))
  rw [fl, hr e he, add_comm (ENNReal.ofReal _), ENNReal.add_right_inj fin] at t
  rw [← t, ← fl a, up_up, up_up, add_comm]

end IsGauge
end GaussianFoundations.Cube
end
end

-- Cube/Height/ConstantGauge.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology
open scoped ENNReal

variable {R J : Type} [Ring R] {ι κ μ : Type}

def lift (f : Matrix ι κ R) : Matrix ι κ (RealShiftAlgebra R) := f.map AddMonoidAlgebra.singleZeroRingHom

def lin [Fintype ι] (f : Matrix ι κ R) : Row R ι →ₗ[RealShiftAlgebra R] Row R κ := (lift f).vecMulLinear

theorem lin_apply [Fintype ι] (f : Matrix ι κ R) (x : Row R ι) : lin f x = x ᵥ* lift f := rfl
theorem lift_mul [Fintype κ] (f : Matrix ι κ R) (g : Matrix κ μ R) : lift (f * g) = lift f * lift g :=
  Matrix.map_mul
@[simp] theorem lift_one [DecidableEq κ] : lift (1 : Matrix κ κ R) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

def rows [Finite ι] (f : Matrix ι κ R) : Rows R κ := .of (lift f)

open Classical in
instance [Finite κ] : One (Rows R κ) := ⟨rows (1 : Matrix κ κ R)⟩

variable [Fintype ι] [Fintype κ] [Fintype μ]

@[simp] theorem rows_one [DecidableEq κ] : rows (1 : Matrix κ κ R) = 1 := by
  change _ = rows _; congr!
@[simp] theorem map_lin_lin (f : Matrix ι κ R) (g : Matrix κ μ R) (m : Rows R ι) :
    (m.map (lin f)).map (lin g) = m.map (lin (f * g)) := by
  rw [Rows.map_map]; congr 1; exact LinearMap.ext fun x => by simp [lin_apply, lift_mul]
@[simp] theorem map_lin_one [DecidableEq κ] (m : Rows R κ) : m.map (lin (1 : Matrix κ κ R)) = m := by apply Rows.ext; ext; simp [lin_apply]
@[simp] theorem rows_map_lin (f : Matrix ι κ R) (g : Matrix κ μ R) : (rows f).map (lin g) = rows (f * g) := by
  rw [rows, rows, lift_mul]; exact Rows.map_of ..
@[simp] theorem one_map_lin (g : Matrix κ μ R) : (1 : Rows R κ).map (lin g) = rows g := by
  classical rw [← rows_one, rows_map_lin, Matrix.one_mul]
theorem of_fromRows (f : Matrix ι κ (RealShiftAlgebra R)) (g : Matrix μ κ (RealShiftAlgebra R)) :
    Rows.of (f.fromRows g) = .of f ⊔ .of g := Rows.ext (Set.Sum.elim_range ..)
@[simp] theorem rows_fromRows (f : Matrix ι κ R) (g : Matrix μ κ R) : rows (f.fromRows g) = rows f ⊔ rows g := by
  rw [rows, lift, fromRows_map, of_fromRows]; rfl
theorem lin_mem (f : Matrix ι κ R) (x) : lin f x ∈ Submodule.span (RealShiftAlgebra R) (rows f).1 :=
  (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, (vecMul_eq_sum ..).symm⟩
theorem dom_map_lin (f : Matrix ι κ R) (m : Rows R ι) : Dom (m.map (lin f)) (rows f) := by
  rintro _ ⟨x, -, rfl⟩; exact lin_mem f x
theorem dom_one (m : Rows R κ) : Dom m 1 := by classical simpa using dom_map_lin (1 : Matrix κ κ R) m
theorem up_rows (f : Matrix ι κ R) (b : ℝ) : up b (rows f) = .of (f.map (AddMonoidAlgebra.single (-b))) := by
  refine (Rows.map_of _ _).trans (congrArg Rows.of (funext₂ fun i k => ?_))
  simp [upL_apply, lift, sh]

theorem tendsto_increment {φ : ℝ → ℝ} {e r : ℝ} (he : 0 < e) (h : Monotone fun b => φ (b + e) - φ b)
    (t : Tendsto (fun b => φ b / b) atTop (𝓝 r)) : Tendsto (fun b => φ (b + e) - φ b) atTop (𝓝 (e * r)) := by
  have key (b : ℝ) : Tendsto (fun n : ℕ => (φ (b + n * e) - φ b) / n) atTop (𝓝 (e * r)) := by
    have u : Tendsto (fun n : ℕ => b + n * e) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const he)
    have := (((tendsto_const_div_atTop_nhds_zero_nat b).add_const e).mul (t.comp u)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (φ b))
    simp only [zero_add, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [u.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h1 h2
    simp only [Function.comp]; field_simp
  refine tendsto_atTop_isLUB h ⟨?_, fun c hc => le_of_tendsto (key 0) ?_⟩
  · rintro _ ⟨b, rfl⟩
    refine ge_of_tendsto (key b) ((eventually_gt_atTop 0).mono fun n hn => (le_div_iff₀ (by positivity)).2 ?_)
    clear hn; induction n with
    | zero => simp
    | succ n ih =>
      have := h (le_add_of_nonneg_right (by positivity) : b ≤ b + n * e)
      push_cast at *; rw [add_mul, one_mul, ← add_assoc]; linarith
  · refine (eventually_gt_atTop 0).mono fun n hn => (div_le_iff₀ (by positivity)).2 ?_
    clear hn; induction n with
    | zero => simp
    | succ n ih =>
      have := hc ⟨0 + n * e, rfl⟩
      push_cast at *; rw [add_mul, one_mul, ← add_assoc]; linarith

variable {O : Subring (RealShiftAlgebra R)} {ρ : ConstFun J R} {ℓ : ConstFun J (RealShiftAlgebra R)} {C : κ → J} {m n : Rows R κ}

variable (ℓ C) in
def len (m : Rows R κ) : ℝ := have := m.2.fintype; ℓ (.of fun x : m.1 => x.1) C

variable (ℓ C) in
def cond : GaugeFun R κ := fun m n => .ofReal (len ℓ C (n ⊔ m) - len ℓ C n)

variable (ℓ C) in
def sat : GaugeFun R κ := fun m n => ⨆ b, cond ℓ C (up b m) (up b n)

theorem Rows.exists_of (m : Rows R κ) : ∃ (ι : Type) (_ : Fintype ι) (f : Matrix ι κ (RealShiftAlgebra R)), m = .of f :=
  have := m.2.fintype; ⟨m.1, this, fun x => x.1, Rows.ext Subtype.range_coe.symm⟩

def Plain (a : Matrix κ μ (RealShiftAlgebra R)) (C : κ → J) (C' : μ → J) : Prop :=
  ∀ k k', a k k' = 0 ∨ C k = C' k' ∧ ∃ e, 0 ≤ e ∧ a k k' = sh R e

namespace IsLength
variable (h : IsLength O ρ ℓ)
include h

theorem isOrder : IsOrder O := ⟨h.sh_mem _, h.bounded⟩

theorem le {f : Matrix ι κ (RealShiftAlgebra R)} {g : Matrix μ κ (RealShiftAlgebra R)} (l : RowsInSpan O (.of f) (.of g)) : ℓ f C ≤ ℓ g C := by
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun O).1 (l ⟨i, rfl⟩)
  convert h.left (.of fun i j => (a i j).1) g C fun i j => (a i j).2
  funext i k; simp [← ha i, Matrix.mul_apply, Subring.smul_def]

theorem len_of (f : Matrix ι κ (RealShiftAlgebra R)) : len ℓ C (.of f) = ℓ f C := by
  let _ := (Rows.of f).2.fintype
  exact le_antisymm (h.le (.of_le Subtype.range_coe.le)) (h.le (.of_le Subtype.range_coe.ge))

theorem len_nonneg (m : Rows R κ) : 0 ≤ len ℓ C m := by
  obtain ⟨_, _, f, rfl⟩ := m.exists_of; rw [h.len_of]; exact h.nonneg ..

theorem len_mono (l : RowsInSpan O m n) : len ℓ C m ≤ len ℓ C n := by
  obtain ⟨_, _, f, rfl⟩ := m.exists_of; obtain ⟨_, _, g, rfl⟩ := n.exists_of
  rw [h.len_of, h.len_of]; exact h.le l

theorem len_submod (m m' n : Rows R κ) :
    len ℓ C (m ⊔ (m' ⊔ n)) + len ℓ C n ≤ len ℓ C (m ⊔ n) + len ℓ C (m' ⊔ n) := by
  obtain ⟨_, _, f, rfl⟩ := m.exists_of; obtain ⟨_, _, f', rfl⟩ := m'.exists_of
  obtain ⟨_, _, g, rfl⟩ := n.exists_of
  simpa only [← h.len_of, of_fromRows] using h.submod f f' g C

theorem gauge_cond (C : κ → J) : IsGauge O (cond ℓ C) where
  zero l := by simpa [cond] using h.len_mono (RowsInSpan.rfl.sup l)
  chain m m' n := by
    unfold cond
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.len_mono RowsInSpan.rfl.inl)) (sub_nonneg.2 (h.len_mono RowsInSpan.rfl.inl)),
      sup_assoc]; congr 1; ring
  anti m n n' := ENNReal.ofReal_le_ofReal <| by
    have := h.len_submod (C := C) m n' n
    rw [sup_comm m, sup_comm m, sup_comm n'] at this; linarith

theorem cond_map {a : Matrix κ μ (RealShiftAlgebra R)} {C'} (ha : Plain a C C') (m n : Rows R κ) :
    cond ℓ C' (m.map a.vecMulLinear) (n.map a.vecMulLinear) ≤ cond ℓ C m n := by
  obtain ⟨_, _, f, rfl⟩ := m.exists_of; obtain ⟨_, _, g, rfl⟩ := n.exists_of
  have e {ι : Type} [Fintype ι] (f : Matrix ι κ (RealShiftAlgebra R)) : (Rows.of f).map a.vecMulLinear = .of (f * a) :=
    Rows.map_of ..
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sup_comm, sup_comm (Rows.of g), e, e]
  simpa only [← h.len_of, of_fromRows] using h.right f g a C C' ha

theorem monotone_cond (m n : Rows R κ) : Monotone fun b => cond ℓ C (up b m) (up b n) := fun a b l => by
  classical
  have e (m : Rows R κ) : m.map (diagonal fun _ => sh R (b - a)).vecMulLinear = up (a - b) m := by
    unfold up; congr 1; exact LinearMap.ext fun x => funext fun k => by simp [upL_apply, sh_comm]
  simpa [e] using h.cond_map (a := diagonal fun _ => sh R (b - a)) (C := C) (C' := C) (fun k k' => by
    obtain rfl | e := eq_or_ne k k'
    exacts [.inr ⟨rfl, b - a, by linarith, by simp⟩, .inl (by simp [e])]) (up b m) (up b n)

theorem gauge_sat (C : κ → J) : IsGauge O (sat ℓ C) where
  zero l := by simp [sat, (h.gauge_cond C).zero (l.up _)]
  chain m m' n := by
    unfold sat
    rw [ENNReal.iSup_add_iSup_of_monotone (h.monotone_cond ..) (h.monotone_cond ..)]
    simp [(h.gauge_cond C).chain]
  anti m n n' := iSup_mono fun b => by simp [(h.gauge_cond C).anti]

omit h in
theorem flat_sat : Flat (sat ℓ C) := .of_le fun e m n => iSup_le fun b => le_iSup_of_le (b + e) (by simp)

omit h in
theorem cond_le_sat : cond ℓ C ≤ sat ℓ C := fun m n => le_iSup_of_le (0 : ℝ) (by simp)

theorem sat_map {a : Matrix κ μ (RealShiftAlgebra R)} {C'} (ha : Plain a C C') (m n : Rows R κ) :
    sat ℓ C' (m.map a.vecMulLinear) (n.map a.vecMulLinear) ≤ sat ℓ C m n :=
  iSup_mono fun b => by simpa using h.cond_map ha (up b m) (up b n)

theorem len_up_sup {a b : ℝ} (l : a ≤ b) : len ℓ C (up a m ⊔ up b m) = len ℓ C (up b m) :=
  have := h.isOrder
  (h.len_mono ((up_le_up l).sup .rfl)).antisymm (h.len_mono RowsInSpan.rfl.inr)

theorem sat_rank (f : Matrix ι κ R) (e : ℝ) (he : 0 ≤ e) :
    sat ℓ C (up e (rows f)) (rows f) = .ofReal (e * ρ f C) := by
  obtain rfl | pos := he.eq_or_lt
  · simpa using (h.gauge_sat C).zero .rfl
  have := h.isOrder
  have mono := h.monotone_cond (C := C) (up e (rows f)) (rows f)
  refine tendsto_nhds_unique (tendsto_atTop_iSup mono) ?_
  simp only [cond, up_up, h.len_up_sup (le_add_of_nonneg_right he)] at mono ⊢
  refine ENNReal.tendsto_ofReal (tendsto_increment (φ := fun b => len ℓ C (up b (rows f))) pos
    (fun a b l => ?_) (by simpa only [up_rows, h.len_of] using h.slope f C))
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (h.len_mono (up_le_up (by linarith))))).1 (mono l)

theorem sat_eq_cond {f : Matrix ι κ R} (hf : ∀ b, 0 ≤ b → len ℓ C (up b (rows f)) = b * ρ f C)
    (l : RowsInSpan O (rows f) n) (d : Dom m (rows f)) (d' : Dom n (rows f)) : sat ℓ C m n = cond ℓ C m n := by
  have := h.isOrder
  obtain ⟨e, e1, e2, e0⟩ := ((d.eventually O).and ((d'.eventually O).and (eventually_ge_atTop 0))).exists
  have G := h.gauge_sat C
  have G' := h.gauge_cond C
  have := (G.count (n := rows f) G' cond_le_sat e2 (by
    have h0 := hf 0 le_rfl
    have h1 := h.len_up_sup (C := C) (m := rows f) e0
    rw [up_zero] at h0 h1
    simp [h.sat_rank f e e0, cond, h0, h1, hf e e0]) (by simp [cond])).2
  refine (G.count G' cond_le_sat e1 ?_ (by simp [cond])).1
  exact (G.mono .rfl (l.sup .rfl)).trans (this.le.trans (G'.mono .rfl RowsInSpan.rfl.inr))

theorem len_null_sup (z : len ℓ C n = 0) (m : Rows R κ) : len ℓ C (n ⊔ m) = len ℓ C m := by
  have := h.len_submod (C := C) n m ⊥
  have h0 : 0 ≤ len ℓ C ⊥ := h.len_nonneg _
  simp only [sup_bot_eq] at this
  linarith [h.len_mono (C := C) (RowsInSpan.rfl.inr : RowsInSpan O m (n ⊔ m))]

theorem sat_one (m : Rows R κ) : (sat ℓ C m 1).toReal = len ℓ C m := by
  classical
  have st b (hb : 0 ≤ b) : len ℓ C (up b (rows (1 : Matrix κ κ R))) = b * ρ (1 : Matrix κ κ R) C := by
    rw [up_rows, h.len_of, ← h.steep C b hb]; congr 1
    funext i k; by_cases e : i = k <;> simp [Matrix.one_apply, e, sh]
  have z : len ℓ C 1 = 0 := by simpa using st 0 le_rfl
  rw [h.sat_eq_cond st (by simp) (by simp [dom_one]) (by simp), cond, h.len_null_sup z, z, sub_zero]
  exact ENNReal.toReal_ofReal (h.len_nonneg _)

end IsLength
end GaussianFoundations.Cube
end
end

-- Cube/Height/DefinableSubspaces.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology Lin.Sub
open scoped ENNReal

variable {R J : Type} [Ring R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]
  {O : Subring (RealShiftAlgebra R)} {ℓ : ConstFun J (RealShiftAlgebra R)}

namespace IsLength
variable {ρ : ConstFun J R} {C : κ → J} (h : IsLength O ρ ℓ)
include h

theorem exhaust (m n k : Rows R κ) :
    Tendsto (fun b => sat ℓ C m (n ⊔ up (-b) k)) atTop (𝓝 (sat ℓ C m n)) := by
  have := h.isOrder
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => .of_forall fun b => ((h.gauge_sat C).anti ..).trans_lt hx⟩
  obtain ⟨a, ha⟩ := lt_iSup_iff.1 hx
  filter_upwards [(dom_one (up a k)).eventually O] with b hb
  have z : len ℓ C 1 = 0 := by rw [← h.sat_one, (h.gauge_sat C).zero .rfl]; rfl
  refine ha.trans_le (le_iSup_of_le a (le_trans ?_ ((h.gauge_cond C).mono (n := 1 ⊔ up a n) .rfl ?_)))
  · simp [cond, sup_assoc, h.len_null_sup z]
  · rw [up_sup]; exact RowsInSpan.rfl.inr.sup (RowsInSpan.inl (by simpa [add_comm] using hb.up (-b)))

theorem cut_rank (f : Matrix ι κ R) (g : Matrix μ κ R) {e : ℝ} (he : 0 ≤ e) :
    cut (sat ℓ C) (.span _ (rows g).1) (up e (rows f)) (rows f) + .ofReal (e * ρ g C) =
      .ofReal (e * ρ (f.fromRows g) C) := by
  have := h.isOrder
  have G := h.gauge_sat C
  rw [← h.sat_rank g e he]
  refine tendsto_nhds_unique ((G.tendsto_cut ..).add (h.exhaust _ _ (rows f ⊔ up e (rows f))))
    (tendsto_const_nhds.congr fun b => ?_)
  rw [← G.rank_eq (k := rows f ⊔ up b (rows g)) flat_sat (h.sat_rank _) _ _ he, up_sup, G.chain]
  · congr 1; rw [← flat_sat (-b)]; congr 1 <;> simp; order
  all_goals rw [rows_fromRows]
  exacts [Dom.rfl.inl.sup (Dom.rfl.inr.up b), Dom.rfl.inl.sup (dom_up b).inr]

end IsLength

variable (R J ι) in
structure Form where
  (κ μ : Type)
  [fκ : Fintype κ]
  [fμ : Fintype μ]
  C : κ → J
  g : Matrix μ κ R
  p : Matrix ι κ R

instance fgx495_1 : FoundationFieldType (@Form.fκ) := @Form.fκ
instance fgx495_2 : FoundationFieldType (@Form.fμ) := @Form.fμ

variable {L : Lin} [Module R L.M] [Acts R L] {c : J → L.Sub Unit}

namespace Form
variable (φ : Form R J ι) (ψ : Form R J ι') (f : Matrix ι' ι R)

variable (c) in
def sub : L.Sub ι := image φ.p (const (fun k => c (φ.C k)) ⊓ kernel φ.g)
abbrev im : Form R J ι' := ⟨φ.κ, φ.μ, φ.C, φ.g, f * φ.p⟩
abbrev ker : Form R J ι := ⟨φ.κ, φ.μ ⊕ ι', φ.C, φ.g.fromRows (f * φ.p), φ.p⟩
abbrev prod : Form R J (ι ⊕ ι') :=
  ⟨φ.κ ⊕ ψ.κ, φ.μ ⊕ ψ.μ, Sum.elim φ.C ψ.C, fromBlocks φ.g 0 0 ψ.g, fromBlocks φ.p 0 0 ψ.p⟩

theorem sub_im : (φ.im f).sub c = image f (φ.sub c) := (image_image ..).symm
theorem sub_ker : (φ.ker f).sub c = φ.sub c ⊓ kernel f := by
  have (a : φ.μ → L.M) (b : ι' → L.M) : Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff]
  apply GaussianFoundations.Lin.Sub.ext; intro; simp only [sub, mem_image, mem_inf, mem_preimage, mem_bot, act_fromRows, this, act_mul]; aesop
theorem sub_prod : (φ.prod ψ).sub c = (φ.sub c).prod (ψ.sub c) := by
  apply GaussianFoundations.Lin.Sub.ext; intro; simp [sub, ← fromRows_fromCols_eq_fromBlocks, funext_iff]
  exact ⟨fun ⟨x, h⟩ => ⟨⟨fun k => x (.inl k), by tauto⟩, fun k => x (.inr k), by tauto⟩,
    fun ⟨⟨x, h⟩, y, h'⟩ => ⟨Sum.elim x y, by simp; tauto⟩⟩

variable (ℓ) in
def gauge : GaugeFun R ι := fun m n =>
  cut (sat ℓ φ.C) (.span _ (rows φ.g).1) (m.map (lin φ.p)) (n.map (lin φ.p))

theorem gauge_im (m n) : (φ.im f).gauge ℓ m n = φ.gauge ℓ (m.map (lin f)) (n.map (lin f)) := by simp [gauge]

end Form

variable (R c) in
def IsDefinableSubspace (Y : L.Sub ι) : Prop := ∃ φ : Form R J ι, φ.sub c = Y

namespace IsDefinableSubspace
variable {Y : L.Sub ι} {Z : L.Sub ι'}

theorem image (h : IsDefinableSubspace R c Y) (f : Matrix ι' ι R) : IsDefinableSubspace R c (image f Y) := by
  obtain ⟨φ, rfl⟩ := h; exact ⟨_, φ.sub_im f⟩
theorem ker (h : IsDefinableSubspace R c Y) (f : Matrix ι' ι R) : IsDefinableSubspace R c (Y ⊓ kernel f) := by
  obtain ⟨φ, rfl⟩ := h; exact ⟨_, φ.sub_ker f⟩
theorem prod (h : IsDefinableSubspace R c Y) (h' : IsDefinableSubspace R c Z) : IsDefinableSubspace R c (Y.prod Z) := by
  obtain ⟨φ, rfl⟩ := h; obtain ⟨ψ, rfl⟩ := h'; exact ⟨_, φ.sub_prod ψ⟩
theorem const (C : ι → J) : IsDefinableSubspace R c (const fun k => c (C k)) := by
  classical exact ⟨⟨ι, ι, C, 0, 1⟩, by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Form.sub]⟩

end IsDefinableSubspace

variable (c ℓ) in
def gauge (Y : L.Sub ι) : GaugeFun R ι := fun m n => ⨆ φ : {φ : Form R J ι // φ.sub c ≤ Y}, φ.1.gauge ℓ m n

theorem Form.le_gauge {Y : L.Sub ι} (φ : Form R J ι) (h : φ.sub c ≤ Y) : φ.gauge ℓ ≤ Cube.gauge ℓ c Y :=
  fun _ _ => le_iSup_of_le ⟨φ, h⟩ le_rfl

theorem gauge_mono {Y Z : L.Sub ι} (h : Y ≤ Z) : gauge ℓ c Y ≤ gauge ℓ c Z :=
  fun _ _ => iSup_le fun φ => φ.1.le_gauge (φ.2.trans h) _ _

theorem gauge_map {Y : L.Sub ι} {Z : L.Sub ι'} {f : Matrix ι' ι R} (h : ∀ x ∈ Y, act f x ∈ Z) (m n) :
    gauge ℓ c Y (Rows.map (lin f) m) (Rows.map (lin f) n) ≤ gauge ℓ c Z m n :=
  iSup_le fun φ => (φ.1.gauge_im f m n).ge.trans <| Form.le_gauge _
    (by rw [Form.sub_im]; rintro _ ⟨x, hx, rfl⟩; exact h x (φ.2 hx)) _ _

theorem flat_gauge {Y : L.Sub ι} : Flat (gauge ℓ c Y) := fun e m n =>
  iSup_congr fun φ => by simp only [Form.gauge, map_up, IsLength.flat_sat.cut _ e]

variable [Ranked L]

variable (R c) in
abbrev ranks : ConstFun J R := fun _ _ _ _ f C => rk (image f (const fun k => c (C k)))

def graphMap [DecidableEq ι] (f : Matrix ι' ι R) (B : ℝ) : Row R (ι ⊕ ι') →ₗ[RealShiftAlgebra R] Row R ι :=
  (fromRows 1 (sh R (-B) • lift f)).vecMulLinear

theorem mul_sh_smul (a : Matrix ι κ (RealShiftAlgebra R)) (b : Matrix κ μ (RealShiftAlgebra R)) (e : ℝ) :
    a * (sh R e • b) = sh R e • (a * b) := by
  funext i k; simp [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, sh_comm e (a _ _)]

theorem lift_fromBlocks (f : Matrix ι κ R) (g : Matrix ι' μ R) :
    lift (fromBlocks f 0 0 g) = fromBlocks (lift f) 0 0 (lift g) := by simp [lift, fromBlocks_map]

namespace IsLength
variable (h : IsLength O (ranks R c) ℓ) {Y : L.Sub ι}
include h

theorem form_gauge (φ : Form R J ι) : IsGauge O (φ.gauge ℓ) := ((h.gauge_sat _).cut _).map _

theorem form_rank (φ : Form R J ι) (f : Matrix ι' ι R) {e : ℝ} (he : 0 ≤ e) :
    φ.gauge ℓ (up e (rows f)) (rows f) = .ofReal (e * rk (image f (φ.sub c))) := by
  have t := h.cut_rank (C := φ.C) (f * φ.p) φ.g he
  have r : ranks R c ((f * φ.p).fromRows φ.g) φ.C = rk (image f (φ.sub c)) + ranks R c φ.g φ.C := by
    unfold ranks Form.sub
    generalize const (fun k => c (φ.C k)) = X
    rw [← rk_exact .snd, ← rk_map_eq (f := .fst) (X := _ ⊓ _) (by aesop)]
    congr 2 <;> (apply GaussianFoundations.Lin.Sub.ext; intro) <;> aesop
  rw [r, mul_add, ENNReal.ofReal_add (mul_nonneg he (rk_nonneg _)) (mul_nonneg he (rk_nonneg _)),
    ENNReal.add_left_inj (by simp)] at t
  simpa [Form.gauge] using t

theorem form_le {φ : Form R J ι} {ψ : Form R J ι'} (a : Matrix ψ.κ φ.κ (RealShiftAlgebra R)) (t : Matrix ι' ι (RealShiftAlgebra R))
    (u : Matrix ψ.μ φ.μ (RealShiftAlgebra R)) (ha : Plain a ψ.C φ.C) (hp : lift ψ.p * a = t * lift φ.p)
    (hg : lift ψ.g * a = u * lift φ.g) (m n : Rows R ι') :
    φ.gauge ℓ (m.map t.vecMulLinear) (n.map t.vecMulLinear) ≤ ψ.gauge ℓ m n := by
  have e (m : Rows R ι') : (m.map t.vecMulLinear).map (lin φ.p) = (m.map (lin ψ.p)).map a.vecMulLinear := by
    simp only [Rows.map_map]; congr 1; exact LinearMap.ext fun x => by simp [lin_apply, hp]
  refine le_cut fun k (hk : Dom k _) => (cut_le _ ((hk.map a.vecMulLinear).trans ?_)).trans ?_
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (congrFun hg i) (lin_mem φ.g (u i))
  · rw [e, e, ← Rows.map_sup]; exact h.sat_map ha ..

theorem exists_ge (φ ψ : {φ : Form R J ι // φ.sub c ≤ Y}) :
    ∃ χ : {φ : Form R J ι // φ.sub c ≤ Y}, φ.1.gauge ℓ ≤ χ.1.gauge ℓ ∧ ψ.1.gauge ℓ ≤ χ.1.gauge ℓ := by
  classical
  have one (m : Rows R ι) : m.map (1 : Matrix ι ι (RealShiftAlgebra R)).vecMulLinear = m := by apply Rows.ext; ext; simp
  have l : lift (fromCols 1 1 : Matrix ι (ι ⊕ ι) R) = fromCols 1 1 := by
    rw [lift, fromCols_map]; exact congrArg₂ _ lift_one lift_one
  refine ⟨⟨(φ.1.prod ψ.1).im (fromCols 1 1), ?_⟩, fun m n => ?_, fun m n => ?_⟩
  · rw [Form.sub_im, Form.sub_prod]; rintro _ ⟨x, hx, rfl⟩
    simpa using add_mem (φ.2 (mem_prod.1 hx).1) (ψ.2 (mem_prod.1 hx).2)
  · refine le_trans (by rw [one, one]) (h.form_le (φ := φ.1) (fromRows 1 0) 1 (fromRows 1 0) ?_
      (by simp only [lift_mul, l, lift_fromBlocks]; simp [Matrix.mul_assoc, fromBlocks_mul_fromRows, fromCols_mul_fromRows])
      (by simp [lift_fromBlocks, fromBlocks_mul_fromRows]) m n)
    rintro (k | k) k'; swap; exact .inl rfl
    obtain rfl | e := eq_or_ne k k'
    exacts [.inr ⟨rfl, 0, by simp⟩, .inl (by simp [e])]
  · refine le_trans (by rw [one, one]) (h.form_le (φ := ψ.1) (fromRows 0 1) 1 (fromRows 0 1) ?_
      (by simp only [lift_mul, l, lift_fromBlocks]; simp [Matrix.mul_assoc, fromBlocks_mul_fromRows, fromCols_mul_fromRows])
      (by simp [lift_fromBlocks, fromBlocks_mul_fromRows]) m n)
    rintro (k | k) k'; exact .inl rfl
    obtain rfl | e := eq_or_ne k k'
    exacts [.inr ⟨rfl, 0, by simp⟩, .inl (by simp [e])]

theorem isGauge (Y : L.Sub ι) : IsGauge O (gauge ℓ c Y) where
  zero l := by simp [gauge, (h.form_gauge _).zero l]
  anti m n n' := iSup_mono fun φ => (h.form_gauge _).anti ..
  chain m m' n := by
    unfold gauge
    rw [ENNReal.iSup_add_iSup fun φ ψ => (h.exists_ge φ ψ).imp fun _ l => add_le_add (l.1 _ _) (l.2 _ _)]
    simp only [(h.form_gauge _).chain]

theorem rank (d : IsDefinableSubspace R c Y) (f : Matrix ι' ι R) {k : Rows R ι} (d1 : Dom k (rows f)) (d2 : Dom (rows f) k)
    {e : ℝ} (he : 0 ≤ e) : gauge ℓ c Y (up e k) k = .ofReal (e * rk (image f Y)) := by
  have := h.isOrder
  refine (h.isGauge Y).rank_eq flat_gauge (fun e he => le_antisymm (iSup_le fun φ => ?_) ?_) d1 d2 he
  · rw [h.form_rank _ _ he]; gcongr; apply rk_mono; exact AddSubgroup.map_mono (K := (φ.1.sub c).group) φ.2
  · obtain ⟨φ, rfl⟩ := d; rw [← h.form_rank _ _ he]; exact φ.le_gauge le_rfl _ _

theorem rank_full (d : IsDefinableSubspace R c Y) {k : Rows R ι} (d2 : Dom 1 k) {e : ℝ} (he : 0 ≤ e) :
    gauge ℓ c Y (up e k) k = .ofReal (e * rk Y) := by
  classical simpa using h.rank d (1 : Matrix ι ι R) (k := k) (by simp [dom_one]) (by simpa) he

theorem ne_top (d : IsDefinableSubspace R c Y) {m n : Rows R ι} (d2 : Dom 1 n) : gauge ℓ c Y m n ≠ ⊤ := by
  have := h.isOrder
  obtain ⟨e, l, he⟩ := ((((dom_one m).trans d2).eventually O).and (eventually_ge_atTop 0)).exists
  exact ne_top_of_le_ne_top (by simp [h.rank_full d d2 he]) ((h.isGauge Y).mono l .rfl)

theorem iInf_le_ker (d : IsDefinableSubspace R c Y) (f : Matrix ι' ι R) (m : Rows R ι) {n : Rows R ι} (d2 : Dom 1 n) :
    ⨅ b, gauge ℓ c Y m (n ⊔ up b (rows f)) ≤ gauge ℓ c (Y ⊓ kernel f) m n := by
  classical
  have := h.isOrder
  obtain ⟨φ, rfl⟩ := id d
  refine le_trans (le_cut fun k (hk : Dom k _) => ?_) ((φ.ker f).le_gauge (φ.sub_ker f).le m n)
  obtain ⟨b, hb⟩ := (hk.eventually O).exists
  have d3 : Dom 1 (n ⊔ up b (rows f)) := d2.inl
  obtain ⟨e, l, he⟩ := ((((dom_one m).trans d3).eventually O).and (eventually_ge_atTop 0)).exists
  have r := (h.form_gauge φ).rank_eq (k := n ⊔ up b (rows f))
    (fun e m n => by simp only [Form.gauge, map_up, flat_sat.cut _ e])
    (fun e he => h.form_rank φ (1 : Matrix ι ι R) he) (by simp [dom_one]) (by simpa) he
  refine iInf_le_of_le b ?_
  rw [((h.isGauge _).count (h.form_gauge φ) (φ.le_gauge le_rfl) l
    (by rw [r, h.rank_full d d3 he, image_one]) (by rw [r]; simp)).1]
  refine (cut_le _ (Dom.rfl.up b)).trans ((h.gauge_sat _).mono .rfl ((RowsInSpan.rfl.sup_sup hb).trans (.of_le ?_)))
  simp only [rows_fromRows, up_sup, Rows.map_sup, map_up, rows_map_lin]; order

theorem graph_le [DecidableEq ι] (f : Matrix ι' ι R) {B : ℝ} (hB : 0 ≤ B) (m n : Rows R (ι ⊕ ι')) :
    gauge ℓ c Y (m.map (graphMap f B)) (n.map (graphMap f B)) ≤ gauge ℓ c (Y.prod (image f Y)) m n := by
  classical
  have e (m : Rows R (ι ⊕ ι')) :
      up (-B) (m.map (graphMap f B)) = m.map (fromRows (sh R B • 1) (lift f)).vecMulLinear := by
    simp only [up, Rows.map_map]; congr 1
    refine LinearMap.ext fun x => ?_
    refine (congrFun (mul_sh_smul (.of fun _ : Unit => x) _ _) ()).symm.trans (congrArg (x ᵥ* ·) ?_)
    funext i k; cases i <;> simp [← mul_assoc, ← sh_add]
  rw [← flat_gauge (-B), e, e]
  refine iSup_le fun φ => le_trans (h.form_le (ψ := φ.1.prod (φ.1.im f)) (fromRows (sh R B • 1) 1) _
    (fromRows (sh R B • 1) 1) ?_ ?_ ?_ m n) (Form.le_gauge _ ?_ m n)
  · rintro (k | k) k' <;> obtain rfl | e := eq_or_ne k k'
    exacts [.inr ⟨rfl, B, by simpa⟩, .inl (by simp [e]), .inr ⟨rfl, 0, by simp⟩, .inl (by simp [e])]
  iterate 2 simp [lift_fromBlocks, fromBlocks_mul_fromRows, mul_sh_smul, lift_mul]
  rw [Form.sub_prod, Form.sub_im]
  exact fun x ⟨a, y, b, e⟩ => ⟨φ.2 a, y, φ.2 b, e⟩

end IsLength
end GaussianFoundations.Cube
end
end

-- Cube/Height/LocalDegrees.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology Lin.Sub
open scoped ENNReal

variable {R J : Type} [Ring R] {ι κ : Type} [Fintype ι] [Fintype κ] {O : Subring (RealShiftAlgebra R)} {ℓ : ConstFun J (RealShiftAlgebra R)}

variable (R) in
open Classical in
def dg (a : ι → ℝ) : Rows R ι := .of fun i => Pi.single i (sh R (a i))

theorem shiftDiagonal_eq [DecidableEq ι] (a : ι → ℝ) : dg R a = .of fun i => Pi.single i (sh R (a i)) := by unfold dg; congr!

@[simp] theorem shiftDiagonal_zero : dg R (0 : ι → ℝ) = 1 := by
  classical
  rw [← rows_one, rows, lift_one, shiftDiagonal_eq]
  exact congrArg Rows.of (funext₂ fun i k => by simp [Matrix.one_eq_pi_single])

theorem up_shiftDiagonal (e : ℝ) (a : ι → ℝ) : up e (dg R fun i => a i + e) = dg R a := by
  classical
  simp only [shiftDiagonal_eq, up, Rows.map_of, upL_apply, ← Pi.single_smul, smul_eq_mul, ← sh_add, neg_add_cancel_comm_assoc]

theorem dg_map_lin_le_of_single_mem {a : ι → ℝ} {a' : κ → ℝ} {f : Matrix κ ι R}
    (h : ∀ k i, AddMonoidAlgebra.single (a' k - a i) (f k i) ∈ O) : RowsInSpan O ((dg R a').map (lin f)) (dg R a) := by
  classical
  rw [shiftDiagonal_eq, shiftDiagonal_eq, Rows.map_of]; rintro _ ⟨k, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun O).2 ⟨fun i => ⟨_, h k i⟩, funext fun i => ?_⟩
  simp [lin_apply, Pi.single_apply, Subring.smul_def, lift, sh]

theorem dg_anti₂ [IsOrder O] {a a' : ι → ℝ} (h : a ≤ a') : RowsInSpan O (dg R a') (dg R a) := by
  classical
  simpa using dg_map_lin_le_of_single_mem (O := O) (a := a) (a' := a') (f := 1) fun k i => by
    obtain rfl | e := eq_or_ne k i
    exacts [by rw [Matrix.one_apply_eq]; exact IsOrder.sh_mem (sub_nonneg.2 (h k)), by simp [e]]

theorem dom_one_dg (a : ι → ℝ) : Dom 1 (dg R a) := by
  classical
  have := (dg_map_lin_le_of_single_mem (O := (⊤ : Subring (RealShiftAlgebra R))) (a := a) (a' := 0) (f := (1 : Matrix ι ι R)) (by simp)).dom
  rwa [map_lin_one, shiftDiagonal_zero] at this

theorem dg_sum_elim_eq_map_sup_map [DecidableEq ι] [DecidableEq κ] (a : ι → ℝ) (b : κ → ℝ) : dg R (Sum.elim a b) =
    (dg R a).map (lin (fromCols 1 0)) ⊔ (dg R b).map (lin (fromCols 0 1)) := by
  simp only [shiftDiagonal_eq, Rows.map_of]
  refine Rows.ext (Eq.trans (congrArg Set.range ?_) (Set.Sum.elim_range ..))
  funext i k; cases i <;> cases k <;>
    simp [lin_apply, lift, Pi.single_apply, Matrix.one_apply, eq_comm, -AddMonoidAlgebra.singleZeroRingHom_apply]

theorem rows_ofMat_le (f : Mat ι κ) : RowsInSpan O (rows (ofMat R f)) 1 := by
  simpa using dg_map_lin_le_of_single_mem (O := O) (a := 0) (a' := 0) (f := ofMat R f) fun k i => by
    simpa [ofMat, AddMonoidAlgebra.intCast_def] using intCast_mem O (f.row k i)

theorem map_fst_graph [DecidableEq ι] (f : Matrix κ ι R) (B) (m : Rows R ι) :
    (m.map (lin (fromCols 1 0))).map (graphMap f B) = m := by
  apply Rows.ext; ext; simp [graphMap, lin_apply, lift, fromCols_map, -AddMonoidAlgebra.singleZeroRingHom_apply]

theorem map_snd_graph [DecidableEq ι] [DecidableEq κ] (f : Matrix κ ι R) (B) (m : Rows R κ) :
    (m.map (lin (fromCols 0 1))).map (graphMap f B) = up B (m.map (lin f)) := by
  simp only [up, Rows.map_map]; congr 1
  refine LinearMap.ext fun x => Eq.trans (b := x ᵥ* (sh R (-B) • lift f)) ?_
    (congrFun (mul_sh_smul (.of fun _ : Unit => x) _ _) ())
  simp [graphMap, lin_apply, lift, fromCols_map, -AddMonoidAlgebra.singleZeroRingHom_apply]

variable {L : Lin} [Module R L.M] [Acts R L] [Ranked L] {c : J → L.Sub Unit}

variable (ℓ c) in
def ell (Y : L.Sub ι) (m n : Rows R ι) : ℝ := (gauge ℓ c Y m n).toReal

variable (ℓ c) in
def delta (a : ι → ℝ) (Y : L.Sub ι) : ℝ := ell ℓ c Y 1 (dg R a) - ell ℓ c Y (dg R a) 1

namespace IsLength
variable (h : IsLength O (ranks R c) ℓ) {Y Y' : L.Sub ι} {Z : L.Sub κ} {m n k : Rows R ι} {a a' : ι → ℝ}
include h

theorem ell_chain (d : IsDefinableSubspace R c Y) (dn : Dom 1 n) (m m') :
    ell ℓ c Y (m ⊔ m') n = ell ℓ c Y m n + ell ℓ c Y m' (n ⊔ m) := by
  rw [ell, (h.isGauge Y).chain, ENNReal.toReal_add (h.ne_top d dn) (h.ne_top d dn.inl)]; rfl

theorem ell_split (d : IsDefinableSubspace R c Y) (dn : Dom 1 n) (l : RowsInSpan O m k) :
    ell ℓ c Y k n = ell ℓ c Y m n + ell ℓ c Y k (n ⊔ m) := by
  rw [ell, (h.isGauge Y).split l, ENNReal.toReal_add (h.ne_top d dn) (h.ne_top d dn.inl)]; rfl

theorem ell_sup (l : RowsInSpan O k n) (m) : ell ℓ c Y m (k ⊔ n) = ell ℓ c Y m n :=
  congrArg ENNReal.toReal ((h.isGauge Y).congr .rfl .rfl (l.sup .rfl) RowsInSpan.rfl.inr)

theorem ell_up (d : IsDefinableSubspace R c Y) (dn : Dom 1 n) {e : ℝ} (he : 0 ≤ e) : ell ℓ c Y (up e n) n = e * rk Y := by
  rw [ell, h.rank_full d dn he, ENNReal.toReal_ofReal (mul_nonneg he (rk_nonneg _))]

theorem ell_retract [DecidableEq ι] {f : Matrix ι κ R} (g : Matrix κ ι R) (hf : ∀ x ∈ Z, act f x ∈ Y)
    (hg : ∀ x ∈ Y, act g x ∈ Z) (e : f * g = 1) {k : Rows R κ} (l : RowsInSpan O (n.map (lin f)) k)
    (l' : RowsInSpan O (k.map (lin g)) n) : ell ℓ c Z (m.map (lin f)) k = ell ℓ c Y m n :=
  congrArg _ <| (((h.isGauge Z).mono .rfl l).trans (gauge_map hf ..)).antisymm <|
    ((h.isGauge Y).mono (by simp [e]) l').trans (gauge_map hg ..)

theorem ell_const (C : ι → J) (m) : ell ℓ c (const fun k => c (C k)) m 1 = len ℓ C m := by
  classical
  have := h.isOrder
  obtain ⟨e, l, he⟩ := (((dom_one m).eventually O).and (eventually_ge_atTop 0)).exists
  have r := h.sat_rank (C := C) (1 : Matrix ι ι R) e he
  rw [rows_one] at r
  rw [← h.sat_one, ell, ((h.isGauge _).count (h.gauge_sat C) (fun m n => ?_) l
    (by simp [r, ranks, h.rank_full (.const C) .rfl he]) (by simp [r])).1]
  refine le_trans (le_cut fun k hk => (h.gauge_sat C).mono (by simp) (RowsInSpan.sup (by simp) fun x hx => ?_))
    (Form.le_gauge ⟨ι, Empty, C, 0, 1⟩ (by simp [Form.sub]) m n)
  simp [show x = 0 by simpa [show (rows (0 : Matrix Empty ι R)).1 = ∅ from Set.range_eq_empty _] using hk hx]

theorem delta_sub (d : IsDefinableSubspace R c Y) (l : a ≤ a') :
    delta ℓ c a' Y - delta ℓ c a Y = ell ℓ c Y (dg R a) (dg R a') := by
  have := h.isOrder
  have h1 := h.ell_chain d (dom_one_dg a') (dg R a) 1
  rw [sup_comm, h.ell_chain d (dom_one_dg a'), h.ell_sup (dg_anti₂ l), sup_comm] at h1
  unfold delta; linarith [h.ell_split d .rfl (dg_anti₂ l)]

theorem delta_add (d : IsDefinableSubspace R c Y) (a : ι → ℝ) (e : ℝ) :
    delta ℓ c (fun i => a i + e) Y = delta ℓ c a Y + e * rk Y := by
  have key (a : ι → ℝ) (e) (he : 0 ≤ e) : delta ℓ c (fun i => a i + e) Y - delta ℓ c a Y = e * rk Y := by
    rw [h.delta_sub d fun i => by simpa, ← up_shiftDiagonal e a, h.ell_up d (dom_one_dg _) he]
  obtain he | he := le_total 0 e
  · linarith [key a e he]
  · have := key (fun i => a i + e) (-e) (by simpa); simp only [add_neg_cancel_right] at this; linarith

theorem delta_prod (d : IsDefinableSubspace R c Y) (d' : IsDefinableSubspace R c Z) (a : ι → ℝ) (b : κ → ℝ) :
    delta ℓ c (Sum.elim a b) (Y.prod Z) = delta ℓ c a Y + delta ℓ c b Z := by
  classical
  have z {ι κ : Type} [Fintype ι] (m : Rows R ι) (n : Rows R κ) : RowsInSpan O (m.map (lin 0)) n := by
    rintro _ ⟨x, -, rfl⟩; simp [lin_apply, lift]
  have key (a a' b b') : ell ℓ c (Y.prod Z) (dg R (Sum.elim a b)) (dg R (Sum.elim a' b')) =
      ell ℓ c Y (dg R a) (dg R a') + ell ℓ c Z (dg R b) (dg R b') := by
    rw [dg_sum_elim_eq_map_sup_map a, h.ell_chain (d.prod d') (dom_one_dg _), dg_sum_elim_eq_map_sup_map]; congr 1
    · exact h.ell_retract (fromRows 1 0) (by simp +contextual) (by simp) (by simp [fromCols_mul_fromRows])
        RowsInSpan.rfl.inl (by simp [fromCols_mul_fromRows, z])
    · exact h.ell_retract (fromRows 0 1) (by simp) (by simp) (by simp [fromCols_mul_fromRows])
        RowsInSpan.rfl.inr.inl (by simp [fromCols_mul_fromRows, z])
  have h1 := key a 0 b 0
  have h2 := key 0 a 0 b
  simp only [Sum.elim_zero_zero, shiftDiagonal_zero] at h1 h2
  unfold delta; linarith

theorem tendsto_graph [DecidableEq ι] (d : IsDefinableSubspace R c Y) (f : Matrix κ ι R) (m) :
    Tendsto (fun B => ell ℓ c Y (up B (rows f) ⊔ Rows.map (graphMap f B) m) 1 - ell ℓ c Y (up B (rows f)) 1)
      atTop (𝓝 (ell ℓ c ((Y ⊓ kernel f).prod (image f Y)) m 1)) := by
  classical
  have := h.isOrder
  have dX := (d.ker f).prod (d.image f)
  set X := (Y ⊓ kernel f).prod (image f Y)
  have one B : Rows.map (graphMap f B) 1 = 1 ⊔ up B (rows f) := by
    rw [← shiftDiagonal_zero, ← Sum.elim_zero_zero, dg_sum_elim_eq_map_sup_map, Rows.map_sup, map_fst_graph, map_snd_graph]; simp
  simp only [h.ell_chain d .rfl, add_sub_cancel_left, ← one]
  have upper (m n) (l : RowsInSpan O 1 n) x (hx : ell ℓ c X m n < x) :
      ∀ᶠ B in atTop, ell ℓ c Y (m.map (graphMap f B)) (n.map (graphMap f B)) < x := by
    have i := h.iInf_le_ker (d.prod (d.image f)) (f * fromCols (1 : Matrix ι ι R) (0 : Matrix ι κ R)) m l.dom
    rw [show Y.prod (image f Y) ⊓ _ = X by apply GaussianFoundations.Lin.Sub.ext; intro; simp [X]; tauto] at i
    obtain ⟨b, hb⟩ := iInf_lt_iff.1 (i.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt (h.ne_top dX l.dom)).2 hx))
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 0] with B l1 l2
    refine ENNReal.toReal_lt_of_lt_ofReal ((((h.isGauge Y).mono .rfl ?_).trans (h.graph_le f l2 _ _)).trans_lt hb)
    rw [Rows.map_sup, map_up, ← rows_map_lin, map_fst_graph]
    exact RowsInSpan.rfl.sup (.trans (by rw [one]; exact (up_le_up l1).inr) (l.map _))
  refine tendsto_order.2 ⟨fun x hx => ?_, upper m 1 .rfl⟩
  obtain ⟨e, l, he⟩ := (((dom_one m).eventually O).and (eventually_ge_atTop 0)).exists
  have s := h.ell_split dX .rfl l
  rw [h.ell_up dX .rfl he, rk_prod, rk_kernel_add_image] at s
  filter_upwards [upper (up e 1) (1 ⊔ m) RowsInSpan.rfl.inl (e * rk Y - x) (by linarith)] with B hB
  have dB : Dom 1 (Rows.map (graphMap f B) 1) := by rw [one]; exact Dom.rfl.inl
  have s := h.ell_split d dB (l.map (graphMap f B))
  rw [map_up, h.ell_up d dB he] at s; rw [map_up, Rows.map_sup] at hB; linarith

theorem det_le (d : IsDefinableSubspace R c Y) {f : Matrix κ ι R} {a : ι → ℝ} {a' : κ → ℝ}
    (hf : ∀ k i, AddMonoidAlgebra.single (a' k - a i) (f k i) ∈ O) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ B in atTop, ell ℓ c Y (up B (rows f)) 1 ≤ B * rk (image f Y) +
      (delta ℓ c a (Y ⊓ kernel f) + delta ℓ c a' (image f Y) - delta ℓ c a Y) + η := by
  classical
  wlog l : Sum.elim a a' ≤ 0 generalizing a a'
  · obtain ⟨e, he⟩ := Finite.exists_le (Sum.elim a a')
    refine (this (a := fun i => a i + -e) (a' := fun i => a' i + -e) (by simpa using hf)
      fun i => by have := he i; cases i <;> simpa using this).mono fun B hB => ?_
    rw [h.delta_add d, h.delta_add (d.ker f), h.delta_add (d.image f), ← rk_kernel_add_image f Y] at hB; linarith
  have := h.isOrder
  have la : a ≤ 0 := fun i => l (.inl i)
  have neg {ι : Type} [Fintype ι] {Y : L.Sub ι} (d : IsDefinableSubspace R c Y) {a} (l : a ≤ 0) :
      ell ℓ c Y (dg R a) 1 = -delta ℓ c a Y := by rw [← shiftDiagonal_zero, ← h.delta_sub d l]; simp [delta]
  have t := h.tendsto_graph d f (dg R (Sum.elim a a'))
  rw [neg ((d.ker f).prod (d.image f)) l, h.delta_prod (d.ker f) (d.image f)] at t
  filter_upwards [t.eventually_const_lt (sub_lt_self _ hη), eventually_ge_atTop 0] with B hB B0
  suffices ell ℓ c Y (up B (rows f) ⊔ Rows.map (graphMap f B) (dg R (Sum.elim a a'))) 1 ≤
    -delta ℓ c a Y + B * rk (image f Y) by linarith
  rw [dg_sum_elim_eq_map_sup_map, Rows.map_sup, map_fst_graph, map_snd_graph, sup_left_comm, h.ell_chain d .rfl, neg d la]
  have lf : RowsInSpan O (rows f) ((dg R a').map (lin f)) := by
    simpa using (dg_anti₂ (O := O) (a := a') (a' := 0) fun i => l (.inr i)).map (lin f)
  refine add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal (mul_nonneg B0 (rk_nonneg _)) ?_)
  rw [← h.rank d f (dom_map_lin ..) lf.dom B0]
  exact (h.isGauge Y).mono ((lf.up B).sup .rfl) (dg_map_lin_le_of_single_mem hf).inr

theorem le_ell_zero (hl : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (C : κ → J) (b : ℝ), 0 ≤ b →
      ℓ (f.map (AddMonoidAlgebra.single (-b))) C = b * ranks R c f C)
    (d : IsDefinableSubspace R c Y) (f : Matrix κ ι R) {B : ℝ} (hB : 0 ≤ B) :
    B * rk (image f Y) ≤ ell ℓ c Y (up B (rows f)) 1 := by
  refine (ENNReal.ofReal_le_iff_le_toReal (h.ne_top d .rfl)).1 ?_
  obtain ⟨φ, rfl⟩ := d
  have st {ι : Type} [Fintype ι] (f : Matrix ι φ.κ R) b (hb : 0 ≤ b) :
      len ℓ φ.C (up b (rows f)) = b * ranks R c f φ.C := by rw [up_rows, h.len_of, hl _ _ _ hb]
  rw [← h.form_rank φ f hB]
  refine le_trans (le_cut fun k (hk : Dom k _) => (cut_le _ (Dom.rfl.sup hk)).trans ?_) (φ.le_gauge le_rfl _ _)
  simp only [map_up, rows_map_lin, one_map_lin]
  rw [h.sat_eq_cond (st ((f * φ.p).fromRows φ.g))]
  · refine le_trans ?_ (((h.gauge_cond _).mono (n := rows φ.p ⊔ (rows (f * φ.p) ⊔ (rows φ.g ⊔ k))) .rfl
      (.of_le (by order))).trans (cond_le_sat _ _))
    have z : len ℓ φ.C (rows φ.p) = 0 := by simpa using st φ.p 0 le_rfl
    simp [cond, sup_assoc, h.len_null_sup z]
  all_goals rw [rows_fromRows]
  exacts [.of_le (by order), Dom.rfl.inl.up B, Dom.rfl.inl.sup (Dom.rfl.sup hk).inr]

end IsLength
end GaussianFoundations.Cube
end
end

-- CategoriesAndStructures/CategoryOfStructure/SymmetricSequences.lean
section
noncomputable section
namespace GaussianFoundations.Converse
open Function Equiv Finset
open scoped NNReal Nat

abbrev Block := ℕ ↪ Site

instance : DecidableEq Block := Classical.decEq _

structure Good (T : Multiset Block) : Prop where
  nodup : T.Nodup
  eq : ∀ a ∈ T, ∀ b ∈ T, ∀ m n, a m = b n → a = b

theorem Good.mono {A T} (h : Good T) (l : A ≤ T) : Good A :=
  ⟨Multiset.nodup_of_le l h.1, fun a p b q => h.2 a (Multiset.mem_of_le l p) b (Multiset.mem_of_le l q)⟩

theorem Good.map {T} (h : Good T) (g : Perm Site) : Good (T.map (g • ·)) := ⟨h.1.map (MulAction.injective g), by
  simp only [Multiset.forall_mem_map_iff]; exact fun a p b q m n e => congrArg _ (h.2 a p b q m n (g.injective e))⟩

structure Grade where
  val : Multiset Block
  good : Good val

theorem Grade.ext {a b : Grade} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

def sites (T : Multiset Block) : Set Site := {x | ∃ b ∈ T, ∃ n, b n = x}

theorem Good.disjoint {A B} (h : Good (A + B)) : Disjoint (sites A) (sites B) := Set.disjoint_left.2 fun _ ⟨a, p, m, e⟩ ⟨b, q, n, e'⟩ =>
  Multiset.disjoint_left.1 (Multiset.disjoint_of_nodup_add h.1) p (h.2 a (by simp [p]) b (by simp [q]) m n (e.trans e'.symm) ▸ q)

namespace Grade

abbrev card (T : Grade) : ℕ := T.1.card
def move (g : Perm Site) (T : Grade) : Grade := ⟨_, T.2.map g⟩
def finset (T : Grade) : Finset Block := ⟨T.1, T.2.1⟩

theorem exists_card (n : ℕ) : ∃ T : Grade, T.card = n := by
  obtain ⟨u, i, -⟩ := Site.exists_new (ℕ × ℕ) Set.countable_empty
  let b k : Block := ⟨(u ⟨k, ·⟩), i.comp (Prod.mk_right_injective k)⟩
  have e {k l m n} (h : b k m = b l n) : k = l := congrArg Prod.fst (i h)
  exact ⟨⟨(Multiset.range n).map b, (Multiset.nodup_range n).map fun k l h => e (DFunLike.congr_fun h 0), by
    simp only [Multiset.forall_mem_map_iff]; exact fun _ _ _ _ _ _ h => congrArg b (e h)⟩, by simp [card]⟩

theorem exists_move {T T' : Grade} (h : T.card = T'.card) : ∃ g : Perm Site, T.1.map (g • ·) = T'.1 := by
  let e := equivOfCardEq (s := T.finset) (t := T'.finset) h
  have inj (T : Grade) : Injective fun p : T.finset × ℕ => p.1.1 p.2 := fun ⟨a, m⟩ ⟨b, n⟩ h => by
    obtain rfl := Subtype.ext (T.2.2 _ a.2 _ b.2 _ _ h); rw [a.1.injective (a₁ := m) h]
  obtain ⟨g, k⟩ := Site.exists_perm (u := fun p : T.finset × ℕ => p.1.1 p.2) (v := fun p => (e p.1).1 p.2)
    fun _ _ => (inj T).eq_iff.trans ((inj T').comp (e.injective.prodMap injective_id)).eq_iff.symm
  refine ⟨g, Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (T.2.map g).1).2 (Multiset.forall_mem_map_iff.2 fun b m => ?_)) (by simpa using h.ge)⟩
  rw [show g • b = e ⟨b, m⟩ from Embedding.ext fun n => k (⟨b, m⟩, n)]; exact (e _).2

end Grade

def grade (n : ℕ) : Grade := (Grade.exists_card n).choose

@[simp] theorem card_grade (n : ℕ) : (grade n).card = n := (Grade.exists_card n).choose_spec

structure Split (T : Grade) where
  fst : Grade
  snd : Grade
  add : fst.1 + snd.1 = T.1

variable {T T' : Grade}
theorem Split.ext {a b : Split T} (hx : a.fst = b.fst) (hy : a.snd = b.snd) : a = b := by
  cases a; cases b; simp_all

def Split.of (A B) (h : A + B = T.1) : Split T :=
  ⟨⟨A, T.2.mono (h ▸ Multiset.le_add_right ..)⟩, ⟨B, T.2.mono (h ▸ Multiset.le_add_left ..)⟩, h⟩

def Split.equiv : T.finset.powerset ≃ Split T where
  toFun A := .of A.1.1 _ (add_tsub_cancel_of_le (val_le_iff.2 (mem_powerset.1 A.2)))
  invFun d := ⟨d.1.finset, mem_powerset.2 (val_le_iff.1 ((Multiset.le_add_right ..).trans d.add.le))⟩
  right_inv d := Split.ext rfl (Grade.ext (by simp [of, Grade.finset, ← d.add]))

instance : Fintype (Split T) := .ofEquiv _ Split.equiv

variable {V : Type*} [AddCommMonoid V] [Module ℝ≥0 V]

def weight (n : ℕ) : ℝ≥0 := (n ! : ℝ≥0)⁻¹
def total (c : Grade → V) : V := ∑ᶠ n, weight n • c (grade n)

theorem total_eq {c : Grade → V} {N : ℕ} (h : ∀ T : Grade, N ≤ T.card → c T = 0) : total c = ∑ n ∈ range N, weight n • c (grade n) :=
  finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun n m => by rw [h _ (by simpa using m), smul_zero])

theorem total_split (h : ℕ → ℕ → V) {M N : ℕ} (z : ∀ a b, M ≤ a ∨ N ≤ b → h a b = 0) :
    (total fun T => ∑ d : Split T, h d.1.card d.2.card) = ∑ a ∈ range M, ∑ b ∈ range N, (weight a * weight b) • h a b := by
  have e (T : Grade) : ∑ d : Split T, h d.1.card d.2.card = ∑ a ∈ range (T.card + 1), T.card.choose a • h a (T.card - a) := by
    refine .trans ?_ (sum_powerset_apply_card (x := T.finset) fun a => h a (T.card - a))
    rw [← sum_coe_sort T.finset.powerset, ← Split.equiv.sum_comp]
    exact sum_congr rfl fun A _ => congrArg _ (Multiset.card_sub (val_le_iff.2 (mem_powerset.1 A.2)))
  simp only [e]
  rw [total_eq (N := M + N) fun T l => sum_eq_zero fun a _ => by rw [z _ _ (by omega), smul_zero]]
  trans ∑ n ∈ range (M + N), ∑ a ∈ range (n + 1), (weight a * weight (n - a)) • h a (n - a)
  · simp only [card_grade, smul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun a m => ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul, Nat.cast_choose _ (mem_range_succ_iff.1 m)]; congr 1
    unfold weight; field_simp
  rw [sum_range_diag_flip _ fun a b => (weight a * weight b) • h a b]
  refine (sum_subset_zero_on_sdiff (by simp) (fun a m => sum_eq_zero fun b _ => ?_) fun a m => sum_subset (by grind) fun b _ m => ?_).symm
  all_goals rw [z _ _ (by grind), smul_zero]

inductive Shape | unit | block | sum (s t : Shape) | prod (s t : Shape)

namespace Shape

abbrev type : Shape → Type
  | unit => Unit
  | block => Block
  | sum s t => s.type ⊕ t.type
  | prod s t => s.type × t.type

instance : CoeSort Shape Type := ⟨type⟩

@[simp] def supp : ∀ s : Shape, s → Multiset Block
  | unit => fun _ => 0
  | block => fun b => {b}
  | sum s t => Sum.elim s.supp t.supp
  | prod s t => fun p => s.supp p.1 + t.supp p.2

@[simp] def move (g : Perm Site) : ∀ s : Shape, s ≃ s
  | unit => .refl _
  | block => MulAction.toPerm g
  | sum s t => (s.move g).sumCongr (t.move g)
  | prod s t => (s.move g).prodCongr (t.move g)

def bound : Shape → ℕ
  | unit => 1
  | block => 2
  | sum s t | prod s t => s.bound + t.bound

variable {s t u v : Shape} {g : Perm Site}

theorem card_lt (i : s) : (s.supp i).card < s.bound := by
  induction s with
  | sum s t h k => obtain i | i := i; exacts [(h i).trans_le le_self_add, (k i).trans_le le_add_self]
  | prod s t h k => exact (Multiset.card_add ..).trans_lt (add_lt_add (h _) (k _))
  | _ => simp [bound]

theorem supp_move (i : s) : s.supp (s.move g i) = (s.supp i).map (g • ·) := by
  induction s with
  | sum s t h k => obtain i | i := i; exacts [h i, k i]
  | _ => simp [*]

theorem move_inv (i : s) : s.move g⁻¹ (s.move g i) = i := by
  induction s with
  | sum s t h k => cases i <;> simp [*]
  | prod s t h k => exact Prod.ext (h _) (k _)
  | _ => simp

theorem move_fixed (i : s) (e : ∀ x ∈ sites (s.supp i), g x = x) : s.move g i = i := by
  replace e : ∀ b ∈ s.supp i, g • b = b := fun b m => Embedding.ext fun n => e _ ⟨b, m, n, rfl⟩
  induction s with
  | sum s t h k => obtain i | i := i; exacts [congrArg _ (h i e), congrArg _ (k i e)]
  | prod s t h k => exact Prod.ext (h _ fun b m => e b (by simp [m])) (k _ fun b m => e b (by simp [m]))
  | _ => simp_all

abbrev Fib (s : Shape) (T : Grade) := {i : s // s.supp i = T.1}

def split : (Σ d : Split T, s.Fib d.1 × t.Fib d.2) ≃ (s.prod t).Fib T where
  toFun p := ⟨(p.2.1, p.2.2), by simp [p.2.1.2, p.2.2.2, p.1.add]⟩
  invFun p := ⟨.of _ _ p.2, ⟨p.1.1, rfl⟩, p.1.2, rfl⟩
  left_inv := by rintro ⟨⟨⟨A, _⟩, ⟨B, _⟩, _⟩, ⟨i, (rfl : _ = A)⟩, k, (rfl : _ = B)⟩; rfl

instance finite : Finite (s.Fib T) := by
  induction s generalizing T with
  | unit => exact Subtype.finite
  | block => exact @Finite.of_subsingleton _ ⟨fun a b => Subtype.ext (by simpa using a.2.trans b.2.symm)⟩
  | sum s t h k => exact .of_equiv (s.Fib T ⊕ t.Fib T) (subtypeSum (p := fun i => (s.sum t).supp i = T.1)).symm
  | prod s t h k => exact .of_equiv _ split

instance : Finite (unit.Fib T) := unit.finite
instance : Finite (block.Fib T) := block.finite
instance : Finite ((s.sum t).Fib T) := (s.sum t).finite
instance : Finite ((s.prod t).Fib T) := (s.prod t).finite

theorem isEmpty (h : s.bound ≤ T.card) : IsEmpty (s.Fib T) := ⟨fun i => (card_lt i.1).not_ge (by rwa [i.2])⟩

def shift (h : T.1.map (g • ·) = T'.1) : s.Fib T ≃ s.Fib T' :=
  (s.move g).subtypeEquiv fun i => by rw [supp_move, ← h, (Multiset.map_injective (MulAction.injective g)).eq_iff]

@[simp] theorem shift_val (h : T.1.map (g • ·) = T'.1) (i : s.Fib T) : (shift h i).1 = s.move g i := rfl

structure Map (s t : Shape) where
  toFun : s → t
  supp (i) : t.supp (toFun i) = s.supp i
  move (g : Perm Site) (i) : t.move g (toFun i) = toFun (s.move g i)

namespace Map

def id : Map s s := ⟨fun i => i, fun _ => rfl, fun _ _ => rfl⟩
def comp (q : Map t u) (p : Map s t) : Map s u := ⟨fun i => q.1 (p.1 i), by simp [q.supp, p.supp], by simp [q.move, p.move]⟩
def inl : Map s (s.sum t) := ⟨.inl, fun _ => rfl, fun _ _ => rfl⟩
def inr : Map t (s.sum t) := ⟨.inr, fun _ => rfl, fun _ _ => rfl⟩
def elim (p : Map s u) (q : Map t u) : Map (s.sum t) u := ⟨Sum.elim p.1 q.1, Sum.rec p.supp q.supp, fun g => Sum.rec (p.move g) (q.move g)⟩
def prod (p : Map s u) (q : Map t v) : Map (s.prod t) (u.prod v) :=
  ⟨fun i => (p.1 i.1, q.1 i.2), by simp [q.supp, p.supp], by simp [q.move, p.move]⟩
def swap : Map (s.prod t) (t.prod s) := ⟨Prod.swap, fun _ => add_comm _ _, fun _ _ => rfl⟩
def assoc : Map ((s.prod t).prod u) (s.prod (t.prod u)) := ⟨fun i => (i.1.1, i.1.2, i.2), fun _ => (add_assoc _ _ _).symm, fun _ _ => rfl⟩
def prodAssocInv : Map (s.prod (t.prod u)) ((s.prod t).prod u) := ⟨fun i => ((i.1, i.2.1), i.2.2), fun _ => add_assoc _ _ _, fun _ _ => rfl⟩
def unit : Map s (unit.prod s) := ⟨((), ·), fun _ => zero_add _, fun _ _ => rfl⟩
def snd : Map (Shape.unit.prod s) s := ⟨Prod.snd, fun _ => (zero_add _).symm, fun _ _ => rfl⟩

def fib (p : Map s t) (T : Grade) (i : s.Fib T) : t.Fib T := ⟨p.1 i, (p.supp i).trans i.2⟩

@[simp] theorem shift_fib (p : Map s t) (h : T.1.map (g • ·) = T'.1) (i) : shift h (p.fib T i) = p.fib T' (shift h i) := Subtype.ext (p.move ..)

end Map
end Shape
end GaussianFoundations.Converse
end
end

-- CostComplexityMeasures/AuxiliaryRegisters/SingleStep.lean
section
namespace GaussianFoundations.Cost.Batch
open Fintype (card)
open Real (log exp)

variable {A B A' B' X Y X' Y' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] {b c E H M ρ x y y' r d : ℝ} {s j k p q n : ℕ}
  {T : Arr A B A' B' ℤ} {Z : Arr X Y X' Y' ℤ}

def stage (T : Arr A B A' B' ℤ) (j p q : ℕ) :=
  tens (power j T) (1 : Arr (Fin p) (Fin q) (Fin p) (Fin q) ℤ)

def Part (T : Arr A B A' B' ℤ) (ρ x : ℝ) (j : ℕ) (y : ℝ) (Z : Arr X Y X' Y' ℤ) : Prop :=
  ∃ p q s : ℕ, 0 < p ∧ 0 < q ∧ 0 < s ∧ Through 1 s (stage T j p q) Z ∧
    log p + log q + 2 * ρ * log s + x * j ≤ y

variable (X Y X' Y') in
structure Sizes (T : Arr A B A' B' ℤ) (ρ x c : ℝ) (k : ℕ) (y E : ℝ) : Prop where
  pos : 0 < ρ
  one : 1 ≤ c
  cA : card A ≤ c
  cB : card B ≤ c
  cA' : card A' ≤ c
  cB' : card B' ≤ c
  bdd : Bdd c T
  pow : c ^ k ≤ E
  cX : card X ≤ E
  cY : card Y ≤ E
  cX' : card X' ≤ E
  cY' : card Y' ≤ E
  long : y ≤ log E
  short : y ≤ 2 * ρ * log E
  plain : log (card A') + log (card B') ≤ x
  wideX : log ((c ^ k) ^ 4) + log (card X) ≤ y
  wideY : log ((c ^ k) ^ 4) + log (card Y) ≤ y

lemma card_prod_le {m n : ℕ} (h : card A ≤ E ^ m) (h' : card B ≤ E ^ n) :
    card (A × B) ≤ E ^ (m + n) := by
  rw [Fintype.card_prod, Nat.cast_mul, pow_add]
  exact mul_le_mul h h' (by simp) (le_trans (by simp) h)

namespace Sizes
variable (S : Sizes X Y X' Y' T ρ x c k y' E)
include S

lemma one_le : 1 ≤ E := (one_le_pow₀ S.one).trans S.pow

lemma up {m n : ℕ} (h : b ≤ E ^ m) (hm : m ≤ n := by norm_num) : b ≤ E ^ n :=
  h.trans (pow_le_pow_right₀ S.one_le hm)

lemma up' {n : ℕ} (h : b ≤ E) (hm : 1 ≤ n := by norm_num) : b ≤ E ^ n := S.up (by simpa) hm

lemma words {C : Type} [Fintype C] (h : card C ≤ c) (hj : j ≤ n) : card (Fin j → C) ≤ c ^ n := by
  refine le_trans ?_ (pow_le_pow_right₀ S.one hj)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; gcongr

lemma leg {C : Type} [Fintype C] (h : card C ≤ c) (hj : j ≤ k) (hp : p ≤ E) :
    card ((Fin j → C) × Fin p) ≤ E ^ 2 :=
  card_prod_le (m := 1) (n := 1) (S.up' ((S.words h hj).trans S.pow)) (by simpa)

lemma talk (hj : j ≤ n) : card ((Fin j → B') × (Fin j → B)) ≤ (c ^ n) ^ 2 :=
  card_prod_le (m := 1) (n := 1) (by rw [pow_one]; exact S.words S.cB' hj)
    (by rw [pow_one]; exact S.words S.cB hj)

lemma bdd_power (hj : j ≤ k) : Bdd E (power j T) := fun a b => by
  refine le_trans ?_ ((pow_le_pow_right₀ S.one hj).trans S.pow)
  simp only [power, Matrix.of_apply, Int.cast_prod, Finset.abs_prod]
  rw [← Fin.prod_const]; gcongr; exact S.bdd _ _

lemma bdd_stage (hj : j ≤ k) : Bdd E (stage T j p q) := fun _ _ =>
  (abs_mul_le (S.bdd_power hj _ _) (abs_ite_le le_rfl)).trans (by simp)

lemma wires_le_of_log_le (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (h : log p + log q + 2 * ρ * log s + x * j ≤ y') :
    p ≤ E ∧ q ≤ E ∧ s ≤ E := by
  have := S.pos; have := S.one_le; have := S.long; have := S.short
  have := Real.log_natCast_nonneg p; have := Real.log_natCast_nonneg q
  have : 0 ≤ 2 * ρ * log s := by positivity
  have : 0 ≤ x := le_trans (by positivity) S.plain
  have : 0 ≤ x * j := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  · linarith
  · linarith
  · exact le_of_mul_le_mul_left (a := 2 * ρ) (by linarith) (by positivity)

variable [Nonempty A] [Nonempty B] [Nonempty A'] [Nonempty B'] [Nonempty X] [Nonempty Y] [Nonempty Y']

lemma finish_plain (hj : j ≤ k) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (h : Through 1 s (stage T j p q) Z) (hr : 1 ≤ r)
    (hy : log p + log q + 2 * ρ * log s + x * j + ρ * log r ≤ y')
    (hc : card ((Fin j → B') × (Fin j → B)) ≤ s * r) : Net 1 ρ 0 ((E ^ 7) ^ 5) y' Z := by
  classical
  have hρ := S.pos; have hE := S.one_le; have := NeZero.of_pos hp; have := NeZero.of_pos hq
  obtain ⟨bp, bq, bs⟩ := S.wires_le_of_log_le (j := j) hp hq hs (by nlinarith [Real.log_nonneg hr])
  obtain ⟨O, U, hO, hU, rfl⟩ := h
  have h1 : HasTwoPartyFactorization E _ (power j T) := .intro
    (fun (t : (Fin j → B') × (Fin j → B)) a b => power j T (a, t.1) (b, t.2))
    (fun t a b => if t = (a, b) then 1 else 0) rfl (fun _ _ _ => S.bdd_power hj _ _)
    (fun _ _ _ => abs_ite_le hE) (by simp)
  have h2 := (h1.tens (HasTwoPartyFactorization.one le_rfl)).mul hU (by positivity) (S.leg S.cA hj bp) (S.leg S.cB hj bq)
  have h3 := S.talk hj
  have h4 : 0 < card ((Fin j → B') × (Fin j → B)) := Fintype.card_pos
  generalize card ((Fin j → B') × (Fin j → B)) = t at *
  rw [Matrix.mul_assoc]
  refine net_of_funnel (hO.mono (S.up' hE)) (h2.mono (S.up (m := 3) (le_of_eq (by ring))))
    (by positivity) (S.up (S.leg S.cA' hj bp)) (S.up (S.leg S.cB' hj bq)) (S.up (m := 3) ?_)
    (S.up' S.cY') ?_
  · have := S.one; have := S.pow
    rw [mul_one, Nat.cast_mul, pow_succ]; gcongr; exact h3.trans (by gcongr)
  have h5 := Real.log_le_log (by positivity) hc
  have h6 := mul_le_mul_of_nonneg_right S.plain j.cast_nonneg
  rw [Real.log_mul (by positivity) (by positivity)] at h5
  simp [Real.log_mul, hp.ne', hq.ne', hs.ne', h4.ne']
  linarith [mul_le_mul_of_nonneg_left h5 hρ.le]

lemma finish_narrow (hj : j ≤ k) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (h : Through 1 s (stage T j p q) Z) (bp : p ≤ E) (bq : q ≤ E) (bs : s ≤ E)
    (h1 : s ≤ (c ^ k) ^ 2) (h2 : p ≤ c ^ k ∨ q ≤ c ^ k) : Net 1 ρ 0 ((E ^ 7) ^ 5) y' Z := by
  have hE := S.one_le
  have := NeZero.of_pos hp; have := NeZero.of_pos hq; have := NeZero.of_pos hs
  obtain ⟨O, U, hO, hU, rfl⟩ := h
  have hb := bdd_mul hO (S.bdd_stage hj) (by positivity)
    (card_prod_le (S.leg S.cA' hj bp) (S.leg S.cB' hj bq))
  have k1 {C : Type} [Fintype C] {p : ℕ} (h : card C ≤ c) (hp : p ≤ E) :
      card (((Fin j → C) × Fin p) × Fin s) ≤ E ^ 7 :=
    S.up (card_prod_le (n := 1) (S.leg h hj hp) (by simpa))
  have k2 {C : Type} [Fintype C] [Nonempty C] {p : ℕ} [NeZero p] (h : card C ≤ c) (hp : p ≤ c ^ k) :
      log (card (((Fin j → C) × Fin p) × Fin s)) ≤ log ((c ^ k) ^ 4) :=
    Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) (card_prod_le (n := 2)
      (card_prod_le (m := 1) (n := 1) (by rw [pow_one]; exact S.words h hj) (by simpa)) (by simpa))
  rcases h2 with h2 | h2
  · obtain ⟨O', U', hO', hU', e⟩ := narrow hb hU (by positivity) (S.leg S.cB hj bq)
    rw [e]
    refine net_of_funnel (hO'.mono (le_of_eq (by ring))) (hU'.mono (S.up' hE)) one_pos (k1 S.cA bp)
      (S.up' S.cY) (S.up' (by simpa)) (S.up' S.cY') ?_
    rw [Nat.cast_one, Real.log_one]; linarith [k2 S.cA h2, S.wideY]
  · obtain ⟨O', U', hO', hU', e⟩ := narrow' hb hU (by positivity) (S.leg S.cA hj bp)
    rw [e]
    refine net_of_funnel (hO'.mono (le_of_eq (by ring))) (hU'.mono (S.up' hE)) one_pos (S.up' S.cX)
      (k1 S.cB bq) (S.up' (by simpa)) (S.up' S.cY') ?_
    rw [Nat.cast_one, Real.log_one]; linarith [k2 S.cB h2, S.wideX]

omit S in
lemma exists_split (hn : 0 < n) (h : n ≤ p) :
    ∃ p' : ℕ, 0 < p' ∧ log p' + log n ≤ log 2 + log p ∧ Nonempty (Fin p ↪ Fin p' × Fin n) := by
  have h1 := Nat.div_add_mod p n
  have h2 := Nat.mod_lt p hn
  have hp := hn.trans_le h
  refine ⟨p / n + 1, by positivity, ?_, Function.Embedding.nonempty_of_card_le (by simp; nlinarith)⟩
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by norm_cast; nlinarith [Nat.zero_le (p % n)])

omit S in
lemma one_split {p' q' p₁ q₁ : ℕ} (e : Fin p ↪ Fin p' × Fin p₁) (e' : Fin q ↪ Fin q' × Fin q₁)
    (a b : Fin p × Fin q) : (1 : Matrix _ _ ℤ) a b =
    (1 : Matrix (Fin p' × Fin q') (Fin p' × Fin q') ℤ) ((e a.1).1, (e' a.2).1) ((e b.1).1, (e' b.2).1) *
    (1 : Matrix (Fin p₁ × Fin q₁) (Fin p₁ × Fin q₁) ℤ) ((e a.1).2, (e' a.2).2) ((e b.1).2, (e' b.2).2) := by
  simp only [Matrix.one_apply, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ?_ rfl rfl
  rw [Prod.ext_iff, ← e.apply_eq_iff_eq, ← e'.apply_eq_iff_eq]
  simp only [Prod.ext_iff]
  exact and_and_and_comm

lemma insert {κ D : ℕ} (hj : j + κ ≤ k) (hs : 0 < s) (h : Through 1 s (stage T (j + κ) p q) Z)
    (hy : log p + log q + 2 * ρ * log s + x * (j + κ : ℕ) ≤ y) (bp : p ≤ E) (bq : q ≤ E) (bs : s ≤ E)
    (hn : 0 < n) (hp : n ≤ p) (hq : n ≤ q) (hH : 0 ≤ H) (hD : E ^ 7 < 2 ^ D)
    (hG : Gen (H * E ^ 14) M (Net 1 (2 * ρ) 0 E (x * κ + 2 * log n + d)) (spare n (power κ T))) :
    Gen H (M * D ^ 3) (Part T ρ x j (y + (d + 2 * log 2))) Z := by
  have hE := S.one_le
  obtain ⟨p', hp', lp, ⟨e⟩⟩ := exists_split hn hp
  obtain ⟨q', hq', lq, ⟨e'⟩⟩ := exists_split hn hq
  obtain ⟨O, U, hO, hU, rfl⟩ := h
  let u (C : Type) {p p' : ℕ} (e : Fin p ↪ Fin p' × Fin n) (a : (Fin (j + κ) → C) × Fin p) :=
    ((a.1 ∘ Fin.castAdd κ, (e a.2).1), (a.1 ∘ Fin.natAdd j, (e a.2).2))
  let Φ (g : Arr _ _ _ _ ℤ) := (tens (stage T j p' q') g).submatrix (Prod.map (u A' e) (u B' e'))
    (Prod.map (u A e) (u B e'))
  have eq : stage T (j + κ) p q = Φ (spare n (power κ T)) := by
    ext a b
    simp only [Φ, u, stage, spare, tens, power, Matrix.submatrix_apply, Matrix.of_apply, Prod.map_fst,
      Prod.map_snd, Fin.prod_univ_add, Function.comp]
    rw [mul_mul_mul_comm, one_split e e']; rfl
  have cO := card_prod_le (S.leg S.cA' hj bp) (S.leg S.cB' hj bq)
  have cA := S.leg S.cA hj bp
  have cB := S.leg S.cB hj bq
  rw [eq]
  refine .bind (hG.map (fun g => O * Φ g * U) (fun f g => ?_) (fun g hg => bdd_mul (bdd_mul hO
    (b' := E * 1) (fun _ _ => abs_mul_le (S.bdd_stage (by omega) _ _) (hg _ _)) (by positivity) cO)
    (hU.bdd bs) (by positivity) (card_prod_le cA cB)) (by positivity)
    (card_prod_le (card_prod_le (m := 1) (n := 1) (S.up' S.cX') (S.up' S.cY'))
      (card_prod_le (m := 1) (n := 1) (S.up' S.cX) (S.up' S.cY))) (le_of_eq (by ring)) ?_)
    (by positivity) fun _ h => h
  · rw [← Matrix.add_mul, ← Matrix.mul_add]; congr 2; ext; exact mul_add _ _ _
  rintro g ⟨p₁, q₁, s₁, s₂, hp₁, hq₁, hs₁, hs₂, hb, ⟨U', O', hU', hO', eg⟩, hc⟩
  have bs₂ : s₂ ≤ E := le_trans (by norm_cast; exact Nat.le_mul_of_pos_left _ (by positivity)) hb
  have t1 : Through (E ^ 3) s₁ (1 : Arr (Fin p₁) (Fin q₁) _ _ ℤ) g :=
    ⟨O', U', (hO'.bdd bs₂).mono (le_of_eq (by ring)), hU'.mono (S.up' le_rfl), by simpa⟩
  let w (C : Type) (p q : ℕ) : (Fin j → C) × Fin (p * q) ≃ ((Fin j → C) × Fin p) × Fin q :=
    ((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm
  have t2 : Through (E ^ 3) s₁ (stage T j (p' * p₁) (q' * q₁)) (tens (stage T j p' q') g) := by
    refine Eq.subst (motive := fun W => Through (E ^ 3) s₁ W (tens (stage T j p' q') g)) ?_
      ((t1.tens (stage T j p' q')).equiv (w _ _ _) (w _ _ _) ((w _ _ _).prodCongr (w _ _ _)))
    ext a b
    exact (mul_assoc _ _ _).trans (congrArg _ (one_split finProdFinEquiv.symm.toEmbedding
      finProdFinEquiv.symm.toEmbedding (a.1.2, a.2.2) (b.1.2, b.2.2)).symm)
  refine ((Through.trans ⟨O, U, hO, hU, rfl⟩ (t2.comp _ _ _) (by positivity) (S.up cA) (S.up cB) cO).digits
    (H := H) (n := D) (lt_of_eq_of_lt (by ring) hD)).mono le_rfl le_rfl fun f hf =>
    ⟨_, _, _, by positivity, by positivity, by positivity, hf, ?_⟩
  push_cast at hy ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  linarith

lemma run {κ D : ℕ} (hn : 0 < n) (bn : n ≤ c ^ k) (hH : 0 ≤ H) (hD : E ^ 7 < 2 ^ D)
    (hM : 1 ≤ M * D ^ 3) (hd : 0 ≤ d)
    (hG : Gen (H * E ^ 14) M (Net 1 (2 * ρ) 0 E (x * κ + 2 * log n + d)) (spare n (power κ T)))
    (hr : (c ^ j) ^ 2 ≤ r) (m : ℕ) (hj : j + m * κ ≤ k) (h : Part T ρ x (j + m * κ) y Z)
    (hy : y + m * (d + 2 * log 2) + ρ * log r ≤ y') :
    Gen H ((M * D ^ 3) ^ m) (Net 1 ρ 0 ((E ^ 7) ^ 5) y') Z := by
  have r1 : 1 ≤ r := (one_le_pow₀ (one_le_pow₀ S.one)).trans hr
  induction m generalizing y Z with
  | zero =>
    obtain ⟨p, q, s, hp, hq, hs, h, hc⟩ := h
    refine .self (S.finish_plain hj hp hq hs h r1 (by push_cast at hy; linarith) ?_) (by simp)
    exact ((S.talk (by simp)).trans hr).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hs))
  | succ m ih =>
    rw [Nat.succ_mul, ← add_assoc] at hj h
    obtain ⟨p, q, s, hp, hq, hs, h, hc⟩ := h
    have h0 : 0 ≤ (m + 1 : ℕ) * (d + 2 * log 2) := by positivity
    obtain ⟨bp, bq, bs⟩ := S.wires_le_of_log_le hp hq hs (hc.trans (by
      linarith [mul_nonneg S.pos.le (Real.log_nonneg r1)]))
    rcases le_total ((c ^ k) ^ 2) s with h1 | h1
    · exact .self (S.finish_plain hj hp hq hs h r1 (by linarith)
        (((S.talk hj).trans h1).trans (le_mul_of_one_le_right (by positivity) r1))) (one_le_pow₀ hM)
    by_cases! h2 : p ≤ c ^ k ∨ q ≤ c ^ k
    · exact .self (S.finish_narrow hj hp hq hs h bp bq bs h1 h2) (one_le_pow₀ hM)
    rw [pow_succ']
    exact (S.insert hj hs h hc bp bq bs hn (Nat.cast_le.1 (bn.trans h2.1.le))
      (Nat.cast_le.1 (bn.trans h2.2.le)) hH hD hG).bind (pow_nonneg (by linarith) _) fun f hf =>
      ih (by omega) hf (by push_cast at hy; linarith)

end Sizes
end GaussianFoundations.Cost.Batch
end

-- CostComplexityMeasures/AuxiliaryRegisters/Main.lean
section
namespace GaussianFoundations.Cost.Batch
open Fintype (card)
open Real (log exp)
open Filter

variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Nonempty A] [Nonempty B]

lemma exists_sizes (T : Arr A B A' B' ℤ) {ρ x x' : ℝ} (hρ : 0 < ρ)
    (hx : log (card A') + log (card B') ≤ x) (hx' : x ≤ x') :
    ∃ (c : ℕ) (e : ℝ), exp 1 ≤ c ∧ ∀ k : ℕ, Sizes ((Fin k → A) × Fin ((c ^ k) ^ 5))
      ((Fin k → B) × Fin ((c ^ k) ^ 5)) ((Fin k → A') × Fin ((c ^ k) ^ 5))
      ((Fin k → B') × Fin ((c ^ k) ^ 5)) T ρ x c k (x' * k + 2 * log ((c ^ k) ^ 5 : ℕ)) (exp (e * k)) := by
  have big (b : ℝ) : ∀ᶠ c : ℕ in atTop, b ≤ c := tendsto_natCast_atTop_atTop.eventually_ge_atTop b
  obtain ⟨c, h1, hA, hB, hA', hB', hT⟩ := ((big (exp 1)).and <| (big (card A)).and <|
    (big (card B)).and <| (big (card A')).and <| (big (card B')).and <|
    eventually_all.2 fun i => eventually_all.2 fun j => big |(T i j : ℝ)|).exists
  have c1 : (1 : ℝ) ≤ c := (Real.one_le_exp zero_le_one).trans h1
  have x0 : 0 ≤ x' := le_trans (by positivity) (hx.trans hx')
  obtain ⟨e, e1, e2⟩ := exists_ge_ge (x' + 10 * log c) ((x' + 10 * log c) / (2 * ρ))
  rw [div_le_iff₀ (by positivity)] at e2
  refine ⟨c, e, h1, fun k => ?_⟩
  replace e1 := mul_le_mul_of_nonneg_right e1 k.cast_nonneg
  replace e2 := mul_le_mul_of_nonneg_right e2 k.cast_nonneg
  have p1 : 0 ≤ x' * k := by positivity
  have p2 : 0 ≤ k * log c := by positivity
  have c0 : c ≠ 0 := by rintro rfl; norm_num at c1
  have lg {C : Type} [Fintype C] (h : card C ≤ (c : ℝ)) :
      log (card ((Fin k → C) × Fin ((c ^ k) ^ 5))) ≤ 6 * (k * log c) := by
    rcases (card ((Fin k → C) × Fin ((c ^ k) ^ 5))).eq_zero_or_pos with h0 | h0
    · rw [h0]; simpa
    refine (Real.log_le_log (y := (c ^ k) ^ 6) (Nat.cast_pos.2 h0) ?_).trans (by simp)
    rw [pow_succ' _ 5]; simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast; gcongr
  have le {C : Type} [Fintype C] (h : card C ≤ (c : ℝ)) :
      card ((Fin k → C) × Fin ((c ^ k) ^ 5)) ≤ exp (e * k) :=
    Real.le_exp_of_log_le (by linarith [lg h])
  refine ⟨hρ, c1, hA, hB, hA', hB', hT, Real.le_exp_of_log_le ?_, le hA, le hB, le hA', le hB', ?_, ?_,
    hx, ?_, ?_⟩ <;> simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Real.log_exp] <;>
    linarith [lg hA, lg hB]

end Batch

open Real (log exp)
open Filter Batch

theorem batches_holds : Batches := by
  rintro A B A' B' _ _ _ _ _ _ _ _ T ρ x x' hρ hx hx' ⟨C₀, h⟩
  obtain ⟨c, e, hc, S⟩ := exists_sizes T hρ hx hx'.le
  obtain ⟨C₁, h01, h1⟩ := exists_ge_ge C₀ 1
  refine ⟨35 * e, fun C δ hδ => ?_⟩
  obtain ⟨η, hη, η1, η2⟩ : ∃ η > 0, η ≤ δ / 2 ∧ η ≤ (x' - x) / 2 :=
    ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Λ, hΛ, h⟩ := h (|C + 14 * e| * (4 * C₁)) η hη
  obtain ⟨m, hm, m1, m2⟩ : ∃ m : ℕ, 0 < m ∧ C₁ * Λ ≤ m ∧ m ≤ 2 * (C₁ * Λ) :=
    ⟨_, Nat.ceil_pos.2 (by positivity), Nat.le_ceil _, Nat.ceil_le_two_mul (by nlinarith)⟩
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (exp (7 * e)) one_lt_two
  have few := ((isLittleO_pow_exp_pos_mul_atTop (3 * m) (half_pos hδ)).const_mul_left
    (((D + 1 : ℕ) : ℝ) ^ (3 * m))).eventuallyLE
  filter_upwards [(Nat.tendsto_div_const_atTop hm.ne').eventually h, eventually_ge_atTop m,
    tendsto_natCast_atTop_atTop.eventually few,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually_ge_atTop
      (m * (2 * log 2) + ρ * log ((c ^ m) ^ 2))] with k ⟨n, hn, bn, hG⟩ hk few slack
  specialize S k
  have c1 := S.one
  have c0 : 0 < c := by exact_mod_cast c1
  have k0 := hm.trans_le hk
  have : NeZero ((c ^ k) ^ 5) := .of_pos (by positivity)
  have e1 := Nat.mod_add_div k m
  have e2 := Nat.mod_lt k hm
  have e3 := Nat.div_pos hk hm
  generalize k / m = κ at *
  generalize k % m = j at *
  have k1 : m * κ ≤ (k : ℝ) := by norm_cast; omega
  have k2 : (k : ℝ) ≤ 2 * (m * κ) := by norm_cast; nlinarith
  have k3 := mul_le_mul_of_nonneg_left k1 hη.le
  have b1 : exp (C₀ * (Λ * κ)) ≤ c ^ k :=
    calc _ ≤ exp (C₁ * Λ * κ) := by rw [mul_assoc]; gcongr
      _ ≤ exp k := by gcongr; exact le_trans (by gcongr) k1
      _ ≤ _ := by rw [← Real.exp_one_pow]; gcongr
  have D0 : (1 : ℝ) ≤ ((D + 1) * k : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos D.succ_pos k0)
  refine ⟨(c ^ k) ^ 5, by positivity, ?_, (S.run (H := exp (C * k)) (D := (D + 1) * k) (j := j)
    (r := (c ^ m) ^ 2) (y := x * k + 2 * log ((c ^ k) ^ 5 : ℕ)) hn (bn.trans b1) (by positivity) ?_
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (x := η * κ) (by positivity)) (one_le_pow₀ D0))
    (d := η * κ) (by positivity) (Gen.mono hG ?_ le_rfl fun f hf => hf.mono (b1.trans S.pow) le_rfl)
    (by gcongr; try exact c1) m e1.le ?_ ?_).mono le_rfl ?_ fun f hf => hf.mono ?_ ?_⟩
  · push_cast
    refine (S.up (n := 35) (pow_le_pow_left₀ (by positivity) S.pow 5)).trans ?_
    simp [← Real.exp_nat_mul, mul_assoc]
  · rw [pow_mul, show exp (e * k) ^ 7 = exp (7 * e) ^ k by simp [← Real.exp_nat_mul]; ring]
    exact pow_lt_pow_left₀ (hD.trans_le (pow_le_pow_right₀ one_le_two D.le_succ)) (by positivity) k0.ne'
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    calc _ = (C + 14 * e) * k := by push_cast; ring
      _ ≤ |C + 14 * e| * (2 * (2 * (C₁ * Λ) * κ)) :=
        mul_le_mul (le_abs_self _) (k2.trans (by gcongr)) k.cast_nonneg (abs_nonneg _)
      _ = _ := by ring
  · rw [e1]
    classical
    exact ⟨(c ^ k) ^ 5, (c ^ k) ^ 5, 1, by positivity, by positivity, one_pos,
      ⟨1, 1, (by intro i j; simp only [Matrix.one_apply]; split_ifs <;> norm_num), .one le_rfl, by rw [Matrix.one_mul, Matrix.mul_one]; rfl⟩,
      by rw [Nat.cast_one, Real.log_one]; linarith⟩
  · linarith [mul_le_mul_of_nonneg_right η2 k.cast_nonneg]
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at few
    rw [mul_pow, ← pow_mul, Nat.cast_mul, mul_pow]
    refine (mul_le_mul_of_nonneg_left few (by positivity)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right η1 k.cast_nonneg]
  · simp [← Real.exp_nat_mul]; linarith
  · exact le_add_of_nonneg_right (by positivity)

end GaussianFoundations.Cost
end

-- Zeros/Margin/FourierVanishing.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology Set ComplexConjugate
open Complex (I)
open scoped Convolution ContDiff

variable {a b φ : ℝ → ℝ} {Γ : Set ℝ}

theorem integrable_decay {c : ℝ} (h : 0 < c) : Integrable fun x : ℝ => Real.exp (-c * |x|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
  exact ((integrableOn_exp_mul_Iic h 0).congr_fun (fun x (hx : x ≤ 0) => by simp [abs_of_nonpos hx])
    measurableSet_Iic).union ((exp_neg_integrableOn_Ioi 0 h).congr_fun (fun x (hx : 0 < x) => by
      simp [abs_of_pos hx]) measurableSet_Ioi)

theorem integrable_of_decay {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (C c : ℝ) (hc : 0 < c)
    (hm : AEStronglyMeasurable f) (h : ∀ x, ‖f x‖ ≤ C * Real.exp (-c * |x|)) : Integrable f :=
  ((integrable_decay hc).const_mul C).mono' hm (.of_forall h)

def ft (φ : ℝ → ℝ) (t : ℂ) : ℂ := ∫ x, φ x * Complex.exp (t * x * I)

theorem norm_term (r : ℝ) (t : ℂ) (x : ℝ) : ‖r * Complex.exp (t * x * I)‖ = |r| * Real.exp (-t.im * x) := by
  simp [Complex.norm_exp]

theorem integrable_term (h : Integrable φ) (t : ℝ) : Integrable fun x : ℝ => φ x * Complex.exp (t * x * I) :=
  h.ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x => by simp [Complex.norm_exp])

theorem fourierTransform_add (ha : Integrable a) (hb : Integrable b) (t : ℝ) : ft (fun x => a x + b x) t = ft a t + ft b t := by
  simp only [ft, Complex.ofReal_add, add_mul]; exact integral_add (integrable_term ha t) (integrable_term hb t)

theorem fourier_sub_real (ha : Integrable a) (hb : Integrable b) (t : ℝ) : ft (fun x => a x - b x) t = ft a t - ft b t := by
  simp only [ft, Complex.ofReal_sub, sub_mul]; exact integral_sub (integrable_term ha t) (integrable_term hb t)

theorem fourier_const_mul_real (c : ℝ) (a : ℝ → ℝ) (t : ℂ) : ft (fun x => c * a x) t = c * ft a t := by
  simp [ft, mul_assoc, integral_const_mul]

theorem fourierTransform_shift (a : ℝ → ℝ) (y : ℝ) (t : ℂ) : ft (fun x => a (x - y)) t = ft a t * Complex.exp (t * y * I) := by
  rw [ft, ← integral_add_right_eq_self _ y, ft, ← integral_mul_const]
  simp [mul_add, add_mul, Complex.exp_add, mul_assoc]

theorem fourier_neg_eq_conj (a : ℝ → ℝ) (t : ℝ) : ft a (-t) = conj (ft a t) := by
  simp [ft, ← integral_conj, ← Complex.exp_conj]

theorem fourier_comp_neg (a : ℝ → ℝ) (t : ℂ) : ft (fun x => a (-x)) t = ft a (-t) := by
  rw [ft, ← integral_neg_eq_self]; simp [ft]

theorem fourierTransform_zero (a : ℝ → ℝ) : ft a 0 = ↑(∫ x, a x) := by simp [ft, integral_complex_ofReal]

theorem norm_fourierTransform_le (a : ℝ → ℝ) (t : ℝ) : ‖ft a t‖ ≤ ∫ x, |a x| :=
  (norm_integral_le_integral_norm _).trans_eq (by simp [Complex.norm_exp])

theorem fourier_convolution_eq_mul (ha : Integrable a) (hb : Integrable b) (t : ℝ) : ft (a ⋆ b) t = ft a t * ft b t := by
  refine Eq.trans ?_ (integral_convolution (.mul ℝ ℂ) (integrable_term ha t) (integrable_term hb t))
  simp only [ft, convolution_def, ← integral_complex_ofReal, ← integral_mul_const]
  congr 1; ext x; congr 1; ext y
  simp [mul_sub, sub_mul, Complex.exp_sub]; field_simp

theorem differentiableAt_fourierTransform {t : ℂ} {ε : ℝ} (hε : 0 < ε) (hm : Measurable φ)
    (h : Integrable fun x => |φ x| * Real.exp (-t.im * x + 2 * ε * |x|)) : DifferentiableAt ℂ (ft φ) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s (x : ℝ) => φ x * Complex.exp (s * x * I))
    (F' := fun s x => φ x * Complex.exp (s * x * I) * (x * I)) (Metric.ball_mem_nhds t hε)
    (.of_forall fun _ => by fun_prop) (h.mono' (by fun_prop) (.of_forall fun x => ?_)) (by fun_prop)
    (.of_forall fun x s hs => ?_) (h.div_const ε) (.of_forall fun x s _ => ?_)).2.differentiableAt
  · rw [norm_term]; gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h1 : |t.im - s.im| ≤ ε := (Complex.abs_im_le_norm (t - s)).trans (mem_ball_iff_norm'.1 hs).le
    have h2 : (t.im - s.im) * x ≤ ε * |x| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have h3 : |x| ≤ Real.exp (ε * |x|) / ε := by rw [le_div_iff₀ hε]; linarith [Real.add_one_le_exp (ε * |x|)]
    rw [norm_mul, norm_term, show ‖x * I‖ = |x| by simp]
    calc _ ≤ |φ x| * Real.exp (-s.im * x) * (Real.exp (ε * |x|) / ε) := by gcongr
      _ = |φ x| * Real.exp (-s.im * x + ε * |x|) / ε := by rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr _ * Real.exp ?_ / _; linarith
  · simpa [mul_assoc] using ((((hasDerivAt_id s).mul_const (x : ℂ)).mul_const I).cexp).const_mul (φ x : ℂ)

structure Principal (Γ : Set ℝ) (a : ℝ → ℝ) : Prop where
  integrable : Integrable a
  zero {t : ℝ} : t ∈ Γ → ft a t = 0

namespace Principal

theorem add (ha : Principal Γ a) (hb : Principal Γ b) : Principal Γ fun x => a x + b x :=
  ⟨ha.1.add hb.1, fun h => by simp [fourierTransform_add ha.1 hb.1, ha.2 h, hb.2 h]⟩

theorem const_mul (ha : Principal Γ a) (c : ℝ) : Principal Γ fun x => c * a x :=
  ⟨ha.1.const_mul c, fun h => by simp [fourier_const_mul_real, ha.2 h]⟩

theorem shift (ha : Principal Γ a) (y : ℝ) : Principal Γ fun x => a (x - y) :=
  ⟨ha.1.comp_sub_right y, fun h => by simp [fourierTransform_shift, ha.2 h]⟩

theorem reflect (ha : Principal Γ a) : Principal Γ fun x => a (-x) :=
  ⟨ha.1.comp_neg, fun h => by simp [fourier_comp_neg, fourier_neg_eq_conj, ha.2 h]⟩

theorem convolution (ha : Principal Γ a) (hb : Integrable b) : Principal Γ (a ⋆ b) :=
  ⟨ha.1.integrable_convolution _ hb, fun h => by simp [fourier_convolution_eq_mul ha.1 hb, ha.2 h]⟩

end Principal

structure Weight (w : ℝ → ℝ) : Prop where
  integrable : Integrable w
  nonneg (x) : 0 ≤ w x
  le (x y) : w x ≤ Real.exp |x - y| * w y

namespace Weight
variable {w : ℝ → ℝ} (h : Weight w)
include h

theorem near {x y : ℝ} (hxy : |x - y| ≤ 1) : w x ≤ 3 * w y :=
  (h.le x y).trans (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 hxy).trans Real.exp_one_lt_three.le) (h.nonneg y))

theorem shift (y : ℝ) : Weight fun x => w (x + y) :=
  ⟨h.1.comp_add_right y, fun _ => h.nonneg _, fun x x' => by simpa using h.le (x + y) (x' + y)⟩

theorem reflect : Weight fun x => w (-x) :=
  ⟨h.1.comp_neg, fun _ => h.nonneg _, fun x y => by simpa only [neg_sub_neg, abs_sub_comm] using h.le (-x) (-y)⟩

end Weight

def wt (δ C x : ℝ) : ℝ := min (min (δ * Real.exp (1 * x)) (δ * Real.exp (1 / 4 * x))) (C * Real.exp (-1 * x))

variable {δ C : ℝ}

theorem continuous_wt (δ C : ℝ) : Continuous (wt δ C) := by unfold wt; fun_prop

theorem wt_nonneg (hδ : 0 ≤ δ) (hC : 0 ≤ C) (x : ℝ) : 0 ≤ wt δ C x := by unfold wt; positivity

theorem wt_mul {c : ℝ} (hc : 0 ≤ c) (δ C x : ℝ) : wt (c * δ) (c * C) x = c * wt δ C x := by
  simp only [wt, mul_min_of_nonneg _ _ hc, mul_assoc]

theorem exp_mul_wt (s δ C x : ℝ) : Real.exp (s * x) * wt δ C x =
    min (min (δ * Real.exp ((s + 1) * x)) (δ * Real.exp ((s + 1 / 4) * x))) (C * Real.exp ((s + -1) * x)) := by
  simp only [wt, mul_min_of_nonneg _ _ (Real.exp_pos _).le, add_mul, Real.exp_add, mul_left_comm]

theorem integrable_wt (hδ : 0 ≤ δ) (hC : 0 ≤ C) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    Integrable fun x => Real.exp (s * x) * wt δ C x := by
  refine integrable_of_decay (δ + C) (1 / 2) (by norm_num) (by apply Continuous.aestronglyMeasurable; have fRule := @continuous_wt; fun_prop) fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (wt_nonneg hδ hC x)), exp_mul_wt]
  rw [abs_le] at hs
  rcases le_total x 0 with h | h
  · refine min_le_of_left_le (min_le_of_left_le ?_)
    rw [abs_of_nonpos h]; gcongr ?_ * Real.exp ?_ <;> nlinarith
  · refine min_le_of_right_le ?_
    rw [abs_of_nonneg h]; gcongr ?_ * Real.exp ?_ <;> nlinarith

theorem integral_wt_le (hδ : 0 ≤ δ) (hC : 0 ≤ C) :
    ∫ x, Real.exp (-(1 / 2) * x) * wt δ C x ≤ δ * ∫ x : ℝ, Real.exp (-(1 / 4) * |x|) := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_wt hδ hC (by norm_num)) ((integrable_decay (by norm_num)).const_mul δ) fun x => ?_
  simp only [exp_mul_wt]
  rcases le_total x 0 with h | h
  · refine min_le_of_left_le (min_le_of_left_le ?_)
    rw [abs_of_nonpos h]; gcongr _ * Real.exp ?_; linarith
  · refine min_le_of_left_le (min_le_of_right_le ?_)
    rw [abs_of_nonneg h]; gcongr _ * Real.exp ?_; linarith

theorem weight_wt (hδ : 0 ≤ δ) (hC : 0 ≤ C) : Weight (wt δ C) := by
  refine ⟨by simpa using integrable_wt hδ hC (s := 0) (by norm_num), wt_nonneg hδ hC, fun x y => ?_⟩
  simp only [wt, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_left_comm (Real.exp _), ← Real.exp_add]
  gcongr <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]

end GaussianFoundations.Zeros.Margins
end
end

-- Zeros/Margin/Density.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology Set ComplexConjugate
open Complex (I)
open scoped ContDiff Real FourierTransform

variable {Γ : Set ℝ} {F : ℂ → ℂ} {φ : ℝ → ℝ} {C D δ σ : ℝ}

def strip : Set ℂ := {t | |t.im| ≤ 1}

def Sparse (Γ : Set ℝ) : Prop := ∃ m : ℝ → ℝ, 0 ≤ m ∧ (Summable fun t => m t / (1 + t ^ 2)) ∧ ∀ t ∈ Γ, 1 ≤ m t

theorem Sparse.symm (h : Sparse Γ) : Sparse {t | t ∈ Γ ∨ -t ∈ Γ} := by
  obtain ⟨m, h0, hs, h1⟩ := h
  refine ⟨fun t => m t + m (-t), fun t => add_nonneg (h0 t) (h0 (-t)), ?_, fun t ht => ht.elim
    (fun h => le_add_of_le_of_nonneg (h1 _ h) (h0 (-t))) fun h => le_add_of_nonneg_of_le (h0 t) (h1 _ h)⟩
  simpa [add_div] using hs.add (hs.comp_injective neg_injective)

def Killed (Γ : Set ℝ) (δ : ℝ) : Prop :=
  ∃ (B : ℂ → ℂ) (C : ℝ), DifferentiableOn ℂ B strip ∧ (∀ t ∈ strip, ‖B t‖ ≤ C) ∧ (∀ γ ∈ Γ, B γ = 0) ∧
    ∀ t ∈ strip, 1 / 4 ≤ t.im → ‖1 - B t‖ ≤ δ * (1 + t.re ^ 2)

theorem lorentz {u : ℂ} (h : |u.im| ≤ 2) :
    u ^ 2 + 8 ≠ 0 ∧ ‖1 + -8 / (u ^ 2 + 8)‖ ≤ 1 ∧ ‖-8 / (u ^ 2 + 8)‖ ≤ 8 / (1 + u.re ^ 2) := by
  rw [abs_le] at h
  have h1 : u.re ^ 2 - 4 ≤ (u ^ 2).re := by simp only [sq, Complex.mul_re]; nlinarith
  generalize u ^ 2 = v at *
  have h2 : 1 + u.re ^ 2 ≤ ‖v + 8‖ := le_trans (by simp; linarith) (Complex.re_le_norm _)
  have h3 : v + 8 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h2)
  refine ⟨h3, ?_, by simp only [norm_div, norm_neg, Complex.norm_ofNat]; gcongr⟩
  rw [one_add_div h3, add_neg_cancel_right, norm_div]
  refine div_le_one_of_le₀ (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  simp [Complex.normSq_apply]; nlinarith

set_option maxHeartbeats 1000000 in
theorem killed_of_summable (h : Summable fun γ : Γ => 1 / (1 + γ.1 ^ 2)) :
    Killed Γ (16 * ∑' γ : Γ, 1 / (1 + γ.1 ^ 2)) := by
  classical
  let k (γ : Γ) (t : ℂ) : ℂ := -8 / ((t - γ.1) ^ 2 + 8)
  have L (γ : Γ) {t : ℂ} (ht : |t.im| ≤ 2) := lorentz (u := t - γ.1) (by simpa)
  have two {t} (ht : t ∈ strip) : |t.im| < 2 := lt_of_le_of_lt ht one_lt_two
  have hk (γ : Γ) {t : ℂ} (ht : |t.im| ≤ 2) : ‖k γ t‖ ≤ 16 * (1 + t.re ^ 2) * (1 / (1 + γ.1 ^ 2)) := by
    refine (L γ ht).2.2.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), Complex.sub_re, Complex.ofReal_re]
    nlinarith [sq_nonneg (2 * t.re - γ), sq_nonneg (t.re * (t.re - γ))]
  have hp {t} (ht : t ∈ strip) := (multipliable_one_add_of_summable
    ((h.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) fun γ => hk γ (two ht).le)).hasProd
  have hb {t} (ht : t ∈ strip) (s : Finset Γ) : ‖∏ γ ∈ s, (1 + k γ t)‖ ≤ 1 ∧
      ‖1 - ∏ γ ∈ s, (1 + k γ t)‖ ≤ ∑ γ ∈ s, ‖k γ t‖ := by
    induction s using Finset.induction with
    | empty => simp
    | insert γ s hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs]
      refine ⟨(norm_mul_le_of_le (L γ (two ht).le).2.1 ih.1).trans (by simp), ?_⟩
      rw [one_add_mul, ← sub_sub]
      exact (norm_sub_le_of_le ih.2 (norm_mul_le_of_le le_rfl ih.1)).trans (by linarith)
  refine ⟨fun t => ∏' γ, (1 + k γ t), 1, fun t ht => ?_, fun t ht => le_of_tendsto' (Tendsto.norm (hp ht))
    fun s => (hb ht s).1, fun γ hγ => tprod_of_exists_eq_zero ⟨⟨γ, hγ⟩, by simp [k]⟩, fun t ht _ =>
      le_of_tendsto' (Tendsto.const_sub 1 (hp ht)).norm fun s => (hb ht s).2.trans ?_⟩
  · let K := {s : ℂ | |s.im| < 2} ∩ {s | s.re ^ 2 < t.re ^ 2 + 1}
    have hK : IsOpen K := (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
    have hd (γ) : DifferentiableOn ℂ (k γ) K := .div (by fun_prop) (by fun_prop) fun s hs => (L γ hs.1.le).1
    have := (h.mul_left (16 * (1 + (t.re ^ 2 + 1)))).hasProdLocallyUniformlyOn_one_add hK
      (.of_forall fun γ s hs => (hk γ hs.1.le).trans (by gcongr _ * (_ + ?_) * _; exact hs.2.le))
      fun γ => (hd γ).continuousOn
    exact ((TendstoLocallyUniformlyOn.differentiableOn this (.of_forall fun s =>
      .fun_finsetProd fun γ _ => (hd γ).const_add 1) hK).differentiableAt
        (hK.mem_nhds ⟨two ht, by simp⟩)).differentiableWithinAt
  · refine (Finset.sum_le_sum fun γ _ => hk γ (two ht).le).trans ?_
    rw [← Finset.mul_sum, mul_right_comm]; gcongr
    exact h.sum_le_tsum s fun _ _ => by positivity

theorem Killed.mono {Γ' δ'} (h : Killed Γ δ) (hΓ : Γ' ⊆ Γ) (hδ : δ ≤ δ') : Killed Γ' δ' := by
  obtain ⟨B, C, h1, h2, h3, h4⟩ := h
  exact ⟨B, C, h1, h2, fun γ h => h3 γ (hΓ h), fun t a b => (h4 t a b).trans (by gcongr)⟩

theorem Killed.insert {δ'} (h : Killed Γ δ) (hδ : δ < δ') (γ : ℝ) : Killed (insert γ Γ) δ' := by
  obtain ⟨B, C, h1, h2, h3, h4⟩ := h
  obtain ⟨L, L0, hL⟩ := ((eventually_ge_atTop 0).and
    ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).eventually_lt_const (u := δ' - δ) (by simpa))).exists
  let e (t : ℂ) := Complex.exp (4 * L * (t - γ) * I)
  have he {t : ℂ} {s} (h : -(4 * L * t.im) ≤ s) : ‖e t‖ ≤ Real.exp s := by simpa [e, Complex.norm_exp] using h
  refine ⟨fun t => B t - B t * e t, C + C * Real.exp (4 * L), h1.sub (h1.mul (by fun_prop)), fun t ht =>
    norm_sub_le_of_le (h2 t ht) (norm_mul_le_of_le (h2 t ht) (he (by nlinarith [neg_le_of_abs_le (a := t.im) ht]))), ?_,
    fun t ht h => ?_⟩
  · rintro _ (rfl | h)
    · simp [e]
    · simp [h3 _ h]
  · rw [← sub_add]
    refine (norm_add_le_of_le (h4 t ht h) (norm_mul_le_of_le (h2 t ht) (he (s := -L) (by nlinarith)))).trans ?_
    nlinarith [sq_nonneg t.re]

theorem Sparse.killed (h : Sparse Γ) (hδ : 0 < δ) : Killed Γ δ := by
  classical
  obtain ⟨m, h0, hs, h1⟩ := h
  obtain ⟨s, hl⟩ := ((tendsto_tsum_compl_atTop_zero fun t => m t / (1 + t ^ 2)).eventually_lt_const
    (u := δ / 32) (by positivity)).exists
  have le (γ : ↥(Γ \ s)) : 1 / (1 + γ.1 ^ 2) ≤ m γ / (1 + γ.1 ^ 2) := by gcongr; exact h1 _ γ.2.1
  have sm := (hs.subtype (· ∈ Γ \ s)).of_nonneg_of_le (fun _ => by positivity) le
  have high : Killed (Γ \ s) (δ / 2) := (killed_of_summable sm).mono le_rfl <| by
    have := (sm.tsum_le_tsum_of_inj (g := fun t : {x // x ∉ s} => m t / (1 + t.1 ^ 2)) (fun γ => ⟨γ.1, γ.2.2⟩)
      (fun _ _ h => Subtype.ext (by simpa using h)) (fun t _ => div_nonneg (h0 t) (by positivity)) le
      (hs.subtype _)).trans_lt hl
    linarith
  have all (u : Finset ℝ) : ∀ δ' > δ / 2, Killed (u ∪ Γ \ s) δ' := by
    induction u using Finset.induction with
    | empty => exact fun _ h => high.mono (by simp) h.le
    | insert γ u _ ih =>
      intro δ' h
      obtain ⟨d, a, b⟩ := exists_between h
      simpa [insert_union] using (ih d a).insert b γ
  exact (all s δ (by linarith)).mono (by simp) le_rfl

theorem integrable_line (hF : DifferentiableOn ℂ F strip) (hσ : |σ| ≤ 1)
    (h : ∀ t : ℂ, t.im = σ → (1 + t.re ^ 2) * ‖F t‖ ≤ D) :
    (Integrable fun x : ℝ => F (x + σ * I)) ∧ ‖∫ x : ℝ, F (x + σ * I)‖ ≤ π * D := by
  have b (x : ℝ) : ‖F (x + σ * I)‖ ≤ (1 + x ^ 2)⁻¹ * D := by
    rw [le_inv_mul_iff₀ (by positivity)]; simpa using h (x + σ * I) (by simp)
  have i := integrable_inv_one_add_sq.mul_const D
  exact ⟨i.mono' (hF.continuousOn.comp_continuous (by fun_prop) fun _ => by simpa [strip]).aestronglyMeasurable
    (.of_forall b), (norm_integral_le_of_norm_le i (.of_forall b)).trans (by simp [integral_mul_const])⟩

theorem integral_line (hF : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C)
    (hσ : |σ| ≤ 1) : ∫ x : ℝ, F x = ∫ x : ℝ, F (x + σ * I) := by
  have lim {s : ℝ} (hs : |s| ≤ 1) := intervalIntegral_tendsto_integral
    (integrable_line hF hs fun t ht => h t (by simpa [strip, ht])).1 tendsto_neg_atTop_atBot tendsto_id
  have mem {y : ℝ} (hy : y ∈ uIcc 0 σ) : |y| ≤ 1 := le_trans (by simpa using abs_sub_left_of_mem_uIcc hy) hσ
  have side (g : ℝ → ℝ) (hg : ∀ T, g T ^ 2 = T ^ 2) :
      Tendsto (fun T => ∫ y in (0 : ℝ)..σ, F (g T + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => intervalIntegral.norm_integral_le_of_norm_le_const (C := C / (1 + T ^ 2))
      fun y hy => ?_) ?_
    · rw [le_div_iff₀' (by positivity)]
      simpa [hg] using h (g T + y * I) (by simpa [strip] using mem (uIoc_subset_uIcc hy))
    · simpa using ((tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)).const_div_atTop C).mul_const |σ|
  have := (((lim (s := 0) (by simp)).sub (lim hσ)).add ((side id fun _ => rfl).const_smul I)).sub
    ((side Neg.neg neg_sq).const_smul I)
  simpa [sub_eq_zero] using tendsto_nhds_unique this (tendsto_const_nhds.congr fun T =>
    (Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨-T, 0⟩ ⟨T, σ⟩ (hF.mono fun t ht => mem ht.2)).symm)

def inv (F : ℂ → ℂ) (x : ℝ) : ℂ := ∫ t : ℝ, F t * Complex.exp (-(t * x * I))

theorem norm_inv_le (hF : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C) (hσ : |σ| ≤ 1)
    (hD : ∀ t : ℂ, t.im = σ → (1 + t.re ^ 2) * ‖F t‖ ≤ D) (x : ℝ) : ‖inv F x‖ ≤ π * (D * Real.exp (σ * x)) := by
  have hd : DifferentiableOn ℂ (fun t => F t * Complex.exp (-(t * x * I))) strip := hF.mul (by fun_prop)
  have e (t : ℂ) : (1 + t.re ^ 2) * ‖F t * Complex.exp (-(t * x * I))‖ =
      (1 + t.re ^ 2) * ‖F t‖ * Real.exp (t.im * x) := by simp [Complex.norm_exp, mul_assoc]
  rw [inv, integral_line hd (C := C * Real.exp |x|) (fun t ht => ?_) hσ]
  · exact (integrable_line hd hσ fun t ht => by rw [e, ht]; gcongr; exact hD t ht).2
  · rw [e]
    exact mul_le_mul_of_nonneg (h t ht) (Real.exp_le_exp.2 ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht))) (by positivity) (by positivity)

theorem integrable_real (hF : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C) :
    Integrable fun x : ℝ => F x := by
  simpa using (integrable_line hF (σ := 0) (by simp) fun t ht => h t (by simp [strip, ht])).1

theorem inversion (hF : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) * ‖F t‖ ≤ C) :
    Integrable (inv F) ∧ ∀ γ : ℝ, ∫ x, inv F x * Complex.exp (γ * x * I) = 2 * π * F γ := by
  have hi := integrable_real hF h
  have e : 𝓕 (fun x : ℝ => F x) = fun v => inv F (2 * π * v) := by
    ext v
    rw [Real.fourier_real_eq_integral_exp_smul, inv]
    congr 1; ext t; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  have hc : Continuous (inv F) := continuous_of_dominated (fun _ => hi.1.mul (by fun_prop))
    (fun x => .of_forall fun t => by simp [Complex.norm_exp]) hi.norm (.of_forall fun _ => by fun_prop)
  have i : Integrable (inv F) := integrable_of_decay (π * C) 1 one_pos hc.aestronglyMeasurable fun x => by
    have b (s : ℝ) (hs : |s| ≤ 1) := norm_inv_le hF h hs (fun t ht => h t (by simpa [strip, ht])) x
    rcases le_total x 0 with hx | hx
    · simpa [abs_of_nonpos hx, mul_assoc] using b 1 (by simp)
    · simpa [abs_of_nonneg hx, mul_assoc] using b (-1) (by simp)
  refine ⟨i, fun γ => ?_⟩
  have := hi.fourierInv_fourier_eq (e ▸ i.comp_mul_left' (by positivity)) (v := γ)
    (hF.continuousOn.comp_continuous Complex.continuous_ofReal (by simp [strip])).continuousAt
  have s := Measure.integral_comp_mul_left (fun x => inv F x * Complex.exp (γ * x * I)) (2 * π)
  rw [abs_of_pos (by positivity), eq_inv_smul_iff₀ (by positivity), Complex.real_smul] at s
  rw [← this, ← s, e, Real.fourierInv_eq']
  congr 1
  · simp
  congr 1; ext v; rw [smul_eq_mul, mul_comm]; congr 3; simp; ring

def Below (b w : ℝ → ℝ) : Prop := ∀ x, |b x| ≤ w x ∧ ∀ h, |h| ≤ 1 → |b (x + h) - b x| ≤ |h| * w x

theorem Below.min {b v w : ℝ → ℝ} (h : Below b v) (h' : Below b w) : Below b fun x => min (v x) (w x) :=
  fun x => ⟨le_min (h x).1 (h' x).1, fun y hy => by
    rw [mul_min_of_nonneg _ _ (abs_nonneg y)]; exact le_min ((h x).2 y hy) ((h' x).2 y hy)⟩

theorem norm_exp_sub_one {t : ℂ} (ht : t ∈ strip) {h : ℝ} (hh : |h| ≤ 1) :
    ‖Complex.exp (-(t * h * I)) - 1‖ ≤ 8 * |h| * (1 + t.re ^ 2) := by
  have ht : |t.im| ≤ 1 := ht
  have a : ‖-(t * h * I)‖ ≤ 2 * (1 + t.re ^ 2) * |h| := by
    simp only [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; gcongr
    nlinarith [t.norm_le_abs_re_add_abs_im, sq_abs t.re, sq_nonneg (|t.re| - 1)]
  rcases le_total ‖-(t * h * I)‖ 1 with b | b
  · linarith [Complex.norm_exp_sub_one_le b, norm_nonneg (-(t * h * I))]
  · have : ‖Complex.exp (-(t * h * I))‖ ≤ Real.exp 1 := by
      simpa [Complex.norm_exp] using (le_abs_self (t.im * h)).trans
        ((abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg h) ht).trans hh))
    linarith [norm_sub_le_of_le this norm_one.le, Real.exp_one_lt_three]

theorem drop_sq {t : ℂ} (h : (1 + t.re ^ 2) ^ 2 * ‖F t‖ ≤ C) : (1 + t.re ^ 2) * ‖F t‖ ≤ C :=
  le_trans (by gcongr; nlinarith [sq_nonneg t.re]) h

theorem below_inv (hF : DifferentiableOn ℂ F strip) (h : ∀ t ∈ strip, (1 + t.re ^ 2) ^ 2 * ‖F t‖ ≤ C) (hσ : |σ| ≤ 1)
    (hD : ∀ t ∈ strip, t.im = σ → (1 + t.re ^ 2) ^ 2 * ‖F t‖ ≤ D / 4) :
    Below (fun x => (inv F x).re / (2 * π)) fun x => D * Real.exp (σ * x) := by
  have mem {t : ℂ} (ht : t.im = σ) : t ∈ strip := by simpa [strip, ht]
  have re {z : ℂ} {a b : ℝ} (h : ‖z‖ ≤ π * a) (e : 0 ≤ a → a ≤ 2 * b) : |z.re / (2 * π)| ≤ b := by
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
    nlinarith [z.abs_re_le_norm, Real.pi_pos, e (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) Real.pi_pos)]
  refine fun x => ⟨re (norm_inv_le hF (fun t ht => drop_sq (h t ht)) hσ (fun t ht => drop_sq (hD t (mem ht) ht)) x)
    fun _ => by linarith, fun y hy => ?_⟩
  let F' (t : ℂ) := F t * (Complex.exp (-(t * y * I)) - 1)
  have b {t c} (ht : t ∈ strip) (h : (1 + t.re ^ 2) ^ 2 * ‖F t‖ ≤ c) : (1 + t.re ^ 2) * ‖F' t‖ ≤ 8 * |y| * c := calc
    _ ≤ (1 + t.re ^ 2) * (‖F t‖ * (8 * |y| * (1 + t.re ^ 2))) := by
      gcongr; exact norm_mul_le_of_le le_rfl (norm_exp_sub_one ht hy)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h (abs_nonneg y)]
  have i (x : ℝ) : Integrable fun t : ℝ => F t * Complex.exp (-(t * x * I)) :=
    (integrable_real hF fun t ht => drop_sq (h t ht)).mul_bdd (c := 1) (by fun_prop) (by simp [Complex.norm_exp])
  have e : inv F (x + y) - inv F x = inv F' x := by
    rw [inv, inv, ← integral_sub (i _) (i _), inv]
    congr 1; ext t
    simp only [F', Complex.ofReal_add, mul_add, add_mul, neg_add, Complex.exp_add]; ring
  simp only [← sub_div, ← Complex.sub_re, e]
  exact re (norm_inv_le (F := F') (hF.mul (by fun_prop)) (fun t ht => b ht (h t ht)) hσ
    (fun t ht => b (mem ht) (hD t (mem ht) ht)) x) fun _ => by linarith

theorem integrable_test (h : Continuous φ) (hs : HasCompactSupport φ) {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable fun x => φ x * g x :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (hs.comp_left (g := Complex.ofReal) rfl).mul_right

set_option maxHeartbeats 1000000 in
theorem fourier_deriv_eq_neg_mul (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (t : ℂ) : ft (deriv φ) t = -(ft φ t * (t * I)) := by
  have hv : Continuous fun x : ℝ => Complex.exp (t * x * I) :=
    ((Complex.continuous_ofReal.const_mul t).mul_const I).cexp
  have h₁ := integrable_test h.continuous hs (hv.mul_const (t * I))
  have h₂ := integrable_test (h.continuous_deriv (by simp)) hs.deriv hv
  have h₃ := integrable_test h.continuous hs hv
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x => (φ x : ℂ)) (u' := fun x => ↑(deriv φ x))
    (v := fun x => Complex.exp (t * x * I)) (v' := fun x => Complex.exp (t * x * I) * (t * I))
    (fun x _ => (h.differentiable (by simp) x).hasDerivAt.ofReal_comp)
    (fun x _ => by simpa using (((hasDerivAt_id x).ofReal_comp.const_mul t).mul_const I).cexp)
    (by simpa only [Pi.mul_def] using h₁) (by simpa only [Pi.mul_def] using h₂) (by simpa only [Pi.mul_def] using h₃)
  simp only [← mul_assoc (φ _ : ℂ), integral_mul_const] at this
  simp only [ft, this, neg_neg]

theorem fourier_rapid_decay_on_strip (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (n : ℕ) :
    ∃ C > 0, ∀ t ∈ strip, (1 + t.re ^ 2) ^ n * ‖ft φ t‖ ≤ C := by
  induction n generalizing φ with
  | zero =>
    have := h.continuous
    refine ⟨(∫ x, |φ x| * Real.exp |x|) + 1, by positivity, fun t ht => ?_⟩
    rw [pow_zero, one_mul]
    refine le_add_of_le_of_nonneg (norm_integral_le_of_norm_le (Continuous.integrable_of_hasCompactSupport
      (by fun_prop) hs.abs.mul_right) (.of_forall fun x => ?_)) zero_le_one
    rw [norm_term]; gcongr
    exact (le_abs_self _).trans (by rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) ht)
  | succ n ih =>
    have h' := (contDiff_infty_iff_deriv.1 h).2
    obtain ⟨A, A0, hA⟩ := ih h hs
    obtain ⟨B, B0, hB⟩ := ih (contDiff_infty_iff_deriv.1 h').2 hs.deriv.deriv
    refine ⟨A + B, by positivity, fun t ht => le_trans ?_ (add_le_add (hA t ht) (hB t ht))⟩
    calc _ ≤ (1 + t.re ^ 2) ^ n * (1 + ‖t‖ ^ 2) * ‖ft φ t‖ := by
          rw [pow_succ]; gcongr _ * (_ + ?_) * _; exact sq_le_sq.2 (by simpa using t.abs_re_le_norm)
      _ = _ := by simp [fourier_deriv_eq_neg_mul h' hs.deriv, fourier_deriv_eq_neg_mul h hs]; ring

theorem differentiable_fourierTransform (h : Continuous φ) (hs : HasCompactSupport φ) : Differentiable ℂ (ft φ) := fun _ =>
  differentiableAt_fourierTransform one_pos h.measurable (Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.abs.mul_right)

theorem Sparse.dense (hΓ : Sparse Γ) (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hδ : 0 < δ) :
    ∃ C ≥ 0, ∃ b, Below b (wt δ C) ∧ Principal Γ fun x => φ x - b x := by
  obtain ⟨A, A0, hA⟩ := fourier_rapid_decay_on_strip h hs 3
  obtain ⟨A', A0', hA'⟩ := fourier_rapid_decay_on_strip h hs 2
  obtain ⟨B, C, h1, h2, h3, h4⟩ := hΓ.symm.killed (δ := δ / 4 / A) (by positivity)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h2 0 (by simp [strip]))
  let F (t : ℂ) := ft φ t * (1 - B t)
  have hF : DifferentiableOn ℂ F strip := (differentiable_fourierTransform h.continuous hs).differentiableOn.mul (h1.const_sub 1)
  have hC (t) (ht : t ∈ strip) : (1 + t.re ^ 2) ^ 2 * ‖F t‖ ≤ A' * (1 + C) := by
    rw [norm_mul, ← mul_assoc]; gcongr; exacts [hA' t ht, norm_sub_le_of_le norm_one.le (h2 t ht)]
  have small {s : ℝ} (a : |s| ≤ 1) (b : 1 / 4 ≤ s) := below_inv (D := δ) hF hC a fun t ht e => calc
    _ ≤ (1 + t.re ^ 2) ^ 2 * (‖ft φ t‖ * (δ / 4 / A * (1 + t.re ^ 2))) := by
      rw [norm_mul]; gcongr; exact h4 t ht (e ▸ b)
    _ = (1 + t.re ^ 2) ^ 3 * ‖ft φ t‖ * (δ / 4 / A) := by ring
    _ ≤ A * (δ / 4 / A) := by gcongr; exact hA t ht
    _ = δ / 4 := by field_simp
  obtain ⟨i, e⟩ := inversion hF fun t ht => drop_sq (hC t ht)
  have iφ : Integrable φ := h.continuous.integrable_of_hasCompactSupport hs
  have ib : Integrable fun x => (inv F x).re / (2 * π) := i.re.div_const _
  refine ⟨4 * (A' * (1 + C)), by positivity, _, ((small (by norm_num) (by norm_num)).min
    (small (by norm_num) le_rfl)).min (below_inv hF hC (by norm_num) fun t ht _ => by linarith [hC t ht]),
    iφ.sub ib, fun {γ} hγ => ?_⟩
  have j (γ : ℝ) : Integrable fun x : ℝ => inv F x * Complex.exp (γ * x * I) :=
    i.mul_bdd (c := 1) (by fun_prop) (by simp [Complex.norm_exp])
  have key : ft (fun x => (inv F x).re / (2 * π)) γ = (2 * π * F γ + conj (2 * π * F ↑(-γ))) / (4 * π) := by
    rw [← e, ← e, ← integral_conj, ← integral_add (j γ)
      (by exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (j _)), ← integral_div, ft]
    congr 1; ext x
    simp [Complex.re_eq_add_conj, ← Complex.exp_conj]; ring
  rw [fourier_sub_real iφ ib, key]
  simp only [F, h3 γ (.inl hγ), h3 (-γ) (.inr (by simpa))]
  simp [fourier_neg_eq_conj, map_ofNat]; field_simp; ring

end GaussianFoundations.Zeros.Margins
end
end

-- Zeros/RiemannZeta/NoPositiveZero.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set
variable {F F' : ℂ → ℂ} {σ₀ σ₁ : ℝ}

theorem eqOn_of_real (hF : AnalyticOnNhd ℂ F {s | σ₀ < s.re}) (hF' : AnalyticOnNhd ℂ F' {s | σ₀ < s.re})
    (h : ∀ σ : ℝ, σ₁ < σ → F σ = F' σ) : EqOn F F' {s | σ₀ < s.re} := by
  obtain ⟨x, hx⟩ := exists_gt (max σ₀ σ₁)
  rw [max_lt_iff] at hx
  refine hF.eqOn_of_preconnected_of_frequently_eq hF' (convex_halfSpace_re_gt σ₀).isPreconnected
    (z₀ := (x : ℂ)) hx.1 ?_
  have : Tendsto Complex.ofReal (𝓝[>] x) (𝓝[≠] x) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun y hy => by simpa using ne_of_gt hy
  refine this.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy using h y (hx.2.trans hy)

theorem norm_cpow_sub_le {s : ℂ} {a : ℝ} (hs : 0 < s.re) (ha : 0 < a) :
    ‖(a : ℂ) ^ (-s) - (↑(a + 1) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have s0 : -s ≠ 0 := neg_ne_zero.2 (Complex.ne_zero_of_re_pos hs)
  rw [norm_sub_rev]
  refine (norm_image_sub_le_of_norm_deriv_le_segment' (f := fun x : ℝ => (x : ℂ) ^ (-s)) (a := a) (b := a + 1)
    (C := ‖s‖ * a ^ (-s.re - 1))
    (fun x hx => (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' s0).hasDerivWithinAt) (fun x hx => ?_)
    (a + 1) (by simp)).trans (by simp)
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1 (by simp; linarith)) (norm_nonneg _)

def etaTerm (n : ℕ) (s : ℂ) : ℂ := (↑(2 * n + 1 : ℝ) : ℂ) ^ (-s) - (↑(2 * n + 1 + 1 : ℝ) : ℂ) ^ (-s)

theorem exists_eta_bound {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ s ∈ {s : ℂ | δ < s.re ∧ ‖s‖ < R}, ‖etaTerm n s‖ ≤ u n := by
  refine ⟨fun n => R * (↑(n + 1) : ℝ) ^ (-δ - 1),
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))).mul_left R, fun n s ⟨h, h'⟩ => ?_⟩
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine (norm_cpow_sub_le (hδ.trans h) (by positivity)).trans
    (mul_le_mul h'.le ?_ (by positivity) ((norm_nonneg _).trans h'.le))
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith))

theorem hasSum_eta {s : ℂ} (hs : 1 < s.re) : HasSum (etaTerm · s) ((1 - 2 * 2 ^ (-s)) * riemannZeta s) := by
  let f (n : ℕ) : ℂ := (n + 1) ^ (-s)
  have hf : Summable f := by
    simpa [f, Complex.cpow_neg] using (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
  have hz : HasSum f (riemannZeta s) := by
    simpa [zeta_eq_tsum_one_div_nat_add_one_cpow hs, f, Complex.cpow_neg] using hf.hasSum
  have ho : HasSum (fun n => f (2 * n + 1)) (2 ^ (-s) * riemannZeta s) := (hz.mul_left _).congr_fun fun n => by
    have := Complex.natCast_mul_natCast_cpow 2 (n + 1) (-s)
    push_cast at this
    simp only [f, ← this]; congr 1; push_cast; ring
  obtain ⟨e, he⟩ : Summable fun n => f (2 * n) := hf.comp_injective (mul_right_injective₀ two_ne_zero)
  rw [show (1 - 2 * 2 ^ (-s)) * riemannZeta s = e - 2 ^ (-s) * riemannZeta s by
    linear_combination hz.unique (he.even_add_odd ho)]
  exact (he.sub ho).congr_fun fun n => by simp [f, etaTerm]

theorem zeta₁_ne_zero {σ : ℝ} (hσ : 0 < σ) : riemannZeta₁ σ ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (fun s => ∑' n, etaTerm n s) {s | 0 < s.re} := fun s hs => by
    obtain ⟨u, hu, h⟩ := exists_eta_bound (half_pos hs) (‖s‖ + 1)
    have ho : IsOpen {z : ℂ | s.re / 2 < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).and (isOpen_lt continuous_norm continuous_const)
    have d {a : ℝ} (h : 0 < a) : Differentiable ℂ fun s : ℂ => (a : ℂ) ^ (-s) :=
      differentiable_neg.const_cpow (.inl (by simpa using h.ne'))
    exact (Complex.differentiableOn_tsum_of_summable_norm (F := etaTerm) hu
      (fun n => ((d (by positivity)).sub (d (by positivity))).differentiableOn) ho h).analyticAt
      (ho.mem_nhds ⟨half_lt_self hs, lt_add_one _⟩)
  have hd : Differentiable ℂ fun s : ℂ => (1 - 2 * 2 ^ (-s)) * riemannZeta₁ s :=
    (((differentiable_neg.const_cpow (.inl two_ne_zero)).const_mul 2).const_sub 1).mul differentiable_riemannZeta₁
  have e := eqOn_of_real (F := fun s => (s - 1) * ∑' n, etaTerm n s) (σ₁ := 1)
    (fun s hs => (analyticAt_id.sub analyticAt_const).mul (ha s hs)) (fun s _ => hd.analyticAt s) (fun x hx => by
      have x1 : (x : ℂ) ≠ 1 := by simpa using hx.ne'
      have := sub_ne_zero.2 x1
      rw [(hasSum_eta (s := x) hx).tsum_eq, riemannZeta_eq_inv_sub_mul x1]; field_simp) (x := σ) hσ
  intro h0
  simp only [h0, mul_zero, mul_eq_zero, sub_eq_zero] at e
  obtain e | e := e
  · simp [e] at h0
  obtain ⟨u, hu, h⟩ := exists_eta_bound (half_pos hσ) (‖(σ : ℂ)‖ + 1)
  have hs := Complex.hasSum_re (hu.of_norm_bounded fun n => h n σ ⟨half_lt_self hσ, lt_add_one _⟩).hasSum
  have pos (n) : 0 < (etaTerm n σ).re := by
    rw [etaTerm, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity)]
    exact sub_pos.2 (Real.rpow_lt_rpow_of_neg (by positivity) (lt_add_one _) (neg_lt_zero.2 hσ))
  exact (pos 0).not_ge (by simpa [e] using le_hasSum hs 0 fun n _ => (pos n).le)

theorem zeta_ne_zero {σ : ℝ} (hσ : 0 < σ) : riemannZeta σ ≠ 0 := by
  by_cases h : (σ : ℂ) = 1
  · exact h ▸ riemannZeta_one_ne_zero
  · rw [riemannZeta_eq_inv_sub_mul h]; exact mul_ne_zero (inv_ne_zero (sub_ne_zero.2 h)) (zeta₁_ne_zero hσ)

end GaussianFoundations.Zeros.Zeta
end
end

-- Integers/Rigidity/IntegerPowers.lean
section
namespace GaussianFoundations.Integers.Rigid
open Filter Topology Finset

private def diff (M : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | k + 1, x => diff M f k (x + M) - diff M f k x

variable {M : ℝ}

private theorem hasDerivAt_diff (m : 0 < M) (a : ℝ) : ∀ k, ∀ x > 0, HasDerivAt (diff M (· ^ a) k) (a * diff M (· ^ (a - 1)) k x) x
  | 0, _, p => Real.hasDerivAt_rpow_const (.inl p.ne')
  | k + 1, x, p => (((hasDerivAt_diff m a k _ (add_pos p m)).comp_add_const x M).sub (hasDerivAt_diff m a k x p)).congr_deriv (mul_sub ..).symm

private theorem diff_eq (m : 0 < M) (k : ℕ) : ∀ a : ℝ, ∀ x > 0, ∃ y ≥ x, diff M (· ^ a) k x = (∏ j ∈ range k, M * (a - j)) * y ^ (a - k) := by
  induction k with
  | zero => exact fun a x _ => ⟨x, le_rfl, by simp [diff]⟩
  | succ k ih =>
    intro a x p
    have d := hasDerivAt_diff m a k
    obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_of_pos_right x m)
      (fun z h => (d z (p.trans_le h.1)).continuousAt.continuousWithinAt) fun z h => d z (p.trans h.1)
    obtain ⟨y, l, h⟩ := ih (a - 1) z (p.trans hz.1)
    refine ⟨y, hz.1.le.trans l, ?_⟩
    rw [add_sub_cancel_left, eq_div_iff m.ne'] at e
    simp only [diff, ← e, h, prod_range_succ', Nat.cast_succ, sub_add_eq_sub_sub_swap, Nat.cast_zero]; ring

theorem exists_nat_of_rpow {a : ℝ} (h : ∀ᶠ p : Nat.Primes in cofinite, ∃ n : ℕ, (p : ℝ) ^ a = n) : ∃ n : ℕ, a = n := by
  obtain ⟨M, m, big⟩ : ∃ M : ℕ, 0 < M ∧ ∀ p : Nat.Primes, ¬p.1 ∣ M → ∃ n : ℕ, (p : ℝ) ^ a = n :=
    ⟨∏ p ∈ (eventually_cofinite.1 h).toFinset, p.1, prod_pos fun p _ => p.2.pos, fun p => Not.imp_symm fun n => dvd_prod_of_mem _ (by simpa using n)⟩
  have int (n : ℕ) : n ≠ 0 → n.Coprime M → ∃ k : ℕ, (n : ℝ) ^ a = k := by
    induction n using induction_on_primes with
    | zero => simp
    | one => exact fun _ _ => ⟨1, by simp⟩
    | prime_mul p n pr ih =>
      intro ne c
      obtain ⟨k, e⟩ := ih (right_ne_zero_of_mul ne) c.coprime_mul_left
      obtain ⟨j, e' : (p : ℝ) ^ a = j⟩ := big ⟨p, pr⟩ (pr.coprime_iff_not_dvd.1 c.coprime_mul_right)
      exact ⟨j * k, by simp [Real.mul_rpow, e, e']⟩
  have ints k (n : ℕ) : ∃ j : ℤ, diff M (· ^ a) k (n * M + 1) = j := by
    induction k generalizing n with
    | zero => obtain ⟨k, e⟩ := int (n * M + 1) (by simp) (by simp); exact ⟨k, by simpa [diff] using e⟩
    | succ k ih =>
      obtain ⟨⟨i, e⟩, j, e'⟩ := And.intro (ih (n + 1)) (ih n)
      exact ⟨i - j, by push_cast [diff, ← e, ← e']; ring_nf⟩
  by_contra! ne
  have m' : (0 : ℝ) < M := Nat.cast_pos.2 m
  obtain ⟨k, l⟩ := exists_nat_gt a
  choose y ge e using fun n : ℕ => diff_eq m' k a (n * M + 1) (by positivity)
  have t := (((tendsto_rpow_neg_atTop (sub_pos.2 l)).comp (tendsto_atTop_mono ge (tendsto_atTop_add_const_right _ 1
    (tendsto_natCast_atTop_atTop.atTop_mul_const m')))).const_mul (∏ j ∈ range k, M * (a - j))).abs
  obtain ⟨n, small⟩ := (t.eventually_lt_const (u := 1) (by simp)).exists
  obtain ⟨j, h⟩ := ints k n
  rw [Function.comp, neg_sub, ← e, h] at small
  rw [Int.abs_lt_one_iff.1 (show |j| < 1 from mod_cast small), e, Int.cast_zero] at h
  exact mul_ne_zero (prod_ne_zero_iff.2 fun j _ => mul_ne_zero m'.ne' (sub_ne_zero.2 (ne j)))
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) (ge n)) _).ne' h

end GaussianFoundations.Integers.Rigid
end

-- Cube/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open GaussianFoundations.Cost MeasureTheory
open scoped symmDiff

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P]

abbrev Op (A s : Type) [Ring A] := MonoidAlgebra A (Equiv.Perm (s → Bool))

variable (s) in
def order (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) : Subring (RealShiftAlgebra (Op A s)) :=
  Subring.closure {x | ∃ a g e, Φ.Small v a e ∧ x = AddMonoidAlgebra.single e (MonoidAlgebra.single g a)}

variable (s) in
structure Fibre (Φ : Coeffs K A) (v : P → AbsoluteValue K ℝ) (C D : ℝ) where
  L : Lin
  [ranked : Ranked L]
  [complete : Complete L]
  [module : Module (Op A s) L.M]
  [acts : Acts (Op A s) L]
  y : Finset s → Flag (L.Sub Unit)
  mean (Z) : (y Z).mean = 0
  opposite (Z) : ∀ᵐ p ∂(y Z).joint (y Zᶜ), p.1 + p.2 = 0
  norm (Z) : ‖y Z‖ ^ 2 = D * Fintype.card s
  pair (Z Z') : D * (Fintype.card s - 2 * (Z ∆ Z').card) ≤ (y Z).pair (y Z')
  tail (Z Z') (a : ℝ) : (Z ∆ Z').card = 1 → 0 ≤ a →
    ∫ p, max (p.1 - p.2 - a) 0 ∂(y Z).joint (y Z') ≤ C * Real.exp (-a)
  equivariant (a : A) (g : Equiv.Perm (s → Bool)) (Z Z') : loc g g * swap Z = swap Z' * loc g g →
    ∀ t, ∀ x ∈ y Z t, (MonoidAlgebra.single g a : Op A s) • x ∈ y Z' t
  J : Type
  c : J → L.Sub Unit
  top_mem : ⊤ ∈ Set.range c
  step_mem (Z t) : y Z t ∈ Set.range c
  lengths : Lengths (fun p : Option P => order s Φ (p.elim (zero K) v))
    fun _ _ _ _ f C => rk (image f (const fun k => c (C k)))

instance fgx489_1 : FoundationFieldType (@Fibre.ranked) := @Fibre.ranked
instance fgx489_2 : FoundationFieldType (@Fibre.complete) := @Fibre.complete
instance fgx489_3 : FoundationFieldType (@Fibre.module) := @Fibre.module
instance fgx489_4 : FoundationFieldType (@Fibre.acts) := @Fibre.acts

end GaussianFoundations.Cube
end
end

