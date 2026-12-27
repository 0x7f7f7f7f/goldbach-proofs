import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastWidth

/-!
任意正则背景的等价类质量公式。编号可以是任意集合，只需同号等价于
两个整数残差相差一个背景。用这个形式比较不同数目的附加测量。
-/
noncomputable section
namespace ContrastClasses

open ContrastPeaks ContrastFrames ContrastRegular ContrastAtoms ContrastDescent ContrastTensor
open scoped Classical

variable {m : ℕ} {C : Type} {U : Submodule ℝ (Vec m)} {D : Set (Row m)}
  {p : ℝ}

def bestRule (D : Set (Row m)) (p : ℝ) :=
  accept D (rate (price p p) m) (rate (price p p) m) (tie m)

def value (D : Set (Row m)) (p : ℝ) :=
  chance (rate p m) (rate p m) (bestRule D p)

def diff (U : Submodule ℝ (Vec m)) (x y : Row m) :=
  ContrastDescent.cast x - ContrastDescent.cast y ∈ U

theorem same_obs (x y : Row m) :
    diff U x y ↔ observations U x = observations U y := by
  constructor
  · intro e
    ext t
    change t-ContrastDescent.cast x ∈ U ↔ t-ContrastDescent.cast y ∈ U
    rw [show t-ContrastDescent.cast x = t-ContrastDescent.cast y -
        (ContrastDescent.cast x-ContrastDescent.cast y) by abel]
    exact U.sub_mem_iff_left e
  · intro h
    change ContrastDescent.cast x ∈ observations U y
    rw [← h]
    change ContrastDescent.cast x - ContrastDescent.cast x ∈ U
    rw [sub_self]
    exact U.zero_mem

theorem breaks (reg : Regular U D) (nonzero : ∀ d ∈ D, d ≠ 0)
    (d : Row m) (hd : d ∈ D) : line (tie m) (ContrastDescent.cast d) ≠ 0 := by
  intro he
  have z : ∑ i, weights m i * d i = 0 := by
    unfold line tie ContrastDescent.cast at he
    exact_mod_cast he
  exact nonzero d hd (funext (unique_sum d (reg.unit _ hd) z))

theorem best (hp : 0 < p) (hg : 0 < 1-p-p) (reg : Regular U D)
    (nz : ∀ d ∈ D, d ≠ 0) :
    (∀ f, chance (rate p m) (rate p m) (strict U f) ≤ value D p) ∧
    ∃ f, chance (rate p m) (rate p m) (succeeds U f) = value D p := by
  obtain ⟨h,k⟩ := ContrastRegular.optimal (rate p m) (rate p m) (tie m)
    (fun _ => hp) (fun _ => hp) (fun _ => hg) reg (breaks reg nz)
  exact ⟨h,_,k⟩

structure Peaks (code : Row m → C) (D : Set (Row m)) (p : ℝ) (a : C → ℝ) : Prop where
  total : HasSum a (value D p)
  attained (c : C) : ∃ x, code x = c ∧ a c = weight p x
  largest (x : Row m) : weight p x ≤ a (code x)

theorem peaks (hp : 0 < p) (hg : 0 < 1-p-p) (reg : Regular U D)
    (nz : ∀ d ∈ D, d ≠ 0) (code : Row m → C) (onto : Function.Surjective code)
    (key : ∀ x y, code x = code y ↔ diff U x y) :
    ∃ a, Peaks code D p a := by
  let T := {x : Row m // bestRule D p (tag ∘ x)}
  let label : T → C := fun x => code x.val
  have high (x : Row m) : ∃ y : T, label y = code x ∧ weight p x ≤ weight p y.val := by
    have step : ∀ x d, d ∈ D → code (x+d) = code x := fun x d hd =>
      (key _ _).mpr ((same_obs _ _).mpr (same reg x d hd))
    have h := advance (rate p m) (rate p m) (tie m) (fun _ => hg) D
      reg.unit (breaks reg nz) code step
    have hs := total (P := rate p m) (B := rate p m) (fun _ => hp) (fun _ => hp) (fun _ => hg)
    obtain ⟨y,hy,ey,hm⟩ := improve hs.summable (mass_pos (fun _ => hg)) code
      (fun w => -line (tie m) (ContrastDescent.cast w)) (fun z => bestRule D p (tag ∘ z)) h x
    exact ⟨⟨y,hy⟩,ey,hm⟩
  have inj : Function.Injective label := by
    intro x y e
    have nn (i) : 0 ≤ rate (price p p) m i := (positive hp hg).le
    apply Subtype.ext
    exact separate _ _ _ (weaken _ (reaches reg nn nn x.property))
      (weaken _ (reaches reg nn nn y.property)) ((same_obs _ _).mp ((key _ _).mp e))
  have sur : Function.Surjective label := by
    intro c
    obtain ⟨x,rfl⟩ := onto c
    obtain ⟨y,hy,_⟩ := high x
    exact ⟨y,hy⟩
  let E := Equiv.ofBijective label ⟨inj,sur⟩
  refine ⟨fun c => weight p (E.symm c).val,?_,?_,?_⟩
  · have hs : HasSum (fun x : T => weight p x.val) (value D p) :=
      lift (P := rate p m) (B := rate p m) (fun _ => hp) (fun _ => hp) (fun _ => hg)
        (bestRule D p)
    exact (E.symm.hasSum_iff).mpr hs
  · exact fun c => ⟨_,E.apply_symm_apply c,rfl⟩
  intro x
  obtain ⟨y,hy,hf⟩ := high x
  have eq : y = E.symm (code x) := inj (hy.trans (E.apply_symm_apply _).symm)
  rw [← eq]
  exact hf

end ContrastClasses
