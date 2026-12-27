import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastFrames

/-!
按顺序给每条边指派二的幂，在任何非零割上都能打破平局。
把最优解码器接受的整数读数和每个等价类的最大质量逐一对应。
-/
noncomputable section
namespace ContrastPeaks

open ContrastFrames ContrastTensor ContrastAtoms ContrastRegular ContrastDescent
  ContrastPairwise ContrastSigns Finset
open scoped Classical

variable {V C : Type} {m : ℕ}

def weights : (n : ℕ) → Row n
  | 0 => fun _ => 0
  | n+1 => put 1 fun i => 2 * weights n i

theorem unique_sum (d : Row m) (h : ∀ i, -1 ≤ d i ∧ d i ≤ 1)
    (e : ∑ i, weights m i * d i = 0) : ∀ i, d i = 0 := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ] at e
    simp only [weights, put, Fin.cons_zero, Fin.cons_succ, one_mul,
      mul_assoc, ← mul_sum] at e
    have h0 := h 0
    have tail := ih (fun i => d i.succ) (fun i => h i.succ) (by omega)
    intro i
    cases i using Fin.cases with
    | zero => omega
    | succ j => exact tail j

def tie (m : ℕ) := ContrastDescent.cast (weights m)

variable [Fintype V] {a b : Fin m → V}

theorem breaks (con : Connected a b) (d : Row m) (hd : d ∈ directions a b) :
    line (tie m) (ContrastDescent.cast d) ≠ 0 := by
  intro he
  have z : ∑ i, weights m i * d i = 0 := by
    unfold line tie ContrastDescent.cast at he
    exact_mod_cast he
  have h := unique_sum d ((regular a b).unit _ hd) z
  obtain ⟨s,hs,he',rfl⟩ := hd
  obtain ⟨u,hu⟩ := hs
  let f : V → ℤ := fun x => if x ∈ s then 1 else 0
  have eq : ∀ i, f (b i) = f (a i) := fun i => sub_eq_zero.mp (h i)
  apply he'
  ext v
  have hv := con f eq u v
  by_cases hv' : v ∈ s
  · simp [hv']
  simp [f,hu,hv'] at hv

def rate (p : ℝ) (m : ℕ) : Vec m := fun _ => p

def accepted (a b : Fin m → V) (p : ℝ) :=
  accept (directions a b) (rate (price p p) m) (rate (price p p) m) (tie m)

def probability (a b : Fin m → V) (p : ℝ) :=
  chance (rate p m) (rate p m) (accepted a b p)

def weight (p : ℝ) (x : Row m) := mass (rate p m) (rate p m) x

def optimality (a b : Fin m → V) (p result : ℝ) :=
  let U := LinearMap.range (grad a b)
  (∀ f, chance (rate p m) (rate p m) (strict U f) ≤ result) ∧
  ∃ f, chance (rate p m) (rate p m) (succeeds U f) = result

theorem best (con : Connected a b) {p : ℝ} (hp : 0 < p) (hg : 0 < 1-p-p) :
    optimality a b p (probability a b p) := by
  obtain ⟨h,k⟩ := ContrastRegular.optimal (rate p m) (rate p m) (tie m)
    (fun _ => hp) (fun _ => hp) (fun _ => hg) (regular a b) (breaks con)
  exact ⟨h,_,k⟩

/-- 字典中每个编号的整数残差最大质量。 -/
structure Peaks (a b : Fin m → V) (z : C → Row m) (p : ℝ) (f : C → ℝ) : Prop where
  total : HasSum f (probability a b p)
  attained (c : C) : ∃ g, f c = weight p (res a b (z c) g)
  largest (c : C) (g : V → ℤ) : weight p (res a b (z c) g) ≤ f c

theorem by_code (con : Connected a b) {z : C → Row m} (R : Frame a b z)
    {p : ℝ} (hp : 0 < p) (hg : 0 < 1-p-p) : ∃ f, Peaks a b z p f := by
  obtain ⟨code,repr,key⟩ := classify R
  let good := fun x : Row m => accepted a b p (tag ∘ x)
  let T := {x : Row m // good x}
  let label : T → C := fun x => code x.val
  have high (x : Row m) : ∃ y : T, label y = code x ∧ weight p x ≤ weight p y.val := by
    have h := advance (rate p m) (rate p m) (tie m) (fun _ => hg) (directions a b)
      (regular a b).unit (breaks con) code (same_code code repr key)
    have hs := total (P := rate p m) (B := rate p m) (fun _ => hp) (fun _ => hp) (fun _ => hg)
    obtain ⟨y,hy,ey,hm⟩ := improve hs.summable (mass_pos (fun _ => hg)) code
      (fun w => -line (tie m) (ContrastDescent.cast w)) good h x
    exact ⟨⟨y,hy⟩,ey,hm⟩
  have inj : Function.Injective label := by
    intro x y e
    have nn (i) : 0 ≤ rate (price p p) m i := (positive hp hg).le
    apply Subtype.ext
    exact separate _ _ _ (weaken _ (reaches (regular a b) nn nn x.property))
      (weaken _ (reaches (regular a b) nn nn y.property))
      (equal_reading code repr _ _ e)
  have sur : Function.Surjective label := by
    intro c
    obtain ⟨y,hy,_⟩ := high (res a b (z c) 0)
    exact ⟨y,hy.trans (key c _)⟩
  let E := Equiv.ofBijective label ⟨inj,sur⟩
  refine ⟨fun c => weight p (E.symm c).val,?_,?_,?_⟩
  · have hs : HasSum (fun x : T => weight p x.val) (probability a b p) :=
      lift (P := rate p m) (B := rate p m) (fun _ => hp) (fun _ => hp) (fun _ => hg)
        (accepted a b p)
    exact (E.symm.hasSum_iff).mpr hs
  · intro c
    obtain ⟨g,hg'⟩ := repr (E.symm c).val
    rw [show code (E.symm c).val = c from E.apply_symm_apply c] at hg'
    exact ⟨g,congrArg (weight p) hg'⟩
  · intro c g
    obtain ⟨y,hy,hf⟩ := high (res a b (z c) g)
    have eq : y = E.symm c := inj ((hy.trans (key c g)).trans (E.apply_symm_apply c).symm)
    rw [← eq]
    exact hf

end ContrastPeaks
