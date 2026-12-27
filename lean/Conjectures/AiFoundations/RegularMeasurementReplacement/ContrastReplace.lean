import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastClasses

/-!
单行替换的线性系统版本。旧附加行与新行组在公共读数上分别为 -f 和 -B。
等价类只增加读数减相应背景值的编号。新系统的一个实幅度解码器
支配旧系统的任意严格整数幅度解码器。
-/
noncomputable section
namespace ContrastReplace

open ContrastClasses ContrastFrames ContrastRegular ContrastAtoms ContrastTensor
  ContrastEven ContrastDescent
open scoped Classical

variable {m k : ℕ} {U : Submodule ℝ (Vec m)} {E : Set (Row m)}
  {f : Row m →+ ℤ} {B : Row m →+ Row k} {p : ℝ}

abbrev Index (U : Submodule ℝ (Vec m)) := Set.range (observations U)

def key (U : Submodule ℝ (Vec m)) (z : Row m) : Index U := ⟨observations U z,z,rfl⟩

theorem onto (U : Submodule ℝ (Vec m)) : Function.Surjective (key U) := by
  rintro ⟨_,z,rfl⟩
  exact ⟨z,rfl⟩

theorem equal (x y : Row m) : key U x = key U y ↔ diff U x y := by
  rw [same_obs,Subtype.ext_iff]
  rfl

theorem peel (reg : Regular U E) (nz : ∀ d ∈ E, d ≠ 0) (limit : ∀ d ∈ E, f d ≤ 1)
    (u : Row m) (hu : ContrastDescent.cast u ∈ U) (pos : 0 < f u) :
    ∃ d ∈ E, along 0 u d ∧ f d = 1 := by
  suffices h : ∀ n : ℕ, ∀ w : Row m, ContrastDescent.cast w ∈ U →
      0 < f w → size w ≤ (n : ℤ) → ∃ d ∈ E, along 0 w d ∧ f d = 1 by
    exact h (size u).toNat u hu pos (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw posw hsize
    have ne : ContrastDescent.cast w ≠ 0 := by
      intro e
      have hw' : w = 0 := by
        ext i
        have ei := congrFun e i
        simpa [ContrastDescent.cast] using ei
      simp [hw'] at posw
    obtain ⟨d,hd,ha⟩ := reg.witness _ hw ne
    have h : along 0 w d := by
      intro i
      have a := ha i

      simp only [Pi.zero_apply]
      rcases a with e | ⟨ep,hpos⟩ | ⟨en,hneg⟩
      · have he : d i = 0 := by exact_mod_cast (show (d i : ℝ) = 0 from e)
        omega
      · have hp : 0 < w i := by exact_mod_cast (show 0 < (w i : ℝ) from hpos)
        have he : d i = 1 := by exact_mod_cast (show (d i : ℝ) = 1 from ep)
        omega
      have hn : w i < 0 := by exact_mod_cast (show (w i : ℝ) < 0 from hneg)
      have he : d i = -1 := by exact_mod_cast (show (d i : ℝ) = -1 from en)
      omega
    by_cases good : 0 < f d
    · exact ⟨d,hd,h,by have l := limit _ hd; omega⟩
    have sd : 0 < size d := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (nz d hd)
      change d i ≠ 0 at hi
      exact lt_of_lt_of_le (abs_pos.mpr hi)
        (Finset.single_le_sum (f := fun j => |d j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
    have e : size (w-d) + size d = size w := by
      unfold size
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have a := h i
      simp only [Pi.zero_apply] at a
      simp only [Pi.sub_apply,abs_eq_max_neg]
      omega
    have dec : (size (w-d)).toNat < n := by
      have hpos := positive (w-d)
      omega
    have rest : ContrastDescent.cast (w-d) ∈ U := by
      rw [show ContrastDescent.cast (w-d) = ContrastDescent.cast w - ContrastDescent.cast d by
        ext i; simp [ContrastDescent.cast]]
      exact U.sub_mem hw (reg.inside d hd)
    obtain ⟨a,ha',ba,ea⟩ := ih _ dec _ rest (by rw [map_sub]; omega) (by omega)
    refine ⟨a,ha',?_,ea⟩
    intro i
    have s := h i
    have t := ba i
    simp only [Pi.zero_apply,Pi.sub_apply] at s t ⊢
    omega

theorem cover_of_even (reg : Regular U E) (nz : ∀ d ∈ E, d ≠ 0)
    (limit : ∀ d ∈ E, f d ≤ 1) (detect : ∀ d ∈ E, f d = 1 → Even (size d) → B d ≠ 0)
    (c : Index U) : cover (fun z => key U z = c) f B := by
  intro x y hx hy lt
  have u : ContrastDescent.cast (y-x) ∈ U := by
    rw [show ContrastDescent.cast (y-x) = ContrastDescent.cast y - ContrastDescent.cast x by
      ext i; simp [ContrastDescent.cast]]
    exact (equal _ _).mp (hy.trans hx.symm)
  obtain ⟨d,hd,h,e⟩ := peel reg nz limit _ u (by rw [map_sub]; omega)
  refine ⟨d,?_,e,detect _ hd e,fun z hz => ?_⟩
  · intro i
    simpa only [Pi.zero_apply,Pi.sub_apply,sub_zero] using h i
  constructor
  · exact (Subtype.ext (same reg z d hd)).trans hz
  rw [sub_eq_add_neg]
  exact (Subtype.ext (same reg z (-d) (reg.symm _ hd))).trans hz

variable {L : Type} [AddCommGroup L] {n : ℕ}

def code (U : Submodule ℝ (Vec m)) (pack : (L × Row m) ≃ Row n)
    (F : Row m → L) (z : Row n) : Index U × L :=
  (key U (pack.symm z).2, (pack.symm z).1 + F (pack.symm z).2)

theorem pack_key (pack : (L × Row m) ≃ Row n) (F : Row m → L) (t : L) (z : Row m) :
    code U pack F (pack (t,z)) = (key U z,t+F z) := by simp [code]

theorem surjective (pack : (L × Row m) ≃ Row n) (F : Row m → L) :
    Function.Surjective (code U pack F) := by
  rintro ⟨c,t⟩
  obtain ⟨z,rfl⟩ := onto U c
  exact ⟨pack (t-F z,z),by rw [pack_key,sub_add_cancel]⟩

def extendsBy (U : Submodule ℝ (Vec m)) (V : Submodule ℝ (Vec n))
    (pack : (L × Row m) ≃ Row n) (F : Row m → L) :=
  ∀ s t x y, diff V (pack (s,x)) (pack (t,y)) ↔ diff U x y ∧ s + F x = t + F y

theorem classified {V : Submodule ℝ (Vec n)} {pack : (L × Row m) ≃ Row n}
    {F : Row m → L} (h : extendsBy U V pack F) (x y : Row n) :
    code U pack F x = code U pack F y ↔ diff V x y := by
  obtain ⟨⟨s,x⟩,rfl⟩ := pack.surjective x
  obtain ⟨⟨t,y⟩,rfl⟩ := pack.surjective y
  rw [pack_key,pack_key,Prod.mk.injEq,equal,h]

def one (m : ℕ) : (ℤ × Row m) ≃ Row (m+1) := Fin.consEquiv fun _ => ℤ
def many (k m : ℕ) : (Row k × Row m) ≃ Row (k+m) := Fin.appendEquiv k m

theorem weight_one (p : ℝ) (t : ℤ) (z : Row m) :
    ContrastPeaks.weight p (one m (t,z)) = ContrastPeaks.weight p z * atom p p t := by
  change ContrastPeaks.weight p (put t z) = _
  unfold ContrastPeaks.weight mass ContrastPeaks.rate
  rw [Fin.prod_univ_succ,mul_comm]
  simp [put]

theorem weight_many (p : ℝ) (t : Row k) (z : Row m) :
    ContrastPeaks.weight p (many k m (t,z)) = ContrastPeaks.weight p z * ContrastPeaks.weight p t := by
  change ContrastPeaks.weight p (Fin.append t z) = _
  unfold ContrastPeaks.weight mass ContrastPeaks.rate
  rw [Fin.prod_univ_add,mul_comm]
  simp

variable {V : Submodule ℝ (Vec (m+1))} {W : Submodule ℝ (Vec (k+m))}
  {D : Set (Row (m+1))} {G : Set (Row (k+m))}

/-- 每个可使旧读数加一的偶长基本步，至少有一个新读数会改变。 -/
theorem monotone (hp : 0 < p) (hg : 0 < 1-p-p)
    (reg : Regular U E) (nz : ∀ d ∈ E, d ≠ 0)
    (old : Regular V D) (nd : ∀ d ∈ D, d ≠ 0)
    (fresh : Regular W G) (ng : ∀ d ∈ G, d ≠ 0)
    (lo : extendsBy U V (one m) f) (hi : extendsBy U W (many k m) B)
    (limit : ∀ d ∈ E, f d ≤ 1)
    (detect : ∀ d ∈ E, f d = 1 → Even (size d) → B d ≠ 0) :
    value D p ≤ value G p := by
  obtain ⟨a,ha⟩ := peaks hp hg old nd _ (surjective _ _) (classified lo)
  obtain ⟨b,hb⟩ := peaks hp hg fresh ng _ (surjective _ _) (classified hi)
  have left := ha.total.prod_fiberwise (fun c => (ha.total.summable.prod_factor c).hasSum)
  have right := hb.total.prod_fiberwise (fun c => (hb.total.summable.prod_factor c).hasSum)
  refine hasSum_le (fun c => ?_) left right
  refine ContrastWidth.compare hp hg (onto U c) (cover_of_even reg nz limit detect c)
    (ha.total.summable.prod_factor c).hasSum (hb.total.summable.prod_factor c).hasSum ?_ ?_
  · intro t
    obtain ⟨u,e,h⟩ := ha.attained (c,t)
    obtain ⟨⟨s,z⟩,rfl⟩ := (one m).surjective u
    rw [pack_key,Prod.mk.injEq] at e
    refine ⟨z,e.1,le_of_eq ?_⟩
    rw [h,weight_one, ← e.2,add_sub_cancel_right]
  intro z hz t
  have bound := hb.largest (many k m (t-B z,z))
  rw [weight_many,pack_key,sub_add_cancel,hz] at bound
  exact bound

/-- 新解码器恢复实数误差（允许删项），比较对象只要求处理严格同号整数。 -/
theorem replace_one (hp : 0 < p) (hg : 0 < 1-p-p)
    (reg : Regular U E) (nz : ∀ d ∈ E, d ≠ 0)
    (old : Regular V D) (nd : ∀ d ∈ D, d ≠ 0)
    (fresh : Regular W G) (ng : ∀ d ∈ G, d ≠ 0)
    (lo : extendsBy U V (one m) f) (hi : extendsBy U W (many k m) B)
    (limit : ∀ d ∈ E, f d ≤ 1)
    (detect : ∀ d ∈ E, f d = 1 → Even (size d) → B d ≠ 0) :
    ∃ g, ∀ h, chance (ContrastPeaks.rate p (m+1)) (ContrastPeaks.rate p (m+1)) (strict V h) ≤
      chance (ContrastPeaks.rate p (k+m)) (ContrastPeaks.rate p (k+m)) (succeeds W g) := by
  obtain ⟨g,he⟩ := (best hp hg fresh ng).2
  refine ⟨g,fun h => ?_⟩
  rw [he]
  exact ((best hp hg old nd).1 h).trans
    (monotone hp hg reg nz old nd fresh ng lo hi limit detect)

end ContrastReplace
