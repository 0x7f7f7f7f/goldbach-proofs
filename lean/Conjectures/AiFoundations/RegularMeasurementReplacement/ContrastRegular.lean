import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastDescent

/-!
把可见的符号移动和零代价平局合在一起。在每个非零背景变化都包含一个同向单位向量时，
带权符号判据达到所有解码器的最优统一成功率。
-/
noncomputable section
namespace ContrastRegular

open Finset ContrastSigns ContrastAtoms ContrastDescent
open scoped Classical

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

def allow : Label → ℝ → Prop
  | none => fun t => t = 0
  | some true => fun t => 0 ≤ t
  | some false => fun t => t ≤ 0

def follows (s : Fin n → Label) (x : Vec n) := ∀ i, allow (s i) (x i)

def agrees (t d : ℝ) := d = 0 ∨ (d = 1 ∧ 0 < t) ∨ (d = -1 ∧ t < 0)

/-- 每个非零向量的符号中含有一个基本方向即可，无需预先给出完整分解。 -/
structure Regular (U : Submodule ℝ (Vec n)) (D : Set (Fin n → ℤ)) : Prop where
  unit : ∀ d ∈ D, ∀ i, -1 ≤ d i ∧ d i ≤ 1
  inside : ∀ d ∈ D, cast d ∈ U
  symm : ∀ d ∈ D, -d ∈ D
  witness : ∀ v ∈ U, v ≠ 0 → ∃ d ∈ D, ∀ i, agrees (v i) (cast d i)

private theorem opposite {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s t : Label} (hs : allow s u) (ht : allow t v) (h : u < v) :
    change a b s 1 + change a b t (-1) ≤ 0 := by
  rcases s with _ | (_ | _) <;> rcases t with _ | (_ | _) <;>
    norm_num [allow, change, cost] at * <;> linarith

theorem two_sides {a b u v d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s t : Label} (hs : allow s u) (ht : allow t v) (h : agrees (v-u) d) :
    change a b s d + change a b t (-d) ≤ 0 := by
  rcases h with rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases s with _ | (_ | _) <;> rcases t with _ | (_ | _) <;> simp [change, cost]
  · exact opposite ha hb hs ht (sub_pos.mp h)
  rw [neg_neg, add_comm]
  exact opposite ha hb ht hs (sub_neg.mp h)

variable {U : Submodule ℝ (Vec n)} {D : Set (Fin n → ℤ)} {a b c : Vec n}

/-- 两个通过检验的标签表，即使各自任意删去部分非零项，也不可能在同一读数上发生歧义。 -/
theorem unique (reg : Regular U D) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {s t : Fin n → Label} (hs : accept D a b c s) (ht : accept D a b c t)
    {x y : Vec n} (hx : follows s x) (hy : follows t y) (hxy : y-x ∈ U) : x = y := by
  by_contra hne
  obtain ⟨d,hd,h⟩ := reg.witness _ hxy (sub_ne_zero.mpr (Ne.symm hne))
  have sum : shift a b s (cast d) + shift a b t (cast (-d)) ≤ 0 := by
    unfold shift
    rw [← sum_add_distrib]
    refine sum_nonpos fun i _ => ?_
    have ne : cast (-d) i = -cast d i := by simp [ContrastDescent.cast]
    rw [ne]
    exact two_sides (ha i) (hb i) (hx i) (hy i) (h i)
  have neg : line c (cast (-d)) = -line c (cast d) := by
    simp [line, ContrastDescent.cast, sum_neg_distrib]
  rcases hs d hd with h1 | ⟨h1,h2⟩ <;>
    rcases ht (-d) (reg.symm d hd) with h3 | ⟨h3,h4⟩ <;> linarith

def succeeds (U : Submodule ℝ (Vec n)) (f : Vec n → Vec n) (s : Fin n → Label) :=
  ∀ x, follows s x → ∀ v ∈ U, f (v+x) = x

def candidates (U : Submodule ℝ (Vec n)) (D : Set (Fin n → ℤ)) (a b c y x : Vec n) :=
  y-x ∈ U ∧ ∃ s, accept D a b c s ∧ follows s x

def decode (U : Submodule ℝ (Vec n)) (D : Set (Fin n → ℤ)) (a b c y : Vec n) :=
  if h : ∃ x, candidates U D a b c y x then h.choose else 0

theorem reaches (reg : Regular U D) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {s : Fin n → Label} (hs : accept D a b c s) :
    succeeds U (decode U D a b c) s := by
  intro x hx v hv
  have e : ∃ y, candidates U D a b c (v+x) y :=
    ⟨x,by simpa using hv, s,hs,hx⟩
  unfold decode
  rw [dite_eq_left e]
  obtain ⟨he,t,ht,hy⟩ := e.choose_spec
  refine unique reg ha hb ht hs hy hx ?_
  rw [show x-e.choose = (v+x-e.choose)-v by abel]
  exact U.sub_mem he hv

def observations (U : Submodule ℝ (Vec n)) (x : Fin n → ℤ) : Set (Vec n) :=
  {y | y-cast x ∈ U}

theorem same (reg : Regular U D) (x d : Fin n → ℤ) (hd : d ∈ D) :
    observations U (x+d) = observations U x := by
  have he : cast (x+d) = cast x + cast d := by ext i; simp [ContrastDescent.cast]
  ext y
  change y-cast (x+d) ∈ U ↔ y-cast x ∈ U
  rw [he, ← sub_sub]
  exact U.sub_mem_iff_left (reg.inside d hd)

/-- 竞争者只需在严格整数幅度上成功，非零项无需允许删成零。 -/
def strict (U : Submodule ℝ (Vec n)) (f : Vec n → Vec n) (s : Fin n → Label) :=
  ∀ x : Fin n → ℤ, tag ∘ x = s → ∀ v ∈ U, f (v+cast x) = cast x

theorem separate (f : Vec n → Vec n) (x y : Fin n → ℤ)
    (hx : strict U f (tag ∘ x)) (hy : strict U f (tag ∘ y))
    (h : observations U x = observations U y) : x = y := by
  have e : cast x - cast y ∈ U := by
    change cast x ∈ observations U y
    rw [← h]
    change cast x - cast x ∈ U
    rw [sub_self]
    exact U.zero_mem
  have eq := hy y rfl _ e
  rw [sub_add_cancel] at eq
  have base := hx x rfl _ (U.zero_mem)
  rw [zero_add] at base
  ext i
  have v := congrFun (base.symm.trans eq) i
  exact Int.cast_injective (α := ℝ) v

theorem weaken (f : Vec n → Vec n) {s : Fin n → Label} (h : succeeds U f s) : strict U f s := by
  rintro x rfl
  refine h (cast x) ?_
  intro i
  simp only [Function.comp_apply, tag, ContrastDescent.cast]
  split
  · rename_i hi
    change 0 ≤ (x i : ℝ)
    exact_mod_cast hi.le
  split
  · rename_i hi
    change (x i : ℝ) ≤ 0
    exact_mod_cast hi.le
  change (x i : ℝ) = 0
  exact_mod_cast (show x i = 0 by omega)

/-- 同一判据给出精确值。左侧允许任意解码器并仅在整数幅度上考查，
右侧的构造同时恢复所有同向实数幅度，包含删项。 -/
theorem optimal (P B c : Vec n) (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i)
    (hg : ∀ i, 0 < 1-P i-B i) (reg : Regular U D)
    (hc : ∀ d ∈ D, line c (cast d) ≠ 0) :
    let a := fun i => price (P i) (B i)
    let b := fun i => price (B i) (P i)
    (∀ f, chance P B (strict U f) ≤ chance P B (accept D a b c)) ∧
    chance P B (succeeds U (decode U D a b c)) = chance P B (accept D a b c) := by
  intro a b
  have upper (f) : chance P B (strict U f) ≤ chance P B (accept D a b c) :=
    optimal_bound P B c hp hb hg D reg.unit hc (observations U) (same reg) _ (separate f)
  have hw (i) (s : Label) : 0 ≤ law (P i) (B i) s := by
    rcases s with _ | (_ | _)
    · exact (hg i).le
    · exact (hb i).le
    exact (hp i).le
  refine ⟨upper, le_antisymm ((ContrastTensor.score_mono hw
    (fun _ h => weaken _ h)).trans (upper _)) ?_⟩
  have ha (i) : 0 ≤ a i := (positive (hp i) (hg i)).le
  have hB (i) : 0 ≤ b i := (positive (hb i) (show 0 < 1-B i-P i by linarith [hg i])).le
  exact ContrastTensor.score_mono hw (fun _ h => reaches reg ha hB h)

end ContrastRegular
