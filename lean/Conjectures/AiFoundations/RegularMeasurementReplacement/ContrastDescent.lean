import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastAtoms

/-!
在整数残差中按背景等价类比较。任一失败点能改进代价或严格打破平局时，
每个等价类都有可接受且质量不减的代表。
-/
noncomputable section
namespace ContrastDescent

open Finset Filter ContrastAtoms ContrastSigns
open scoped Classical

variable {X C : Type}

/-- 可和的正质量在任一正水平以上只有有限多个点，故还能二次选优。 -/
theorem improve {f : X → ℝ} (hf : Summable f) (hpos : ∀ x, 0 < f x)
    (code : X → C) (tie : X → ℝ) (ok : X → Prop)
    (step : ∀ x, ¬ok x → ∃ y, code y = code x ∧
      (f x < f y ∨ (f x = f y ∧ tie x < tie y))) (x : X) :
    ∃ y, ok y ∧ code y = code x ∧ f x ≤ f y := by
  have hfin : {y | ¬f y < f x}.Finite :=
    eventually_cofinite.mp (hf.tendsto_cofinite_zero.eventually (gt_mem_nhds (hpos x)))
  let S := hfin.toFinset.filter (fun y => code y = code x)
  have hs (y) : y ∈ S ↔ f x ≤ f y ∧ code y = code x := by
    simp [S, not_lt]
  obtain ⟨v,hv,hm⟩ := exists_max_image S f ⟨x,(hs x).mpr ⟨le_rfl,rfl⟩⟩
  obtain ⟨y,hy,hymax⟩ := exists_max_image (S.filter fun t => f t = f v)
    tie ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨hy',he⟩ := mem_filter.mp hy
  obtain ⟨hle,hcode⟩ := (hs y).mp hy'
  refine ⟨y,?_,hcode,hle⟩
  by_contra bad
  obtain ⟨z,hz,h⟩ := step y bad
  have hz' : z ∈ S := (hs z).mpr
    ⟨hle.trans (h.elim LT.lt.le (fun e => e.1.le)), hz.trans hcode⟩
  rcases h with h | ⟨h,h'⟩
  · exact h.not_ge ((hm z hz').trans he.ge)
  exact h'.not_ge (hymax z (mem_filter.mpr ⟨hz',h.symm.trans he⟩))

/-- 竞争者的成功集在每个等价类中至多有一个元素。逐点送往较大质量的代表即得总界。 -/
theorem bound {f : X → ℝ} (hf : Summable f) (hpos : ∀ x, 0 < f x)
    (code : X → C) (tie : X → ℝ) (ok good : X → Prop)
    (step : ∀ x, ¬ok x → ∃ y, code y = code x ∧
      (f x < f y ∨ (f x = f y ∧ tie x < tie y)))
    (sep : ∀ x y, good x → good y → code x = code y → x = y)
    {s t : ℝ} (hs : HasSum (fun x : {x // good x} => f x.val) s)
    (ht : HasSum (fun x : {x // ok x} => f x.val) t) :
    s ≤ t := by
  choose g hg hcode hle using improve hf hpos code tie ok step
  let e (x : {x // good x}) : {x // ok x} := ⟨g x, hg x⟩
  have hinj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply sep _ _ x.property y.property
    exact (hcode x).symm.trans ((congrArg code (congrArg Subtype.val h)).trans (hcode y))
  rw [← hs.tsum_eq, ← ht.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj e hinj (fun _ _ => (hpos _).le) (fun x => hle x)
    hs.summable ht.summable

/-- 逐坐标目标为非对称绝对值。零标签使用折点处的单侧斜率。 -/
def change (a b : ℝ) (s : Label) (d : ℝ) :=
  match s with
  | some true => a*d
  | some false => -b*d
  | none => cost a b d

/-- 在整数点沿单位步移动，代价差就是方向导数，允许恰好到达零点。 -/
theorem unit_change (a b : ℝ) (x d : ℤ) (h : -1 ≤ d ∧ d ≤ 1) :
    cost a b ↑(x+d) - cost a b ↑x = change a b (tag x) d := by
  have hc : ∀ t : ℤ, t ≤ 0 → cost a b t = -b*(t : ℝ) := by
    intro t ht
    rcases eq_or_lt_of_le ht with ht | ht
    · simp [ht, cost]
    exact ite_eq_right (not_le.mpr (Int.cast_lt_zero.mpr ht))
  have hp : ∀ t : ℤ, 0 ≤ t → cost a b t = a*(t : ℝ) := fun t ht =>
    ite_eq_left (by exact_mod_cast ht)
  rcases lt_trichotomy x 0 with e | e | e
  · rw [hc x e.le, hc (x+d) (by omega)]
    simp only [tag, ite_eq_right e.not_gt, ite_eq_left e, change, Int.cast_add]
    ring
  · simp [e, tag, change, show cost a b 0 = 0 by simp [cost]]
  rw [hp x e.le, hp (x+d) (by omega)]
  simp only [tag, ite_eq_left e, change, Int.cast_add]
  ring

variable {n : ℕ}

def shift (a b : Fin n → ℝ) (z : Fin n → Label) (v : Fin n → ℝ) :=
  ∑ i, change (a i) (b i) (z i) (v i)

def line (c v : Fin n → ℝ) := ∑ i, c i * v i

def cast (x : Fin n → ℤ) := fun i => (x i : ℝ)

def first (a b : Fin n → ℝ) (x : Fin n → ℤ) :=
  ∑ i, cost (a i) (b i) (x i)

def accept (D : Set (Fin n → ℤ)) (a b c : Fin n → ℝ) (z : Fin n → Label) :=
  ∀ d ∈ D, 0 < shift a b z (cast d) ∨
    (shift a b z (cast d) = 0 ∧ 0 < line c (cast d))

theorem ratio (P B : Fin n → ℝ) (x : Fin n → ℤ) :
    mass P B x = (∏ i, (1-P i-B i)) *
      Real.exp (-first (fun i => price (P i) (B i)) (fun i => price (B i) (P i)) x) := by
  unfold first mass atom
  rw [← sum_neg_distrib, Real.exp_sum, prod_mul_distrib]

theorem increments (a b c : Fin n → ℝ) (x d : Fin n → ℤ) (hd : ∀ i, -1 ≤ d i ∧ d i ≤ 1) :
    first a b (x+d) - first a b x = shift a b (tag ∘ x) (cast d) ∧
    line c (cast (x+d)) = line c (cast x)+line c (cast d) := by
  constructor
  · unfold first
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => unit_change _ _ _ _ (hd i)
  simp only [line, cast, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]

/-- 失败的整数读数沿一个方向严格改进，或在第一代价相同的情况下改进第二代价。 -/
theorem advance (P B c : Fin n → ℝ)
    (hg : ∀ i, 0 < 1-P i-B i) (D : Set (Fin n → ℤ))
    (hd : ∀ d ∈ D, ∀ i, -1 ≤ d i ∧ d i ≤ 1)
    (hc : ∀ d ∈ D, line c (cast d) ≠ 0)
    (code : (Fin n → ℤ) → C) (hcode : ∀ x d, d ∈ D → code (x+d) = code x) :
    ∀ x, ¬accept D (fun i => price (P i) (B i)) (fun i => price (B i) (P i)) c (tag ∘ x) →
      ∃ y, code y = code x ∧ (mass P B x < mass P B y ∨
        (mass P B x = mass P B y ∧ -line c (cast x) < -line c (cast y))) := by
  let a i := price (P i) (B i)
  let b i := price (B i) (P i)
  intro x h
  change ¬accept D a b c (tag ∘ x) at h
  unfold accept at h
  obtain ⟨d,h⟩ := not_forall.mp h
  obtain ⟨hd',he⟩ := not_imp.mp h
  refine ⟨x+d,hcode _ _ hd',?_⟩
  have hpos : 0 < ∏ i, (1-P i-B i) := prod_pos (fun i _ => hg i)
  obtain ⟨ef,el⟩ := increments a b c x d (hd d hd')
  rw [ratio, ratio]
  change (∏ i, (1-P i-B i)) * Real.exp (-first a b x) <
    (∏ i, (1-P i-B i)) * Real.exp (-first a b (x+d)) ∨
    ((∏ i, (1-P i-B i)) * Real.exp (-first a b x) =
    (∏ i, (1-P i-B i)) * Real.exp (-first a b (x+d)) ∧ _)
  rcases lt_trichotomy (shift a b (tag ∘ x) (cast d)) 0 with e | e | e
  · exact Or.inl (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg (sub_neg.mp (ef.trans_lt e)))) hpos)
  · have hn := (lt_or_gt_of_ne (hc d hd')).resolve_right (fun h' => he (Or.inr ⟨e,h'⟩))
    right
    rw [sub_eq_zero.mp (ef.trans e), el]
    exact ⟨rfl, neg_lt_neg (add_lt_of_neg_right _ hn)⟩
  exact (he (Or.inl e)).elim

/-- 不论是否出现代价平局，单步检验给出任意可区分标签族的概率上界。
等价类标识只需在允许的单位步上不变。 -/
theorem optimal_bound (P B c : Fin n → ℝ) (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i)
    (hg : ∀ i, 0 < 1-P i-B i) (D : Set (Fin n → ℤ))
    (hd : ∀ d ∈ D, ∀ i, -1 ≤ d i ∧ d i ≤ 1)
    (hc : ∀ d ∈ D, line c (cast d) ≠ 0)
    (code : (Fin n → ℤ) → C) (hcode : ∀ x d, d ∈ D → code (x+d) = code x)
    (ok : (Fin n → Label) → Prop)
    (sep : ∀ x y, ok (tag ∘ x) → ok (tag ∘ y) → code x = code y → x = y) :
    chance P B ok ≤ chance P B (accept D
      (fun i => price (P i) (B i)) (fun i => price (B i) (P i)) c) := by
  let a i := price (P i) (B i)
  let b i := price (B i) (P i)
  refine bound (total hp hb hg).summable (mass_pos hg) code
    (fun x => -line c (cast x)) (fun x => accept D a b c (tag ∘ x)) (fun x => ok (tag ∘ x))
    (advance P B c hg D hd hc code hcode) sep
    (lift hp hb hg ok) (lift hp hb hg (accept D a b c))

end ContrastDescent
