import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastRegular
import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastFlow

/-!
任意有限图的边差背景。沿顶点势的任意非零变化，都能抽出一个同向割。
用顶点需求非整数的流给出所有割都能打破平局的次级代价。
-/
noncomputable section
namespace ContrastPairwise

open Finset ContrastAtoms ContrastDescent ContrastRegular ContrastFlow ContrastCut ContrastGraph
open scoped Classical

variable {V : Type} [Fintype V] {m : ℕ} (a b : Fin m → V)

def grad : (V → ℝ) →ₗ[ℝ] Vec m where
  toFun := diff a b
  map_add' g h := by ext i; simp [diff]; ring
  map_smul' c g := by ext i; simp [diff, mul_sub]

def cut (s : Finset V) (i : Fin m) : ℤ :=
  (if b i ∈ s then 1 else 0) - (if a i ∈ s then 1 else 0)

def directions : Set (Fin m → ℤ) :=
  {d | ∃ s : Finset V, s.Nonempty ∧ s ≠ univ ∧ d = cut a b s}

omit [Fintype V] in
theorem real_cut (s : Finset V) : cast (cut a b s) = diff a b (mark s) := by
  ext i
  simp [ContrastDescent.cast, diff, cut, mark, apply_ite Int.cast]

theorem regular : Regular (LinearMap.range (grad a b)) (directions a b) := by
  constructor
  · rintro d ⟨s,_,_,rfl⟩ i
    unfold cut
    split <;> split <;> omega
  · rintro d ⟨s,_,_,rfl⟩
    exact ⟨mark s,(real_cut a b s).symm⟩
  · rintro d ⟨s,hs,he,rfl⟩
    refine ⟨sᶜ,?_,?_,?_⟩
    · by_contra! h
      apply he
      ext i
      simpa using (show i ∉ sᶜ by rw [h]; simp)
    · obtain ⟨i,hi⟩ := hs
      intro h
      exact (notMem_compl.mpr hi) (by rw [h]; exact mem_univ i)
    ext i
    by_cases h : a i ∈ s <;> by_cases k : b i ∈ s <;> simp [cut,h,k]
  · rintro _ ⟨g,rfl⟩ ne
    obtain ⟨e,he⟩ := Function.ne_iff.mp ne
    change g (b e)-g (a e) ≠ 0 at he
    obtain ⟨u,v,h⟩ : ∃ u v, g u < g v := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mp he) with l | l
      · exact ⟨_,_,l⟩
      exact ⟨_,_,l⟩
    let S := univ.filter fun i => g u < g i
    have hs : S.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have he' : S ≠ univ := by
      intro bad
      have h' : u ∈ S := by rw [bad]; exact mem_univ _
      exact lt_irrefl _ (mem_filter.mp h').2
    refine ⟨cut a b S,⟨S,hs,he',rfl⟩,?_⟩
    rw [real_cut]
    intro i
    change agrees (g (b i)-g (a i)) (mark S (b i)-mark S (a i))
    by_cases h1 : g u < g (b i) <;> by_cases h2 : g u < g (a i) <;>
      norm_num [S, mark, agrees, h1, h2] <;> linarith

/-- 只要求统一的顶点平衡。此处流方向取负号，因为次级项加在残差上。 -/
theorem distinct (root : V) (c : Vec m) (hc : divergence a b c = -bias root) :
    ∀ d ∈ directions a b, line c (cast d) ≠ 0 := by
  rintro d ⟨s,hs,he,rfl⟩
  unfold line
  rw [real_cut, ← integrate a b c, hc]
  have h := generic root s hs he 0
  simpa only [Pi.neg_apply, neg_mul, sum_neg_distrib, neg_ne_zero, Int.cast_zero] using h

/-- 有限图，无需正则性或扩张性。对手只在严格整数幅度上考查，构造保证所有实数幅度和删项。 -/
theorem optimal (root : V) (c : Vec m) (hc : divergence a b c = -bias root)
    (P B : Vec m) (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i) (hg : ∀ i, 0 < 1-P i-B i) :
    let U := LinearMap.range (grad a b)
    let p := fun i => price (P i) (B i)
    let q := fun i => price (B i) (P i)
    (∀ f, chance P B (strict U f) ≤ chance P B (accept (directions a b) p q c)) ∧
    chance P B (succeeds U (decode U (directions a b) p q c)) =
      chance P B (accept (directions a b) p q c) :=
  ContrastRegular.optimal P B c hp hb hg (regular a b) (distinct a b root c hc)

end ContrastPairwise
