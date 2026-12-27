import Conjectures.AiFoundations.SplitSignMeasurement.ContrastHeights

/-!
在任意有限连通底图上，将同一对端点的额外一条测量换成经过第三点的两条独立测量。
比较对象为全部解码器能保证的最优成功概率。
-/
noncomputable section
namespace ContrastSplitting

open ContrastFrames ContrastPeaks ContrastHeights ContrastExchange ContrastOrbitMass
  ContrastAtoms ContrastRegular ContrastTensor
open scoped Classical

variable {V C : Type} [Fintype V] {m : ℕ} {p : ℝ} {a b : Fin m → V}

private theorem compare {z : C → Row m} (con : Connected a b)
    (hp : 0 < p) (hg : 0 < 1-p-p) (u v w : V)
    {A : C × ℤ → ℝ} {B : (C × ℤ) × ℤ → ℝ}
    (old : Peaks (put u a) (put v b) (fun c : C × ℤ => put c.2 (z c.1)) p A)
    (fresh : Peaks (put w (put w a)) (put v (put u b))
      (fun c : (C × ℤ) × ℤ => put c.2 (put c.1.2 (z c.1.1))) p B)
    (c : C) {R S : ℝ} (hR : HasSum (fun t => A (c,t)) R)
    (hS : HasSum (fun x : ℤ × ℤ => B ((c,x.1),x.2)) S) : R ≤ S := by
  let q := p/(1-p)
  obtain ⟨hq,hu,hn⟩ := symmetric hp (by linarith)
  have ne : ContrastOrbitMass.norm q = 1-p-p := hn.trans (by ring)
  obtain ⟨M,l,r,hm,base,hl,hr,hb⟩ := endpoints con (z c) u v
  apply (div_le_div_iff_of_pos_right (pow_pos hg m)).mp
  refine ContrastOrbitMass.split hq.le hu (rules a b (z c)) base hm w u v hl hr hb
    (fun t => A (c,t)/(1-p-p)^m) (fun x => B ((c,x.1),x.2)/(1-p-p)^m)
    ?_ ?_ (hR.div_const _) (hS.div_const _)
  · intro t
    obtain ⟨g,eq⟩ := old.attained (c,t)
    refine ⟨g,le_of_eq ?_⟩
    rw [eq, mass_eq hp hg, extended, pow_succ, div_eq_iff (pow_pos hg m).ne']
    rw [show ContrastOrbitMass.norm (p/(1-p)) = _ from ne]
    ring
  · intro s t g
    rw [le_div_iff₀ (pow_pos hg m)]
    refine le_trans (le_of_eq ?_) (fresh.largest ((c,s),t) g)
    rw [mass_eq hp hg,extended,extended]
    rw [show ContrastOrbitMass.norm (p/(1-p)) = _ from ne, pow_succ, pow_succ]
    ring

/-- 不假定边标签幅度的分布。成功率定义在可同时恢复的符号表上。 -/
theorem monotone (con : Connected a b) (hp : 0 < p) (hg : 0 < 1-p-p) (u v w : V) :
    probability (put u a) (put v b) p ≤
    probability (put w (put w a)) (put v (put u b)) p := by
  obtain ⟨z,R⟩ := representatives a b
  obtain ⟨A,hA⟩ := by_code (connected_add con u v) (prepend con R u v) hp hg
  obtain ⟨B,hB⟩ := by_code (connected_add (connected_add con w u) w v)
    (prepend (connected_add con w u) (prepend con R w u) w v) hp hg
  let D := Set.range (orbit a b)
  let T := Equiv.prodAssoc D ℤ ℤ
  have hb := (T.symm.hasSum_iff).mpr hB.total
  have left := hA.total.prod_fiberwise (fun c => (hA.total.summable.prod_factor c).hasSum)
  have right := hb.prod_fiberwise (fun c => (hb.summable.prod_factor c).hasSum)
  exact hasSum_le (fun c => compare con hp hg u v w hA hB c
      (hA.total.summable.prod_factor c).hasSum (hb.summable.prod_factor c).hasSum) left right

/-- 一个同时处理所有实幅度及同向删项的新解码器，胜过所有只要求严格整数幅度的旧解码器。 -/
theorem split (con : Connected a b) (hp : 0 < p) (hg : 0 < 1-p-p) (u v w : V) :
    ∃ f, ∀ h, chance (rate p (m+1)) (rate p (m+1))
        (strict (LinearMap.range (ContrastPairwise.grad (put u a) (put v b))) h) ≤
      chance (rate p (m+2)) (rate p (m+2))
        (succeeds (LinearMap.range (ContrastPairwise.grad
          (put w (put w a)) (put v (put u b)))) f) := by
  obtain ⟨f,hf⟩ := (best (connected_add (connected_add con w u) w v) hp hg).2
  refine ⟨f,fun h => ?_⟩
  rw [hf]
  exact ((best (connected_add con u v) hp hg).1 h).trans (monotone con hp hg u v w)

end ContrastSplitting
