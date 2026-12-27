import Conjectures.AiFoundations.SplitSignMeasurement.ContrastBridge

/-!
任意一次成对测量都可以换成在已有顶点处转接的两次独立测量。
这里对旧边是否为桥不作假设。
-/
noncomputable section
namespace ContrastDetour

open ContrastBridge ContrastFrames ContrastPeaks ContrastHeights ContrastExchange
  ContrastOrbitMass ContrastAtoms ContrastRegular ContrastTensor
open scoped Classical

variable {V C : Type} [Fintype V] {m : ℕ} {p : ℝ} {a b : Fin m → V} {u v : V}

private theorem compare {z : C → Row m} {d : V → ℤ} (cut : Free a b u v d)
    (hp : 0 < p) (hg : 0 < 1-p-p) (w : V)
    {A : C → ℝ} {B : C × ℤ → ℝ}
    (old : Peaks (put u a) (put v b) (fun c => put 0 (z c)) p A)
    (fresh : Peaks (put w (put w a)) (put v (put u b))
      (fun c : C × ℤ => put c.2 (put c.2 (z c.1))) p B)
    (c : C) {S : ℝ} (hS : HasSum (fun t => B (c,t)) S) : A c ≤ S := by
  let q := p/(1-p)
  obtain ⟨hq,hu,hn⟩ := symmetric hp (by linarith)
  have ne : ContrastOrbitMass.norm q = 1-p-p := hn.trans (by ring)
  obtain ⟨g,eq⟩ := old.attained c
  obtain ⟨l,chosen⟩ := bridge_cost cut g (z c) w
  let e := loss a b (z c) g
  have he : 0 ≤ e := nonneg a b (z c) g
  let K := (1-p-p)^(m+1) * q^e.toNat
  have first : A c ≤ K := by
    rw [eq,mass_eq hp hg,extended]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hu.le ?_) (pow_nonneg hg.le _)
    apply Int.toNat_le_toNat
    exact le_add_of_nonneg_right (abs_nonneg _)
  have one : factor q l l = 1 := by simp [factor]
  have h := (interval hq.le hu (le_refl l)).mul_left K
  rw [one,mul_one] at h
  refine first.trans (hasSum_le (fun t => ?_) h hS)
  obtain ⟨f,hf⟩ := chosen t
  refine le_trans (le_of_eq ?_) (fresh.largest (c,t) f)
  rw [mass_eq hp hg, hf]
  have pos : 0 ≤ gap l l t := le_max_left _ _
  have add : (loss a b (z c) g + gap l l t).toNat = e.toNat + (gap l l t).toNat := by
    change (e + gap l l t).toNat = _
    omega
  unfold K kernel
  rw [ne,add,pow_add,pow_succ]
  unfold q
  ring

theorem bridge (old : Connected (put u a) (put v b)) (dis : ¬Connected a b)
    (hp : 0 < p) (hg : 0 < 1-p-p) (w : V) :
    probability (put u a) (put v b) p ≤
    probability (put w (put w a)) (put v (put u b)) p := by
  obtain ⟨d,cut⟩ := cut_exists old dis
  obtain ⟨z,R⟩ := representatives a b
  obtain ⟨A,hA⟩ := by_code old (old_frame cut R) hp hg
  obtain ⟨B,hB⟩ := by_code (new_connected old w) (new_frame old cut R w) hp hg
  have right := hB.total.prod_fiberwise (fun c => (hB.total.summable.prod_factor c).hasSum)
  exact hasSum_le (fun c => compare cut hp hg w hA hB c
    (hB.total.summable.prod_factor c).hasSum) hA.total right

/-- 连通多重图中一次拆边的最优成功概率单调性。 -/
theorem monotone (old : Connected (put u a) (put v b))
    (hp : 0 < p) (hg : 0 < 1-p-p) (w : V) :
    probability (put u a) (put v b) p ≤
    probability (put w (put w a)) (put v (put u b)) p := by
  by_cases con : Connected a b
  · exact ContrastSplitting.monotone con hp hg u v w
  exact bridge old con hp hg w

/-- 新测量的一个解码器同时支配所有旧解码器。左侧仅要求严格整数幅度，
右侧要求任意同向实幅度，包括删成零。 -/
theorem detour (old : Connected (put u a) (put v b))
    (hp : 0 < p) (hg : 0 < 1-p-p) (w : V) :
    ∃ f, ∀ h, chance (rate p (m+1)) (rate p (m+1))
        (strict (LinearMap.range (ContrastPairwise.grad (put u a) (put v b))) h) ≤
      chance (rate p (m+2)) (rate p (m+2))
        (succeeds (LinearMap.range (ContrastPairwise.grad
          (put w (put w a)) (put v (put u b)))) f) := by
  obtain ⟨f,hf⟩ := (best (new_connected old w) hp hg).2
  refine ⟨f,fun h => ?_⟩
  rw [hf]
  exact ((best old hp hg).1 h).trans (monotone old hp hg w)

end ContrastDetour
