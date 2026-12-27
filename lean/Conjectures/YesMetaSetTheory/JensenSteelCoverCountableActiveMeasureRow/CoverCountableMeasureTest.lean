import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableActiveMeasureRow.CoverCountableTestReflection

/-! # 两根共同坐标上的首个活动测度测试

三个普通函数代表分别读取活动支撑、测度图和低段的测试子集。在共同有限
支撑上测试实际测度成员关系，再沿同一个反射嵌入保存上侧种子选定的真值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Jcm_value_d / jcm_value_m (K n m q D h s x) in M :=
  ⟪∃ r ∈ D, cp0_sat_l(m, n, K, q, s, r) ∧ rd_entry0_sat_l(r, x, h)⟫

private theoremₛ jcm_value_delta_l {d} (K n m q D h s x : Term d) :
    (jcm_value_m K n m q D h s x).IsDelta0 :=
  .existsMem _ (.conj (cp0_delta_l ..) (rd_entry0_delta_l ..))

/-- 在同一个有限坐标赋值上读取活动支撑、测度图、测试子集和实际测度分量。 -/
set_predicate Jcm_point_d / jcm_point_m
    (K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ A B C U s) in M :=
  ⟪∃ a ∈ A, ∃ F ∈ B, ∃ x ∈ C, ∃ W ∈ U,
    Jcm_value_d(K, n, m₀, q₀, D₀, h₀, s, a) ∧ Jcm_value_d(K, n, m₁, q₁, D₁, h₁, s, F) ∧
    Jcm_value_d(K, n, m₂, q₂, D₂, h₂, s, x) ∧ rd_entry0_sat_l(a, W, F) ∧ x ∈ W⟫

theoremₛ jcm_point_delta_l {d} (K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ A B C U s : Term d) :
    (jcm_point_m K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ A B C U s).IsDelta0 := by
  apply Formula.IsDelta0.existsMem
  apply Formula.IsDelta0.existsMem
  apply Formula.IsDelta0.existsMem
  apply Formula.IsDelta0.existsMem
  exact .conj (jcm_value_delta_l ..) (.conj (jcm_value_delta_l ..) (.conj (jcm_value_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.mem ..))))

include Z in
private theoremₛ jcm_value_eq_l {K n m q D R h s r x y : M.Domain}
    (hq : Fn0_d m n q) (hs : Fn0_d n K s) (p : Cp0_d m n K q s r)
    (fn : Fn0_d D R h) (rx : Rd_entry_d r x h) (sy : Jcm_value_d K n m q D h s y) : y = x := by
  obtain_dep ⟨t, _, proj, ty⟩ := sy
  have eq := cp0_unique_l Z.1 hq hs proj p
  subst t
  exact (fn0_function_l (ZF.modelsKP Z) fn).1.2 r y x ty rx

/-- 读出实际函数代表后，有界测试恰是原测度上的成员关系。 -/
theoremₛ jcm_point_read_l
    {K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ A B C U s r₀ r₁ r₂ a F x W : M.Domain}
    (hs : Fn0_d n K s) (hq₀ : Fn0_d m₀ n q₀) (hq₁ : Fn0_d m₁ n q₁) (hq₂ : Fn0_d m₂ n q₂)
    (p₀ : Cp0_d m₀ n K q₀ s r₀) (p₁ : Cp0_d m₁ n K q₁ s r₁) (p₂ : Cp0_d m₂ n K q₂ s r₂)
    (f₀ : Fn0_d D₀ A h₀) (f₁ : Fn0_d D₁ B h₁) (f₂ : Fn0_d D₂ C h₂)
    (e₀ : Rd_entry_d r₀ a h₀) (e₁ : Rd_entry_d r₁ F h₁) (e₂ : Rd_entry_d r₂ x h₂)
    (family : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (value : Rd_entry_d a W F) (bound : M.mem W U) :
    Jcm_point_d K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ A B C U s ↔ M.mem x W := by
  constructor
  · rintro ⟨b, _, G, _, y, _, V, _, vb, vG, vy, bV, hy⟩
    have eb := jcm_value_eq_l Z hq₀ hs p₀ f₀ e₀ vb
    have eG := jcm_value_eq_l Z hq₁ hs p₁ f₁ e₁ vG
    have ey := jcm_value_eq_l Z hq₂ hs p₂ f₂ e₂ vy
    subst b G y
    exact family.2 a V W bV value ▸ hy
  · intro hx
    exact ⟨a, (f₀.bound_l e₀).2, F, (f₁.bound_l e₁).2, x, (f₂.bound_l e₂).2, W, bound,
      ⟨r₀, (f₀.bound_l e₀).1, p₀, e₀⟩, ⟨r₁, (f₁.bound_l e₁).1, p₁, e₁⟩,
      ⟨r₂, (f₂.bound_l e₂).1, p₂, e₂⟩, value, hx⟩

/-- 正负真值均有精确的测试集合。输出可充当共同坐标回拉的一行 `hits`。 -/
theoremₛ js_cover_countable_measure_test_l
    {ω N V V₀ P P' π K K' n m₀ m₁ m₂ q₀ q₁ q₂ D D' D₀ D₀' D₁ D₁' D₂ D₂'
      h₀ h₀' h₁ h₁' h₂ h₂' A A' B B' C C' U U' c : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (power : M.IsPowerSetOf V V₀)
    (imageK : Rd_entry_d K K' π) (imageD : Rd_entry_d D D' π) (seed : M.mem c D')
    (invarN : Rd_entry_d n n π) (invarM₀ : Rd_entry_d m₀ m₀ π)
    (invarM₁ : Rd_entry_d m₁ m₁ π) (invarM₂ : Rd_entry_d m₂ m₂ π)
    (invarQ₀ : Rd_entry_d q₀ q₀ π) (invarQ₁ : Rd_entry_d q₁ q₁ π) (invarQ₂ : Rd_entry_d q₂ q₂ π)
    (imageD₀ : Rd_entry_d D₀ D₀' π) (imageD₁ : Rd_entry_d D₁ D₁' π) (imageD₂ : Rd_entry_d D₂ D₂' π)
    (imageH₀ : Rd_entry_d h₀ h₀' π) (imageH₁ : Rd_entry_d h₁ h₁' π) (imageH₂ : Rd_entry_d h₂ h₂' π)
    (imageA : Rd_entry_d A A' π) (imageB : Rd_entry_d B B' π)
    (imageC : Rd_entry_d C C' π) (imageU : Rd_entry_d U U' π) :
    ∃ T T', Rd_entry_d T T' π ∧ M.mem c T' ∧ (∀ s, M.mem s T ↔ M.mem s D ∧
      (Jcm_point_d K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ A B C U s ↔
        Jcm_point_d K' n m₀ m₁ m₂ q₀ q₁ q₂ D₀' D₁' D₂' h₀' h₁' h₂' A' B' C' U' c)) := by
  let env (L E₀ E₁ E₂ g₀ g₁ g₂ X Y S W : M.Domain) : Env M 18 :=
    ⟨fun i => [W, S, Y, X, g₂, g₁, g₀, E₂, E₁, E₀, q₂, q₁, q₀, m₂, m₁, m₀, n, L].get i, fun _ => L⟩
  let ρ := env K D₀ D₁ D₂ h₀ h₁ h₂ A B C U
  let η := env K' D₀' D₁' D₂' h₀' h₁' h₂' A' B' C' U'
  let φ : Delta0UnarySchema 18 := {
    code := closedₛ jcm_point_m (.bound 18) (.bound 17) (.bound 16) (.bound 15) (.bound 14)
      (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ jcm_point_delta_l .. }
  have params : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) π :=
    Fin.cases imageU (Fin.cases imageC (Fin.cases imageB (Fin.cases imageA
      (Fin.cases imageH₂ (Fin.cases imageH₁ (Fin.cases imageH₀
        (Fin.cases imageD₂ (Fin.cases imageD₁ (Fin.cases imageD₀
          (Fin.cases invarQ₂ (Fin.cases invarQ₁ (Fin.cases invarQ₀
            (Fin.cases invarM₂ (Fin.cases invarM₁ (Fin.cases invarM₀
              (Fin.cases invarN (fun i => by
                have zero : i = (0 : Fin 1) := Subsingleton.elim _ _
                subst i
                exact imageK)))))))))))))))))
  have sat L E₀ E₁ E₂ g₀ g₁ g₂ X Y S W s : φ.toUnarySchema.denote (env L E₀ E₁ E₂ g₀ g₁ g₂ X Y S W) s ↔
      Jcm_point_d L n m₀ m₁ m₂ q₀ q₁ q₂ E₀ E₁ E₂ g₀ g₁ g₂ X Y S W s := by
    simp only [schema_eval, φ, jcm_point_sat_l Z.1] <;> rfl
  have pn := sat K D₀ D₁ D₂ h₀ h₁ h₂ A B C U
  have pv := sat K' D₀' D₁' D₂' h₀' h₁' h₂' A' B' C' U'
  classical
  by_cases yes : Jcm_point_d K' n m₀ m₁ m₂ q₀ q₁ q₂ D₀' D₁' D₂' h₀' h₁' h₂' A' B' C' U' c
  · obtain_dep ⟨T, T', edge, source, target⟩ := js_cover_countable_separate_l Z hw tN tV emb power imageD φ ρ η params
    refine ⟨T, T', edge, (target c).mpr ⟨seed, (pv c).mpr yes⟩, fun s => ?_⟩
    exact (source s).trans (and_congr_right fun _ => (pn s).trans
      ⟨fun hs => ⟨fun _ => yes, fun _ => hs⟩, fun hs => hs.mpr yes⟩)
  · let ψ : Delta0UnarySchema 18 := { code := .neg φ.code, delta0 := .neg φ.delta0 }
    have neg (r : Env M 18) s : ψ.toUnarySchema.denote r s ↔ ¬ φ.toUnarySchema.denote r s := by
      rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
      exact Formula.satisfies_neg_iff ..
    obtain_dep ⟨T, T', edge, source, target⟩ := js_cover_countable_separate_l Z hw tN tV emb power imageD ψ ρ η params
    have hit := (target c).mpr ⟨seed, (neg η c).mpr fun h => yes ((pv c).mp h)⟩
    refine ⟨T, T', edge, hit, fun s => (source s).trans (and_congr_right fun _ => ?_)⟩
    exact (neg ρ s).trans ((not_congr (pn s)).trans
      ⟨fun hs => ⟨fun h => (hs h).elim, fun h => (yes h).elim⟩, fun hs h => yes (hs.mp h)⟩)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
