import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

-- Coordinate separation adapted from the verified TorusTestModuleSpecialization.Dense.

namespace ChamberAux

open Filter Topology

def expandAt {n : ℕ} (j : Fin n) (t : ℝ) (x : Fin n → ℂ) (i : Fin n) : ℂ :=
  (if i = j then (t : ℂ) else 1) * x i

theorem expand_prod {n : ℕ} (j : Fin n) (t : ℝ) (x : Fin n → ℂ) (v : Fin n → ℤ) :
    (∏ i, expandAt j t x i ^ v i) = (t : ℂ) ^ v j * ∏ i, x i ^ v i := by
  simp only [expandAt, mul_zpow, Finset.prod_mul_distrib]
  congr 1
  simp [ite_pow]

theorem independent_at {n : ℕ} (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0)
    (s : Finset (Fin n → ℤ)) (v : Fin n → ℤ) (hv : v ∈ s)
    (c : (Fin n → ℤ) → ℂ)
    (h : ∀ᶠ y in 𝓝 x, (∑ u ∈ s, c u * ∏ i, y i ^ u i) = 0) : c v = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hs : ∃ w ∈ s, v ≠ w
    · obtain ⟨w, hw, hne⟩ := hs
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hc : Continuous (fun t : ℝ => expandAt j t x) := by
        apply continuous_pi
        intro i
        by_cases hi : i = j <;> simp only [expandAt, hi, ↓reduceIte] <;> fun_prop
      have hone : expandAt j 1 x = x := by ext i; simp [expandAt]
      have htend : Tendsto (fun t : ℝ => expandAt j t x) (𝓝[>] 1) (𝓝 x) := by
        simpa only [hone] using (hc.tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      obtain ⟨t, ht, ht'⟩ := ((eventually_mem_nhdsWithin :
        ∀ᶠ t in 𝓝[>] (1 : ℝ), t ∈ Set.Ioi 1).and (htend.eventually h.eventually_nhds)).exists
      have he : Continuous (expandAt j t) := by
        apply continuous_pi
        intro i
        exact continuous_const.mul (continuous_apply i)
      let d := fun u : Fin n → ℤ => c u * ((t : ℂ) ^ u j - (t : ℂ) ^ w j)
      have hd : d v = 0 := by
        apply ih (s.erase w) (Finset.erase_ssubset hw) (Finset.mem_erase.mpr ⟨hne, hv⟩) d
        filter_upwards [h, (he.tendsto x).eventually ht'] with y hy hy'
        rw [Finset.sum_erase_eq_sub hw]
        simp only [d, sub_self, mul_zero, zero_mul, sub_zero]
        trans (∑ u ∈ s, c u * ∏ i, expandAt j t y i ^ u i) -
          (t : ℂ) ^ w j * (∑ u ∈ s, c u * ∏ i, y i ^ u i)
        · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro u _
          rw [expand_prod]
          ring
        · rw [hy, hy', mul_zero, sub_zero]
      have hpow : (t : ℂ) ^ v j ≠ (t : ℂ) ^ w j := by
        rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow]
        exact Complex.ofReal_injective.ne ((zpow_right_strictMono₀ (show 1 < t from ht)).injective.ne hj)
      exact (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hpow)
    · have h0 := h.self_of_nhds
      rw [Finset.sum_eq_single_of_mem v hv (fun u hu hne => (hs ⟨u, hu, hne.symm⟩).elim)] at h0
      exact (mul_eq_zero.mp h0).resolve_right (Finset.prod_ne_zero_iff.mpr
        fun i _ => zpow_ne_zero _ (hx i))


end ChamberAux
open ChamberAux Filter Topology


theorem Conjectures.LanglandsBridges.DanusChamberRegularPoint : (by
  classical
  exact
    ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (I : Type) [Finite I]
      (p : (Fin n → ℤ) →₀ ℂ) (u v : I → Fin n → ℤ) (a b : I → ℂˣ),
      let zpow := fun (x : Fin n → ℂ) (m : Fin n → ℤ) => ∏ j, x j ^ m j
      IsOpen Ω → Ω.Nonempty → (∀ x ∈ Ω, ∀ j, x j ≠ 0) →
      p ≠ 0 → (∀ i, u i ≠ v i) →
      ∃ x ∈ Ω, p.sum (fun m c => c * zpow x m) ≠ 0 ∧
        (∀ i, (a i).val * zpow x (u i) ≠ (b i).val * zpow x (v i)) ∧
        ∃ z : Fin n → ℂ, ∀ j, Complex.exp (z j) = x j) := by
  classical
  intro n Ω I _ p u v a b zp ho hn hz hp hu
  let _ := Fintype.ofFinite I
  have ok (s : Finset I) : ∃ x : Fin n → ℂ, ∀ᶠ y in 𝓝 x, y ∈ Ω ∧
      ∀ i ∈ s, (a i).val * zp y (u i) ≠ (b i).val * zp y (v i) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hn
      exact ⟨x,(ho.eventually_mem hx).mono fun y hy => ⟨hy,by simp⟩⟩
    | @insert i s hi ih =>
      obtain ⟨x,hx⟩ := ih
      have f : ¬ ∀ᶠ y in 𝓝 x, (a i).val * zp y (u i) = (b i).val * zp y (v i) := by
        intro he
        apply (a i).ne_zero
        let c := fun m => if m = u i then (a i).val else -(b i).val
        have e := independent_at x (hz x hx.self_of_nhds.1) {u i,v i} (u i)
          (by simp) c (he.mono fun y h => by
            simp [c,hu i,(hu i).symm,neg_mul,← sub_eq_add_neg]
            exact sub_eq_zero.mpr h)
        simp [c] at e
      have freq : ∃ᶠ y in 𝓝 x, (a i).val * zp y (u i) ≠ (b i).val * zp y (v i) :=
        fun hn => f (hn.mono fun _ h => not_not.mp h)
      obtain ⟨y,ne,hy⟩ := Filter.frequently_iff_forall_eventually_exists_and.mp freq hx.eventually_nhds
      have cont (m : Fin n → ℤ) : ContinuousAt (fun z => zp z m) y := by
        exact tendsto_finsetProd (f := fun j (z : Fin n → ℂ) => z j ^ m j)
          (a := fun j => y j ^ m j) Finset.univ fun j _ =>
          ((continuous_apply j).tendsto y).zpow₀ (m j) (.inl (hz y hy.self_of_nhds.1 j))
      have cd : ContinuousAt (fun z => (a i).val * zp z (u i) - (b i).val * zp z (v i)) y :=
        (continuousAt_const.mul (cont (u i))).sub (continuousAt_const.mul (cont (v i)))
      have hne : ∀ᶠ z in 𝓝 y, (a i).val * zp z (u i) ≠ (b i).val * zp z (v i) :=
        (cd.eventually_ne (sub_ne_zero.mpr ne)).mono fun _ h => sub_ne_zero.mp h
      refine ⟨y,(hy.and hne).mono ?_⟩
      rintro z ⟨⟨mem,H⟩,E⟩
      exact ⟨mem,fun k hk => (Finset.mem_insert.mp hk).elim (fun e => e ▸ E) (H k)⟩
  obtain ⟨x,hx⟩ := ok Finset.univ
  by_contra! bad
  apply hp
  ext m
  by_contra hm
  apply hm
  apply independent_at x (hz x hx.self_of_nhds.1) p.support m (Finsupp.mem_support_iff.mpr hm) p
  filter_upwards [hx] with y hy
  by_contra he
  obtain ⟨j,hj⟩ := bad y hy.1 he (fun i => hy.2 i (Finset.mem_univ _)) (fun j => Complex.log (y j))
  exact hj (Complex.exp_log (hz y hy.1 j))
