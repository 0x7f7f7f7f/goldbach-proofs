import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Width
import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.SiteCount

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Filter Function MeasureTheory
open scoped Classical Topology
noncomputable section
variable {A I : Type} [Fintype I]

def FlatBars (W : Width) (F : Row A) (a b : I → ℕ) (C : ℤ) : Prop :=
  ∀ x : ℝ, (∑ i, F.load (a i + 0) (a i + W.a) x) +
    (∑ i, F.load (b i + W.a) (b i + 1) x) = C

lemma Row.load_list (F : Row A) {s : ℝ} (hp : F.repeats s) (hs : 0 < s)
    (a : I → ℕ) {l r : ℝ} (h : l < r) :
    (∫ x in Set.Ico 0 s, ((∑ i, F.load (a i + l) (a i + r) x : ℤ) : ℝ)) =
      (Fintype.card I : ℝ) * ((F.count s : ℝ) * (r-l)) := by
  simp only [Int.cast_sum]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => F.load_integrable _ _ s)]
  simp only [add_sub_add_left_eq_sub,fun i => F.period_mass hp hs (show (a i : ℝ) + l < a i + r by linarith),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma Row.list_integrable (F : Row A) (s : ℝ) (a : I → ℕ) (l r : ℝ) :
    MeasureTheory.IntegrableOn
      (fun x => ((∑ i, F.load (a i + l) (a i + r) x : ℤ) : ℝ)) (Set.Ico 0 s) := by
  simp only [Int.cast_sum]
  exact MeasureTheory.integrable_finsetSum _ (fun i _ => F.load_integrable _ _ s)

variable {W : Width} {F : Row A} {a b : I → ℕ} {C : ℤ}

lemma FlatBars.pitch (hb : FlatBars W F a b C) {s : ℝ}
    (hp : F.repeats s) (hs : 0 < s) (hc : 0 < C) : W.w s = 0 := by
  have ht : (∫ x in Set.Ico 0 s,
        (((∑ i, F.load (a i + 0) (a i + W.a) x : ℤ) : ℝ) +
        ((∑ i, F.load (b i + W.a) (b i + 1) x : ℤ) : ℝ))) = (C : ℝ) * s := by
      unfold FlatBars at hb
      simp only [← Int.cast_add, hb, setIntegral_const,
        Real.volume_real_Ico,sub_zero,max_eq_left hs.le,smul_eq_mul,mul_comm]
  rw [MeasureTheory.integral_add (F.list_integrable s a 0 W.a) (F.list_integrable s b W.a 1),
    F.load_list hp hs a W.pos, F.load_list hp hs b W.lt] at ht
  have he : (C : ℝ) * s = Fintype.card I * (F.count s : ℝ) := by linarith
  have k := congrArg W.w he
  rw [map_integer_mul,map_natural_mul,W.on_int,mul_zero] at k
  exact (mul_eq_zero.mp k).resolve_left (by exact_mod_cast hc.ne')

lemma Row.list_jump (F : Row A) (a : I → ℕ) {l r : ℝ} (h : l < r) (x : ℝ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      (∑ i, F.load (a i + l) (a i + r) x) - (∑ i, F.load (a i + l) (a i + r) (x-e)) =
      F.places a (x-l) - F.places a (x-r) := by
  have k := eventually_all.mpr fun i =>
    F.load_jump (show (a i : ℝ) + l < a i + r by linarith) x
  filter_upwards [k] with e he
  unfold places
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,add_comm (a i : ℝ) l,add_comm (a i : ℝ) r,← sub_sub,← sub_sub]

lemma FlatBars.jumps (hb : FlatBars W F a b C) (x : ℝ) :
    (F.places a x - F.places a (x-W.a)) +
    (F.places b (x-W.a) - F.places b (x-1)) = 0 := by
  obtain ⟨e,ha,he⟩ := ((F.list_jump a W.pos x).and (F.list_jump b W.lt x)).exists
  rw [sub_zero] at ha
  rw [← ha,← he]
  have hl := hb x
  have hr := hb (x-e)
  linarith

end
end TilingPlane
