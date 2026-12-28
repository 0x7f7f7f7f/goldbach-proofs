import Conjectures.TriangleLogSaving.Rv01.CTame

noncomputable section
namespace TriangleRv01.Low
open Finset Osc Real
open scoped Classical
variable {c : Case} {F : ℝ → Vec} {B v : ℝ} {u : Vec}

def excess (F : ℝ → Vec) (v : ℝ) (u : Vec) (x : ℝ) :=
  F x - F v - ((x-v:ℝ):ℂ) • u

def Slope (B : ℝ) (F : ℝ → Vec) (v : ℝ) (u : Vec) : Prop :=
  ∀ x ∈ Osc.interval, ‖excess F v u x‖ ≤ B * |x-v|^2

lemma slopes_near (hf : Many.Rapid B F) (hv : v ∈ Osc.interval)
    (hu : Slope B F v u) {x : ℝ} (hx : x ∈ Osc.interval) :
    ∃ w : Vec, Slope B F x w ∧ ‖w-u‖ ≤ 2*B*|x-v| := by
  by_cases h : x = v
  · exact ⟨u,by rwa [h],by simp [h]⟩
  obtain ⟨w,_,hw⟩ := hf x hx
  refine ⟨w,hw,?_⟩
  have he : ((x-v:ℝ):ℂ) • (w-u) = excess F v u x + excess F x w v := by
    rw [excess,excess,← neg_sub x v,Complex.ofReal_neg,neg_smul,smul_sub]
    abel
  have he' := (norm_add_le _ _).trans (add_le_add (hu x hx) (hw v hv))
  change ‖excess F v u x + excess F x w v‖ ≤ _ at he'
  rw [← he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm v x] at he'
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mp
  exact he'.trans_eq (by ring)

lemma excess_lip (hf : Many.Rapid B F) (hb : 0 ≤ B) (hv : v ∈ Osc.interval)
    (hu : Slope B F v u) {x y L : ℝ} (hx : x ∈ Osc.interval) (hy : y ∈ Osc.interval)
    (ha : |y-x| ≤ L) (hc : |x-v| ≤ L) :
    ‖excess F v u y - excess F v u x‖ ≤ 3*B*L*|y-x| := by
  obtain ⟨w,hw,hd⟩ := slopes_near hf hv hu hx
  have he : excess F v u y - excess F v u x =
      excess F x w y + ((y-x:ℝ):ℂ) • (w-u) := by
    unfold excess
    rw [smul_sub,show y-v = (y-x)+(x-v) by ring,Complex.ofReal_add,add_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (hw y hy) (mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_left hc (by positivity))) (abs_nonneg _))).trans ?_
  have hl : |y-x|^2 ≤ L*|y-x| := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  exact (add_le_add (mul_le_mul_of_nonneg_left hl hb) le_rfl).trans_eq (by ring)

namespace Room
variable (d : Room c)
include d

lemma expanded {a : Index c → ℂ} (h : Prefix Many.part a (d.b.w 12))
    (hs : ∀ i, a i ≠ 0 → Real.log (Many.part i) ≤ 2*c.Z)
    (hf : Many.Rapid B F) (hb : 0 ≤ B)
    (hv : 2*c.Z/c.H ≤ v) (ht : v ≤ 1) (hu : Slope B F v u) :
    ‖∑ i, a i • excess F v u (v-Real.log (Many.part i)/c.H)‖ ≤ d.b.w 22 * (B/c.H^2) := by
  have h₀ : 0 ≤ 2*c.Z := by linarith [d.zlo]
  have h₁ := d.H_pos
  have h₂ : v ∈ Osc.interval := ⟨(div_nonneg h₀ h₁.le).trans hv,ht⟩
  let M := 3*(2*c.Z)*(B/c.H^2)
  have hm : 0 ≤ M := by unfold M;positivity
  have ha : ∀ x ∈ Set.Icc (0:ℝ) (2*c.Z), |v-x/c.H-v| ≤ 2*c.Z/c.H := by
    intro x hx
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (div_nonneg hx.1 h₁.le)]
    exact div_le_div_of_nonneg_right hx.2 h₁.le
  refine (d.weighted h h₀ le_rfl hm hs (fun t => excess F v u (v-t/c.H)) ?_ ?_).trans ?_
  · intro t ht'
    refine (hu _ (d.segment hv ht ht')).trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (ha _ ht') 2) hb).trans ?_
    unfold M
    rw [show 2*c.Z * (3*(2*c.Z)*(B/c.H^2)) = 3*(B*(2*c.Z/c.H)^2) by ring]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro s t h₃ h₄ h₅
    have h₆ : t-s ≤ 2*c.Z := by linarith
    have hs' : s ∈ Set.Icc (0:ℝ) (2*c.Z) := ⟨h₃,h₄.trans h₅⟩
    have ht' : t ∈ Set.Icc (0:ℝ) (2*c.Z) := ⟨h₃.trans h₄,h₅⟩
    refine (excess_lip hf hb h₂ hu (d.segment hv ht ht') (d.segment hv ht hs')
        (by rw [d.diff_shift v h₄]; exact div_le_div_of_nonneg_right h₆ h₁.le)
        (ha t ht')).trans_eq ?_
    rw [d.diff_shift v h₄]
    unfold M
    ring
  unfold M
  rw [← mul_assoc]
  have he := d.b.mul_le (d.rich.num (by norm_num : (3:ℝ) ≤ 10^80))
    d.twice_Z h₀ (k:=5) le_rfl
  exact mul_le_mul_of_nonneg_right (d.b.mul_le le_rfl he (by positivity) le_rfl) (by positivity)

end Room
end TriangleRv01.Low
