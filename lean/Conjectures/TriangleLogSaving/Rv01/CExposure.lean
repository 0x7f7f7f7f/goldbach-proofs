import Conjectures.TriangleLogSaving.Rv01.CReserve
import Conjectures.TriangleLogSaving.Rv01.SupportPatch

noncomputable section
namespace TriangleRv01.Low
open Osc Finset Complex
open PrimeRows (X)
open scoped Classical
variable {c : Case} {r : ℕ}

lemma high_mem (hr : r ∈ c.high) : 0 < r ∧ r ≤ c.K :=
  mem_Icc.mp (mem_filter.mp hr).1

lemma ix_id (hr : r ∈ c.high) : (ix c.K r).val = r := num_eq (high_mem hr).2

lemma high_card (c : Case) : (c.high.image (ix c.K)).card = c.high.card := by
  apply card_image_of_injOn
  intro r hr s hs h
  exact (ix_id hr).symm.trans ((congrArg Fin.val h).trans (ix_id hs))

lemma gain_mass (sv : c.SieveLaw) :
    (c.K:ℝ) ≤ gain c ^ 2 * ((c.high.image (ix c.K)).card:ℝ) := by
  rw [high_card,gain,Real.sq_sqrt (by have := c.b.pos;positivity)]
  exact sv.upper

lemma tall (d : Room c) (sv : c.SieveLaw) :
    (c.high.image (ix c.K)).Nonempty := by
  have h := (Nat.cast_pos.mpr d.K_pos).trans_le (gain_mass sv)
  by_contra hg
  rw [not_nonempty_iff_eq_empty.mp hg,card_empty,Nat.cast_zero,mul_zero] at h
  exact (lt_irrefl _ h)

lemma size_level (d : Room c) (sv : c.SieveLaw) (hr : r ∈ c.high)
    (G : ℂ → ℂ) (a : ℕ → ℝ) (w : ℂ) :
    (gain c * level G a w r)⁻¹ ^ 2 ≤ 8 * ((c.high.image (ix c.K)).card:ℝ) := by
  rw [mul_inv,mul_pow,inv_pow,← div_eq_inv_mul]
  have hg := zero_lt_one.trans_le d.gain_ge
  refine (div_le_iff₀ (by positivity)).mpr ?_
  have hl := level_bound (G:=G) (d:=a) (high_mem hr).1 w
  have hk : (r:ℝ) ≤ c.K := by exact_mod_cast (high_mem hr).2
  nlinarith only [hl,hk,gain_mass sv,Nat.cast_nonneg (α:=ℝ) c.K]

namespace Setup
variable (e : Setup c) (x : Point c)

lemma freeze_ct : Continuous (e.freeze x) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val ∈ PrimeRows.P e.q
  · simp only [freeze,ite_eq_left hi]
    exact continuous_const
  simp only [freeze,ite_eq_right hi]
  exact continuous_apply _

lemma subj_ct (z : ℂ) : Continuous (fun y => e.subject x y z) :=
  (Support.model_ct c e.q e.twist (c.scaleAt e.α) (chart c.H e.center z)).comp (e.freeze_ct x)

lemma freeze_update (hr : r ∈ c.high) (y : X c.K) (t : ℝ) :
    e.freeze x (Function.update y (ix c.K r) t) =
      Function.update (e.freeze x y) (ix c.K r) t := by
  have hn : r ∉ PrimeRows.P e.q := by
    intro h
    obtain ⟨hp,hq⟩ := PrimeRows.mem.mp h
    exact (not_lt.mpr (hq.trans e.q_le)) ((mem_filter.mp hr).2.2 r hp dvd_rfl)
  ext i
  by_cases hi : i = ix c.K r
  · subst i
    simp only [freeze,ix_id hr,ite_eq_right hn,Function.update_self]
  rw [Function.update_of_ne hi]
  simp only [freeze,Function.update_of_ne hi]

def exposure (d : Room c) (sv : c.SieveLaw) (z : ℂ) :
    Tiny.Patch (fun y => ((gain c:ℂ) * e.subject x y z).re) where
  ids := c.high.image (ix c.K)
  ne := tall d sv
  f := continuous_re.comp (continuous_const.mul (e.subj_ct x z))
  c i := gain c * level c.G (Many.correction c.S e.twist) (chart c.H e.center z) i.val
  a i := (offset c.G (Many.correction c.S e.twist) (chart c.H e.center z) i.val).re
  pos := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    rw [ix_id hr]
    exact mul_ne_zero (zero_lt_one.trans_le d.gain_ge).ne' (level_pos (high_mem hr).1 _).ne'
  size := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    rw [ix_id hr]
    exact size_level d sv hr _ _ _
  wave := by
    intro i hi y
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨u,hu⟩ := Support.project e.legal e.adjacent (Support.high_scale e.legal e.α)
      e.twist (chart c.H e.center z) hr (e.freeze x y)
    refine ⟨gain c*u,fun t => ?_⟩
    rw [subject,e.freeze_update x hr,ix_id hr,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    change gain c * (Support.model _ _ _ (c.scaleAt e.α)
      (Function.update (e.freeze x y) (TriangleRv03.ix c.K r) t) _).re = _
    rw [hu]
    ring

end Setup
end TriangleRv01.Low
