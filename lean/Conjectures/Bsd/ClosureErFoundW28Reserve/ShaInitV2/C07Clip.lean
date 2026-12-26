import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Free
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Metric

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/Square/WC/{Red,Spec,Clip}.lean. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2

open Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Roof.c07_mod_res {G : W1.Scale} (t : Roof G) {x : Hy ℝ} (hx : t.r.Mod x) :
    t.r.Mod (ScaleExt.res G x).val := by
  have lift : G.Mod x := by
    obtain ⟨n,hn⟩ := ScaleExt.mod_iff.mp hx
    obtain ⟨m,hm⟩ := ScaleExt.mod_iff.mp t.r_le_G
    apply ScaleExt.mod_iff.mpr
    refine ⟨m * n, ?_⟩
    rw [pow_mul]
    exact hn.trans (pow_le_pow_left₀ (ScaleExt.v_pos _).le ((le_abs_self _).trans hm) n)
  have e : G.Tiny (x - (ScaleExt.res G x).val) := ScaleExt.res_approx lift
  have er : t.r.Mod (x - (ScaleExt.res G x).val) := by
    apply ScaleExt.mod_iff.mpr
    refine ⟨0, ?_⟩
    simpa only [pow_zero,inv_one] using (ScaleExt.tiny_iff.mp e 0).le
  simpa only [sub_sub_cancel] using ScaleExt.mod_sub hx er

end Conjectures.Bsd.ShaInitialV2.W2

namespace Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle

open Conjectures.Bsd.ShaInitialV2.W2.HX HXSys HXSys.Obj HXSys.Obj.Sub

variable {G : W1.Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
  {t : Roof G} {W : Curve C H t} {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'}

section
variable [W.Sound]

theorem mod_sub_dim (a : W.Bundle X X') (U : X.Sub) : t.r.Mod U.dim.val := by
  obtain ⟨n,hn⟩ := ScaleExt.mod_iff.mp (Sound.mod_dim a)
  apply ScaleExt.mod_iff.mpr
  refine ⟨n, ?_⟩
  have nn : 0 ≤ U.dim.val := c07_dim_nonneg U
  have le : U.dim.val ≤ X.dim.val := c07_dim_mono (c07_top U)
  rw [abs_of_nonneg nn]
  exact le.trans ((le_abs_self _).trans hn)

theorem dim_hot (a : W.Bundle X X') (hp : p ∈ t.primes) :
    (X' p).dim = ScaleExt.res G t.bar * X.dim := by
  have h := Sound.dim_red a hp ⊤
  rw [Sound.red_top a hp] at h
  exact h

theorem red_bot (a : W.Bundle X X') (hp : p ∈ t.primes) : a.red p ⊥ = ⊥ := by
  apply c07_dim_zero.mp
  rw [Sound.dim_red a hp, c07_dim_bot, mul_zero]

theorem mod_dim_hot (a : W.Bundle X X') (hp : p ∈ t.primes) :
    t.r.Mod (X' p).dim.val := by
  rw [dim_hot a hp]
  exact ScaleExt.mod_mul (t.c07_mod_res t.bar_bounds.2) (Sound.mod_dim a)

theorem red_leak (a : W.Bundle X X') (hp : p ∈ t.primes) (U V : X.Sub) :
    (a.red p U).leak (a.red p V) ≤ ScaleExt.res G t.bar * U.leak V := by
  have h := c07_dim_mono (c07_le_inf (Sound.red_mono a hp (c07_inf_left U V))
    (Sound.red_mono a hp (c07_inf_right U V)))
  rw [Sound.dim_red a hp] at h
  rw [leak, leak, Sound.dim_red a hp, mul_sub]
  exact sub_le_sub le_rfl h

theorem Arrow.red_maps {f f'} (hf : a.Arrow b f f') (hp : p ∈ t.primes)
    {U : X.Sub} {V : Y.Sub} (h : f.image U ≤ V) :
    (f' p).image (a.red p U) ≤ b.red p V :=
  le_trans (Sound.arrow_red hf hp U) (Sound.red_mono b hp h)
end

theorem Arrow.congr {f g f' g'} (hf : a.Arrow b f f')
    (h : f = g) (h' : ∀ p, f' p = g' p) : a.Arrow b g g' := by
  rwa [← h, ← funext h']

theorem Spec.congr {f g f' g'} (hf : a.Spec b p f f')
    (h : f = g) (h' : f' = g') : a.Spec b p g g' := by rwa [← h,← h']

variable (a b)

@[simp] theorem d_bot (k : t.Speed := t.fast) : a.d ⊥ k = 0 := sub_self _
@[simp] theorem d_top (k : t.Speed := t.fast) : a.d ⊤ k = a.vol k := rfl

def Best (U V : X.Sub) (k : t.Speed) : Prop :=
  ∀ V', a.score U V' k ≤ a.score U V k

theorem Best.clip {a : W.Bundle X X'} {k : t.Speed} {U V : X.Sub} (h : a.Best U V k) :
    a.clip U k = a.mark V - k.rate * U.delta V := by
  have e : ∃ V, ∀ V', a.score U V' k ≤ a.score U V k := ⟨V,h⟩
  rw [Bundle.clip, dite_eq_left e]
  exact le_antisymm (h _) (e.choose_spec V)

def cap : G.R := a.clip ⊥ ⟨0, le_rfl, t.fast.nonneg⟩

theorem Best.c07_le_clip {a : W.Bundle X X'} {k : t.Speed} {U V : X.Sub} (h : a.Best U V k)
    (V' : X.Sub) : a.mark V' - k.rate * U.delta V' ≤ a.clip U k := by
  rw [h.clip]
  exact h V'

theorem Best.c07_mark_le_clip {a : W.Bundle X X'} {k : t.Speed} {U V : X.Sub}
    (h : a.Best U V k) : a.mark U ≤ a.clip U k := by
  simpa only [delta_self, mul_zero, sub_zero] using h.c07_le_clip U

theorem c07_clip_le_mark {U V : X.Sub} {k : t.Speed} (h : a.Best U V k) :
    a.clip U k ≤ a.mark V := by
  rw [h.clip]
  exact sub_le_self _ (mul_nonneg k.nonneg (delta_nonneg ..))

theorem c07_clip_upper [W.Sound] (U : X.Sub) (k : t.Speed) :
    t.r.Mod (max (a.clip U k) 0).val := by
  by_cases h : ∃ V, a.Best U V k
  · obtain ⟨V,hv⟩ := h
    have le : (max (a.clip U k) 0).val ≤ (max (a.mark V) 0).val :=
      max_le_max (a.c07_clip_le_mark hv) le_rfl
    obtain ⟨n,hn⟩ := ScaleExt.mod_iff.mp (Sound.mark_upper a V)
    apply ScaleExt.mod_iff.mpr
    have nn : 0 ≤ (max (a.clip U k) 0).val := le_max_right (a.clip U k) 0
    refine ⟨n, ?_⟩
    rw [abs_of_nonneg nn]
    exact le.trans ((le_abs_self _).trans hn)
  · unfold Best at h
    rw [clip, dite_eq_right h, max_self]
    exact ScaleExt.mod_zero t.r

end Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle
