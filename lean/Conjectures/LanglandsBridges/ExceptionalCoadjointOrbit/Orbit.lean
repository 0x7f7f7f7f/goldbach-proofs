import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.RootCases
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Straighten
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Retract
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Kernel
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.AddLaw

noncomputable section
open scoped Classical
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {k : Type} [Field k]

theorem criterion_result [Infinite k] [CharP k p] (hp : 0 < p) (ha : Good p a)
    (h : Criterion a p k) : Result a p k := by
  obtain ⟨hw,hr,hc,htop,q,b,hRank,hb⟩ := h
  obtain ⟨P,hP⟩ := get_project ha hRank
  obtain ⟨D,hD⟩ := chart_inverse ha hP
  let F := compP (pol a p k) D
  obtain ⟨ho,hd⟩ := straight_deriv ha hr hc hb hD
  have hs := straight_scale ha hP hD
  have he : Descent a p q F := get_descent hp ha hb.1 hw hd hs
  obtain ⟨R,hR⟩ := retract_emb hw hP (straight_rec hD) (straight_top hw htop hP hD he)
  have hf (x : Fin n → k) :
      ev (pol a p k) x = ev (emb a p q F) (power p q (ev (chart a p q P) x)) := by
    rw [emb_power he, show F = compP (pol a p k) D from rfl, ev_compP, (hD x).2]
  have hz : ev (emb a p q F) 0 = 0 := by
    funext j
    have h0 : zap q (0 : Fin n → k) = 0 := by funext i; simp [zap]
    rw [ev_emb, h0, Pi.zero_apply, mul_zero, add_zero]
    rw [show F = compP (pol a p k) D from rfl, ev_compP, straight_zero hD, ev_pol, phi_zero]
  exact ⟨q, chart a p q P, D, emb a p q F, R, hb.1,
    fun x => ⟨(hD x).1, (hD x).2, hR x, hf x⟩,
    fun s x => ⟨chart_scale ha hP s x, emb_scale hb.1 hs s x⟩,
    kernel_of_factor hD hR hz hf, add_of_ode hp (straight_zero hD) ho⟩

theorem orbit [Infinite k] [CharP k p] (hp : p = 2 ∨ p = 5)
    {a : Fin (if p = 2 then 6 else 120) → Vec (if p = 2 then 2 else 8)}
    (ha : Good p a) : Result a p k := by
  rcases hp with rfl | rfl
  · exact criterion_result (by decide) ha (criterionG ha k)
  · exact criterion_result (by decide) ha (criterion8 ha k)

end ECO
