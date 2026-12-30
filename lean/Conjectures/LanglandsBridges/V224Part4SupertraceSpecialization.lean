import Mathlib.LinearAlgebra.Trace

open LinearMap

private theorem eqTrNull {k M : Type} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (P d X Y c : Module.End k M)
    (pd : P*d = -(d*P)) (h : X - Y = d*c + c*d) :
    trace k M (P * X) = trace k M (P * Y) := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← mul_sub, h, mul_add, map_add, ← mul_assoc P d,
      pd, neg_mul, map_neg, mul_assoc d P, ← mul_assoc P c,
      LinearMap.trace_mul_comm k d, neg_add_cancel]

private theorem eqTrComp {k M : Type} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (P d X F c : Module.End k M) (pd : P*d = -(d*P))
    (df : Commute d F) (h : X - 1 = d*c + c*d) :
    trace k M (P * (X*F)) = trace k M (P * F) := by
  apply eqTrNull P d _ _ (c*F) pd
  calc
    _ = (X - 1) * F := by rw [sub_mul, one_mul]
    _ = _ := by rw [h, add_mul, mul_assoc, mul_assoc, df.eq, mul_assoc]

theorem Conjectures.LanglandsBridges.V224Part4SupertraceSpecialization : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
      (d P F a : Module.End k V) (e Q G b : Module.End k W)
      (s h : V →ₗ[k] W) (t : W →ₗ[k] V),
      d*d = 0 → e*e = 0 → P*P = 1 → Q*Q = 1 →
      P*d = -(d*P) → Q*e = -(e*Q) → Commute d F → Commute e G →
      s.comp P = Q.comp s → t.comp Q = P.comp t →
      s.comp d = e.comp s → t.comp e = d.comp t →
      t.comp s - 1 = d*a + a*d → s.comp t - 1 = e*b + b*e →
      G.comp s - s.comp F = e.comp h + h.comp d →
      LinearMap.trace k V (P*F) = LinearMap.trace k W (Q*G)) := by
  intro k V W _ _ _ _ _ _ _ _ d P F a e Q G b s h t _ _ _ _ pd qe df eg sp tq sd te ts st gs
  have aux : t.comp (G.comp s) - (t.comp s) * F = d * (t.comp h) + (t.comp h) * d := by
    change t.comp (G.comp s) - (t.comp s).comp F = d.comp (t.comp h) + (t.comp h).comp d
    rw [LinearMap.comp_assoc, ← LinearMap.comp_sub, gs, LinearMap.comp_add,
      ← LinearMap.comp_assoc, te]
    <;> rfl
  calc
    _ = trace k V (P * ((t.comp s)*F)) := (eqTrComp P d _ F a pd df ts).symm
    _ = trace k V (P * t.comp (G.comp s)) := (eqTrNull P d _ _ (t.comp h) pd aux).symm
    _ = trace k V ((P.comp (t.comp G)).comp s) := rfl
    _ = trace k W (s.comp (P.comp (t.comp G))) := LinearMap.trace_comp_comm' s (P.comp (t.comp G))
    _ = trace k W (Q * ((s.comp t)*G)) := by
      rw [← LinearMap.comp_assoc, sp] <;> rfl
    _ = _ := eqTrComp Q e _ G b qe eg st
