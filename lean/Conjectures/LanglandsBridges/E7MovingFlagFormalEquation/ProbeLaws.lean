import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Coords

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

variable {K : Type} [Field K]

private theorem line_cc (K : Type) [Field K] (i : P) :
    constantCoeff (pack 0 0 (leg : O K) i) = 0 := by
  rcases coverP i with ⟨j, rfl⟩ | rfl | rfl
  · rw [pack_uid, Pi.zero_apply, map_zero]
  · rw [pack_chi, map_zero]
  · rw [pack_leg, constantCoeff_X]

private theorem probe_cc (v : U → K) (c : K) (i : P) :
    constantCoeff (pack (fun j => chi * C (v j)) (chi * C c) leg i) = 0 := by
  rcases coverP i with ⟨j, rfl⟩ | rfl | rfl
  · rw [pack_uid, map_mul, constantCoeff_X, zero_mul]
  · rw [pack_chi, map_mul, constantCoeff_X, zero_mul]
  · rw [pack_leg, constantCoeff_X]

private theorem line_ok (K : Type) [Field K] :
    HasSubst (pack 0 0 (leg : O K)) :=
  hasSubst_of_constantCoeff_zero (line_cc K)

private theorem probe_ok (v : U → K) (c : K) :
    HasSubst (pack (fun i => chi * C (v i)) (chi * C c) leg) :=
  hasSubst_of_constantCoeff_zero (probe_cc v c)

private def asAlg {a : P → O K} (ha : HasSubst a) : O K →ₐ[K] O K where
  toFun := subst a
  map_zero' := by rw [← substAlgHom_apply ha, map_zero]
  map_one' := by rw [← substAlgHom_apply ha, map_one]
  map_add' := subst_add ha
  map_mul' := subst_mul ha
  commutes' := by
    intro k
    rw [← substAlgHom_apply ha]
    exact (substAlgHom (R := K) ha).commutes k

def onLineAlg (K : Type) [Field K] : O K →ₐ[K] O K := asAlg (line_ok K)

def probeAlg (v : U → K) (c : K) : O K →ₐ[K] O K := asAlg (probe_ok v c)

theorem onLineAlg_apply (f : O K) : onLineAlg K f = onLine f := rfl

theorem probeAlg_apply (v : U → K) (c : K) (f : O K) : probeAlg v c f = probe v c f := rfl

theorem onLine_uvar (i : U) : onLine (uvar i : O K) = 0 := by
  rw [onLine, uvar, subst_X (line_ok K), pack_uid, Pi.zero_apply]

theorem onLine_chi : onLine (chi : O K) = 0 := by
  rw [onLine, chi, subst_X (line_ok K), pack_chi]

theorem onLine_leg : onLine (leg : O K) = leg := by
  rw [onLine, leg, subst_X (line_ok K), pack_leg]

theorem probe_uvar (v : U → K) (c : K) (i : U) :
    probe v c (uvar i) = chi * C (v i) := by
  rw [probe, uvar, subst_X (probe_ok v c), pack_uid]

theorem probe_chi (v : U → K) (c : K) : probe v c chi = chi * C c := by
  rw [probe, chi, subst_X (probe_ok v c), pack_chi]

theorem probe_leg (v : U → K) (c : K) : probe v c leg = leg := by
  rw [probe, leg, subst_X (probe_ok v c), pack_leg]

theorem onLine_probe (v : U → K) (c : K) (f : O K) :
    onLine (probe v c f) = onLine f := by
  have h : (fun i => onLine (pack (fun j => chi * C (v j)) (chi * C c) leg i)) =
      pack 0 0 leg := by
    funext i
    rcases coverP i with ⟨j, rfl⟩ | rfl | rfl
    · rw [pack_uid, pack_uid, ← onLineAlg_apply, map_mul, onLineAlg_apply, onLine_chi,
        zero_mul, Pi.zero_apply]
    · rw [pack_chi, pack_chi, ← onLineAlg_apply, map_mul, onLineAlg_apply, onLine_chi, zero_mul]
    · rw [pack_leg, pack_leg, onLine_leg]
  rw [onLine, probe, subst_comp_subst_apply (probe_ok v c) (line_ok K) f]
  exact congrArg (fun a : P → O K => subst a f) h

private theorem cc_subst_same {a : P → O K} (ha : ∀ i, constantCoeff (a i) = 0) (f : O K) :
    constantCoeff (subst a f) = constantCoeff f := by
  have h₀ : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  have h := hasSubst_of_constantCoeff_zero ha
  have he := constantCoeff_subst_eq_zero h ha h₀
  rw [subst_sub h, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at he
  exact he

theorem cc_onLine (f : O K) : constantCoeff (onLine f) = constantCoeff f :=
  cc_subst_same (line_cc K) f

theorem cc_probe (v : U → K) (c : K) (f : O K) : constantCoeff (probe v c f) = constantCoeff f :=
  cc_subst_same (probe_cc v c) f

theorem probe_subst (v : U → K) (c : K) {x : O K} (h : constantCoeff x = 0)
    (l : PowerSeries K) : probe v c (PowerSeries.subst x l) =
      PowerSeries.subst (probe v c x) l :=
  subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero h).const (probe_ok v c) l

theorem onLine_subst {x : O K} (h : constantCoeff x = 0) (l : PowerSeries K) :
    onLine (PowerSeries.subst x l) = PowerSeries.subst (onLine x) l :=
  subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero h).const (line_ok K) l

end EMF
