import Mathlib

theorem Conjectures.LanglandsBridges.E8RamifiedRayProjectionDetection : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharP k 3]
      [Field E] [CharZero E] (l : ℕ) (c : PowerSeries k) (C : k),
      C ≠ 0 → PowerSeries.coeff 0 c = 0 → PowerSeries.coeff 1 c ≠ 0 →
      let R := PowerSeries k × (Fin l → k)
      let good := fun r : R =>
        PowerSeries.coeff 0 r.1 = 0 ∧
        PowerSeries.subst r.1 c = (PowerSeries.C C : PowerSeries k) * (PowerSeries.X : PowerSeries k) ^ 3 ∧
        Function.Injective r.2 ∧ ∀ j, r.2 j ≠ 0 ∧ r.2 j ≠ 1
      (∃ r : R, good r) ∧
      ∀ (V U Z : Type) [AddCommGroup V] [Module E V]
        [AddCommGroup U] [Module E U] [AddCommGroup Z] [Module E Z]
        (W : R → Type) [∀ r, AddCommGroup (W r)] [∀ r, Module E (W r)]
        (P : ∀ r, W r →ₗ[E] V)
        (compose : Module.Dual E V →ₗ[E] Z) (res : Z →ₗ[E] U)
        (test : ∀ r, Z →ₗ[E] Module.Dual E (W r))
        (A B D : R → Type)
        [∀ r, AddCommGroup (A r)] [∀ r, Module E (A r)]
        [∀ r, AddCommGroup (B r)] [∀ r, Module E (B r)]
        [∀ r, AddCommGroup (D r)] [∀ r, Module E (D r)]
        (u : ∀ r, A r →ₗ[E] B r) (v : ∀ r, B r →ₗ[E] D r)
        (forget : ∀ r, B r →ₗ[E] E),
        (∀ r : R, good r → Function.Surjective (P r)) →
        (∀ r : R, good r → ∀ q : Module.Dual E V, test r (compose q) = q.comp (P r)) →
        (∀ r : R, good r → LinearMap.ker (v r) = LinearMap.range (u r)) →
        (∀ r : R, good r → (forget r).comp (u r) = 0) →
        (∀ z ∈ LinearMap.ker res, ∀ r : R, good r →
          ∃ f : W r →ₗ[E] B r, (v r).comp f = 0 ∧ test r z = (forget r).comp f) →
        Function.Injective (res.comp compose) ∧
          ∀ q : Module.Dual E V, q ≠ 0 → res (compose q) ≠ 0) := by
  classical
  intro k E _ _ _ _ _ l c C _ hc hd R good
  have hc' : PowerSeries.constantCoeff c = 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hu := isUnit_iff_ne_zero.mpr hd
  let t : PowerSeries k := PowerSeries.C C * PowerSeries.X ^ 3
  have ht : PowerSeries.constantCoeff t = 0 := by simp [t]
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' ht
  let w := PowerSeries.subst t (c.substInvOfIsUnit hu)
  have hw : PowerSeries.coeff 0 w = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_subst_eq_zero (a := t) ht _
      (PowerSeries.constantCoeff_substInvOfIsUnit c hu)
  have hcub : PowerSeries.subst w c = t := by
    dsimp only [w]
    rw [← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.substInvOfIsUnit c hu) hsub c,
      PowerSeries.subst_substInvOfIsUnit_right c hc' hu, PowerSeries.subst_X hsub]
  let Z := ({0,1} : Set k)ᶜ
  have hZ : Z.Infinite := ((Set.finite_singleton (1 : k)).insert 0).infinite_compl
  let e := Set.Infinite.natEmbedding Z hZ
  let r : R := (w, fun i : Fin l => (e i.val).val)
  have hg : good r := by
    refine ⟨hw,hcub,fun i j he => Fin.ext (e.injective (Subtype.ext he)),?_⟩
    intro j
    have hj : (e j.val).val ∉ ({0,1} : Set k) := (e j.val).property
    exact ⟨fun h => hj (Or.inl h), fun h => hj (Or.inr h)⟩
  refine ⟨⟨r,hg⟩,?_⟩
  intro V U Z' _ _ _ _ _ _ W _ _ P compose res test A B D _ _ _ _ _ _ u v forget
    hP htest hker hu hfac
  have hv (q : Module.Dual E V) (hq : res (compose q) = 0) : q = 0 := by
    obtain ⟨f,hf,h⟩ := hfac (compose q) (LinearMap.mem_ker.mpr hq) r hg
    rw [htest r hg q] at h
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := hP r hg x
    have hy : f y ∈ LinearMap.ker (v r) := LinearMap.mem_ker.mpr (LinearMap.congr_fun hf y)
    rw [hker r hg] at hy
    obtain ⟨a,ha⟩ := hy
    change q (P r y) = 0
    calc
      _ = forget r (f y) := LinearMap.congr_fun h y
      _ = 0 := by rw [← ha]; exact LinearMap.congr_fun (hu r hg) a
  exact ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hv),
    fun q hq he => hq (hv q he)⟩
