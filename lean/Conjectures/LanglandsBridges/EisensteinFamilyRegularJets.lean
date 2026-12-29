import Mathlib

open scoped Pointwise
open Filter Topology

private theorem separateMonomials {n : ℕ} (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (U : Set (Fin n → ℂ)) (ho : IsOpen U)
    (hne : U.Nonempty) (hnz : ∀ x ∈ U, ∀ j, x j ≠ 0)
    (h : ∀ x ∈ U, ∑ a ∈ s, c a * ∏ j, x j ^ a j = 0) :
    ∀ a ∈ s, c a = 0 := by
  classical
  induction s using Finset.induction_on generalizing c U with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := hne
    have hrest (b) (hb : b ∈ s) : c b = 0 := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (show b ≠ a by rintro rfl; contradiction)
      let T (q : ℝ) (z : Fin n → ℂ) (i : Fin n) := if i = j then (q : ℂ) * z i else z i
      have ht : Continuous (fun q => T q x) := by
        apply continuous_pi
        intro i
        by_cases hij : i = j <;> simp [T, hij] <;> fun_prop
      have hlim : ∀ᶠ q in 𝓝[>] (1 : ℝ), T q x ∈ U :=
        by
          have h1 : T 1 x = x := by funext i; simp [T]
          exact (ht.continuousWithinAt).eventually (ho.mem_nhds (show T 1 x ∈ U by rw [h1]; exact hx))
      obtain ⟨q,hq,hqx⟩ := (Filter.Eventually.and (show ∀ᶠ q in 𝓝[>] (1 : ℝ), (1 : ℝ) < q from self_mem_nhdsWithin) hlim).exists
      change (1 : ℝ) < q at hq
      have htc : Continuous (T q) := by
        apply continuous_pi
        intro i
        by_cases hij : i = j <;> simp [T, hij] <;> fun_prop
      have hscale (z : Fin n → ℂ) (d : Fin n → ℤ) :
          (∏ i, T q z i ^ d i) = (q : ℂ) ^ d j * ∏ i, z i ^ d i := by
        have hh : (q : ℂ) ^ d j = ∏ i : Fin n, if i = j then (q : ℂ) ^ d i else 1 := by simp
        rw [hh, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hij : i = j <;> simp [T, hij, mul_zpow]
      have hc := ih (fun d => c d * ((q : ℂ) ^ d j - (q : ℂ) ^ a j))
        (U ∩ T q ⁻¹' U) (ho.inter (ho.preimage htc)) ⟨x,hx,hqx⟩
        (fun z hz => hnz z hz.1) (by
          intro z hz
          have h₁ := h z hz.1
          have h₂ := h (T q z) hz.2
          have hh := congrArg₂ (· - ·) h₂ (congrArg ((q : ℂ) ^ a j * ·) h₁)
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha] at hh
          simp only [hscale, mul_zero, sub_zero] at hh
          rw [← zero_add (∑ d ∈ s, c d * ((q : ℂ) ^ d j - (q : ℂ) ^ a j) * ∏ i, z i ^ d i)]
          refine Eq.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)) hh
          · ring
          · intro d _; ring) b hb
      refine (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr ?_)
      intro he
      apply hj
      apply (zpow_right_strictMono₀ hq).injective
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_zpow] using he
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hds
    · have he := h x hx
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun b hb => by rw [hrest b hb, zero_mul])] at he
      have hz : c d * (∏ i, x i ^ d i) = 0 := by simpa using he
      exact (mul_eq_zero.mp hz).resolve_right (Finset.prod_ne_zero_iff.mpr
        fun i _ => zpow_ne_zero _ (hnz x hx i))
    · exact hrest d hds


private theorem torusAux : (by
  classical
  exact
    ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (R L : Type)
      [CommRing R] [IsDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
      (e : AddMonoidAlgebra ℂ (Fin n → ℤ) ≃+* R) (ev : Ω → R →+* ℂ)
      (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
      (I : Type) (m : I → M) (b : I → R),
      IsOpen Ω → Ω.Nonempty →
      (∀ (x : Ω) (j : Fin n), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin n → ℤ) (c : ℂ),
        ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) →
      let solves : {F : Type} → [Field F] → (R →+* F) → (M → F) → Prop :=
        fun {_} [_] φ u =>
          (∀ s t : M, u (s + t) = u s + u t) ∧
          (∀ (r : R) (t : M), u (r • t) = φ r * u t) ∧
          (∀ i : I, u (m i) = φ (b i))
      (∀ x : Ω, ∃! u : M → ℂ, solves (ev x) u) →
      (∀ r : R, (∀ x : Ω, ev x r = 0) → r = 0) ∧
      ∃ f : M →ₗ[R] L,
        (∀ g : M → L, (solves (algebraMap R L) g ↔ g = ⇑f)) ∧
        ∀ x₀ : Ω, ∃ (p : R) (y : M →ₗ[R] R),
          p ≠ 0 ∧ ev x₀ p ≠ 0 ∧
          (∀ t : M, algebraMap R L (y t) = algebraMap R L p * f t) ∧
          ∀ (x : Ω) (u : M → ℂ), solves (ev x) u →
            ∀ t : M, ev x (y t) = ev x p * u t) := by

  classical
  intro n Ω R L _ _ _ _ _ e ev M _ _ _ I m b ho hne hnz hev solves hu
  have sep (r : R) (h : ∀ x, ev x r = 0) : r = 0 := by
    obtain ⟨a,rfl⟩ := e.surjective r
    have he : ∑ v ∈ a.coeff.support, AddMonoidAlgebra.single v (a.coeff v) = a :=
      AddMonoidAlgebra.sum_coeff_single a
    have hh := separateMonomials a.coeff.support a.coeff Ω ho hne
      (fun x hx => hnz ⟨x,hx⟩) (by
        intro x hx
        have h' := h ⟨x,hx⟩
        rw [← he, map_sum, map_sum] at h'
        simpa only [hev] using h')
    rw [← he, Finset.sum_eq_zero (fun v hv => by rw [hh v hv]; simp), map_zero]
  refine ⟨sep, ?_⟩
  have extR (r s : R) (h : ∀ x, ev x r = ev x s) : r = s :=
    sub_eq_zero.mp (sep _ (by intro x; rw [map_sub, h, sub_self]))
  let N := Submodule.span R (Set.range m)
  have hm (i) : m i ∈ N := Submodule.subset_span ⟨i,rfl⟩
  have clear (x : Ω) : ∃ p : R, ev x p = 1 ∧ ∀ t : M, p • t ∈ N := by
    let J := RingHom.ker (ev x)
    let Q := N ⊔ J • (⊤ : Submodule R M)
    let C : ℂ →+* R := e.toRingHom.comp AddMonoidAlgebra.singleZeroRingHom
    have hC (z : ℂ) : ev x (C z) = z := by
      change ev x (e (AddMonoidAlgebra.single 0 z)) = z
      simp [hev]
    have htop : (⊤ : Submodule R M) ≤ Q := by
      intro t _
      by_contra ht
      let : Module ℂ (M ⧸ Q) := Module.compHom _ C
      have ht' : Q.mkQ t ≠ 0 := by simpa using ht
      obtain ⟨d,hd⟩ := Module.Projective.exists_dual_ne_zero ℂ ht'
      have hs (r : R) (z : M) : Q.mkQ (r • z) = ev x r • Q.mkQ z := by
        change Q.mkQ (r • z) = C (ev x r) • Q.mkQ z
        rw [← map_smul, ← sub_eq_zero, ← map_sub, ← sub_smul]
        have hr : r - C (ev x r) ∈ J := by
          change ev x _ = 0
          rw [map_sub, hC, sub_self]
        exact Submodule.Quotient.mk_eq_zero _ |>.mpr
          (show (r - C (ev x r)) • z ∈ Q from
            (show J • (⊤ : Submodule R M) ≤ Q from le_sup_right) (Submodule.smul_mem_smul hr (Submodule.mem_top : z ∈ (⊤ : Submodule R M))))
      obtain ⟨u,hu₁,hu₂⟩ := hu x
      have he := hu₂ (fun z => u z + d (Q.mkQ z)) (by
        refine ⟨?_, ?_, ?_⟩
        all_goals dsimp only
        · intro z w
          rw [hu₁.1, map_add, map_add]; ring
        · intro r z
          rw [hu₁.2.1, hs, map_smul, smul_eq_mul, mul_add]
        · intro i
          have hmi : Q.mkQ (m i) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr ((show N ≤ Q from le_sup_left) (hm i))
          simp [hu₁.2.2, hmi])
      apply hd
      simpa using congrFun he t
    obtain ⟨p,hp,hpN⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      Module.Finite.fg_top le_rfl htop
    change ev x (p - 1) = 0 at hp
    rw [map_sub, map_one, sub_eq_zero] at hp
    exact ⟨p,hp,fun t => hpN (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)⟩
  let rel := fun (z : M) (r : R) => ∀ {F : Type} [Field F] (φ : R →+* F)
      (u : M → F), solves φ u → φ r = u z
  have lift (z : M) (hz : z ∈ N) : ∃ r, rel z r := by
    induction hz using Submodule.span_induction with
    | mem z h => obtain ⟨i,rfl⟩ := h; exact ⟨b i, fun _ _ h => (h.2.2 i).symm⟩
    | zero =>
      refine ⟨0, ?_⟩
      intro F _ φ u h
      simpa using (h.2.1 0 0).symm
    | add z w _ _ hz hw =>
      obtain ⟨r,hr⟩ := hz
      obtain ⟨s,hs⟩ := hw
      exact ⟨r+s, fun φ u h => by rw [map_add, hr φ u h, hs φ u h, h.1]⟩
    | smul a z _ hz =>
      obtain ⟨r,hr⟩ := hz
      exact ⟨a*r, fun φ u h => by rw [map_mul, hr φ u h, h.2.1]⟩
  have localize (x : Ω) : ∃ (p : R) (y : M →ₗ[R] R),
      p ≠ 0 ∧ ev x p = 1 ∧ ∀ t, rel (p • t) (y t) := by
    obtain ⟨p,hp,hpN⟩ := clear x
    choose y hy using fun t => lift _ (hpN t)
    have hy' (x' : Ω) (t : M) (u : M → ℂ) (h : solves (ev x') u) :
        ev x' (y t) = ev x' p * u t := (hy t (ev x') u h).trans (h.2.1 _ _)
    have hadd (z w) : y (z+w) = y z + y w := by
      apply extR
      intro x'
      obtain ⟨u,h,_⟩ := hu x'
      rw [map_add, hy' x' _ u h, hy' x' _ u h, hy' x' _ u h, h.1, mul_add]
    have hsmul (r : R) (z) : y (r • z) = r • y z := by
      apply extR
      intro x'
      obtain ⟨u,h,_⟩ := hu x'
      rw [smul_eq_mul, map_mul, hy' x' _ u h, hy' x' _ u h, h.2.1, mul_left_comm]
    exact ⟨p, ⟨⟨y,hadd⟩,hsmul⟩, fun he => by simp [he] at hp, hp, hy⟩
  obtain ⟨p,y,hp,_,hy⟩ := localize ⟨hne.some, hne.some_mem⟩
  let A := algebraMap R L
  have hA : A p ≠ 0 := (map_ne_zero_iff A (IsFractionRing.injective R L)).mpr hp
  let f : M →ₗ[R] L := (A p)⁻¹ • (Algebra.linearMap R L).comp y
  have hf (z : M) : f z = (A p)⁻¹ * A (y z) := rfl
  have hsol : solves A f := by
    refine ⟨f.map_add, fun r z => (f.map_smul r z).trans (Algebra.smul_def _ _), ?_⟩
    intro i
    have hi : y (m i) = p * b i := by
      apply extR
      intro x
      obtain ⟨u,h,_⟩ := hu x
      rw [hy _ (ev x) u h, h.2.1, h.2.2, map_mul]
    rw [hf, hi, map_mul, inv_mul_cancel_left₀ hA]
  refine ⟨f, fun g => ⟨?_, fun he => he.symm ▸ hsol⟩, ?_⟩
  · intro hg
    funext z
    apply mul_left_cancel₀ hA
    exact ((hg.2.1 p z).symm.trans (hy z A g hg).symm).trans
      ((hy z A f hsol).trans (hsol.2.1 _ _))
  · intro x
    obtain ⟨q,w,hq,hqx,hw⟩ := localize x
    exact ⟨q,w,hq,by rw [hqx]; exact one_ne_zero, fun t => (hw t A f hsol).trans (hsol.2.1 _ _),
      fun x' u h t => (hw t (ev x') u h).trans (h.2.1 _ _)⟩
namespace RegularJets

open PowerSeries

variable {Z S T : Type} [AddCommGroup Z] [CommRing S] [CommRing T]

private def diff (p : Z × S) (g : Z → S) (u : Z) := g (u + p.1) - p.2 * g u

private def run (w : List (Z × S)) (g : Z → S) :=
  w.foldl (fun a p => diff p a) g

private theorem runCons (p : Z × S) (w : List (Z × S)) (g : Z → S) :
    run (p::w) g = run w (diff p g) := rfl

private theorem runZero (w : List (Z × S)) : run w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [runCons, show diff p 0 = 0 by funext z; simp [diff], ih]

private theorem runMul (w : List (Z × S)) (b : S) (g : Z → S) :
    run w (fun z => b * g z) = fun z => b * run w g z := by
  induction w generalizing g with
  | nil => rfl
  | cons p w ih =>
    rw [runCons, runCons, show diff p (fun z => b * g z) = fun z => b * diff p g z by
      funext z; unfold diff; ring, ih]

private theorem runAdd (w : List (Z × S)) (g h : Z → S) :
    run w (g + h) = run w g + run w h := by
  induction w generalizing g h with
  | nil => rfl
  | cons p w ih =>
    rw [runCons, runCons, runCons, show diff p (g + h) = diff p g + diff p h by
      funext z; simp only [diff, Pi.add_apply]; ring, ih]

private theorem commute (w v : List (Z × S)) (g : Z → S) :
    run w (run v g) = run v (run w g) := by
  have one (p : Z × S) (h : Z → S) : diff p (run v h) = run v (diff p h) := by
    induction v generalizing h with
    | nil => rfl
    | cons q v ih =>
      rw [runCons, runCons, ih]
      congr 1
      funext z
      simp only [diff, add_right_comm z q.1 p.1]
      ring
  induction w generalizing g with
  | nil => rfl
  | cons p w ih => rw [runCons, one, ih, runCons]

private def word {s : ℕ} (a : Fin s → Z) (h : Fin s → Z → S) :=
  List.ofFn (fun l => (a l, h l (a l)))

private theorem runMap (φ : S →+* T) {s : ℕ} (a : Fin s → Z)
    (h : Fin s → Z → S) (g : Z → S) :
    (fun z => φ (run (word a h) g z)) =
    run (word a (fun i u => φ (h i u))) (fun z => φ (g z)) := by
  suffices ∀ (w : List (Z × S)) (f : Z → S), (fun z => φ (run w f z)) =
      run (w.map (fun p => (p.1, φ p.2))) (fun z => φ (f z)) by
    simpa [word, List.map_ofFn, Function.comp_def] using this (word a h) g
  intro w f
  induction w generalizing f with
  | nil => rfl
  | cons p w ih =>
    simp only [List.map_cons, runCons, ih, diff, map_mul, map_sub] <;> rfl

private theorem runCoeff {s : ℕ} (a : Fin s → Z) (h : Fin s → Z → ℂ)
    (j : ℕ) (g : Z → PowerSeries ℂ) :
    (fun z => coeff j (run (word a (fun i u => C (h i u))) g z)) =
      run (word a h) (fun z => coeff j (g z)) := by
  suffices ∀ (w : List (Z × ℂ)) (f : Z → PowerSeries ℂ),
      (fun z => coeff j (run (w.map (fun p => (p.1, C p.2))) f z)) =
      run w (fun z => coeff j (f z)) by
    simpa [word, List.map_ofFn, Function.comp_def] using this (word a h) g
  intro w f
  induction w generalizing f with
  | nil => rfl
  | cons p w ih =>
    simp only [List.map_cons, runCons, ih, diff, map_sub, coeff_C_mul] <;> rfl

private abbrev CharZ (Z : Type) [AddCommGroup Z] := Multiplicative Z →* ℂˣ
private def vals {s : ℕ} (η : Fin s → CharZ Z) (i : Fin s) (a : Z) : ℂ :=
  η i (Multiplicative.ofAdd a)

private theorem join {s t : ℕ} (η : Fin s → CharZ Z) (ξ : Fin t → CharZ Z)
    (a : Fin (s+t) → Z) (g : Z → ℂ) :
    run (word a (vals (Fin.append η ξ))) g =
    run (word (fun i => a (Fin.natAdd s i)) (vals ξ))
      (run (word (fun i => a (Fin.castAdd t i)) (vals η)) g) := by
  simp [word, vals, List.ofFn_add, Fin.append_right, run] <;> rfl

private theorem coefficientBlock {s : ℕ} (h : Fin s → Z → PowerSeries ℂ)
    (η : Fin s → CharZ Z) (he : ∀ i z, constantCoeff (h i z) = vals η i z)
    (j : ℕ) :
    ∃ (t : ℕ) (ξ : Fin t → CharZ Z), ∀ (g : Z → PowerSeries ℂ),
      (∀ a, run (word a h) g = 0) →
      ∀ a, run (word a (vals ξ)) (fun z => coeff j (g z)) = 0 := by
  have hzero (g : Z → PowerSeries ℂ) (hg : ∀ a, run (word a h) g = 0) (a) :
      run (word a (vals η)) (fun z => constantCoeff (g z)) = 0 := by
    simpa only [he, hg, Pi.zero_apply, map_zero, Pi.zero_def] using
      (runMap constantCoeff a h g).symm
  induction j with
  | zero =>
    refine ⟨s,η,?_⟩
    simpa only [coeff_zero_eq_constantCoeff] using hzero
  | succ j ih =>
    obtain ⟨t,ξ,hξ⟩ := ih
    refine ⟨s+t,Fin.append η ξ,?_⟩
    intro g hg a
    rw [join]
    let b := fun i => a (Fin.castAdd t i)
    let w := word b (fun i u => C (vals η i u))
    have hdiv (z) : X ∣ run w g z := by
      rw [X_dvd_iff]
      have hz := runCoeff b (vals η) 0 g
      simp only [coeff_zero_eq_constantCoeff, hzero g hg b] at hz
      exact congrFun hz z
    choose f hf using hdiv
    have hkill (u) : run (word u h) f = 0 := by
      have hd : run w g = fun z => X * f z := funext hf
      have ha := commute (word u h) w g
      rw [hd, runMul, hg, runZero] at ha
      funext z
      exact (mul_eq_zero.mp (congrFun ha z)).resolve_left X_ne_zero
    rw [← runCoeff]
    have hcf : (fun z => coeff (j+1) (run w g z)) = fun z => coeff j (f z) := by
      funext z; rw [hf, coeff_succ_X_mul]
    rw [show (fun z => coeff (j+1) (run (word b (fun i u => C (vals η i u))) g z)) = _ from hcf]
    exact hξ f hkill _

end RegularJets
open RegularJets


namespace RegularJets

private theorem combine {Z I B : Type} [AddCommGroup Z] [Fintype I]
    (F : I → B → Z → ℂ)
    (h : ∀ i, ∃ (s : ℕ) (η : Fin s → CharZ Z),
       ∀ b a, run (word a (vals η)) (F i b) = 0) :
    ∃ (s : ℕ) (η : Fin s → CharZ Z), ∀ (c : I → ℂ) b a,
      run (word a (vals η)) (fun z => ∑ i, c i * F i b z) = 0 := by
  classical
  suffices ∀ S : Finset I, ∃ (s : ℕ) (η : Fin s → CharZ Z), ∀ (c : I → ℂ) b a,
      run (word a (vals η)) (fun z => ∑ i ∈ S, c i * F i b z) = 0 from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,Fin.elim0,?_⟩
    intros; simp [Pi.zero_def, word, run]
  | @insert i S hi ih =>
    obtain ⟨s,η,hη⟩ := h i
    obtain ⟨t,ξ,hξ⟩ := ih
    refine ⟨s+t, Fin.append η ξ, ?_⟩
    intro c b a
    simp only [Finset.sum_insert hi]
    change run _ ((fun z => c i * F i b z) + (fun z => ∑ i ∈ S, c i * F i b z)) = _
    rw [runAdd, join, join, runMul, hη, commute _ _ (fun z => ∑ i ∈ S, c i * F i b z), hξ]
    simp [runZero, ← Pi.zero_def]

end RegularJets

theorem Conjectures.LanglandsBridges.EisensteinFamilyRegularJets : (by
  classical
  exact
    ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (R L : Type)
      [CommRing R] [IsDomain R] [Algebra ℂ R] [Field L] [Algebra R L] [IsFractionRing R L]
      (e : AddMonoidAlgebra ℂ (Fin n → ℤ) ≃ₐ[ℂ] R) (ev : Ω → R →ₐ[ℂ] ℂ)
      (X Q I W M : Type) [Fintype I] [AddCommGroup M] [Module R M] [Module.Finite R M]
      (m : W → M) (b : W → R) (t : I → X → M) (E : I → Ω → X → ℂ)
      (r : Q → ℕ) (β : Q → Type),
      let Z := fun q : Q => Fin (r q) → ℤ
      ∀ θ : (q : Q) → β q → Z q → (X →₀ ℂ),
        IsOpen Ω → Ω.Nonempty →
        (∀ (x : Ω) (j : Fin n), x.val j ≠ 0) →
        (∀ (x : Ω) (v : Fin n → ℤ) (c : ℂ),
          ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) →
        let solves : {F : Type} → [Field F] → (R →+* F) → (M → F) → Prop :=
          fun {_} [_] φ u =>
            (∀ a d : M, u (a + d) = u a + u d) ∧
            (∀ (a : R) (d : M), u (a • d) = φ a * u d) ∧
            (∀ w : W, u (m w) = φ (b w))
        let kills := fun (q : Q) (s : ℕ) (h : Fin s → Z q → ℂ) (v : X → ℂ) =>
          ∀ (j : β q) (a : Fin s → Z q) (z : Z q),
            (List.ofFn (fun l : Fin s => (a l, h l (a l)))).foldl
              (fun (g : Z q → ℂ) (p : Z q × ℂ) (u : Z q) => g (u + p.1) - p.2 * g u)
              (fun u => Finsupp.linearCombination ℂ v (θ q j u)) z = 0
        (∀ x : Ω, ∃ u : M → ℂ,
          solves (ev x).toRingHom u ∧
          (∀ v : M → ℂ, solves (ev x).toRingHom v → v = u) ∧
          (∀ (i : I) (a : X), u (t i a) = E i x a)) →
        (∀ (i : I) (q : Q), ∃ (s : ℕ) (χ : Fin s → (Multiplicative (Z q) →* Rˣ)),
          ∀ x : Ω, kills q s
            (fun l a => ev x (χ l (Multiplicative.ofAdd a) : R)) (E i x)) →
        ∃ f : M →ₗ[R] L,
          (∀ g : M → L, (solves (algebraMap R L) g ↔ g = ⇑f)) ∧
          ∀ x₀ : Ω, ∃ (p : R) (Y : M →ₗ[R] R),
            p ≠ 0 ∧ ev x₀ p ≠ 0 ∧
            (∀ d : M, algebraMap R L (Y d) = algebraMap R L p * f d) ∧
            (∀ (x : Ω) (i : I) (a : X), ev x (Y (t i a)) = ev x p * E i x a) ∧
            ∀ (γ : R →ₐ[ℂ] PowerSeries ℂ) (j : ℕ) (q : Q),
              ∃ (s : ℕ) (η : Fin s → (Multiplicative (Z q) →* ℂˣ)),
                ∀ c : I → ℂ,
                  kills q s (fun l a => (η l (Multiplicative.ofAdd a) : ℂ))
                    (fun a => ∑ i, c i * PowerSeries.coeff j (γ (Y (t i a))))) := by

  classical
  intro n Ω R L _ _ _ _ _ _ e ev X Q I W M _ _ _ _ m b t E r β Z θ ho hn hnz he solves kills hu hk
  have hs (x : Ω) : ∃! u : M → ℂ, solves (ev x).toRingHom u := by
    obtain ⟨u,h,hh,_⟩ := hu x
    exact ⟨u,h,hh⟩
  obtain ⟨sep,f,hf,hY⟩ := torusAux n Ω R L e.toRingEquiv
    (fun x => (ev x).toRingHom) M W m b ho hn hnz he hs
  refine ⟨f,hf,?_⟩
  intro x₀
  obtain ⟨p,Y,hp,hpx,hy,hev⟩ := hY x₀
  have hE (x : Ω) (i : I) (a : X) : ev x (Y (t i a)) = ev x p * E i x a := by
    obtain ⟨u,h,_,h'⟩ := hu x
    exact (hev x u h _).trans (congrArg (ev x p * ·) (h' i a))
  refine ⟨p,Y,hp,hpx,hy,hE,?_⟩
  intro γ j q
  let G (i : I) (d : β q) (z : Z q) := Finsupp.linearCombination ℂ (fun a => Y (t i a)) (θ q d z)
  let F (i : I) (d : β q) (z : Z q) := PowerSeries.coeff j (γ (G i d z))
  have each (i : I) : ∃ (s : ℕ) (η : Fin s → CharZ (Z q)),
      ∀ d a, run (word a (vals η)) (F i d) = 0 := by
    obtain ⟨s,χ,hχ⟩ := hk i q
    let h (l : Fin s) (a : Z q) : R := χ l (Multiplicative.ofAdd a)
    have hG (d : β q) (a : Fin s → Z q) : run (word a h) (G i d) = 0 := by
      funext z
      apply sep
      intro x
      change ev x (run (word a h) (G i d) z) = 0
      have heq : (fun u => ev x (G i d u)) =
          fun u => ev x p * Finsupp.linearCombination ℂ (E i x) (θ q d u) := by
        funext u
        simp only [G,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
          smul_eq_mul,hE,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      have hr := congrFun (runMap (ev x).toRingHom a h (G i d)) z
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hr
      rw [hr,heq,runMul]
      exact (congrArg (ev x p * ·) (hχ x d a z)).trans (mul_zero _)
    let σ : R →+* ℂ := PowerSeries.constantCoeff.comp γ.toRingHom
    let η (l : Fin s) : CharZ (Z q) := (Units.map σ.toMonoidHom).comp (χ l)
    obtain ⟨k,ξ,hξ⟩ := coefficientBlock (fun l a => γ (h l a)) η (by intros; rfl) j
    refine ⟨k,ξ,?_⟩
    intro d a
    apply hξ (fun z => γ (G i d z)) _ a
    intro u
    have hm := (runMap γ.toRingHom u h (G i d)).symm
    rw [hG] at hm
    exact hm.trans (by funext z; exact map_zero _)
  obtain ⟨s,η,hη⟩ := combine F each
  refine ⟨s,η,?_⟩
  intro c d a z
  have heq : (fun u => Finsupp.linearCombination ℂ
      (fun x => ∑ i, c i * PowerSeries.coeff j (γ (Y (t i x)))) (θ q d u)) =
      (fun u => ∑ i, c i * F i d u) := by
    funext u
    simp only [F,G,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    ring
  change run (word a (vals η)) _ z = 0
  rw [heq]
  exact congrFun (hη c d a) z
