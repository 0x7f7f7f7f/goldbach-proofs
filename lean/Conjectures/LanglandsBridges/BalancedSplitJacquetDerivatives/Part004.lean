import Mathlib
import Conjectures.LanglandsBridges.CosetCoinvariantModulus
import Conjectures.LanglandsBridges.BalancedSplitJacquetDerivatives.Part003

section
noncomputable section
namespace Jac65
open MeasureTheory Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {l N b : ℕ}

theorem ind_uniform (r : K → ℝ) (χ : Fin N → K → ℂ)
    (hbl : (b=1 ∧ l=N) ∨ (b=2 ∧ l=N+N))
    (hnz : ∀ p : Mat K l, IsPar b p → multiplier r χ b p ≠ 0)
    (D : Set (Mat K l)) (hD : ∀ g : Mat K l, g.det ≠ 0 → g ∉ D → ∀ᶠ x in 𝓝 g, x ∉ D)
    (hi : ∀ p, IsPar b p → ∀ g ∈ D, p*g ∈ D)
    (f : Mat K l → ℂ)
    (hf : ∀ g ∈ D, g.det ≠ 0 → ∀ᶠ x in 𝓝 g, x ∈ D → f x = f g)
    (hp : ∀ p, IsPar b p → ∀ g ∈ D, g.det ≠ 0 → f (p*g) = multiplier r χ b p * f g) :
    ∀ᶠ u in 𝓝 (1 : Mat K l), ∀ g ∈ D, g.det ≠ 0 → g*u ∈ D → f (g*u) = f g := by
  obtain ⟨S,hs,hg,hsur⟩ := flag_compact K l
  have hu : ∀ᶠ u in 𝓝 (1 : Mat K l), ∀ g ∈ S, g ∈ D → g*u ∈ D → f (g*u) = f g := by
    apply hs.eventually_forall_of_forall_eventually
    intro g hgs
    have ht : Tendsto (fun p : Mat K l × Mat K l => p.2*p.1) (𝓝 (1,g)) (𝓝 g) := by
      simpa using (show Continuous (fun p : Mat K l × Mat K l => p.2*p.1) from
        continuous_snd.mul continuous_fst).tendsto (1,g)
    by_cases he : g ∈ D
    · have h := hf g he (hg g hgs)
      filter_upwards [ht.eventually h,(continuous_snd.tendsto (1,g)).eventually h] with z h1 h2
      exact fun hz hz' => (h1 hz').trans (h2 hz).symm
    filter_upwards [(continuous_snd.tendsto (1,g)).eventually (hD g (hg g hgs) he)] with z hz
    exact fun h => (hz h).elim
  have h0 : ∀ᶠ u in 𝓝 (1 : Mat K l), u.det ≠ 0 :=
    (continuous_id.matrix_det.tendsto (1 : Mat K l)).eventually (eventually_ne_nhds (by simp))
  filter_upwards [hu,h0] with u hu hu0
  intro g hgd hg0 hgu
  obtain ⟨p,hp1,hps⟩ := hsur g hg0
  have hpb : IsPar b p := by
    rcases hbl with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact hp1
    exact ⟨hp1.1,fun i j h => hp1.2 i j (by omega)⟩
  apply mul_left_cancel₀ (hnz p hpb)
  rw [←hp _ hpb _ hgu (by rw [Matrix.det_mul]; exact mul_ne_zero hg0 hu0), ←hp _ hpb _ hgd hg0]
  rw [← Matrix.mul_assoc]
  exact hu _ hps (hi p hpb g hgd) (by rw [Matrix.mul_assoc]; exact hi p hpb _ hgu)

theorem square_near {α : Type} [TopologicalSpace α] {a : α} {op : α × α → α}
    (ht : Tendsto op (𝓝 (a,a)) (𝓝 a)) {W : Set α} (hw : W ∈ 𝓝 a) :
    ∃ V ∈ 𝓝 a, ∀ x ∈ V, ∀ y ∈ V, op (x,y) ∈ W := by
  have h := ht hw
  rw [nhds_prod_eq] at h
  obtain ⟨A,hA,B,hB,hab⟩ := Filter.mem_prod_iff.mp h
  exact ⟨A ∩ B, inter_mem hA hB, fun _ hx _ hy => hab ⟨hx.1,hy.2⟩⟩

theorem tend_inv_mul {α : Type} [TopologicalSpace α] [Monoid α] [ContinuousMul α] [Inv α]
    (ht : Tendsto (fun x : α => x⁻¹) (𝓝 1) (𝓝 1)) :
    Tendsto (fun p : α × α => p.1⁻¹*p.2) (𝓝 (1,1)) (𝓝 1) := by
  have hh := (ht.comp (continuous_fst.tendsto (1, (1 : α)))).mul (continuous_snd.tendsto (1,(1 : α)))
  rw [show ((1 : α),(1 : α)).2 = 1 from rfl, one_mul] at hh
  exact hh

theorem near_group {W : Set (Mat K l)} (hw : W ∈ 𝓝 1) :
    ∃ C : Set (Mat K l), IsCompact C ∧ IsOpen C ∧ 1 ∈ C ∧ (∀ x ∈ C, x.det ≠ 0) ∧
      ∀ x ∈ C, ∀ y ∈ C, x⁻¹*y ∈ W := by
  obtain ⟨A,hA,hab⟩ := square_near (tend_inv_mul (inv_one_tendsto K l)) hw
  have h0 : {u : Mat K l | u.det ≠ 0} ∈ 𝓝 (1 : Mat K l) :=
    (continuous_id.matrix_det.tendsto (1 : Mat K l)).eventually (eventually_ne_nhds (by simp))
  obtain ⟨C,hc,ho,h1,hle⟩ := near_one (inter_mem h0 hA)
  exact ⟨C,hc,ho,h1,fun _ hx => (hle hx).1,fun _ hx _ hy =>
    hab _ (hle hx).2 _ (hle hy).2⟩

theorem ind_extend [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U) (huc : IsCompact U)
    (hun : U.Nonempty) (χ : Fin N → K → ℂ) (hχ : Chars χ) (b l : ℕ)
    (hbl : (b=1 ∧ l=N) ∨ (b=2 ∧ l=N+N))
    (D : Set (Mat K l)) (hD : ∀ g : Mat K l, g.det ≠ 0 → g ∉ D → ∀ᶠ x in 𝓝 g, x ∉ D)
    (hi : ∀ p, IsPar b p → ∀ g ∈ D, p*g ∈ D)
    (f : Mat K l → ℂ)
    (hf : ∀ g ∈ D, g.det ≠ 0 → ∀ᶠ x in 𝓝 g, x ∈ D → f x = f g)
    (hp : ∀ p, IsPar b p → ∀ g ∈ D, g.det ≠ 0 →
      f (p*g) = multiplier (absK μ U) χ b p * f g) :
    ∃ y, induced (absK μ U) χ b y ∧ ∀ g ∈ D, g.det ≠ 0 → y g = f g := by
  classical
  have hh := ind_uniform (absK μ U) χ hbl
    (fun _ hp => mult_ne μ U hu huc hun χ hχ hbl hp) D hD hi f hf hp
  obtain ⟨C,hc,ho,h1,hdet,hc'⟩ := near_group
    (W := {u | ∀ g ∈ D, g.det ≠ 0 → g*u ∈ D → f (g*u) = f g}) hh
  let R (g : Mat K l) := g.det ≠ 0 ∧ ∃ x ∈ C, g*x ∈ D
  let y (g : Mat K l) := if h : R g then f (g * h.2.choose) else 0
  have hy (g : Mat K l) (hg : g.det ≠ 0) (x : Mat K l) (hx : x ∈ C) (hgd : g*x ∈ D) :
      y g = f (g*x) := by
    have hr : R g := ⟨hg,x,hx,hgd⟩
    unfold y
    rw [dite_eq_left hr]
    have eq : (g*x)*(x⁻¹ * hr.2.choose) = g*hr.2.choose := by
      rw [←Matrix.mul_assoc,Matrix.mul_assoc g x x⁻¹,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet x hx)),mul_one]
    rw [←eq]
    apply hc' x hx _ hr.2.choose_spec.1 (g*x) hgd
    · rw [Matrix.det_mul]
      exact mul_ne_zero hg (hdet x hx)
    · rw [eq]
      exact hr.2.choose_spec.2
  have hz (g : Mat K l) (hg : ¬R g) : y g = 0 := dite_eq_right hg
  refine ⟨y,⟨fun g hg => hz g (fun h => h.1 hg), ?_, ?_⟩,?_⟩
  · filter_upwards [near_mul_set ho hc] with u h
    intro g
    by_cases hr : R (g*u)
    · obtain ⟨hd,x,hx,he⟩ := hr
      have hg : g.det ≠ 0 := left_ne_zero_of_mul (by rw [←Matrix.det_mul]; exact hd)
      rw [hy _ hd x hx he,Matrix.mul_assoc]
      exact (hy _ hg _ (h.2.1 _ hx) (by rwa [←Matrix.mul_assoc])).symm
    rw [hz _ hr]
    symm
    apply hz
    rintro ⟨hg,x,hx,hg'⟩
    apply hr
    refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hg h.1,_,h.2.2 x hx,?_⟩
    rwa [←Matrix.mul_assoc,Matrix.mul_assoc g u u⁻¹,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1),mul_one]
  · intro p g hpd hpar
    have hp' : IsPar b p := ⟨hpd,hpar⟩
    change y (p*g) = multiplier (absK μ U) χ b p * y g
    by_cases hr : R g
    · obtain ⟨hg,x,hx,he⟩ := hr
      rw [hy _ (by rw [Matrix.det_mul]; exact mul_ne_zero hpd hg) x hx
          (by rw [Matrix.mul_assoc]; exact hi p hp' _ he),
        hy g hg x hx he,Matrix.mul_assoc]
      exact hp p hp' _ he (by rw [Matrix.det_mul]; exact mul_ne_zero hg (hdet _ hx))
    rw [hz _ hr,mul_zero]
    apply hz
    rintro ⟨h,x,hx,he⟩
    apply hr
    rw [Matrix.det_mul] at h
    refine ⟨right_ne_zero_of_mul h,x,hx,?_⟩
    have h' := hi _ hp'.inv _ he
    rwa [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hpd),one_mul] at h'
  · intro g hd hg
    simpa using hy g hg 1 h1 (by simpa using hd)

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Filter Topology MeasureTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K]
  [BorelSpace K] {N : ℕ}
  (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
  (huc : IsCompact U) (hun : U.Nonempty) (χ : Fin N → K → ℂ) (hχ : Chars χ)

include hu huc hun hχ

theorem grid_value (hcl : ChartLocal K N) (hunq : GridUniq K N)
    (F : Mat K N → Var K N → ℂ)
    (he : ∀ p : Mat K N, IsPar 1 p → ∀ h, h.det ≠ 0 → ∀ a,
      ∀ q : Mat K (N+N), (∀ i : Fin N, block 2 q i = p i i) →
      F (p*h) (Var.scale p a) = multiplier (absK μ U) χ 2 q * F h a) :
    ∃ f : Mat K (N+N) → ℂ, (∀ x, ¬GoodOrb N N x → f x = 0) ∧
      ∀ x, x.det ≠ 0 → GoodOrb N N x → ∀ (p : Mat K (N+N)) (h : Mat K N) a,
        IsPar 2 p → h.det ≠ 0 → p*x = grid h a →
        multiplier (absK μ U) χ 2 p * f x = F h a := by
  classical
  let M : Mat K (N+N) → ℂ := multiplier (absK μ U) χ 2
  have hb : (2=1 ∧ N+N=N) ∨ (2=2 ∧ N+N=N+N) := Or.inr ⟨rfl,rfl⟩
  have hval (x : Mat K (N+N)) :
      ∃ z : ℂ, (¬GoodOrb N N x → z = 0) ∧
        (x.det ≠ 0 → GoodOrb N N x → ∀ (p : Mat K (N+N)) (h : Mat K N) a,
          IsPar 2 p → h.det ≠ 0 → p*x = grid h a → M p * z = F h a) := by
    by_cases hx : x.det ≠ 0 ∧ GoodOrb N N x
    · obtain ⟨p,h,a,_,_,_,hpp⟩ := grid_local hcl x hx.1 hx.2
      obtain ⟨hp,hh,ex⟩ := hpp.self_of_nhds hx.1 hx.2
      refine ⟨(M (p x))⁻¹ * F (h x) (a x),fun h => (h hx.2).elim,?_⟩
      intro _ _ q k b hq hk eq
      have hq' := hq.mul hp.inv
      have eq' : grid k b = q * (p x)⁻¹ * grid (h x) (a x) := by
        rw [←ex,←mul_assoc,mul_assoc q _ (p x),
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.1),mul_one,eq]
      obtain ⟨hu',hb',he'⟩ := hunq hh hk _ hq' eq'
      have ht := he _ hu' (h x) hh (a x) _ he'
      rw [mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hh),mul_one,←hb'] at ht
      have hm : M (q*(p x)⁻¹) * M (p x) = M q := by
        unfold M
        rw [←mult_mul μ U hu huc hun χ hχ hb hq' hp,mul_assoc,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.1),mul_one]
      have hn : M (p x) ≠ 0 := mult_ne μ U hu huc hun χ hχ hb hp
      rw [←hm,mul_assoc,mul_inv_cancel_left₀ hn]
      exact ht.symm
    exact ⟨0,fun _ => rfl,fun h1 h2 => (hx ⟨h1,h2⟩).elim⟩
  choose f hf using hval
  exact ⟨f,fun x => (hf x).1,fun x => (hf x).2⟩

theorem grid_mult_near {g : Mat K (N+N)} {p : Mat K (N+N) → Mat K (N+N)}
    (hp : ContinuousAt p g) (hg : IsPar 2 (p g)) :
    ∀ᶠ x in 𝓝 g, IsPar 2 (p x) →
      multiplier (absK μ U) χ 2 (p x) = multiplier (absK μ U) χ 2 (p g) := by
  have hb : (2=1 ∧ N+N=N) ∨ (2=2 ∧ N+N=N+N) := Or.inr ⟨rfl,rfl⟩
  have ht : Tendsto (fun x => p x * (p g)⁻¹) (𝓝 g) (𝓝 1) := by
    simpa only [Pi.mul_apply,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.1)] using!
      (hp.mul (continuousAt_const (y := (p g)⁻¹))).tendsto
  filter_upwards [ht.eventually (mult_lc μ U hu huc hun χ hχ hb)] with x hx hxp
  have he := mult_mul μ U hu huc hun χ hχ hb (hxp.mul hg.inv) hg
  rwa [mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.1),mul_one,hx,one_mul] at he

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix Filter Topology
variable {K : Type} [Field K] {N : ℕ}

private lemma closed_rescale (u h : Mat K N) (hu : IsPar 1 u) (a : Var K N) :
    ∃ p : Mat K (N+N), IsPar 2 p ∧ grid (u*h) (Var.scale u a) = p * grid h a := by
  obtain ⟨r,hr,_,he⟩ := chart_scale h (tmat a.1) (qmat a.2) u hu
  obtain ⟨s,hs,_,he'⟩ := chart_trim (u*h) (u*tmat a.1) (qmat a.2)
  have ht : tmat (tvec (u*tmat a.1)) = trim (u*tmat a.1) := by
    ext i j
    simp only [tmat,trim,tvec,Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  refine ⟨s⁻¹*r,hs.inv.mul hr,?_⟩
  simp only [Var.scale,grid,ht,Matrix.mul_assoc,← he,he',← Matrix.mul_assoc s⁻¹ s,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs.1), Matrix.one_mul]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma closed_compact (hs : GridSpec K N) (g : Mat K (N+N)) (hg : g.det ≠ 0)
    (hb : ¬GoodOrb N N g) {C : Set (Mat K N × Var K N)} (hc : IsCompact C)
    (hd : ∀ z ∈ C, z.1.det ≠ 0) :
    ∀ᶠ x in 𝓝 g, ∀ z ∈ C, ∀ p : Mat K (N+N), IsPar 2 p → p*x ≠ grid z.1 z.2 := by
  apply hc.eventually_forall_of_forall_eventually
  intro z hz
  obtain ⟨hi,ho⟩ := hs z.1 (hd z hz) z.2
  have hm : (grid z.1 z.2 * g⁻¹).det ≠ 0 := by
    rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero hi (inv_ne_zero hg)
  have hx : ∃ i j : Fin (N+N), j.val / 2 < i.val / 2 ∧ (grid z.1 z.2 * g⁻¹) i j ≠ 0 := by
    by_contra! h
    have hp : IsPar 2 (grid z.1 z.2 * g⁻¹) := ⟨hm,h⟩
    apply hb
    refine ⟨rfl,fun q j hj => ?_⟩
    rw [← profile_par _ _ hp,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),Matrix.mul_one]
    exact ho.2 _ _ hj
  obtain ⟨i,j,hij,hne⟩ := hx
  let f := fun y : Mat K (N+N) × (Mat K N × Var K N) => grid y.2.1 y.2.2 * y.1⁻¹
  have hf : ContinuousAt f (g,z) :=
    (grid_cont.comp continuous_snd).continuousAt.mul
      ((inv_near hg).comp (f := Prod.fst) (x := (g,z)) continuous_fst.continuousAt)
  have hfi : ContinuousAt (fun y => f y i j) (g,z) :=
    (continuous_id.matrix_elem i j).continuousAt.comp hf
  have hd' : ContinuousAt (fun y : Mat K (N+N) × (Mat K N × Var K N) => y.1.det) (g,z) :=
    continuous_fst.matrix_det.continuousAt
  filter_upwards [hfi.eventually_ne hne,hd'.eventually_ne hg] with y hy hy'
  intro p hp he
  apply hy
  unfold f
  rw [← he, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy'),Matrix.mul_one]
  exact hp.2 i j hij

theorem grid_closed (hs : GridSpec K N) (F : Mat K N → Var K N → ℂ) (hc : UniformSupp F)
    (he : ∀ p : Mat K N, IsPar 1 p → ∀ h : Mat K N, h.det ≠ 0 →
      ∀ a, F h a ≠ 0 → F (p*h) (Var.scale p a) ≠ 0)
    (g : Mat K (N+N)) (hg : g.det ≠ 0) (hb : ¬GoodOrb N N g) :
    ∀ᶠ x in nhds g, ∀ h : Mat K N, h.det ≠ 0 → ∀ a, ∀ p : Mat K (N+N),
      IsPar 2 p → p*x = grid h a → F h a = 0 := by
  obtain ⟨D,hD,hd,hr⟩ := flag_compact K N
  obtain ⟨A,hA,ha⟩ := hc D hD hd
  filter_upwards [closed_compact hs g hg hb (hD.prod hA) (fun z hz => hd _ hz.1)] with x hx
  intro h hh a p hp heq
  by_contra hF
  obtain ⟨u,hu,hum⟩ := hr h hh
  obtain ⟨r,hr,hr'⟩ := closed_rescale u h hu a
  have ham := ha _ hum _ (he u hu h hh a hF)
  apply hx (u*h,Var.scale u a) ⟨hum,ham⟩ _ (hr.mul hp)
  rw [Matrix.mul_assoc,heq]
  exact hr'.symm

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Filter Topology MeasureTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K]
  [BorelSpace K] {N : ℕ}

set_option maxHeartbeats 750000 in
theorem grid_extend (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
    (huc : IsCompact U) (hun : U.Nonempty) (χ : Fin N → K → ℂ) (hχ : Chars χ)
    (hcl : ChartLocal K N) (hunq : GridUniq K N) (hs : GridSpec K N)
    (F : Mat K N → Var K N → ℂ) (hc : UniformSupp F)
    (hl : ∀ h : Mat K N, h.det ≠ 0 → ∀ a, ∀ᶠ z in nhds (h,a), F z.1 z.2 = F h a)
    (he : ∀ p : Mat K N, IsPar 1 p → ∀ h : Mat K N, h.det ≠ 0 → ∀ a,
      ∀ q : Mat K (N+N), (∀ i : Fin N, block 2 q i = p i i) →
      F (p*h) (Var.scale p a) = multiplier (absK μ U) χ 2 q * F h a) :
    ∃ f ∈ GoodSpace (absK μ U) χ, ∀ h : Mat K N, h.det ≠ 0 → ∀ a, f (grid h a) = F h a := by
  obtain ⟨f,hz,hf⟩ := grid_value μ U hu huc hun χ hχ hcl hunq F he
  have hb : (2=1 ∧ N+N=N) ∨ (2=2 ∧ N+N=N+N) := Or.inr ⟨rfl,rfl⟩
  have hn := fun {p} (hp : IsPar 2 (p : Mat K (N+N))) => mult_ne μ U hu huc hun χ hχ hb hp
  have hres (p : Mat K N) (hp : IsPar 1 p) (h : Mat K N) (hh : h.det ≠ 0) (a)
      (ha : F h a ≠ 0) : F (p*h) (Var.scale p a) ≠ 0 := by
    obtain ⟨q,hq,hq',-⟩ := chart_scale h 0 1 p hp
    rw [he p hp h hh a q hq']
    exact mul_ne_zero (hn hq) ha
  let D := {g : Mat K (N+N) | level N g ≤ midlevel N}
  have hD (g) (_ : g.det ≠ 0) (hd : g ∉ D) : ∀ᶠ x in 𝓝 g, x ∉ D := by
    filter_upwards [near_level profile_lsc N g] with x hx hx'
    exact hd (hx.1.trans hx')
  have hi (p) (hp : IsPar 2 p) (g) (hg : g ∈ D) : p*g ∈ D := by
    change level N (p*g) ≤ midlevel N
    rw [level_eq (h := g) (fun i j _ => profile_par p g hp i j)]
    exact hg
  have hc' (g) (hg : g ∈ D) (hd : g.det ≠ 0) : ∀ᶠ x in 𝓝 g, x ∈ D → f x = f g := by
    have hd' : ∀ᶠ x in 𝓝 g, x.det ≠ 0 := continuous_id.matrix_det.continuousAt.eventually_ne hd
    by_cases ho : GoodOrb N N g
    · obtain ⟨p,h,a,hp,hh,ha,he'⟩ := grid_local hcl g hd ho
      obtain ⟨hp',hh',heq⟩ := he'.self_of_nhds hd ho
      have ht : Tendsto (fun x => (h x,a x)) (𝓝 g) (𝓝 (h g,a g)) := (hh.prodMk ha).tendsto
      filter_upwards [near_level profile_lsc N g, hd', he',ht.eventually (hl _ hh' _),
        grid_mult_near μ U hu huc hun χ hχ hp hp'] with x hx hdx hxx hfx hmx hdx'
      have hox : GoodOrb N N x := by
        refine ⟨rfl,fun q j hj => ?_⟩
        rw [hx.2 ((show level N x ≤ midlevel N from hdx').trans (good_level ho).ge)
          q j (by omega),ho.2 q j hj]
      obtain ⟨hp'',hh'',heq'⟩ := hxx hdx hox
      apply mul_left_cancel₀ (hn hp')
      rw [hf g hd ho _ _ _ hp' hh' heq,←hmx hp'',hf x hdx hox _ _ _ hp'' hh'' heq']
      exact hfx
    filter_upwards [hd',grid_closed hs F hc hres g hd ho] with x hdx hx _
    rw [hz g ho]
    by_cases hox : GoodOrb N N x
    · obtain ⟨p,h,a,-,-,-,ht⟩ := grid_local hcl x hdx hox
      obtain ⟨hp,hh,hg'⟩ := ht.self_of_nhds hdx hox
      apply mul_left_cancel₀ (hn hp)
      rw [hf x hdx hox _ _ _ hp hh hg',mul_zero]
      exact hx _ hh _ _ hp hg'
    exact hz x hox
  have he' (p) (hp : IsPar 2 p) (g) (_ : g ∈ D) (hd : g.det ≠ 0) :
      f (p*g) = multiplier (absK μ U) χ 2 p * f g := by
    by_cases ho : GoodOrb N N g
    · have hd' : (p*g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hp.1 hd
      have ho' : GoodOrb N N (p*g) :=
        ⟨rfl,fun i j hij => (profile_par p g hp i j).trans (ho.2 i j hij)⟩
      obtain ⟨q,h,a,-,-,-,ht⟩ := grid_local hcl _ hd' ho'
      obtain ⟨hq,hh,hx⟩ := ht.self_of_nhds hd' ho'
      apply mul_left_cancel₀ (hn hq)
      rw [hf _ hd' ho' _ _ _ hq hh hx,←mul_assoc,←mult_mul μ U hu huc hun χ hχ hb hq hp,
        hf _ hd ho _ _ _ (hq.mul hp) hh (by rwa [mul_assoc])]
    have ho' : ¬GoodOrb N N (p*g) := fun h => ho
      ⟨rfl,fun i j hij => (profile_par p g hp i j).symm.trans (h.2 i j hij)⟩
    rw [hz _ ho,hz _ ho',mul_zero]
  obtain ⟨y,hy,hy'⟩ := ind_extend μ U hu huc hun χ hχ 2 (N+N) hb D hD hi f hc' he'
  refine ⟨y,⟨hy,?_⟩,?_⟩
  · intro g hg
    by_cases hd : g.det = 0
    · exact hy.1 g hd
    rw [hy' g hg.le hd,hz g (fun h => hg.ne (good_level h))]
  intro h hh a
  obtain ⟨hd,ho⟩ := hs h hh a
  have hi : IsPar 2 (1 : Mat K (N+N)) :=
    ⟨by simp,fun i j h => by rw [Matrix.one_apply,ite_eq_right (by omega)]⟩
  rw [hy' _ (good_level ho).le hd,←hf _ hd ho 1 h a hi hh (one_mul _),
      (mult_lc μ U hu huc hun χ hχ hb).self_of_nhds,one_mul]

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Filter Topology MeasureTheory ValuativeRel
variable {K : Type} [Field K] {N : ℕ}

namespace Bump

lemma scale_tvec {p : Mat K N} (hp : IsPar 1 p) (X : Mat K N) :
    tvec (p * tmat (tvec X)) = tvec (p * X) := by
  funext i
  simp only [tvec,Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : N ≤ j.val + i.val.2.val
  · simp [tmat,h,tvec]
  have hi := i.property
  rw [hp.2 _ _ (by omega),zero_mul,zero_mul]

lemma back {p : Mat K N} (hp : IsPar 1 p) (a : Var K N) :
    Var.scale p⁻¹ (Var.scale p a) = a := by
  simp only [Var.scale,scale_tvec hp.inv,← mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.1),one_mul,tvec_tmat]

variable [ValuativeRel K]
def P (K : Type) [Field K] [ValuativeRel K] (N : ℕ) : Subring (Mat K N) :=
  (valuation K).integer.matrix

def Y (K : Type) [Field K] [ValuativeRel K] (N : ℕ) : Set (UpIdx N → K) :=
  Set.univ.pi (fun _ => ((valuation K).integer : Set K))

def L (h : Mat K N) : Set (Var K N) :=
  ((fun X => tvec (h*X)) '' (P K N : Set (Mat K N))) ×ˢ Y K N

lemma scale_iff {p : Mat K N} (hp : IsPar 1 p) (h : Mat K N) (a : Var K N) :
    Var.scale p a ∈ L (p*h) ↔ a ∈ L h := by
  have ht {q : Mat K N} (hq : IsPar 1 q) (g : Mat K N) (z : Var K N) (hz : z ∈ L g) :
      Var.scale q z ∈ L (q*g) := by
    obtain ⟨⟨X,hX,hx⟩,hy⟩ := hz
    refine ⟨⟨X,hX,?_⟩,hy⟩
    change tvec (q*g*X) = tvec (q*tmat z.1)
    rw [← hx,scale_tvec hq,mul_assoc]
  refine ⟨fun ha => ?_,ht hp h a⟩
  have hu := ht hp.inv _ _ ha
  rwa [back hp,← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.1),one_mul] at hu

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

lemma integer_open : IsOpen ((valuation K).integer : Set K) := by
  let H := (valuation K).leAddSubgroup 1
  apply H.isOpen_of_mem_nhds
  refine (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mpr ⟨1,one_ne_zero,?_⟩
  exact fun x hx => (show valuation K x < 1 from hx).le

lemma P_open : IsOpen (P K N : Set (Mat K N)) :=
  (integer_open (K := K)).matrix

lemma P_compact : IsCompact (P K N : Set (Mat K N)) :=
  (IsNonarchimedeanLocalField.isCompact_closedBall K 1).matrix

lemma Y_compact : IsCompact (Y K N) :=
  isCompact_univ_pi (fun _ => IsNonarchimedeanLocalField.isCompact_closedBall K 1)

lemma L_compact (h : Mat K N) : IsCompact (L h) :=
  (P_compact.image (tvec_cont.comp (continuous_const.mul continuous_id))).prod Y_compact

lemma L_open (h : Mat K N) (hd : h.det ≠ 0) : IsOpen (L h) := by
  apply IsOpen.prod _ (isOpen_set_pi Set.finite_univ (fun _ _ => integer_open))
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨X,hX,rfl⟩
  let F := fun y => X + h⁻¹ * (tmat y - tmat (tvec (h*X)))
  have hc : Continuous F := continuous_const.add (continuous_const.mul (tmat_cont.sub continuous_const))
  have hx : F (tvec (h*X)) ∈ P K N := by simp [F]; exact hX
  filter_upwards [(hc.tendsto _).eventually (P_open.mem_nhds hx)] with y hy
  refine ⟨F y,hy,?_⟩
  simp only [F,mul_add,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mul]
  funext i
  simp [tvec,tmat,i.property]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma sub {h g : Mat K N} (hd : h.det ≠ 0) (hg : h⁻¹*g ∈ P K N) : L g ⊆ L h := by
  rintro a ⟨⟨X,hX,hx⟩,hy⟩
  refine ⟨⟨h⁻¹*g*X,(P K N).mul_mem hg hX,?_⟩,hy⟩
  dsimp only at hx ⊢
  rwa [← mul_assoc,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mul]

lemma L_lc (h : Mat K N) (hd : h.det ≠ 0) : ∀ᶠ g in 𝓝 h, L g = L h := by
  have ho : ContinuousAt Inv.inv h := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  have hc : h⁻¹*h ∈ (P K N : Set (Mat K N)) := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
    exact (P K N).one_mem
  have ha : ContinuousAt (fun g => h⁻¹*g) h := continuousAt_const.mul continuousAt_id
  have hb : ContinuousAt (fun g => g⁻¹*h) h := ho.mul continuousAt_const
  filter_upwards [ha.eventually (P_open.mem_nhds hc),hb.eventually (P_open.mem_nhds hc),
    continuous_id.matrix_det.continuousAt.eventually_ne hd] with g h1 h2 h3
  exact Set.Subset.antisymm (sub hd h1) (sub h3 h2)

def I (h : Mat K N) := (L h).indicator (fun _ => (1 : ℂ))

lemma I_lc (h : Mat K N) (hd : h.det ≠ 0) : IsLocallyConstant (I h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ L h
  · filter_upwards [(L_open h hd).mem_nhds hx] with y hy
    rw [I,Set.indicator_of_mem hx,Set.indicator_of_mem hy]
  filter_upwards [(L_compact h).isClosed.isOpen_compl.mem_nhds hx] with y hy
  rw [I,Set.indicator_of_notMem hx,Set.indicator_of_notMem hy]

lemma I_compact (h : Mat K N) : HasCompactSupport (I h) :=
  HasCompactSupport.intro (L_compact h) (fun _ hx => Set.indicator_of_notMem hx _)

lemma I_bound (D : Set (Mat K N)) (hD : IsCompact D) :
    ∃ C : Set (Var K N), IsCompact C ∧ ∀ h ∈ D, L h ⊆ C := by
  let g : Mat K N × Mat K N → TailIdx N → K := fun z => tvec (z.1*z.2)
  have hc : Continuous g := tvec_cont.comp (continuous_fst.mul continuous_snd)
  refine ⟨_,((hD.prod P_compact).image hc).prod Y_compact,?_⟩
  rintro h hh a ⟨⟨X,hX,hx⟩,hy⟩
  exact ⟨⟨(h,X),⟨hh,hX⟩,hx⟩,hy⟩

variable [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure (Var K N)) [ν.IsAddHaarMeasure]

def vol (h : Mat K N) : ℂ := ∫ a, I h a ∂ν

lemma vol_ne (h : Mat K N) (hd : h.det ≠ 0) : vol ν h ≠ 0 := by
  have hn : (L h).Nonempty := by
    refine ⟨(tvec (h*0),0),⟨0,(P K N).zero_mem,rfl⟩,?_⟩
    intro i hi
    exact (valuation K).integer.zero_mem
  have hr := ENNReal.toReal_pos ((L_open h hd).measure_pos ν hn).ne'
    (L_compact h).measure_lt_top.ne
  rw [vol,I,integral_indicator (L_open h hd).measurableSet,setIntegral_const,
    Complex.real_smul,mul_one]
  exact Complex.ofReal_ne_zero.mpr hr.ne'

end Bump

open Bump in
theorem bump {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U) (huc : IsCompact U)
    (hun : U.Nonempty) (N : ℕ) (ν : Measure (Var K N)) [ν.IsAddHaarMeasure] :
    ∃ b : Mat K N → Var K N → ℂ,
      (∀ h, h.det ≠ 0 → ∀ a, ∀ᶠ z in nhds (h,a), b z.1 z.2 = b h a) ∧
      (∀ h, h.det ≠ 0 → (∫ a, b h a ∂ν) = 1) ∧
      (∀ p : Mat K N, IsPar 1 p → ∀ h, h.det ≠ 0 → ∀ a,
        b (p*h) (Var.scale p a) = (modulus (absK μ U) p)⁻¹ * b h a) ∧
      (∀ D : Set (Mat K N), IsCompact D → (∀ h ∈ D,h.det ≠ 0) →
        ∃ A : Set (Var K N), IsCompact A ∧ ∀ h ∈ D, ∀ a, b h a ≠ 0 → a ∈ A) := by
  refine ⟨fun h a => (vol ν h)⁻¹ * I h a,?_,?_,?_,?_⟩
  · intro h hd a
    have h1 : Tendsto Prod.fst (𝓝 (h,a)) (𝓝 h) := continuous_fst.tendsto _
    have h2 : Tendsto Prod.snd (𝓝 (h,a)) (𝓝 a) := continuous_snd.tendsto _
    filter_upwards [h1.eventually (L_lc h hd),h2.eventually ((I_lc h hd).eventually_eq a)]
      with z hz hza
    have he : I z.1 = I h := by rw [I,I,hz]
    rw [vol,vol,he,hza]
  · intro h hd
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (vol_ne ν h hd)
  · intro p hp h hd a
    have hd' : (p*h).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hp.1 hd
    have hi (x : Var K N) : I (p*h) (Var.scale p x) = I h x := by
      by_cases hx : x ∈ L h
      · rw [I,I,Set.indicator_of_mem hx,Set.indicator_of_mem ((scale_iff hp h x).mpr hx)]
      rw [I,I,Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt (scale_iff hp h x).mp hx)]
    have he : vol ν h = (modulus (absK μ U) p)⁻¹ * vol ν (p*h) := by
      have ht := var_scale μ U hu huc hun ν p hp (I (p*h)) (I_lc _ hd') (I_compact _)
      simp_rw [hi] at ht
      exact ht
    have hc : (vol ν (p*h))⁻¹ = (modulus (absK μ U) p)⁻¹ * (vol ν h)⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq₀ (vol_ne ν h hd)).mpr
      rw [he,mul_left_comm,inv_mul_cancel₀ (vol_ne ν _ hd'),mul_one]
    dsimp only
    rw [hi,hc,mul_assoc]
  intro D hD _
  obtain ⟨C,hC,hs⟩ := I_bound D hD
  refine ⟨C,hC,?_⟩
  intro h hh a ha
  apply hs h hh
  by_contra hx
  exact ha (by dsimp only; rw [I,Set.indicator_of_notMem hx,mul_zero])

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Filter Topology MeasureTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K] [MeasurableSpace K]
  [BorelSpace K] {N : ℕ}
  (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
  (huc : IsCompact U) (hun : U.Nonempty)
include hu huc hun

theorem grid_twist_near (h : Mat K N) (hh : h.det ≠ 0) :
    ∀ᶠ x in 𝓝 h, twist (absK μ U) N x = twist (absK μ U) N h := by
  have ht : Tendsto (fun x : Mat K N => x.det/h.det) (𝓝 h) (𝓝 1) :=
    by simpa only [id_eq,div_self hh] using!
      (continuous_id.matrix_det.div_const h.det).tendsto h
  filter_upwards [ht.eventually (Osc64.abs_fix μ U hu huc hun),ht.eventually
    (eventually_ne_nhds one_ne_zero)] with x hx hne
  have he : absK μ U (x.det / h.det * h.det) = absK μ U (x.det / h.det) * absK μ U h.det :=
    Osc61.absK_mul μ U hu huc hun hne hh
  rw [div_mul_cancel₀ _ hh,show absK μ U (x.det / h.det) = 1 from hx,one_mul] at he
  unfold twist
  rw [he]

theorem grid_twist_prod (p h : Mat K N) (hp : p.det ≠ 0) (hh : h.det ≠ 0) :
    twist (absK μ U) N (p*h) = twist (absK μ U) N p * twist (absK μ U) N h := by
  have he : absK μ U (p.det * h.det) = absK μ U p.det * absK μ U h.det :=
    Osc61.absK_mul μ U hu huc hun hp hh
  have hr : 0 < absK μ U p.det := Osc61.absK_pos μ U hu huc hun hp
  unfold twist
  rw [Matrix.det_mul,he,Real.sqrt_mul hr.le,Complex.ofReal_mul,mul_zpow]

theorem grid_surj (χ : Fin N → K → ℂ) (hχ : Chars χ) (ψ : K → ℂ) (hψ : Char ψ)
    (ν : Measure (Var K N)) [ν.IsAddHaarMeasure] (hcl : ChartLocal K N)
    (hunq : GridUniq K N) (hs : GridSpec K N) (y : Mat K N → ℂ) (hy : induced (absK μ U) χ 1 y) :
    ∃ f ∈ GoodSpace (absK μ U) χ, ∀ h : Mat K N, h.det ≠ 0 →
      (∫ a, slice ψ f h a ∂ν) = twist (absK μ U) N h * y h := by
  obtain ⟨b,hl,hi,he,hb⟩ := bump μ U hu huc hun N ν
  let F (h : Mat K N) (a : Var K N) := rhythm ψ a * (twist (absK μ U) N h * y h * b h a)
  have hc : UniformSupp F := by
    intro D hD hd
    obtain ⟨A,hA,h⟩ := hb D hD hd
    exact ⟨A,hA,fun g hg a ha => h g hg a (fun hz => ha (by simp [F,hz]))⟩
  have hloc (h : Mat K N) (hh : h.det ≠ 0) (a) :
      ∀ᶠ z in nhds (h,a), F z.1 z.2 = F h a := by
    have h1 : Tendsto Prod.fst (𝓝 (h,a)) (𝓝 h) := continuous_fst.tendsto _
    have h2 : Tendsto Prod.snd (𝓝 (h,a)) (𝓝 a) := continuous_snd.tendsto _
    filter_upwards [hl h hh a,h1.eventually (hy.near h hh),
      h1.eventually (grid_twist_near μ U hu huc hun h hh),
      h2.eventually ((rhythm_lc hψ).eventually_eq a)] with z hz hy' ht hr
    unfold F
    rw [hz,hy',ht,hr]
  have hF (p : Mat K N) (hp : IsPar 1 p) (h : Mat K N) (hh : h.det ≠ 0) a
      (q : Mat K (N+N)) (hq : ∀ i : Fin N, block 2 q i = p i i) :
      F (p*h) (Var.scale p a) = multiplier (absK μ U) χ 2 q * F h a := by
    have hm : modulus (absK μ U) p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu huc hun (par_diag_ne hp i)).ne')
    have ht := mult_scale μ U hu huc hun χ hχ p hp q hq
    unfold F
    rw [show rhythm ψ (Var.scale p a) = rhythm ψ a by rfl,he p hp h hh a,
      hy.mult p h hp,grid_twist_prod μ U hu huc hun p h hp.1 hh,mul_mul_mul_comm
      (twist _ _ p) _ (multiplier _ _ 1 p) _,←ht]
    calc
      _ = (modulus (absK μ U) p * (modulus (absK μ U) p)⁻¹) *
            (multiplier (absK μ U) χ 2 q * (rhythm ψ a *
              (twist (absK μ U) N h * y h * b h a))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hm,one_mul]
  obtain ⟨f,hf,hf'⟩ := grid_extend μ U hu huc hun χ hχ hcl hunq hs F hc hloc hF
  refine ⟨f,hf,?_⟩
  intro h hh
  have hh' (a) : slice ψ f h a = twist (absK μ U) N h * y h * b h a := by
    rw [slice,hf' h hh a]
    unfold F
    rw [inv_mul_cancel_left₀ (show rhythm ψ a ≠ 0 from hψ.nz _)]
  simp_rw [hh']
  rw [integral_const_mul,hi h hh,mul_one]

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {N : ℕ}

lemma pv_rows_sum (f : Fin (N+N) → K) :
    ∑ k, f k = ∑ i, f (evenRow i) + ∑ i : Fin N, f (oddRow i.rev) := by
  let e : Fin (N+N) → Fin (N+N) := Fin.addCases evenRow (fun i => oddRow i.rev)
  have hs : Function.Surjective e := by
    intro k
    obtain ⟨i,rfl|rfl⟩ := pv_rows k
    · exact ⟨i.castAdd N,by simp [e]⟩
    exact ⟨i.rev.natAdd N,by simp only [e,Fin.addCases_right,Fin.rev_rev]⟩
  have hb : Function.Bijective e := ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective e hb) f,Fin.sum_univ_add]
  simp only [Equiv.ofBijective_apply,e,Fin.addCases_left,Fin.addCases_right]

def pvA (p : Mat K (N+N)) (r : Fin N → Fin (N+N)) : Mat K N :=
  Matrix.of fun i j => p (r i) (evenRow j)

def pvB (p : Mat K (N+N)) (r : Fin N → Fin (N+N)) : Mat K N :=
  Matrix.of fun i j => p (r i) (oddRow j.rev)

lemma pv_rows_left (p : Mat K (N+N)) (h T q : Mat K N) (r : Fin N → Fin (N+N))
    (i j : Fin N) : (p * chart h T q) (r i) (j.castAdd N) = (pvA p r * h) i j := by
  rw [Matrix.mul_apply,pv_rows_sum]
  simp [chart_ea,chart_oa,pvA,Matrix.mul_apply]

lemma pv_rows_right (p : Mat K (N+N)) (h T q : Mat K N) (r : Fin N → Fin (N+N))
    (i j : Fin N) : (p * chart h T q) (r i) (j.natAdd N) = ((pvA p r * T + pvB p r) * q) i j := by
  rw [Matrix.mul_apply,pv_rows_sum,Matrix.add_mul,Matrix.mul_assoc,Matrix.add_apply]
  simp only [chart_eb,chart_ob,Fin.rev_rev]
  rfl

lemma pv_diag {q v D : Mat K N} (hq : Uni N q) (hv : Uni N v) (he : v = D * q)
    (hd : ∀ i j : Fin N, i.val < j.val → D i j = 0) : D = 1 := by
  have ht (i j : Fin N) (h : j ≤ i) : D i j = v i j := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rw [he,Matrix.mul_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),hq.diag,mul_one]
      intro k _ hk
      by_cases hkj : k < j
      · rw [ih k hkj (le_trans hkj.le h),hv _ _ (by omega),ite_eq_right (by omega),zero_mul]
      rw [hq _ _ (by omega),ite_eq_right hk,mul_zero]
  ext i j
  rw [Matrix.one_apply]
  by_cases h : i.val < j.val
  · rw [hd i j h,ite_eq_right (by omega)]
  exact (ht i j (by omega)).trans (hv _ _ (by omega))

set_option maxHeartbeats 650000 in
theorem chart_uniq {h k T R q v : Mat K N} (hh : h.det ≠ 0) (hk : k.det ≠ 0)
    (_ht : TailShape T) (_hr : TailShape R) (hq : Uni N q) (hv : Uni N v)
    (p : Mat K (N+N)) (hp : IsPar 2 p) (he : chart k R v = p * chart h T q) :
    IsPar 1 (k*h⁻¹) ∧ v = q ∧ tvec R = tvec (k*h⁻¹*T) ∧
        ∀ i : Fin N, block 2 p i = (k*h⁻¹) i i := by
  let r : Fin N → Fin (N+N) := fun i => oddRow i.rev
  have ha : k * h⁻¹ = pvA p evenRow := by
    have ha' : k = pvA p evenRow * h := by
      ext i j
      rw [← chart_ea k R v i j,he,pv_rows_left]
    rw [ha',Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),Matrix.mul_one]
  have hc : pvA p r = 0 := by
    have hc' : pvA p r * h = 0 := by
      ext i j
      rw [← pv_rows_left p h T q r i j,← he]
      exact chart_oa _ _ _ _ _
    have hc'' := congrArg (· * h⁻¹) hc'
    rwa [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),Matrix.mul_one,Matrix.zero_mul] at hc''
  have hd : v = pvB p r * q := by
    ext i j
    have he' := pv_rows_right p h T q r i j
    rw [← he,hc,Matrix.zero_mul,zero_add] at he'
    simpa only [r,chart_ob,Fin.rev_rev] using he'
  have hd' : pvB p r = 1 := by
    apply pv_diag hq hv hd
    intro i j hij
    apply hp.2
    simp only [r,oddRow,Fin.val_rev]
    omega
  have hvq : v = q := by rwa [hd',Matrix.one_mul] at hd
  have ht : R = pvA p evenRow * T + pvB p evenRow := by
    have ht' : R * q = (pvA p evenRow * T + pvB p evenRow) * q := by
      ext i j
      rw [← pv_rows_right p h T q evenRow i j,← he,chart_eb,hvq]
    have ht'' := congrArg (· * q⁻¹) ht'
    rwa [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq.det),
      Matrix.mul_one,Matrix.mul_one] at ht''
  refine ⟨⟨?_,?_⟩,hvq,?_,?_⟩
  · rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv']
    exact mul_ne_zero hk (inv_ne_zero hh)
  · intro i j hij
    rw [ha]
    apply hp.2
    simp only [evenRow]
    omega
  · rw [ha,ht]
    funext ij
    obtain ⟨⟨i,j⟩,hij⟩ := ij
    change N ≤ i.val + j.val at hij
    change _ + pvB p evenRow i j = _
    rw [show pvB p evenRow i j = 0 by
      apply hp.2
      simp only [evenRow,oddRow,Fin.val_rev]
      omega,add_zero]
    rfl
  intro i
  have hc' : p (oddRow i) (evenRow i) = 0 := by
    have h' := congrArg (fun a : Mat K N => a i.rev i) hc
    simpa only [pvA,r,Matrix.of_apply,Fin.rev_rev,Matrix.zero_apply] using h'
  have hd'' : p (oddRow i) (oddRow i) = 1 := by
    have h' := congrArg (fun a : Mat K N => a i.rev i.rev) hd'
    simpa [pvB,r] using h'
  have he' : block 2 p i = p (evenRow i) (evenRow i) * p (oddRow i) (oddRow i)
        - p (evenRow i) (oddRow i) * p (oddRow i) (evenRow i) := by
    have hi : 2*i.val < N+N := by omega
    have hi' : 2*i.val+1 < N+N := by omega
    simp [block,get,evenRow,oddRow,Nat.mul_comm i.val 2,hi,hi']
  rw [he',hd'',hc',mul_zero,sub_zero,mul_one,ha]
  rfl

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix
variable {K : Type} [Field K] {N : ℕ}

lemma pv_base (h : Mat K N) (hh : h.det ≠ 0) (u : Fin N) :
    pivot (chart h 0 1) (u.natAdd N) = u.rev.val := by
  have hd := chart_base_det h hh
  apply le_antisymm
  · by_contra! hc
    have hp := (pv_iff hd (u.natAdd N) (u.rev.val+1)).mpr hc
    apply (pv_rank _ _ _).1.mp hp
    have hz : pvCol (chart h 0 1) (u.rev.val+1) (u.natAdd N) = 0 := by
      funext k
      obtain ⟨i,rfl|rfl⟩ := pv_rows k
      · simp only [pvCol,chart_eb]; simp
      simp only [pvCol,chart_ob,Matrix.one_apply,Pi.zero_apply]
      by_cases hi : i.rev = u
      · have he : i = u.rev := by rw [← hi,Fin.rev_rev]
        rw [he,ite_eq_right (by simp only [oddRow]; omega)]
      · simp [hi]
    rw [hz]
    exact Submodule.zero_mem _
  rw [← pv_iff hd, (pv_rank _ _ _).1]
  rintro ⟨x,hx⟩
  have he := congrFun hx (oddRow u.rev)
  have ht : 2*u.rev.val ≤ (oddRow u.rev).val := by simp [oddRow]
  rw [Matrix.mulVecLin_apply,masked_apply] at he
  simp only [pvCol,ht,↓reduceIte,chart_ob,Fin.rev_rev,
    Matrix.mulVec,dotProduct,Fin.sum_univ_add,chart_oa,Matrix.one_apply] at he
  simp only [ite_mul] at he
  simp [pvTrunc] at he

lemma chart_base_good (h : Mat K N) (hh : h.det ≠ 0) : GoodOrb N N (chart h 0 1) := by
  by_contra hb
  obtain ⟨i,j,hi,hij,hp⟩ := pv_bad (chart_base_det h hh) le_rfl (by omega) hb
  obtain ⟨a,ha⟩ : ∃ a : Fin N, i = a.natAdd N :=
    ⟨⟨i.val-N,by omega⟩,Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
  obtain ⟨b,hb⟩ : ∃ b : Fin N, j = b.natAdd N :=
    ⟨⟨j.val-N,by omega⟩,Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
  rw [ha,hb,pv_base _ hh,pv_base _ hh,Fin.val_rev,Fin.val_rev] at hp
  rw [ha,hb,Fin.val_natAdd,Fin.val_natAdd] at hij
  omega

theorem chart_good (h T q : Mat K N) (hh : h.det ≠ 0) (_ht : TailShape T) (hq : Uni N q) :
    (chart h T q).det ≠ 0 ∧ GoodOrb N N (chart h T q) := by
  obtain ⟨hu,he⟩ := chart_uniform h T q hh hq
  rw [he,Matrix.det_mul]
  refine ⟨mul_ne_zero (chart_base_det h hh) hu.det,rfl,?_⟩
  intro p j hj
  rw [profile_uni _ _ _ _ _ hu (by omega)]
  exact (chart_base_good h hh).2 p j hj

lemma chart_hdet {h T q : Mat K N} (hx : (chart h T q).det ≠ 0) : h.det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  let extv := fun u : Vec K N => Fin.addCases (motive := fun _ : Fin (N+N) => K) u (0 : Vec K N)
  have he : (chart h T q) *ᵥ extv v = (chart h T q) *ᵥ extv w := by
    funext k
    obtain ⟨i,rfl|rfl⟩ := pv_rows k
    · simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_add,chart_ea,chart_eb,extv,
        Fin.addCases_left,Fin.addCases_right]
      simpa [Matrix.mulVec,dotProduct] using congrFun hvw i
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_add,chart_oa,chart_ob,extv,
        Fin.addCases_left,Fin.addCases_right]
    simp
  have hh := (Matrix.mulVec_injective_iff_isUnit.mpr
    ((chart h T q).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hx))) he
  funext i
  simpa [extv] using congrFun hh (i.castAdd N)

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix Filter Topology
variable {K : Type} [Field K] {N : ℕ}

lemma pv_odd_ne (x : Mat K (N+N)) (h : GoodOrb N N x) (i : Fin N) (j : Fin (N+N))
    (hj : j.val = N+i.rev.val) (w : Vec K (N+N))
    (hs : ∀ k : Fin (N+N), k.val < 2*i.val → w k = 0)
    (hw : ∀ k : Fin (N+N), k.val ≤ j.val → (w ᵥ* x) k = if k.val = j.val then 1 else 0) :
    w (evenRow i) ≠ 0 ∨ w (oddRow i) ≠ 0 := by
  by_contra! hn
  have hz (k : Fin (N+N)) (hk : k.val < 2*(i.val+1)) : w k = 0 := by
    by_cases ht : k.val < 2*i.val
    · exact hs k ht
    have : k = evenRow i ∨ k = oddRow i := by simp only [evenRow,oddRow,Fin.ext_iff]; omega
    rcases this with rfl|rfl
    · exact hn.1
    · exact hn.2
  have hm : pvCol x (i.val+1) j ∈ (masked x (i.val+1) j.val).mulVecLin.range := by
    by_contra hh
    have ha := (pv_rank x (i.val+1) j).1.mpr hh
    rw [h.2 _ _ (by omega),h.2 _ _ (by omega)] at ha
    rw [Fin.val_rev] at hj
    omega
  obtain ⟨v,hv⟩ := hm
  have he : w ⬝ᵥ (x *ᵥ pvTrunc j.val v) = (w ᵥ* x) j := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : 2*(i.val+1) ≤ k.val
    · have he := congrFun hv k
      simp only [mulVecLin_apply,masked_apply,hk,pvCol,↓reduceIte] at he
      exact congrArg (w k * ·) he
    change w k * _ = w k * _
    rw [hz k (by omega),zero_mul,zero_mul]
  rw [dotProduct_mulVec,hw j le_rfl,ite_eq_left rfl,dotProduct,Finset.sum_eq_zero] at he
  · exact zero_ne_one he
  intro k _
  by_cases hk : k.val < j.val
  · rw [hw _ hk.le,ite_eq_right hk.ne,zero_mul]
  simp [pvTrunc,hk]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem odd_solve (g : Mat K (N+N)) (_hg : g.det ≠ 0) (h : GoodOrb N N g) (i : Fin N) :
    ∃ L : Mat K (N+N) → Vec K (N+N), ContinuousAt L g ∧ ∀ᶠ x in nhds g, x.det ≠ 0 →
      GoodOrb N N x → (∀ j : Fin (N+N), j.val < 2*i.val → L x j = 0) ∧
      (L x (evenRow i) ≠ 0 ∨ L x (oddRow i) ≠ 0) ∧
      ∀ j : Fin (N+N), j.val ≤ N+i.rev.val → (L x ᵥ* x) j = if j.val = N+i.rev.val then 1 else 0 := by
  let j := i.rev.natAdd N
  have hj : j.val = N+i.rev.val := rfl
  let B := fun x : Mat K (N+N) => (masked x i.val (j.val+1))ᵀ
  let e : Vec K (N+N) := Pi.single j 1
  obtain ⟨G,hG,hsG⟩ := local_solve (B g)
  let w := fun x => pvTail i.val (G (B x) e)
  have hB : Continuous B := (pv_cont i.val (j.val+1)).matrix_transpose
  have hw : ContinuousAt w g := by
    have ht : Continuous (pvTail (K := K) (n := N+N) i.val) := by
      apply continuous_pi
      intro l
      unfold pvTail
      split
      · exact continuous_apply _
      exact continuous_const
    exact ht.continuousAt.comp (f := fun x => G (B x) e) ((hG e).comp (f := fun x => (B x,e)) (hB.prodMk (continuous_const (y := e))).continuousAt)
  refine ⟨w,hw,?_⟩
  filter_upwards [hB.continuousAt.eventually hsG] with x hx
  intro _ hxg
  have hB' : profile x i.val j.val < profile x i.val (j.val+1) := by
    rw [hxg.2 _ _ (by omega),hxg.2 _ _ (by omega)]
    rw [Fin.val_rev] at hj
    omega
  have hBr : (B x).rank = (B g).rank := by
    unfold B
    rw [rank_transpose,rank_transpose]
    exact (hxg.2 _ _ (by omega)).trans (h.2 _ _ (by omega)).symm
  have hBx := hx hBr e (pv_dual x i.val j hB')
  have hwi (k : Fin (N+N)) (hk : k.val ≤ j.val) :
      (w x ᵥ* x) k = if k.val = j.val then 1 else 0 := by
    have he : (w x ᵥ* x) k = e k :=
      (masked_dual x i.val _ (G (B x) e) k (by omega)).symm.trans (congrFun hBx k)
    simpa [e,Pi.single_apply,Fin.ext_iff] using he
  have hwt (k : Fin (N+N)) (hk : k.val < 2*i.val) : w x k = 0 := by
    simp [w,pvTail,hk.not_ge]
  exact ⟨hwt,pv_odd_ne x hxg i j hj (w x) hwt hwi,hwi⟩

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix Filter Topology
variable {K : Type} [Field K] {N : ℕ}

private def picked (e : Fin N → Fin (N+N)) (L : Fin N → Vec K (N+N)) :
    Mat K (N+N) := Matrix.of fun i j =>
  let a : Fin N := ⟨i.val/2,by omega⟩
  if i.val % 2 = 0 then (if j = e a then 1 else 0) else L a j

private lemma picked_e (e : Fin N → Fin (N+N)) (L : Fin N → Vec K (N+N))
    (i : Fin N) (j : Fin (N+N)) :
    picked e L (evenRow i) j = if j = e i then 1 else 0 := by
  simp [picked,evenRow]

private lemma picked_o (e : Fin N → Fin (N+N)) (L : Fin N → Vec K (N+N))
    (i : Fin N) (j : Fin (N+N)) : picked e L (oddRow i) j = L i j := by
  have hdiv : (2*i.val+1)/2 = i.val := by omega
  simp [picked,oddRow,Nat.add_mod,hdiv]

private lemma picked_det (e : Fin N → Fin (N+N)) (L : Fin N → Vec K (N+N))
    (he : ∀ i, (e i = evenRow i ∧ L i (oddRow i) ≠ 0) ∨
      (e i = oddRow i ∧ L i (evenRow i) ≠ 0))
    (hL : ∀ i, ∀ j : Fin (N+N), j.val < 2*i.val → L i j = 0) :
    (picked e L).det ≠ 0 := by
  classical
  intro h
  obtain ⟨v,h0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hv0 (i : Fin N) : v (e i) = 0 := by
    have h' := congrFun hv (evenRow i)
    simpa [Matrix.mulVec,dotProduct,picked_e,ite_mul] using h'
  let S := Finset.univ.filter fun j => v j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h0
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image Fin.val hS
  have hvk := (Finset.mem_filter.mp hk).2
  obtain ⟨i,hi⟩ := pv_rows k
  have hki : k ≠ e i := fun heq => hvk (heq.symm ▸ hv0 i)
  have hne : L i k ≠ 0 := by
    rcases he i with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hi with rfl|rfl <;> first | exact hb | exact (hki ha.symm).elim
  have hrow := congrFun hv (oddRow i)
  simp only [Matrix.mulVec,dotProduct,picked_o,Pi.zero_apply] at hrow
  rw [Finset.sum_eq_single k] at hrow
  · exact mul_ne_zero hne hvk hrow
  · intro j _ hj
    by_cases hji : j.val < 2*i.val
    · rw [hL i j hji,zero_mul]
    by_cases hjv : v j = 0
    · rw [hjv,mul_zero]
    have hjk := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjv⟩)
    have hje : j ≠ e i := fun heq => hjv (heq.symm ▸ hv0 i)
    have := he i
    simp only [evenRow,oddRow,Fin.ext_iff] at hi this hki hje hj
    omega
  simp

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

lemma local_pick (g : Mat K (N+N)) (hg : g.det ≠ 0) (h : GoodOrb N N g) :
    ∃ P : Mat K (N+N) → Mat K (N+N), ContinuousAt P g ∧
      ∀ᶠ x in nhds g, x.det ≠ 0 → GoodOrb N N x → IsPar 2 (P x) ∧
        ∀ i : Fin N, ∀ j : Fin (N+N), j.val ≤ N+i.rev.val →
          (P x * x) (oddRow i) j = if j.val = N+i.rev.val then 1 else 0 := by
  classical
  choose L hc hev using odd_solve g hg h
  have ha := Filter.eventually_all.mpr hev
  have h0 (i : Fin N) := ha.self_of_nhds i hg h
  have hex (i : Fin N) : ∃ e, (e = evenRow i ∧ L i g (oddRow i) ≠ 0) ∨
      (e = oddRow i ∧ L i g (evenRow i) ≠ 0) := by
    rcases (h0 i).2.1 with hi|hi
    · exact ⟨_,Or.inr ⟨rfl,hi⟩⟩
    · exact ⟨_,Or.inl ⟨rfl,hi⟩⟩
  choose e he using hex
  let P := fun x => picked e (fun i => L i x)
  have hpc : Continuous (picked (K := K) e) := by
    apply continuous_matrix
    intro i j
    simp only [picked,Matrix.of_apply]
    split
    · exact continuous_const
    · exact (continuous_apply j).comp (continuous_apply _)

  have hP : ContinuousAt P g := hpc.continuousAt.comp
    (f := fun x i => L i x) (continuousAt_pi.mpr hc)
  have hdet : ContinuousAt (fun x => (P x).det) g :=
    (continuous_id.matrix_det).continuousAt.comp hP
  have hne : (P g).det ≠ 0 := picked_det e _ he (fun i => (h0 i).1)
  refine ⟨P,hP,?_⟩
  filter_upwards [ha,hdet.eventually_ne hne] with x hx hd
  intro hx' ho
  refine ⟨⟨hd,?_⟩,?_⟩
  · intro i j hij
    obtain ⟨k,rfl|rfl⟩ := pv_rows i
    · unfold P
      rw [picked_e,ite_eq_right]
      intro hj
      have := he k
      simp only [evenRow,oddRow,Fin.ext_iff] at hij hj this
      omega
    · unfold P
      rw [picked_o]
      exact (hx k hx' ho).1 j (by simp only [oddRow] at hij; omega)
  · intro i j hj
    have hrow := (hx i hx' ho).2.2 j hj
    simpa only [P,Matrix.mul_apply,picked_o,Matrix.vecMul,dotProduct] using hrow

private def cH (y : Mat K (N+N)) : Mat K N := y.submatrix evenRow (Fin.castAdd N)
private def cZ (y : Mat K (N+N)) : Mat K N := y.submatrix evenRow (Fin.natAdd N)
private def cQ (y : Mat K (N+N)) : Mat K N := y.submatrix (fun i => oddRow i.rev) (Fin.natAdd N)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma cQ_uni (y : Mat K (N+N))
    (hy : ∀ i : Fin N, ∀ j : Fin (N+N), j.val ≤ N+i.rev.val →
          y (oddRow i) j = if j.val = N+i.rev.val then 1 else 0) :
    Uni N (cQ y) := by
  intro i j h
  have h' := hy i.rev (j.natAdd N) (by simp only [Fin.val_natAdd,Fin.rev_rev]; omega)
  simp only [Fin.val_natAdd,Fin.rev_rev,Nat.add_right_inj,← Fin.ext_iff] at h'
  simpa only [cQ,Matrix.submatrix_apply,eq_comm] using h'

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma cHQ_eq (y : Mat K (N+N))
    (hy : ∀ i : Fin N, ∀ j : Fin (N+N), j.val ≤ N+i.rev.val →
          y (oddRow i) j = if j.val = N+i.rev.val then 1 else 0) :
    y = chart (cH y) (cZ y * (cQ y)⁻¹) (cQ y) := by
  ext i j
  obtain ⟨k,rfl|rfl⟩ := pv_rows i
  · induction j using Fin.addCases
    · rw [chart_ea]; rfl
    · rw [chart_eb,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
        (cQ_uni y hy).det),Matrix.mul_one]; rfl
  induction j using Fin.addCases with
  | left j =>
    rw [chart_oa,hy k _ (by simp only [Fin.val_castAdd]; omega),ite_eq_right]
    simp only [Fin.val_castAdd]; omega
  | right j => simp only [chart_ob,cQ,Matrix.submatrix_apply,Fin.rev_rev]

lemma local_untrimmed (g : Mat K (N+N)) (hg : g.det ≠ 0) (h : GoodOrb N N g) :
    ∃ (p : Mat K (N+N) → Mat K (N+N)) (h T q : Mat K (N+N) → Mat K N),
      ContinuousAt p g ∧ ContinuousAt h g ∧ ContinuousAt T g ∧ ContinuousAt q g ∧
      ∀ᶠ x in nhds g, x.det ≠ 0 → GoodOrb N N x →
        IsPar 2 (p x) ∧ (h x).det ≠ 0 ∧ Uni N (q x) ∧
        p x * x = chart (h x) (T x) (q x) := by
  obtain ⟨p,hp,hev⟩ := local_pick g hg h
  let y := fun x => p x * x
  have hy : ContinuousAt y g := hp.mul continuousAt_id
  have ch : Continuous (cH (K := K) (N := N)) :=
    continuous_matrix fun i j => continuous_id.matrix_elem _ _
  have cz : Continuous (cZ (K := K) (N := N)) :=
    continuous_matrix fun i j => continuous_id.matrix_elem _ _
  have cq : Continuous (cQ (K := K) (N := N)) :=
    continuous_matrix fun i j => continuous_id.matrix_elem _ _
  have hqi : ContinuousAt Inv.inv (cQ (y g)) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (cQ_uni _ (hev.self_of_nhds hg h).2).det
  refine ⟨p, cH ∘ y, fun x => cZ (y x) * (cQ (y x))⁻¹, cQ ∘ y, hp, ch.continuousAt.comp hy,
    (cz.continuousAt.comp hy).mul (hqi.comp (f := cQ ∘ y) (x := g) (cq.continuousAt.comp hy)),cq.continuousAt.comp hy,?_⟩
  filter_upwards [hev] with x hx
  intro hx' ho
  obtain ⟨hpx,hxy⟩ := hx hx' ho
  have he := cHQ_eq _ hxy
  refine ⟨hpx,?_,cQ_uni _ hxy,he⟩
  have hne : (p x * x).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hpx.1 hx'
  rw [he] at hne
  exact chart_hdet hne

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Matrix Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ}

lemma loc_chart_cont : Continuous
    (fun y : Mat K N × Mat K N × Mat K N => chart y.1 y.2.1 y.2.2) := by
  apply continuous_matrix
  intro i j
  obtain ⟨k,rfl|rfl⟩ := pv_rows i
  · induction j using Fin.addCases
    · simp only [chart_ea]
      exact continuous_fst.matrix_elem _ _
    · simp only [chart_eb]
      exact (continuous_snd.fst.mul continuous_snd.snd).matrix_elem _ _
  induction j using Fin.addCases
  · simp only [chart_oa]
    exact continuous_const
  · simp only [chart_ob]
    exact continuous_snd.snd.matrix_elem _ _

theorem chart_local (N : ℕ) : ChartLocal K N := by
  intro g hg h
  obtain ⟨p,H,T,q,_,hc,ht,hq,hev⟩ := local_untrimmed g hg h
  let y := fun x => chart (H x) (trim (T x)) (q x)
  have htrim : Continuous (trim (K := K) (N := N)) := by
    apply continuous_matrix
    intro i j
    simp only [trim,Matrix.of_apply]
    split
    · exact continuous_const
    · exact continuous_id.matrix_elem _ _
  have ht' : ContinuousAt (trim ∘ T) g := htrim.continuousAt.comp ht
  have hy : ContinuousAt y g := loc_chart_cont.continuousAt.comp
    (f := fun x => (H x,trim (T x),q x)) (hc.prodMk (ht'.prodMk hq))
  have hi : ContinuousAt Inv.inv g := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hg
  refine ⟨fun x => y x * x⁻¹, H, trim ∘ T, q, hy.mul hi, hc, ht', hq,?_⟩
  filter_upwards [hev] with x hx
  intro hx' ho
  obtain ⟨hp,hh,hq',he⟩ := hx hx' ho
  have hi' := isUnit_iff_ne_zero.mpr hx'
  refine ⟨?_,hh,?_,hq',?_⟩
  · obtain ⟨r,hr,_,hr'⟩ := chart_trim (H x) (T x) (q x)
    have he' : y x * x⁻¹ = r⁻¹ * p x := by
      rw [hr'] at he
      have hh' := congrArg (fun z => r⁻¹ * z * x⁻¹) he
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (r⁻¹ * p x) x,
        Matrix.mul_nonsing_inv _ hi',Matrix.mul_one,
        ← Matrix.mul_assoc r⁻¹ r,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr.1),
        Matrix.one_mul] at hh'
      exact hh'.symm
    rw [he']
    exact hr.inv.mul hp
  · intro i j hij
    simp [trim,hij]
  · rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hi',Matrix.mul_one]
    rfl

end Jac65
end
end


section
noncomputable section
namespace Jac65
open Filter Topology MeasureTheory
open scoped Classical
variable {K : Type} [Field K] {N : ℕ}

lemma grid_unique : GridUniq K N := by
  intro h k a b hh hk p hp he
  obtain ⟨hs,hq,ht,hb⟩ := chart_uniq hh hk (tmat_shape a.1) (tmat_shape b.1)
    (qmat_uni a.2) (qmat_uni b.2) p hp he
  refine ⟨hs,Prod.ext ?_ ?_,hb⟩
  · simpa only [tvec_tmat,Var.scale] using ht
  · simpa only [qvec_qmat,Var.scale] using congrArg qvec hq

lemma grid_spec : GridSpec K N := fun h hh a => chart_good h _ _ hh (tmat_shape a.1) (qmat_uni a.2)

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
  (huc : IsCompact U) (hun : U.Nonempty)
  (ψ : K → ℂ) (hψ : Char ψ) (χ : Fin N → K → ℂ) (hχ : Chars χ)
  (ν : Measure (Var K N)) [ν.IsAddHaarMeasure]

include hu huc hun
lemma twist_ne (g : Mat K N) (hg : g.det ≠ 0) : twist (absK μ U) N g ≠ 0 :=
  zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Osc61.absK_pos μ U hu huc hun hg)).ne')

include hχ hψ in
lemma slice_transform {f : Mat K (N+N) → ℂ}
    (hf : f ∈ GoodSpace (absK μ U) χ)
    (p h : Mat K N) (hp : IsPar 1 p) (hh : h.det ≠ 0) :
    (∫ a, slice ψ f (p*h) a ∂ν) =
    (twist (absK μ U) N p * multiplier (absK μ U) χ 1 p) *
      (∫ a, slice ψ f h a ∂ν) := by
  obtain ⟨q,_,hq,_⟩ := chart_scale h 0 1 p hp
  have hm : modulus (absK μ U) p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Osc61.absK_pos μ U hu huc hun (par_diag_ne hp i)).ne')
  have hs (a : Var K N) : slice ψ f (p*h) (Var.scale p a) =
      multiplier (absK μ U) χ 2 q * slice ψ f h a := by
    obtain ⟨q',hp',hq',he⟩ := chart_scale h (tmat a.1) (qmat a.2) p hp
    have heq : multiplier (absK μ U) χ 2 q' = multiplier (absK μ U) χ 2 q := by
      unfold multiplier; simp only [hq,hq']
    have ht : grid (p*h) (Var.scale p a) =
        chart (p*h) (tmat (tvec (p*tmat a.1))) (qmat a.2) := rfl
    rw [slice,ht,← chart_cut (Osc61.absK_one μ U hu huc hun) hχ hf.1,he,
      induced.mult hf.1 _ _ hp',heq,mul_left_comm]
    rfl
  have hn : (p*h).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hp.1 hh
  have hv := var_scale μ U hu huc hun ν p hp (slice ψ f (p*h))
    (slice_lc hψ grid_spec hf.1 _ hn)
    (slice_compact (chart_local _) grid_unique grid_spec hf _ hn)
  simp_rw [hs] at hv
  rw [integral_const_mul] at hv
  rw [← mult_scale μ U hu huc hun χ hχ p hp q hq,mul_assoc,hv,mul_inv_cancel_left₀ hm]

include hψ hχ in
theorem top_core : TopCore (absK μ U) ψ N χ := by
  let ν : Measure (Var K N) := Measure.addHaar
  let r := absK μ U
  have hr : r 1 = 1 := Osc61.absK_one μ U hu huc hun
  let D : GoodSpace r χ →ₗ[ℂ] (Mat K N → ℂ) :=
    LinearMap.pi fun h : Mat K N =>
      if hh : h.det ≠ 0 then
        (twist r N h)⁻¹ • sliceInt ν ψ hψ r χ (chart_local N) grid_unique grid_spec h hh
      else 0
  have d0 (f : GoodSpace r χ) (h : Mat K N) (hh : h.det = 0) : D f h = 0 := by
    simp [D,hh]
  have dh (f : GoodSpace r χ) (h : Mat K N) (hh : h.det ≠ 0) :
      D f h = (twist r N h)⁻¹ * (∫ a, slice ψ f.val h a ∂ν) := by
    simp only [D,LinearMap.pi_apply,dite_eq_left hh,LinearMap.smul_apply,smul_eq_mul]
    rfl
  have inter (g : Mat K N) (hg : g.det ≠ 0) (f : GoodSpace r χ) :
      D ⟨_,good_lift f.2 g hg⟩ = twist r N g • (fun x => D f (x*g)) := by
    funext h
    simp only [Pi.smul_apply,smul_eq_mul]
    by_cases hh : h.det = 0
    · rw [d0 _ _ hh,d0 _ _ (by rw [Matrix.det_mul,hh,zero_mul]),mul_zero]
    have he (a : Var K N) : slice ψ (fun x => f.val (x*lift N g)) h a =
        slice ψ f.val (h*g) a := by simp [slice,grid,chart_lift]
    rw [dh _ _ hh,dh _ _ (by rw [Matrix.det_mul];exact mul_ne_zero hh hg)]
    simp_rw [he]
    have ht : twist r N (h*g) = twist r N h * twist r N g :=
      grid_twist_prod μ U hu huc hun h g hh hg
    rw [ht,mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (twist_ne μ U hu huc hun g hg),one_mul]
  refine ⟨D,?_,?_,?_,inter⟩
  · intro f
    refine ⟨d0 f,?_,?_⟩
    · have ht : Tendsto (lift N) (𝓝 (1 : Mat K N)) (𝓝 (1 : Mat K (N+N))) := by
        have hl : Continuous (lift N (K := K) (m := N)) := by
          apply continuous_matrix
          intro i j
          simp only [lift,Matrix.of_apply]
          split_ifs <;> first | exact continuous_const | exact continuous_id.matrix_elem _ _
        simpa only [lift_one] using hl.tendsto (1 : Mat K N)
      have hn : ∀ᶠ u : Mat K N in 𝓝 1, u.det ≠ 0 :=
        (continuous_id.matrix_det.tendsto 1).eventually
          (eventually_ne_nhds (by simp))
      filter_upwards [ht.eventually f.2.1.2.1,hn,
        grid_twist_near μ U hu huc hun (1 : Mat K N) (by simp)] with u hu' hn' he x
      have hex : (⟨_,good_lift f.2 u hn'⟩ : GoodSpace r χ) = f :=
        Subtype.ext (funext hu')
      have ha := congrFun (inter u hn' f) x
      rw [hex,Pi.smul_apply,show twist r N u = 1 from he.trans (by simp [twist,hr,r])] at ha
      simpa using ha.symm
    intro p h hp ht
    change D f (p*h) = multiplier r χ 1 p * D f h
    by_cases hh : h.det = 0
    · rw [d0 _ _ (by rw [Matrix.det_mul,hh,mul_zero]),d0 _ _ hh,mul_zero]
    rw [dh _ _ (by rw [Matrix.det_mul]; exact mul_ne_zero hp hh),dh _ _ hh,
      slice_transform μ U hu huc hun ψ hψ χ hχ ν f.2 _ _ ⟨hp,ht⟩ hh,
      grid_twist_prod μ U hu huc hun p h hp hh,mul_inv_rev]
    rw [mul_assoc (twist _ _ p),mul_assoc,inv_mul_cancel_left₀ (twist_ne μ U hu huc hun p hp)]
    exact mul_left_comm ..
  · intro y hy
    obtain ⟨f,hf,h⟩ := grid_surj μ U hu huc hun χ hχ ψ hψ ν (chart_local N)
      grid_unique grid_spec y hy
    refine ⟨⟨f,hf⟩,?_⟩
    funext p
    by_cases hp : p.det = 0
    · exact (d0 _ p hp).trans (hy.1 _ hp).symm
    rw [dh _ _ hp,h p hp,inv_mul_cancel_left₀ (twist_ne μ U hu huc hun p hp)]
  intro f
  constructor
  · intro hz
    apply top_kernel ν (chart_local N) grid_unique grid_spec hψ hr hχ f.2
    intro h hh
    exact (mul_eq_zero.mp ((dh f h hh).symm.trans (congrFun hz h))).resolve_left
      (inv_ne_zero (twist_ne μ U hu huc hun h hh))
  intro hf
  funext h
  by_cases hh : h.det = 0
  · exact d0 _ _ hh
  rw [dh _ _ hh,slice_zero ν (chart_local N) grid_unique grid_spec hψ hr hχ f.2 h hh hf,mul_zero]
  rfl

theorem top_derivative (ψ : K → ℂ) (hψ : Char ψ) (N : ℕ) (hN : 2 ≤ N)
    (χ : Fin N → K → ℂ) (hχ : Chars χ) : TopDerivative (absK μ U) ψ N χ :=
  top_of_core hψ (Osc61.absK_one μ U hu huc hun) hχ
    (top_core μ U hu huc hun ψ hψ χ hχ)
end Jac65
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}


theorem cell_hit (j : Fin (n+1)) (H : Mat K n) (t : Fiber K j) :
    cell j H t j = Fin.snoc (fun _ => (0:K)) 1 := by funext l; simp [cell]

theorem cell_miss (j : Fin (n+1)) (H : Mat K n) (t : Fiber K j) (i : Fin n) :
    cell j H t (j.succAbove i) =
      Fin.snoc (H i) (if h : j.val ≤ i.val then t ⟨i,h⟩ else 0) := by funext l; simp [cell]

theorem cell_tor (j : Fin (n+1)) (H : Mat K n) (a : K) (t : Fiber K j) :
    cell j H t * tor n a =
    (Matrix.diagonal (fun i => if i = j then a else 1)) * cell j H (a • t) := by
  ext i l
  rw [tor,Matrix.mul_diagonal,Matrix.diagonal_mul]
  induction i using Fin.succAboveCases j with
  | x => cases l using Fin.lastCases <;> simp [cell_hit]
  | p i =>
    cases l using Fin.lastCases <;> simp [cell_miss]
    split <;> simp [mul_comm]

theorem cell_right (j : Fin (n+1)) (H g : Mat K n) (t : Fiber K j) :
    cell j (H*g) t = cell j H t * (lift 1 g) := by
  ext i l
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  induction i using Fin.succAboveCases j with
  | x => cases l using Fin.lastCases <;> simp [cell_hit,lift,ne_of_gt (Fin.castSucc_lt_last _)]
  | p i => cases l using Fin.lastCases <;> simp [cell_miss,lift,Matrix.mul_apply,ne_of_gt (Fin.castSucc_lt_last _)]

theorem tor_det (n : ℕ) (a : K) : (tor n a).det = a := by
  simp [tor,Matrix.det_diagonal,Fin.prod_univ_castSucc]

theorem tor_mul (n : ℕ) (a b : K) : tor n a * tor n b = tor n (a*b) := by
  rw [tor,tor,tor,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp

theorem unip_det (v : Vec K n) : (unip v).det = 1 := by
  have h : (unip v).BlockTriangular id := by
    intro i j h
    change j.val < i.val at h
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Fin.val_last,Fin.val_castSucc] at h <;>
      simp [unip,Matrix.one_apply,Fin.ext_iff] <;> omega
  rw [Matrix.det_of_isUpperTriangular h]
  apply Finset.prod_eq_one
  intro i _
  cases i using Fin.lastCases <;> simp [unip]

theorem tor_unip (a : K) (ha : a ≠ 0) (v : Vec K n) :
    tor n a * unip v = unip (a⁻¹ • v) * tor n a := by
  ext i j
  rw [tor,Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [unip]
  rw [mul_comm,←mul_assoc,mul_inv_cancel₀ ha,one_mul]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
variable {K : Type} [Field K] {n : ℕ}

theorem cell_det (j : Fin (n+1)) (H : Mat K n) (t : Fiber K j) :
    (cell j H t).det ≠ 0 ↔ H.det ≠ 0 := by
  have hm : (cell j H t).submatrix j.succAbove Fin.castSucc = H := by
    ext i k
    simp [Matrix.submatrix_apply,cell_miss]
  rw [Matrix.det_succ_row _ j,Fin.sum_univ_castSucc]
  simp [cell_hit,hm]

def aug (j : Fin (n+1)) (p : Mat K n) (d : Vec K n) : Mat K (n+1) :=
  Matrix.of (j.insertNth (j.insertNth 1 (fun _ => 0)) (fun i => j.insertNth (d i) (p i)))

theorem aug_par (j : Fin (n+1)) (p : Mat K n) (d : Vec K n) (hp : IsPar 1 p)
    (hd : ∀ i, j.val ≤ i.val → d i = 0) :
    IsPar 1 (aug j p d) ∧
      ∀ i, aug j p d i i = (j.insertNth 1 (fun k => p k k) : Fin (n+1) → K) i := by
  have hdg (i : Fin (n+1)) : aug j p d i i = (j.insertNth 1 (fun k => p k k) : Fin (n+1) → K) i := by
    induction i using Fin.succAboveCases j <;> simp [aug]
  have ht : (aug j p d).IsUpperTriangular := by
    intro i k h
    change k < i at h
    induction i using Fin.succAboveCases j with
    | x =>
      induction k using Fin.succAboveCases j
      · exact False.elim (lt_irrefl _ h)
      · simp [aug]
    | p i =>
      induction k using Fin.succAboveCases j with
      | x =>
        have hn : ¬j.succAbove i < j := not_lt.mpr h.le
        rw [Fin.succAbove_lt_iff] at hn
        simp [aug,hd i (show j ≤ i.castSucc from le_of_not_gt hn)]
      | p k =>
        simp [aug,hp.2 i k (by simpa using Fin.succAbove_lt_succAbove_iff.mp h)]
  refine ⟨⟨?_,fun i k h => ht (show k < i from by simpa using h)⟩,hdg⟩
  have hpt : p.IsUpperTriangular := fun i k h => hp.2 _ _ (by simpa using (show k < i from h))
  rw [Matrix.det_of_isUpperTriangular ht,Fin.prod_univ_succAbove _ j]
  simpa only [hdg,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,one_mul,
    ← Matrix.det_of_isUpperTriangular hpt] using hp.1

theorem cell_left (j : Fin (n+1)) (p : Mat K n) (hp : IsPar 1 p) (H : Mat K n)
    (t : Fiber K j) :
    ∃ b : Mat K (n+1), IsPar 1 b ∧ (∀ i, b i i = (j.insertNth 1 (fun k => p k k) : Fin (n+1) → K) i) ∧
      cell j (p*H) ((p.submatrix (fun i : Tail j => i.val) (fun i => i.val)).mulVec t) =
        b * cell j H t := by
  let w (k : Fin n) := if h : j.val ≤ k.val then t ⟨k,h⟩ else 0
  let d (i : Fin n) := if j.val ≤ i.val then 0 else -(∑ k, p i k * w k)
  obtain ⟨h1,h2⟩ := aug_par j p d hp (fun i hi => by simp [d,hi])
  refine ⟨_,h1,h2,?_⟩
  ext i k
  rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ j]
  induction i using Fin.succAboveCases j with
  | x => simp [cell_hit,aug]
  | p i =>
    cases k using Fin.lastCases with
    | cast k => simp [cell_hit,cell_miss,aug,Matrix.mul_apply]
    | last =>
      simp only [cell_miss,cell_hit,Fin.snoc_last,aug,Matrix.of_apply,Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove,mul_one]
      change _ = d i + ∑ k, p i k * w k
      by_cases hi : j.val ≤ i.val
      · rw [dite_eq_left hi,show d i = 0 by simp [d,hi],zero_add]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin n => j.val ≤ k.val)]
        have hz : (∑ k : {k : Fin n // ¬j.val ≤ k.val}, p i k.val * w k.val) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [w,k.property]
        rw [hz,add_zero]
        simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply]
        apply Finset.sum_congr rfl
        intro a _
        simp [w,a.property]
      · rw [dite_eq_right hi]
        simp [d,hi]

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}


variable [TopologicalSpace K] [MeasurableSpace K]
  {μ : Measure K} {r : K → ℝ} {χ : Fin (n+1) → K → ℂ}

structure Layers (μ : Measure K) (r : K → ℝ) (χ : Fin (n+1) → K → ℂ) : Prop where
  zero : stage r χ 0 = ⊥
  move : ∀ (j : Fin (n+1)) (f : F K (n+1)), f ∈ stage r χ (j.val+1) →
    ∀ a : K, a ≠ 0 → rt (tor n a) f - wt r n (χ j) a • f ∈ stage r χ j.val ⊔ udiff r χ
  ker : ∀ (j : Fin (n+1)) (f g : F K (n+1)),
    f ∈ stage r χ (j.val+1) → g ∈ stage r χ (j.val+1) →
    integral μ r j f = integral μ r j g → f - g ∈ stage r χ j.val ⊔ udiff r χ
  im : ∀ (j : Fin (n+1)) (f : F K (n+1)), f ∈ stage r χ (j.val+1) →
    integral μ r j f ∈ space r (χ ∘ j.succAbove)
  next : ∀ (j k : Fin (n+1)), j.val+1 = k.val → (∀ a, a ≠ 0 → χ j a = χ k a) →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (f : F K (n+1)), f ∈ stage r χ (k.val+1) →
      ∃ g ∈ stage r χ (j.val+1), g ∈ udiff r χ ⊔ tdiff r χ (χ j) ∧
        integral μ r j g = c • integral μ r k f

abbrev ClosedSurj (μ : Measure K) (r : K → ℝ) (χ : Fin (n+1) → K → ℂ)
    (A : Submodule ℂ (F K (n+1))) :=
  ∀ φ ∈ space r (χ ∘ (Fin.last n).succAbove), ∃ f ∈ A, integral μ r (Fin.last n) f = φ

omit [MeasurableSpace K] in
lemma space_congr {ψ ψ' : Fin N → K → ℂ} (r : K → ℝ)
    (h : ∀ i a, a ≠ 0 → ψ i a = ψ' i a) : space r ψ = space r ψ' := by
  have hm (g : Mat K N) (hg : IsPar 1 g) :
      multiplier r ψ 1 g = multiplier r ψ' 1 g :=
    Finset.prod_congr rfl (fun i _ => by
      rw [h i _ (block_ne (.inl ⟨rfl,rfl⟩) hg i)])
  ext f
  constructor
  · intro hf
    refine ⟨hf.1,hf.2.1,?_⟩
    intro g x hg hu
    exact ((show induced r ψ 1 f from hf).mult g x ⟨hg,hu⟩).trans
      (congrArg (· * f x) (hm g ⟨hg,hu⟩))
  · intro hf
    refine ⟨hf.1,hf.2.1,?_⟩
    intro g x hg hu
    exact ((show induced r ψ' 1 f from hf).mult g x ⟨hg,hu⟩).trans
      (congrArg (· * f x) (hm g ⟨hg,hu⟩).symm)

omit [MeasurableSpace K] in
lemma stage_top (r : K → ℝ) (χ : Fin (n+1) → K → ℂ) : stage r χ (n+1) = space r χ :=
  le_antisymm (fun _ hf => hf.1) (fun _ hf => ⟨hf,fun j hj => by omega⟩)

omit [MeasurableSpace K] in
lemma tdiff_congr {η ρ : K → ℂ} (r : K → ℝ) (χ : Fin (n+1) → K → ℂ)
    (h : ∀ a, a ≠ 0 → η a = ρ a) : tdiff r χ η = tdiff r χ ρ := by
  unfold tdiff
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun a => and_congr_right fun ha => by rw [wt,wt,h a ha]

omit [MeasurableSpace K] in
lemma omit_eq {η : K → ℂ} (r : K → ℝ) (j : Fin (n+1))
    (ht : ∀ k : Fin (n+1), j ≤ k → ∀ a, a ≠ 0 → χ k a = η a) :
    space r (χ ∘ j.succAbove) = space r (χ ∘ (Fin.last n).succAbove) := by
  apply space_congr
  intro i a ha
  simp only [Function.comp_apply,Fin.succAbove,ite_eq_left (Fin.castSucc_lt_last i)]
  split
  · rfl
  · rename_i hx
    exact (ht _ ((le_of_not_gt hx).trans (Fin.castSucc_le_succ i)) _ ha).trans
      (ht _ (le_of_not_gt hx) _ ha).symm


lemma tail_lift (HL : Layers μ r χ) {A : Submodule ℂ (F K (n+1))}
    (hA : A ≤ space r χ) (hs : ClosedSurj μ r χ A) (η : K → ℂ)
    (j : Fin (n+1)) (ht : ∀ k : Fin (n+1), j ≤ k → ∀ a, a ≠ 0 → χ k a = η a)
    (φ : F K n) (hφ : φ ∈ space r (χ ∘ (Fin.last n).succAbove)) :
    ∃ g ∈ stage r χ (j.val+1), g ∈ A ⊔ udiff r χ ⊔ tdiff r χ η ∧ integral μ r j g = φ := by
  by_cases he : j = Fin.last n
  · subst j
    obtain ⟨f,hf,hg⟩ := hs φ hφ
    exact ⟨f,by simpa only [Fin.val_last,stage_top] using hA hf,
      (le_sup_left.trans le_sup_left : A ≤ A ⊔ udiff r χ ⊔ tdiff r χ η) hf,hg⟩
  have hj : j.val < n := by simp only [Fin.ext_iff,Fin.val_last] at he; omega
  let k : Fin (n+1) := ⟨j.val+1,by omega⟩
  have hjk : j ≤ k := Nat.le_succ _
  obtain ⟨c,hc,H⟩ := HL.next j k rfl (fun a ha =>
    (ht j le_rfl a ha).trans (ht k hjk a ha).symm)
  obtain ⟨f,hf,_,heq⟩ := tail_lift HL hA hs η k
    (fun i hi => ht i (hjk.trans hi)) (c⁻¹ • φ) (Submodule.smul_mem _ _ hφ)
  obtain ⟨g,hg,hg',hg''⟩ := H f hf
  rw [tdiff_congr r χ (ht j le_rfl)] at hg'
  exact ⟨g,hg,(sup_le_sup_right (le_sup_right : udiff r χ ≤ A ⊔ udiff r χ) _) hg',
    by rw [hg'',heq,smul_inv_smul₀ hc]⟩
termination_by n - j.val
decreasing_by omega

lemma tail_full (HL : Layers μ r χ) (hr : ∀ a, a ≠ 0 → 0 < r a)
    {A : Submodule ℂ (F K (n+1))} (hA : A ≤ space r χ) (hs : ClosedSurj μ r χ A)
    (η : K → ℂ) (ht : ∀ j k : Fin (n+1), j ≤ k → (∀ a, a ≠ 0 → χ j a = η a) →
        ∀ a, a ≠ 0 → χ k a = η a) :
    space r χ ≤ A ⊔ udiff r χ ⊔ tdiff r χ η := by
  let M := A ⊔ udiff r χ ⊔ tdiff r χ η
  have hu : udiff r χ ≤ M := le_sup_right.trans le_sup_left
  have HH (m : ℕ) (hm : m ≤ n+1) : stage r χ m ≤ M := by
    induction m with
    | zero => rw [HL.zero]; exact bot_le
    | succ m ih =>
      let j : Fin (n+1) := ⟨m,hm⟩
      have hL : stage r χ j.val ⊔ udiff r χ ≤ M := sup_le (ih (by omega)) hu
      intro f hf
      by_cases he : ∀ a, a ≠ 0 → χ j a = η a
      · have hφ := HL.im j f hf
        rw [omit_eq r j (fun k hk => ht j k hk he)] at hφ
        obtain ⟨g,hg,hgm,heq⟩ := tail_lift HL hA hs η j (fun k hk => ht j k hk he) _ hφ
        simpa only [sub_add_cancel] using M.add_mem (hL (HL.ker j f g hf hg heq.symm)) hgm
      push Not at he
      obtain ⟨a,ha,he⟩ := he
      have ht' : rt (tor n a) f - wt r n η a • f ∈ M :=
        (le_sup_right : tdiff r χ η ≤ M) (Submodule.subset_span ⟨a,ha,f,hf.1,rfl⟩)
      have hsub := M.sub_mem ht' (hL (HL.move j f hf a ha))
      rw [sub_sub_sub_cancel_left, ← sub_smul] at hsub
      have hw : wt r n (χ j) a - wt r n η a ≠ 0 :=
        sub_ne_zero.mpr (fun h => he (mul_right_cancel₀
          (zpow_ne_zero (-(n:ℤ)) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hr a ha)).ne')) h))
      simpa only [inv_smul_smul₀ hw] using M.smul_mem (wt r n (χ j) a - wt r n η a)⁻¹ hsub
  rw [← stage_top]
  exact HH _ le_rfl

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}

open ValuativeRel

abbrev Orbit (K : Type) [Field K] (n : ℕ) :=
  ∀ g : Mat K (n+1), g.det ≠ 0 →
    ∃ (j : Fin (n+1)) (H : Mat K n) (t : Fiber K j) (b : Mat K (n+1)),
      H.det ≠ 0 ∧ IsPar 1 b ∧ g = b * cell j H t ∧
      (∀ i : Fin (n+1), i < j → g⁻¹ (Fin.last n) i = 0) ∧ g⁻¹ (Fin.last n) j ≠ 0

def adjust (i : Fin n) (s : K) (H : Mat K n) : Mat K (n+1) :=
  1 + Matrix.of fun a b => if a = Fin.last n then -s * (Fin.snoc (H i) (0:K) : Fin (n+1) → K) b else 0

lemma adjust_row (g : Mat K (n+1)) (l : Fin (n+1)) (i : Fin n)
    (H : Mat K n) (s : K) (hs : s ≠ 0) (h : g l = Fin.snoc (H i) s) :
    ∀ k : Fin n, (g * adjust i s⁻¹ H) l k.castSucc = 0 := by
  intro k
  rw [adjust,mul_add,mul_one]
  simp [Matrix.mul_apply,h,←mul_assoc,hs]

variable [TopologicalSpace K] {r : K → ℝ} {χ : Fin (n+1) → K → ℂ}
    {f : F K (n+1)} {m : ℕ}

lemma stage_vanish (ho : Orbit K n) (hf : f ∈ stage r χ m) (g : Mat K (n+1))
    (l : Fin (n+1)) (hl : m ≤ l.val) (h : ∀ k : Fin n, g l k.castSucc = 0) :
    f g = 0 := by
  by_cases hg : g.det = 0
  · exact hf.1.1 g hg
  obtain ⟨j,H,t,b,hH,hb,he,_,hn⟩ := ho g hg
  have hh (u : Fin (n+1)) : g l (Fin.last n) * g⁻¹ (Fin.last n) u = if l = u then 1 else 0 := by
    have hv := congrArg (fun x : Mat K (n+1) => x l u)
      (Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hg))
    simpa [Matrix.mul_apply, Fin.sum_univ_castSucc, h, Matrix.one_apply] using hv
  have hne := left_ne_zero_of_mul_eq_one (show _ = (1:K) by simpa using hh l)
  have hlj : l = j := by
    by_contra hlj
    exact mul_ne_zero hne hn ((hh j).trans (ite_eq_right hlj))
  rw [hlj] at hl
  rw [he,(show induced r χ 1 f from hf.1).mult _ _ hb,hf.2 j hl H hH t,mul_zero]

variable [ValuativeRel K] [IsNonarchimedeanLocalField K]

lemma adjust_fix (hf : f ∈ space r χ) (D : Set (Mat K n)) (hc : IsCompact D) :
    ∀ᶠ s in 𝓝 (0:K), ∀ (i : Fin n), ∀ H ∈ D, ∀ g, f (g * adjust i s H) = f g := by
  apply eventually_all.mpr
  intro i
  apply hc.eventually_forall_of_forall_eventually
  intro H _
  have ht : Continuous (fun p : K × Mat K n => adjust i p.1 p.2) := by
    unfold adjust
    apply continuous_const.add
    apply continuous_matrix
    intro x y
    cases y using Fin.lastCases <;> simp only [Matrix.of_apply,Fin.snoc_castSucc,Fin.snoc_last]
    all_goals split_ifs <;> first | exact continuous_const | fun_prop
  have hz : adjust i (0:K) H = 1 := by ext a b; simp [adjust]
  exact (show Tendsto (fun p : K × Mat K n => adjust i p.1 p.2) (𝓝 (0,H)) (𝓝 1)
    from hz ▸ ht.tendsto (0,H)).eventually hf.2.1

lemma uniform_vanish (ho : Orbit K n) (hf : f ∈ stage r χ m)
    (D : Set (Mat K n)) (hc : IsCompact D) :
    ∃ C : Set K, IsCompact C ∧ ∀ H ∈ D, ∀ (j : Fin (n+1)) (t : Fiber K j) (i : Tail j),
    m ≤ i.val.val+1 → t i ∉ C → f (cell j H t) = 0 := by
  obtain ⟨z,_,hz⟩ := (IsValuativeTopology.hasBasis_nhds_zero K).mem_iff.mp (adjust_fix hf.1 D hc)
  refine ⟨_,IsNonarchimedeanLocalField.isCompact_closedBall K z.val⁻¹,?_⟩
  intro H hH j t i hi hs
  have hs' : z.val⁻¹ < valuation K (t i) := lt_of_not_ge hs
  have hpos := lt_trans (inv_pos.mpr (Units.zero_lt z)) hs'
  have hne : t i ≠ 0 := fun e => by rw [e,map_zero] at hpos; exact lt_irrefl _ hpos
  have ha : valuation K (t i)⁻¹ < z.val := by
    rw [map_inv₀]
    exact (inv_lt_comm₀ hpos (Units.zero_lt z)).mpr hs'
  rw [← hz ha i.val H hH]
  apply stage_vanish ho hf _ (j.succAbove i.val)
  · rw [Fin.succAbove_of_le_castSucc j _ (show j ≤ i.val.castSucc from i.property)]
    exact hi
  apply adjust_row _ _ _ _ _ hne
  rw [cell_miss,dite_eq_left i.property]

lemma layer_support (ho : Orbit K n) (j : Fin (n+1)) (hf : f ∈ stage r χ (j.val+1)) (H : Mat K n) :
    HasCompactSupport (fun t => f (cell j H t)) := by
  obtain ⟨C,hc,hh⟩ := uniform_vanish ho hf _ (isCompact_singleton (x := H))
  apply HasCompactSupport.intro (isCompact_univ_pi (fun _ : Tail j => hc))
  intro t ht
  simp only [Set.mem_pi,Set.mem_univ,true_implies] at ht
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  exact hh H rfl j t i (Nat.succ_le_succ i.property) hi


end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped Classical Topology
variable {K : Type} [Field K] {n N : ℕ}


variable {j k : Fin (n+1)}

def pivot (h : j.val+1=k.val) : Fin n := ⟨j.val,by omega⟩

def first (h : j.val+1=k.val) : Tail j := ⟨pivot h,le_rfl⟩

def rest (h : j.val+1=k.val) (i : Tail k) : Tail j :=
  ⟨i.val,by have := i.property; omega⟩

lemma split_ex (h : j.val+1=k.val) (i : Tail j) :
    i = first h ∨ ∃ w, i = rest h w := by
  by_cases he : i.val.val = j.val
  · exact Or.inl (Subtype.ext (Fin.ext he))
  exact Or.inr ⟨⟨i.val,by have := i.property; omega⟩,rfl⟩

def splitIdx (h : j.val+1=k.val) : Unit ⊕ Tail k ≃ Tail j :=
  Equiv.ofBijective (Sum.elim (fun _ => first h) (rest h)) (by
    constructor
    · rintro (u|i) (v|l) he
      · rfl
      · have hw := congrArg (fun z : Tail j => z.val.val) he
        change j.val = l.val.val at hw
        have := l.property
        omega
      · have hw := congrArg (fun z : Tail j => z.val.val) he
        change i.val.val = j.val at hw
        have := i.property
        omega
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun i : Tail j => i.val) he))
    intro i
    rcases split_ex h i with rfl|⟨w,rfl⟩
    · exact ⟨Sum.inl (), rfl⟩
    · exact ⟨Sum.inr w, rfl⟩)

def join (h : j.val+1=k.val) (s : K) (t : Fiber K k) : Fiber K j :=
  Equiv.piCongrLeft (fun _ => K) (splitIdx h) (Sum.elim (fun _ => s) t)

omit [Field K] in
lemma join_first (h : j.val+1=k.val) (s : K) (t : Fiber K k) : join h s t (first h) = s :=
  Equiv.piCongrLeft_apply_apply (fun _ => K) (splitIdx h)
    (Sum.elim (fun _ => s) t) (Sum.inl ())

omit [Field K] in
lemma join_rest (h : j.val+1=k.val) (s : K) (t : Fiber K k) (i : Tail k) :
    join h s t (rest h i) = t i :=
  Equiv.piCongrLeft_apply_apply (fun _ => K) (splitIdx h)
    (Sum.elim (fun _ => s) t) (Sum.inr i)

lemma join_add (h : j.val+1=k.val) (s : K) (t : Fiber K k) (w : Fiber K j) :
    join h s t + w = join h (s+w (first h)) (t + w ∘ rest h) := by
  funext i
  rcases split_ex h i with rfl|⟨i,rfl⟩
  · simp [join_first]
  · simp [join_rest]

lemma join_smul (h : j.val+1=k.val) (s a : K) (t : Fiber K k) :
    a • join h s t = join h (a*s) (a • t) := by
  funext i
  rcases split_ex h i with rfl|⟨i,rfl⟩
  · simp [join_first]
  · simp [join_rest]

omit [Field K] in
lemma join_cont [TopologicalSpace K] (h : j.val+1=k.val) :
    Continuous (fun p : K × Fiber K k => join h p.1 p.2) := by
  apply continuous_pi
  intro i
  rcases split_ex h i with rfl|⟨i,rfl⟩
  · simp only [join_first]; exact continuous_fst
  · simp only [join_rest]; exact (continuous_apply _).comp continuous_snd

lemma cell_cont [TopologicalSpace K] (j : Fin (n+1)) (H : Mat K n) :
    Continuous (cell j H) := by
  apply continuous_matrix
  intro i l
  induction i using Fin.succAboveCases j
  · simp only [cell_hit]; exact continuous_const
  · simp only [cell_miss]
    cases l using Fin.lastCases
    · simp only [Fin.snoc_last]; split_ifs <;> first | exact continuous_const | exact continuous_apply _
    · simp only [Fin.snoc_castSucc]; exact continuous_const

lemma cell_lc [TopologicalSpace K] [IsTopologicalRing K] {r : K → ℝ}
    {χ : Fin (n+1) → K → ℂ} {f : F K (n+1)} (hf : f ∈ space r χ)
    (j : Fin (n+1)) (H : Mat K n) : IsLocallyConstant (fun t => f (cell j H t)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  by_cases he : H.det ≠ 0
  · exact ((cell_cont j H).tendsto t).eventually
      ((show induced r χ 1 f from hf).near _ ((cell_det j H t).mpr he))
  have h (u : Fiber K j) : f (cell j H u) = 0 :=
    hf.1 _ (not_ne_iff.mp (fun hu => he ((cell_det j H u).mp hu)))
  exact Eventually.of_forall (fun u => (h u).trans (h t).symm)

variable [MeasurableSpace K] (μ : Measure K) [SigmaFinite μ]

omit [Field K] in
theorem split_measure (h : j.val+1=k.val) :
    MeasurePreserving (fun p : K × Fiber K k => join h p.1 p.2)
      (μ.prod (Measure.pi (fun _ => μ))) (Measure.pi (fun _ => μ)) := by
  have hp := (measurePreserving_piUnique (fun _ : Unit => μ)).symm
  have hm := hp.prod (MeasurePreserving.id (Measure.pi (fun _ : Tail k => μ)))
  have hs := measurePreserving_sumPiEquivProdPi_symm (fun _ : Unit ⊕ Tail k => μ)
  have hg := (measurePreserving_piCongrLeft (fun _ : Tail j => μ) (splitIdx h)).comp (hs.comp hm)
  exact hg

def sliced (h : j.val+1=k.val) (f : F K (n+1)) (H : Mat K n) (s : K) :=
  ∫ t : Fiber K k, f (cell j H (join h s t)) ∂Measure.pi (fun _ => μ)

lemma integral_sliced (r : K → ℝ) (h : j.val+1=k.val) (f : F K (n+1)) (H : Mat K n)
    (hf : Integrable (fun t => f (cell j H t)) (Measure.pi (fun _ => μ))) :
    integral μ r j f H = (Real.sqrt (r H.det) : ℂ)⁻¹ * ∫ s, sliced μ h f H s ∂μ := by
  let d := fun p : K × Fiber K k => join h p.1 p.2
  have hm := split_measure μ h
  have hi := hm.integrable_comp_of_integrable hf
  have he : (∫ t : Fiber K j, f (cell j H t) ∂Measure.pi (fun _ => μ)) =
      ∫ p : K × Fiber K k, f (cell j H (d p)) ∂μ.prod (Measure.pi (fun _ => μ)) := by
    rw [←hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [integral,he]
  exact congrArg (fun z : ℂ => (Real.sqrt (r H.det) : ℂ)⁻¹ * z) (integral_prod _ hi)

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Matrix Filter
open scoped NNReal Topology

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
include hu hc hn

theorem img_fin (d : Mat K n) (hd : d.det ≠ 0) (f : Vec K n → ℂ) :
    (∫ t, f (d.mulVec t) ∂Measure.pi (fun _ => μ)) =
      (absK μ U d.det : ℂ)⁻¹ * ∫ t, f t ∂Measure.pi (fun _ => μ) := by
  let m : Measure (Vec K n) := Measure.pi fun _ => μ
  have : m.IsAddHaarMeasure := by unfold m; infer_instance
  have : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m
  let e := opEquiv d hd
  have hi : (∫ t, f t ∂m.map e) = ∫ t, f (d.mulVec t) ∂m :=
    integral_map_equiv e.toHomeomorph.toMeasurableEquiv f
  have hm : m.map e = (addEquivAddHaarChar e)⁻¹ • m := by
    have h := congrArg (fun p : Measure (Vec K n) => (addEquivAddHaarChar e)⁻¹ • p)
      (addEquivAddHaarChar_smul_map m e)
    simpa only [smul_smul, inv_mul_cancel₀ (addEquivAddHaarChar_pos e).ne', one_smul] using h
  rw [hm,integral_smul_nnreal_measure] at hi
  change (((addEquivAddHaarChar e)⁻¹ : ℝ≥0) : ℝ) • (∫ t, f t ∂m) = _ at hi
  rw [NNReal.coe_inv,Complex.real_smul,Complex.ofReal_inv,
    matrix_abs μ U hu hc hn d hd e (fun _ => rfl)] at hi
  exact hi.symm

theorem img_subst {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : Matrix ι ι K) (hd : d.det ≠ 0) (f : (ι → K) → ℂ) :
    (∫ t, f (d.mulVec t) ∂Measure.pi (fun _ => μ)) =
      (absK μ U d.det : ℂ)⁻¹ * ∫ t, f t ∂Measure.pi (fun _ => μ) := by
  let e := (Fintype.equivFin ι).symm
  let g := MeasurableEquiv.piCongrLeft (fun _ : ι => K) e
  have hg (t) (i) : g t (e i) = t i := Equiv.piCongrLeft_apply_apply _ _ _ _
  let d' := reindex e.symm e.symm d
  have he : d'.det = d.det := det_reindex_self _ _
  have he' (t) : d.mulVec (g t) = g (d'.mulVec t) := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [hg]
    simp only [mulVec,dotProduct]
    rw [← e.sum_comp (fun j => d (e i) j * g t j)]
    simp only [hg]
    rfl
  have h := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  rw [← h.integral_comp' (fun t => f (d.mulVec t)), ← h.integral_comp' f]
  have h' := img_fin μ U hu hc hn d' (he ▸ hd) (fun t => f (g t))
  rw [he] at h'
  simp only [← he'] at h'
  exact h'

end Jac65.PS
end
end


section
noncomputable section
namespace Jac65.PS
open MeasureTheory Filter
open scoped NNReal Topology

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
  (hu : IsOpen U) (hc : IsCompact U) (hn : U.Nonempty)
include hu hc hn

def sqR (r : K → ℝ) (x : K) : ℂ := Real.sqrt (r x)

theorem img_one : sqR (absK μ U) 1 = 1 := by
  have h : absK μ U 1 = 1 := Osc61.absK_one μ U hu hc hn
  simp [sqR,h]

theorem img_ne {x : K} (hx : x ≠ 0) : sqR (absK μ U) x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Osc61.absK_pos μ U hu hc hn hx)).ne'

theorem img_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqR (absK μ U) (x*y) = sqR (absK μ U) x * sqR (absK μ U) y := by
  have h : absK μ U (x*y) = absK μ U x * absK μ U y := Osc61.absK_mul μ U hu hc hn hx hy
  unfold sqR
  rw [h,Real.sqrt_mul (show 0 ≤ absK μ U x from (Osc61.absK_pos μ U hu hc hn hx).le),
    Complex.ofReal_mul]

theorem img_sq {x : K} (hx : x ≠ 0) :
    (absK μ U x : ℂ) = sqR (absK μ U) x ^ 2 := by
  unfold sqR
  rw [← Complex.ofReal_pow,Real.sq_sqrt (show 0 ≤ absK μ U x from
    (Osc61.absK_pos μ U hu hc hn hx).le)]

theorem img_prod {ι : Type} [Fintype ι] (w : ι → K) (hw : ∀ i,w i ≠ 0) :
    sqR (absK μ U) (∏ i,w i) = ∏ i,sqR (absK μ U) (w i) := by
  classical
  suffices ∀ s : Finset ι, sqR (absK μ U) (∏ i ∈ s,w i) =
      ∏ i ∈ s,sqR (absK μ U) (w i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [img_one μ U hu hc hn]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,img_mul μ U hu hc hn (hw i)
      (Finset.prod_ne_zero_iff.mpr fun k _ => hw k),ih]

def imgTail (j : Fin (n+1)) (p : Mat K n) : Matrix (Tail j) (Tail j) K :=
  p.submatrix Subtype.val Subtype.val

omit hu hc hn [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
theorem img_tri (j : Fin (n+1)) (p : Mat K n) (hp : IsPar 1 p) :
    p.det = ∏ i,p i i ∧ (∀ i,p i i ≠ 0) ∧
      (imgTail j p).det = ∏ i : Tail j,p i.val i.val ∧ (imgTail j p).det ≠ 0 := by
  have h : p.IsUpperTriangular := fun i k hk => hp.2 i k (by simpa using hk)
  have hd := Matrix.det_of_isUpperTriangular h
  have hne := hp.1
  rw [hd] at hne
  have h' : ∀ i,p i i ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ _)
  have ht : (imgTail j p).IsUpperTriangular := fun i k hk => h (i := i.val) (j := k.val) hk
  refine ⟨hd,h',Matrix.det_of_isUpperTriangular ht,?_⟩
  rw [Matrix.det_of_isUpperTriangular ht]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => h' i.val

def imgM (r : K → ℝ) (χ : Fin n → K → ℂ) (d : Fin n → K) :=
  ∏ i,χ i (d i) * sqR r (d i) ^ ((n:ℤ) - 1 - 2*(i.val:ℤ))

omit hu hc hn [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] in
theorem img_par {r : K → ℝ} {χ : Fin n → K → ℂ} {f : F K n}
    (hf : f ∈ space r χ) (p : Mat K n) (hp : IsPar 1 p) (H : Mat K n) :
    f (p * H) = imgM r χ (fun i => p i i) * f H := by
  simpa only [imgM,sqR,one_mul,mul_one,ite_true,↓reduceDIte,Fin.isLt,Nat.cast_one]
    using hf.2.2 p H hp.1 hp.2

theorem img_mult (χ : Fin (n+1) → K → ℂ) (hχ : Chars χ)
    (j : Fin (n+1)) (p : Mat K n) (hp : IsPar 1 p) :
    imgM (absK μ U) χ (j.insertNth 1 (fun i => p i i)) *
      (absK μ U (imgTail j p).det : ℂ) =
      sqR (absK μ U) p.det * imgM (absK μ U) (χ ∘ j.succAbove) (fun i => p i i) := by
  obtain ⟨hd,hne,ht,hn'⟩ := img_tri j p hp
  rw [img_sq μ U hu hc hn hn',ht,hd,img_prod μ U hu hc hn (fun i : Tail j => p i.val i.val)
    (fun i => hne i.val),img_prod μ U hu hc hn _ hne,← Finset.prod_pow]
  unfold imgM
  rw [Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same, (hχ j).1, img_one μ U hu hc hn,
    one_zpow,one_mul,one_mul]
  have hp' : (∏ i : Tail j,sqR (absK μ U) (p i.val i.val) ^ 2) =
      ∏ i : Fin n, if j.val ≤ i.val then sqR (absK μ U) (p i i)^2 else 1 := by
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype (p := fun i : Fin n => j.val ≤ i.val)
      (Finset.univ.filter fun i : Fin n => j.val ≤ i.val) (fun i => by simp)
      (fun i => sqR (absK μ U) (p i i)^2)).symm
  rw [hp',← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.insertNth_apply_succAbove,Function.comp_apply]
  let a := sqR (absK μ U) (p i i)
  have ha : a ≠ 0 := img_ne μ U hu hc hn (hne i)
  by_cases hi : j.val ≤ i.val
  · rw [ite_eq_left hi,Fin.succAbove_of_le_castSucc _ _ hi, Fin.val_succ, mul_assoc,
      ← zpow_natCast, ← zpow_add₀ ha]
    rw [show ((↑(n+1 : ℕ) : ℤ)-1-2*↑(i.val+1)) + ↑(2:ℕ) =
      1 + ((n:ℤ)-1-2*↑i.val) by omega,zpow_add₀ ha, zpow_one, mul_left_comm]
  · rw [ite_eq_right hi,Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge hi),Fin.val_castSucc,mul_one]
    rw [show (↑(n+1 : ℕ) : ℤ)-1-2*↑i.val = 1 + ((n:ℤ)-1-2*↑i.val) by omega,
      zpow_add₀ ha,zpow_one,mul_left_comm]

end Jac65.PS
end
end
