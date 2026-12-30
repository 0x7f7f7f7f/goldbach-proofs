import Mathlib

private theorem principal_zero_extension : (by
  classical
  exact
    ∀ (E Q : Type) [Group E] [Group Q] (p : E →* Q)
      (R J : Subgroup E) (h : ↥p.ker → ℂ) (S : Finset (↥p.ker)),
      R.map p ⊓ J.map p = ⊥ →
      (∀ (r x j : ↥p.ker), r.val ∈ R → j.val ∈ J → h (r*x*j) = h x) →
      (∀ x, h x ≠ 0 → ∃ y ∈ S, ∃ r j : ↥p.ker,
        r.val ∈ R ∧ j.val ∈ J ∧ x = r*y*j) →
      ∃! f : E → ℂ,
        (∀ r : ↥R, ∀ x : ↥p.ker, ∀ j : ↥J, f (r.val*x.val*j.val) = h x) ∧
        (∀ x, f x ≠ 0 → ∃ y ∈ S, ∃ r : ↥R, ∃ j : ↥J, x = r.val*y.val*j.val) ∧
        ∀ (r : ↥R) x (j : ↥J), f (r.val*x*j.val) = f x) := by
  classical
  intro E Q _ _ p R J h S hdis hinv hs
  let D (z : E) (x : ↥p.ker) : Prop :=
    ∃ r : ↥R, ∃ j : ↥J, z = r.val * x.val * j.val
  have agree (z : E) (x y : ↥p.ker) (hx : D z x) (hy : D z y) : h x = h y := by
    obtain ⟨r, j, hr⟩ := hx
    obtain ⟨s, k, hk⟩ := hy
    let a := r.val⁻¹ * s.val
    let b := k.val * j.val⁻¹
    have ha : a ∈ R := R.mul_mem (R.inv_mem r.property) s.property
    have hb : b ∈ J := J.mul_mem k.property (J.inv_mem j.property)
    have he : x.val = a * y.val * b := by
      calc
        x.val = r.val⁻¹ * (r.val * x.val * j.val) * j.val⁻¹ := by group
        _ = r.val⁻¹ * (s.val * y.val * k.val) * j.val⁻¹ := by rw [← hr, hk]
        _ = a * y.val * b := by unfold a b; group
    have hp : p a * p b = 1 := by
      have hpx := MonoidHom.mem_ker.mp x.property
      have hpy := MonoidHom.mem_ker.mp y.property
      rw [he, map_mul, map_mul, hpy, mul_one] at hpx
      exact hpx
    have hpa : p a = 1 := by
      apply Subgroup.mem_bot.mp
      rw [← hdis]
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rw [eq_inv_of_mul_eq_one_left hp]
      exact (J.map p).inv_mem ⟨b, hb, rfl⟩
    have hpb : p b = 1 := by simpa [hpa] using hp
    let u : ↥p.ker := ⟨a, MonoidHom.mem_ker.mpr hpa⟩
    let v : ↥p.ker := ⟨b, MonoidHom.mem_ker.mpr hpb⟩
    have he' : x = u * y * v := Subtype.ext he
    rw [he']
    exact hinv u y v ha hb
  let f (z : E) := if d : ∃ x, D z x then h d.choose else 0
  have val (z : E) (x : ↥p.ker) (hx : D z x) : f z = h x := by
    have d : ∃ y, D z y := ⟨x, hx⟩
    unfold f
    rw [dite_eq_left d]
    exact agree z _ x d.choose_spec hx
  have supp (z : E) (hz : f z ≠ 0) :
      ∃ y ∈ S, ∃ r : ↥R, ∃ j : ↥J, z = r.val * y.val * j.val := by
    have d : ∃ x, D z x := by
      by_contra hn
      exact hz (dite_eq_right hn)
    obtain ⟨x, hx⟩ := d
    rw [val z x hx] at hz
    obtain ⟨r, j, hr⟩ := hx
    obtain ⟨y, hy, u, v, hu, hv, he⟩ := hs x hz
    refine ⟨y, hy, ⟨r.val * u.val, R.mul_mem r.property hu⟩,
      ⟨v.val * j.val, J.mul_mem hv j.property⟩, ?_⟩
    rw [hr, he]
    simp [mul_assoc]
  refine ⟨f, ⟨fun r x j => val _ x ⟨r, j, rfl⟩, supp, ?_⟩, ?_⟩
  · intro r z j
    by_cases d : ∃ x, D z x
    · obtain ⟨x, hx⟩ := d
      rw [val z x hx]
      obtain ⟨s, k, he⟩ := hx
      apply val
      refine ⟨r * s, k * j, ?_⟩
      rw [he]
      simp [mul_assoc]
    · have hz : f z = 0 := dite_eq_right d
      rw [hz]
      by_contra hn
      obtain ⟨y, _, s, k, he⟩ := supp _ hn
      apply d
      refine ⟨y, r⁻¹ * s, k * j⁻¹, ?_⟩
      calc
        z = r.val⁻¹ * (r.val * z * j.val) * j.val⁻¹ := by group
        _ = _ := by rw [he]; simp [mul_assoc]
  · intro g hg
    funext z
    by_cases d : ∃ x, D z x
    · obtain ⟨x, hx⟩ := d
      rw [val z x hx]
      obtain ⟨r, j, he⟩ := hx
      rw [he]
      exact hg.1 r x j
    · have hz : f z = 0 := dite_eq_right d
      rw [hz]
      by_contra hn
      obtain ⟨y, _, r, j, he⟩ := hg.2.1 z hn
      exact d ⟨y, r, j, he⟩

private theorem central_periodization : (by
  classical
  exact
    ∀ (E L A X : Type) [Group E] [Group L] [Group A] [MeasurableSpace X]
      (d : E →* A) (z : L →* E) (f : E → ℂ)
      (μ : MeasureTheory.Measure X) (u : X → E),
      Function.Injective (d.comp z) → (∀ l x, Commute (z l) x) →
      (∀ x, f x ≠ 0 → d x = 1) → (∀ t, d (u t) = 1) →
      (∀ x, MeasureTheory.Integrable (fun t => f (u t*x)) μ ∧
        (∫ t, f (u t*x) ∂μ) = 0) →
      let F := fun x => ∑ᶠ l, f (z l*x)
      (∀ l x, F (z l*x) = F x) ∧ (∀ x ∈ d.ker, F x = f x) ∧
      ∀ x, MeasureTheory.Integrable (fun t => F (u t*x)) μ ∧
        (∫ t, F (u t*x) ∂μ) = 0) := by
  classical
  intro E L A X _ _ _ _ d z f μ u hinj hcentral hsupp hu hvan F
  have hinv (l : L) (x : E) : F (z l * x) = F x := by
    unfold F
    refine finsum_eq_of_bijective _ (Equiv.mulRight l).bijective ?_
    intro k
    change f (z k * (z l * x)) = f (z (k * l) * x)
    rw [map_mul, mul_assoc]
  have hker (x : E) (hx : x ∈ d.ker) : F x = f x := by
    change d x = 1 at hx
    unfold F
    rw [finsum_eq_single (fun l => f (z l * x)) 1]
    · simp
    · intro k hk
      by_contra hne
      apply hk
      apply hinj
      simpa [map_mul, hx] using hsupp (z k * x) hne
  refine ⟨hinv, hker, ?_⟩
  intro x
  by_cases h : ∃ l, d (z l * x) = 1
  · obtain ⟨l, hl⟩ := h
    have heq : (fun t => F (u t * x)) = (fun t => f (u t * (z l * x))) := by
      funext t
      rw [← hinv l (u t * x), ← mul_assoc, (hcentral l (u t)).eq, mul_assoc]
      apply hker
      change d (u t * (z l * x)) = 1
      rw [map_mul, hu, hl, one_mul]
    rw [heq]
    exact hvan (z l * x)
  · have heq : (fun t => F (u t * x)) = (fun _ : X => (0 : ℂ)) := by
      funext t
      unfold F
      refine Eq.trans (finsum_congr ?_) finsum_zero
      intro l
      by_contra hne
      apply h
      refine ⟨l, ?_⟩
      simpa only [map_mul, hu, one_mul] using hsupp (z l * (u t * x)) hne
    rw [heq]
    exact ⟨MeasureTheory.integrable_zero X ℂ μ, MeasureTheory.integral_zero X ℂ⟩

private theorem constant_term_extension : (by
  classical
  exact
    ∀ (E Q X : Type) [Group E] [Group Q] [MeasurableSpace X]
      (p : E →* Q) (R J : Subgroup E) (h : ↥p.ker → ℂ) (f : E → ℂ)
      (μ : MeasureTheory.Measure X) (u : X → ↥p.ker),
      (∀ r : ↥R, ∀ x : ↥p.ker, ∀ j : ↥J, f (r.val*x.val*j.val) = h x) →
      (∀ x, f x ≠ 0 → ∃ r : ↥R, ∃ y : ↥p.ker, ∃ j : ↥J, x = r.val*y.val*j.val) →
      (∀ r : ↥R, ∃ (v : X → ↥p.ker) (e : X ≃ᵐ X)
        (ν : MeasureTheory.Measure X) (c : ENNReal),
        c ≠ 0 ∧ c ≠ ⊤ ∧ MeasureTheory.Measure.map e μ = c • ν ∧
        (∀ t, (v (e t)).val = r.val⁻¹ * (u t).val * r.val) ∧
        ∀ y, MeasureTheory.Integrable (fun t => h (v t * y)) ν ∧
          (∫ t, h (v t * y) ∂ν) = 0) →
      ∀ x : E, MeasureTheory.Integrable (fun t => f ((u t).val*x)) μ ∧
        (∫ t, f ((u t).val*x) ∂μ) = 0) := by
  classical
  intro E Q X _ _ _ p R J h f μ u hf hs hu x
  by_cases hzero : ∀ t, f ((u t).val * x) = 0
  · rw [show (fun t => f ((u t).val * x)) = (fun _ : X => (0 : ℂ)) from funext hzero]
    exact ⟨MeasureTheory.integrable_zero X ℂ μ, MeasureTheory.integral_zero X ℂ⟩
  obtain ⟨t₀, hn⟩ := not_forall.mp hzero
  obtain ⟨r, y, j, hx⟩ := hs _ hn
  obtain ⟨v, e, ν, c, _, hc, hm, hv, hi⟩ := hu r
  have hact (t : X) (z : ↥p.ker) :
      (u t).val * (r.val * z.val * j.val) = r.val * (v (e t) * z).val * j.val := by
    rw [Subgroup.coe_mul, hv]
    simp only [mul_assoc, mul_inv_cancel_left]
  let z := (v (e t₀))⁻¹ * y
  have hx' : x = r.val * z.val * j.val := by
    apply mul_left_cancel (a := (u t₀).val)
    rw [hx, hact, show v (e t₀) * z = y from mul_inv_cancel_left _ _]
  have heq : (fun t => f ((u t).val * x)) = (fun t => h (v t * z)) ∘ e := by
    funext t
    rw [hx', hact, hf]
    rfl
  rw [heq]
  constructor
  · apply (MeasureTheory.integrable_map_equiv e (fun t => h (v t * z))).mp
    rw [hm]
    exact (hi z).1.smul_measure hc
  · change (∫ t, h (v (e t) * z) ∂μ) = 0
    rw [← MeasureTheory.integral_map_equiv e (fun t => h (v t * z)), hm,
        MeasureTheory.integral_smul_measure, (hi z).2, smul_zero]

theorem Conjectures.LanglandsBridges.DanusCuspLatticeExtension : (by
  classical
  exact
    ∀ (E Q L A X : Type) [Group E] [Group Q] [Group L] [Group A] [MeasurableSpace X]
      (p : E →* Q) (R J : Subgroup E) (h : ↥p.ker → ℂ) (S : Finset (↥p.ker))
      (μ : MeasureTheory.Measure X) (u : X → ↥p.ker)
      (d : E →* A) (z : L →* E),
      R.map p ⊓ J.map p = ⊥ →
      (∀ (r x j : ↥p.ker), r.val ∈ R → j.val ∈ J → h (r*x*j) = h x) →
      (∀ x, h x ≠ 0 → ∃ y ∈ S, ∃ r j : ↥p.ker,
        r.val ∈ R ∧ j.val ∈ J ∧ x = r*y*j) →
      (∀ r : ↥R, ∃ (v : X → ↥p.ker) (e : X ≃ᵐ X)
        (ν : MeasureTheory.Measure X) (c : ENNReal),
        c ≠ 0 ∧ c ≠ ⊤ ∧ MeasureTheory.Measure.map e μ = c • ν ∧
        (∀ t, (v (e t)).val = r.val⁻¹ * (u t).val * r.val) ∧
        ∀ y, MeasureTheory.Integrable (fun t => h (v t * y)) ν ∧
          (∫ t, h (v t * y) ∂ν) = 0) →
      Function.Injective (d.comp z) → (∀ l x, Commute (z l) x) →
      R ≤ d.ker → J ≤ d.ker → p.ker ≤ d.ker → h ≠ 0 →
      ∃ F : E → ℂ, F ≠ 0 ∧ (∀ y : ↥p.ker, F y.val = h y) ∧
        (∀ l x, F (z l*x) = F x) ∧
        (∀ (r : ↥R) x (j : ↥J), F (r.val*x*j.val) = F x) ∧
        ∀ x, MeasureTheory.Integrable (fun t => F ((u t).val*x)) μ ∧
          (∫ t, F ((u t).val*x) ∂μ) = 0) := by
  classical
  intro E Q L A X _ _ _ _ _ p R J h S μ u d z hdis hinv hs hct hinj hcen hR hJ hp hn
  obtain ⟨f, ⟨hf, hfS, hfRJ⟩, _⟩ := principal_zero_extension E Q p R J h S hdis hinv hs
  have hsupp (x : E) (hx : f x ≠ 0) :
      ∃ r : ↥R, ∃ y : ↥p.ker, ∃ j : ↥J, x = r.val * y.val * j.val := by
    obtain ⟨y, _, r, j, he⟩ := hfS x hx
    exact ⟨r, y, j, he⟩
  have hd (x : E) (hx : f x ≠ 0) : d x = 1 := by
    obtain ⟨r, y, j, rfl⟩ := hsupp x hx
    exact MonoidHom.mem_ker.mp
      (d.ker.mul_mem (d.ker.mul_mem (hR r.property) (hp y.property)) (hJ j.property))
  have hvan := constant_term_extension E Q X p R J h f μ u hf hsupp hct
  let F : E → ℂ := fun x => ∑ᶠ l, f (z l * x)
  obtain ⟨hFz, hFd, hFvan⟩ :=
    central_periodization E L A X d z f μ (fun t => (u t).val) hinj hcen hd
      (fun t => MonoidHom.mem_ker.mp (hp (u t).property)) hvan
  have hFh (y : ↥p.ker) : F y.val = h y := by
    calc
      F y.val = f y.val := hFd _ (hp y.property)
      _ = h y := by simpa using hf 1 y 1
  refine ⟨F, ?_, hFh, hFz, ?_, hFvan⟩
  · intro hz
    apply hn
    funext y
    rw [← hFh, hz]
    rfl
  · intro r x j
    unfold F
    apply finsum_congr
    intro l
    rw [← mul_assoc, ← mul_assoc, (hcen l r.val).eq, mul_assoc r.val]
    exact hfRJ r (z l * x) j
