import Mathlib

theorem Conjectures.LanglandsBridges.V221Part6LiftObstructionCorrection : (by
  classical
  exact
    ∀ (G H E B : Type) [Group G] [Group H] [Group E] [Group B]
      [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [TopologicalSpace E] [IsTopologicalGroup E]
      (j : H →* G) (p : E →* B) (s : G → E) (t : H →* E),
      Continuous j → Continuous s → Continuous t →
      (∀ x ∈ p.ker, ∀ y ∈ p.ker, Commute x y) →
      (∀ a b, p (s (a*b)) = p (s a) * p (s b)) → (∀ h, p (s (j h)) = p (t h)) →
      let act := fun g x => s g * x * (s g)⁻¹
      let cob := fun (u : G → E) a b => u a * act a (u b) * (u (a*b))⁻¹
      let loc := fun (u : H → E) a b => u a * act (j a) (u b) * (u (a*b))⁻¹
      (∀ f : G → G → E, Continuous (Function.uncurry f) → (∀ a b, f a b ∈ p.ker) →
        (∀ a b c, f a b * f (a*b) c = act a (f b c) * f a (b*c)) →
        (∃ v : H → E, Continuous v ∧ (∀ h, v h ∈ p.ker) ∧ ∀ a b, loc v a b = f (j a) (j b)) →
        ∃ u : G → E, Continuous u ∧ (∀ g, u g ∈ p.ker) ∧ ∀ a b, cob u a b = f a b) →
      (∀ v : H → E, Continuous v → (∀ h, v h ∈ p.ker) → (∀ a b, loc v a b = 1) →
        ∃ (u : G → E) (z : p.ker), Continuous u ∧ (∀ g, u g ∈ p.ker) ∧
          (∀ a b, cob u a b = 1) ∧ ∀ h, v h = z.val * u (j h) * act (j h) z.val⁻¹) →
      ∃ r : G →* E, Continuous r ∧ (∀ g, p (r g) = p (s g)) ∧ r.comp j = t) := by
  classical
  intro G H E B _ _ _ _ _ _ _ _ _ j p s t hj hs ht hab hps hpt act cob loc H1 H2
  have hact : ∀ u ∈ p.ker, ∀ y x : E, x ∈ p.ker → (u * y) * x * (u * y)⁻¹ = y * x * y⁻¹ := by
    intro u hu y x hx
    have h1 : u * (y * x * y⁻¹) = (y * x * y⁻¹) * u := hab u hu _ (p.normal_ker.conj_mem x hx y)
    calc (u * y) * x * (u * y)⁻¹ = (u * (y * x * y⁻¹)) * u⁻¹ := by group
      _ = y * x * y⁻¹ := by rw [h1]; group
  let f : G → G → E := fun a b => s (a * b) * (s b)⁻¹ * (s a)⁻¹
  have hf : ∀ a b, f a b ∈ p.ker := fun a b => by
    rw [MonoidHom.mem_ker]
    simp only [f, map_mul, map_inv, hps]
    group
  have hfc : Continuous (Function.uncurry f) :=
    ((hs.comp (continuous_fst.mul continuous_snd)).mul (hs.comp continuous_snd).inv).mul (hs.comp continuous_fst).inv
  have hv0 : ∀ h, t h * (s (j h))⁻¹ ∈ p.ker := fun h => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hpt, mul_inv_cancel]
  obtain ⟨u, huc, huk, hu⟩ := H1 f hfc hf (by
      intro a b c
      have h1 : f a b * f (a * b) c = f (a * b) c * f a b := hab _ (hf _ _) _ (hf _ _)
      have h2 : act a (f b c) * f a (b * c) = f a (b * c) * act a (f b c) :=
        hab _ (p.normal_ker.conj_mem _ (hf b c) (s a)) _ (hf _ _)
      rw [h1, h2]
      simp only [f, act, mul_assoc a b c]
      group) ⟨fun h => t h * (s (j h))⁻¹, ht.mul (hs.comp hj).inv, hv0, by
      intro a b
      have hX : f (j a) (j b) ∈ p.ker := hf _ _
      have h1 := hab _ (hv0 (a * b)) _ hX
      have h2 : loc (fun h => t h * (s (j h))⁻¹) a b
          = (t (a * b) * (s (j (a * b)))⁻¹) * f (j a) (j b) * (t (a * b) * (s (j (a * b)))⁻¹)⁻¹ := by
        simp only [loc, act, f, map_mul]
        group
      rw [h2, h1.eq]
      group⟩
  have hr0 : ∀ a b, u (a * b) * s (a * b) = (u a * s a) * (u b * s b) := by
    intro a b
    have h1 : u a * (s a * u b * (s a)⁻¹) * (u (a * b))⁻¹ = s (a * b) * (s b)⁻¹ * (s a)⁻¹ := hu a b
    have h2 : u a * (s a * u b * (s a)⁻¹) * (u (a * b))⁻¹ = (u (a * b))⁻¹ * (u a * (s a * u b * (s a)⁻¹)) :=
      hab _ (p.ker.mul_mem (huk a) (p.normal_ker.conj_mem _ (huk b) (s a))) _ (p.ker.inv_mem (huk _))
    rw [h2] at h1
    have h3 : u a * (s a * u b * (s a)⁻¹) = u (a * b) * (s (a * b) * (s b)⁻¹ * (s a)⁻¹) := by
      rw [← h1]; group
    calc u (a * b) * s (a * b) = u (a * b) * (s (a * b) * (s b)⁻¹ * (s a)⁻¹) * (s a * s b) := by group
      _ = (u a * s a) * (u b * s b) := by rw [← h3]; group
  let r0 : G →* E := MonoidHom.mk' (fun g => u g * s g) hr0
  have hr0a : ∀ g, r0 g = u g * s g := fun _ => rfl
  have ha0 : ∀ g x, x ∈ p.ker → act g x = r0 g * x * (r0 g)⁻¹ := fun g x hx => (hact (u g) (huk g) (s g) x hx).symm
  have hpr0 : ∀ g, p (r0 g) = p (s g) := fun g => by
    rw [hr0a, map_mul, MonoidHom.mem_ker.mp (huk g), one_mul]
  have hv1 : ∀ h, t h * (r0 (j h))⁻¹ ∈ p.ker := fun h => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hpr0, hpt, mul_inv_cancel]
  obtain ⟨w, z, hwc, hwk, hw, hz⟩ := H2 (fun h => t h * (r0 (j h))⁻¹) (ht.mul ((huc.mul hs).comp hj).inv) hv1 (by
    intro a b
    change (t a * (r0 (j a))⁻¹) * act (j a) (t b * (r0 (j b))⁻¹) * (t (a * b) * (r0 (j (a * b)))⁻¹)⁻¹ = 1
    rw [ha0 _ _ (hv1 b)]
    simp only [map_mul]
    group)
  have hr1 : ∀ a b, z.val * (w (a * b) * r0 (a * b)) * z.val⁻¹
      = (z.val * (w a * r0 a) * z.val⁻¹) * (z.val * (w b * r0 b) * z.val⁻¹) := by
    intro a b
    have h1 : w a * act a (w b) * (w (a * b))⁻¹ = 1 := hw a b
    rw [ha0 _ _ (hwk b)] at h1
    rw [← mul_inv_eq_one.mp h1, map_mul]
    group
  refine ⟨MonoidHom.mk' (fun g => z.val * (w g * r0 g) * z.val⁻¹) hr1,
    (continuous_const.mul (hwc.mul (huc.mul hs))).mul continuous_const, fun g => ?_, ?_⟩
  · change p (z.val * (w g * r0 g) * z.val⁻¹) = p (s g)
    rw [map_mul, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp z.2, MonoidHom.mem_ker.mp (hwk g), hpr0]
    group
  · ext h
    change z.val * (w (j h) * r0 (j h)) * z.val⁻¹ = t h
    have h1 : t h * (r0 (j h))⁻¹ = z.val * w (j h) * act (j h) z.val⁻¹ := hz h
    rw [ha0 _ _ (p.ker.inv_mem z.2)] at h1
    calc z.val * (w (j h) * r0 (j h)) * z.val⁻¹
        = (z.val * w (j h) * (r0 (j h) * z.val⁻¹ * (r0 (j h))⁻¹)) * r0 (j h) := by group
      _ = t h := by rw [← h1]; group
