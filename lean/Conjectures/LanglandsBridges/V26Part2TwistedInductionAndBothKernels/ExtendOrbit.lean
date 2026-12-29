import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Extend

/-! A compact unipotent piece times compact inducing representatives. -/
namespace TJ.Ext

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma local_character_on {A : Subgroup G} {ζ : G → ℂ}
    (hmul : ∀ a ∈ A, ∀ b ∈ A, ζ (a*b) = ζ a * ζ b)
    (hζ : ∀ᶠ b in 𝓝 (1 : G), b ∈ A → ζ b = 1) :
    ∀ a ∈ A, ∀ᶠ b in 𝓝[(A : Set G)] a, ζ b = ζ a :=
  fun _ ha => eventually_nhdsWithin_iff.mpr (character_local hmul hζ ha)

lemma local_right_on {H : Subgroup G} {v : G → ℂ}
    (hs : ∀ᶠ t in 𝓝 (1 : G), t ∈ H → ∀ x ∈ H, v (x*t) = v x) :
    ∀ c ∈ H, ∀ᶠ d in 𝓝[(H : Set G)] c, v d = v c := by
  intro c hc
  have hcont : Continuous (fun d : G => c⁻¹ * d) := continuous_const.mul continuous_id
  have ht : Tendsto (fun d : G => c⁻¹ * d) (𝓝 c) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont.tendsto c
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ht.eventually hs] with d hd
  intro h
  simpa only [mul_inv_cancel_left] using hd (H.mul_mem (H.inv_mem hc) h) c hc

theorem extend_orbit (P A₀ H : Subgroup G) (χ ζ : G → ℂ) (w : G)
    (D : Set G) (v₀ : G → ℂ) (Z : Set G)
    (hb : ∀ U ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧
      IsCompact (J : Set G) ∧ (J : Set G) ⊆ U)
    (hP : IsClosed (P : Set G))
    (hmul : ∀ p ∈ P, ∀ q ∈ P, χ (p*q) = χ p * χ q)
    (hχ : ∀ᶠ p in 𝓝 (1 : G), p ∈ P → χ p = 1)
    (hA : IsCompact (A₀ : Set G)) (hD : IsCompact D) (hDH : D ⊆ H)
    (hζ : ∀ a ∈ A₀, ∀ᶠ b in 𝓝[(A₀ : Set G)] a, ζ b = ζ a)
    (hv₀ : ∀ c ∈ H, ∀ᶠ d in 𝓝[(H : Set G)] c, v₀ d = v₀ c)
    (hcompat : ∀ a ∈ A₀, ∀ c ∈ D, ∀ b ∈ A₀, ∀ d ∈ D, ∀ p ∈ P,
      w*a*c = p*(w*b*d) → ζ a * v₀ c = χ p * (ζ b * v₀ d))
    (hZ : IsClosed Z) (hst : ∀ p ∈ P, ∀ a ∈ Z, p*a ∈ Z)
    (hdis : ∀ a ∈ A₀, ∀ c ∈ D, w*a*c ∉ Z) :
    ∃ u : G → ℂ, (∀ p ∈ P, ∀ x, u (p*x) = χ p * u x) ∧
      (∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧
        (∀ j ∈ J, ∀ x, u (x*j) = u x) ∧
        ∀ x, u x ≠ 0 → ∃ p ∈ P, ∃ a ∈ A₀, ∃ c ∈ D, ∃ j ∈ J, x = p*(w*a*c)*j) ∧
      (∀ a ∈ A₀, ∀ c ∈ D, u (w*a*c) = ζ a * v₀ c) ∧ ∀ x ∈ Z, u x = 0 := by
  let C := (A₀ : Set G) ×ˢ D
  let f := fun x : G × G => w * x.1 * x.2
  let v := fun x : G × G => ζ x.1 * v₀ x.2
  have hf : Continuous f := (continuous_const.mul continuous_fst).mul continuous_snd
  have hv (x : G × G) (hx : x ∈ C) : ∀ᶠ y in 𝓝[C] x, v y = v x := by
    have h₁ := eventually_nhdsWithin_iff.mp (hζ x.1 hx.1)
    have h₂ := eventually_nhdsWithin_iff.mp (hv₀ x.2 (hDH hx.2))
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(continuous_fst.tendsto x).eventually h₁,
      (continuous_snd.tendsto x).eventually h₂] with y hy₁ hy₂
    intro hy
    exact congrArg₂ (· * ·) (hy₁ hy.1) (hy₂ (hDH hy.2))
  obtain ⟨u, hl, ⟨J, ho, hc, hr, hs⟩, hu, hz⟩ := extend P χ C f v Z hb hP hmul hχ
    (hA.prod hD) hf.continuousOn hv
    (fun x hx y hy => hcompat _ hx.1 _ hx.2 _ hy.1 _ hy.2)
    hZ hst (fun x hx => hdis _ hx.1 _ hx.2)
  refine ⟨u, hl, ⟨J, ho, hc, hr, ?_⟩, ?_, hz⟩
  · intro x hx
    obtain ⟨p, hp, y, hy, j, hj, hxy⟩ := hs x hx
    exact ⟨p, hp, y.1, hy.1, y.2, hy.2, j, hj, hxy⟩
  · exact fun a ha c hc => hu (a,c) ⟨ha,hc⟩

end TJ.Ext
