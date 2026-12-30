import Mathlib

theorem Conjectures.LanglandsBridges.DanusTrialitySquareCocycle : (by
  classical
  exact
    ∀ (G A : Type) [Group G] [CommGroup A] [MulAction G (Fin 3)]
      (o : Fin 3) (s : Fin 3 → G) (u b : G → Fin 3 → A),
      let coc := fun f : G → Fin 3 → A => ∀ g h i, f (g*h) i = f g (h • i) * f h i
      (∀ a : A, ∃ r : A, r^2 = a) → (∀ i, s i • o = i) →
      coc u → coc b → (∀ g, ∏ i, u g i = 1) →
      (∀ g, g • o = o → b g o ^ 2 = u g o) →
      ∃ c : G → Fin 3 → A, coc c ∧ (∀ g i, c g i ^ 2 = u g i) ∧
        (∀ g, ∏ i, c g i = 1)) := by
  classical
  intro G A _ _ _ o s u b coc hs hso hu hb hn ho
  let d := fun g i => u g i / b g i ^ 2
  have hd : coc d := by
    intro g h i
    unfold d
    rw [hu g h, hb g h, mul_pow, mul_div_mul_comm]
  choose r hr using fun i => hs (d (s i) o)
  have hratio (g : G) (i : Fin 3) : d g i = r (g • i)^2 / r i^2 := by
    let z := (s (g • i))⁻¹ * (g * s i)
    have hz : z • o = o := by
      simp only [z, mul_smul, hso]
      simpa only [hso] using inv_smul_smul (s (g • i)) o
    have h1 : d z o = 1 := by
      unfold d
      rw [ho z hz, div_self']
    have h2 : g * s i = s (g • i) * z := by simp [z]
    rw [hr, hr, eq_div_iff_mul_eq']
    calc
      _ = d (g * s i) o := by rw [hd g (s i), hso]
      _ = _ := by rw [h2, hd (s (g • i)) z, hz, h1, mul_one]
  let a := fun g i => b g i * (r (g • i) / r i)
  have ha : coc a := by
    intro g h i
    unfold a
    rw [hb g h, mul_smul]
    rw [mul_mul_mul_comm (b g (h • i)) (_ / _) (b h i), div_mul_div_cancel]
  have ha2 (g : G) (i : Fin 3) : a g i ^ 2 = u g i := by
    unfold a
    rw [mul_pow, div_pow, ← hratio]
    exact mul_div_cancel _ _
  let p := fun g => ∏ i, a g i
  have hp (g h : G) : p (g*h) = p g * p h := by
    have he : (∏ i, a g (h • i)) = ∏ i, a g i := Equiv.prod_comp (MulAction.toPerm h) (a g)
    unfold p
    simp only [ha g h, Finset.prod_mul_distrib, he]
  have hp2 (g : G) : p g ^ 2 = 1 := by
    unfold p
    rw [← Finset.prod_pow]
    simp only [ha2, hn]
  refine ⟨fun g i => a g i * p g, ?_, ?_, ?_⟩
  · intro g h i
    change a (g*h) i * p (g*h) = (a g (h • i) * p g) * (a h i * p h)
    rw [ha g h i, hp, mul_mul_mul_comm]
  · intro g i
    rw [mul_pow, hp2, mul_one, ha2]
  · intro g
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change p g * p g ^ 3 = 1
    rw [show 3 = 2 + 1 from rfl, pow_succ, hp2, one_mul, ← sq, hp2]
