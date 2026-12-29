import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylChamber

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

variable {K : Type} [Field K] [CharZero K] {a b : L} {g : Op K}

def Diagonal (g : Op K) : Prop :=
  ∃ χ : L → K, χ 0 = 1 ∧ (∀ a b, χ (a + b) = χ a * χ b) ∧
    ∀ i, g (basisV K i) = χ (wtL i) • basisV K i

theorem cor_ne (K : Type) [Field K] [CharZero K] (ha : Rt a) : cor K a ≠ 0 := by
  intro h
  apply rt_ne_zero ha
  apply cor_inj K
  rw [h]
  simp [cor,cart]
  rfl

omit [CharZero K] in
theorem root_pair {χ : L → K} (hg : Aut g)
    (ha : Rt a) (hb : Rt b) (hc : Rt (a + b))
    (h₁ : g (rv K a) = χ a • rv K a) (h₂ : g (rv K b) = χ b • rv K b)
    (hχ : χ (a+b) = χ a * χ b) :
    g (rv K (a+b)) = χ (a+b) • rv K (a+b) := by
  have hn : b ≠ -a := fun he => rt_ne_zero hc (by rw [he, add_neg_cancel])
  have h := hg.br (rv K a) (rv K b)
  rw [h₁, h₂, ad_smul, LinearMap.smul_apply, ad_rv K ha, map_smul, rootOp_rv K ha hb,
    ite_eq_right hn, ite_eq_left hc, map_smul, ← mul_smul, ← hχ, smul_comm] at h
  exact smul_right_injective _ (sign_ne_zero K _ _) h

omit [CharZero K] in
theorem scale_positive {χ : L → K} (hg : Aut g) (hm : ∀ a b, χ (a+b) = χ a * χ b)
    (hs : ∀ i, g (rv K (e i)) = χ (e i) • rv K (e i))
    (ha : Rt a) (hp : Positive a) : g (rv K a) = χ a • rv K a := by
  suffices ∀ n : ℕ, ∀ b, Rt b → Positive b → ht b ≤ n → g (rv K b) = χ b • rv K b by
    exact this _ _ ha hp (Int.self_le_toNat _)
  intro n
  induction n with
  | zero =>
    intro b _ hb hn
    have := hb.ht_pos
    omega
  | succ n ih =>
    intro b hb hpos hn
    by_cases hs' : ∃ i, b = e i
    · obtain ⟨i,rfl⟩ := hs'
      exact hs i
    obtain ⟨i,hr,hp'⟩ := simple_sub hb hpos (not_exists.mp hs')
    have hl := ih _ hr hp' (by rw [ht_sub_simple]; omega)
    have h : Rt (b - e i + e i) := by rwa [sub_add_cancel]
    simpa only [sub_add_cancel] using root_pair hg hr (rt_e i) h hl (hs i) (hm _ _)

theorem diagonal_of_cartan (hg : Aut g) (ht : Tor g) (he : ∀ a, g (cor K a) = cor K a) :
    Diagonal g := by
  have scalar (a : L) (ha : Rt a) : ∃ z : K, z ≠ 0 ∧ g (rv K a) = z • rv K a := by
    obtain ⟨b,hb,z,hz,hu⟩ := image_root hg ht ha
    have e := cor_inj K ((image_cor hg ht ha hb hz hu).symm.trans (he a))
    exact ⟨z,hz,by rw [hu,e]⟩
  choose c hc hrv using fun i => scalar _ (rt_e i)
  let χ := fun a : L => ∏ i, (c i) ^ (a i)
  have ho : χ 0 = 1 := by simp [χ]
  have hm (a b : L) : χ (a+b) = χ a * χ b := by
    simp only [χ, Pi.add_apply, zpow_add₀ (hc _), Finset.prod_mul_distrib]
  have hs (i : I) : g (rv K (e i)) = χ (e i) • rv K (e i) := by
    have hc' : χ (e i) = c i := by
      unfold χ
      rw [Finset.prod_eq_single i]
      · simp [e]
      · intro j _ hji
        simp [e, Ne.symm hji]
      · simp
    rw [hc',hrv]
  refine ⟨χ,ho,hm,?_⟩
  rintro (a | i)
  · change g (rv K a.val) = χ a.val • rv K a.val
    rcases root_sign a.property with hp | hn
    · exact scale_positive hg hm hs a.property hp
    obtain ⟨z,_,hz⟩ := scalar _ a.property
    have hy := scale_positive hg hm hs (rt_neg a.property) hn
    have hh := hg.br (rv K a.val) (rv K (-a.val))
    rw [hz, hy, ad_smul, LinearMap.smul_apply, map_smul, rv_cor K a.property, map_neg,
      he, smul_smul] at hh
    have hzy : z * χ (-a.val) = 1 :=
      smul_left_injective K (neg_ne_zero.mpr (cor_ne K a.property))
        (hh.symm.trans (one_smul _ _).symm)
    have hχ := hm a.val (-a.val)
    rw [add_neg_cancel, ho] at hχ
    have hne : χ (-a.val) ≠ 0 := fun e => one_ne_zero (by rw [← hzy,e,mul_zero])
    rw [hz, mul_right_cancel₀ hne (hzy.trans hχ)]
  · change g (cor K (e i)) = χ 0 • cor K (e i)
    rw [he, ho, one_smul]

theorem aut_induction (P : Op K → Prop)
    (hd : ∀ h, Aut h → Diagonal h → P h)
    (hx : ∀ h, Aut h → ∀ c, Rt c → ∀ t, P (x c t * h) → P h)
    (hg : Aut g) : P g := by
  by_contra hn
  let Q := fun h => Aut h ∧ ¬P h
  have hQ (h : Op K) (hh : Q h) (c : L) (hc : Rt c) (t : K) : Q (x c t * h) :=
    ⟨(aut_x hc t).mul hh.1, fun hp => hh.2 (hx h hh.1 c hc t hp)⟩
  obtain ⟨h,⟨hh,he⟩,ht,hc⟩ :=
    stable_cartan Q (fun _ h => h.1) hQ (g := g) ⟨hg,hn⟩
  exact he (hd h hh (diagonal_of_cartan hh ht hc))

end AQ.Weyl
