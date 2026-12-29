import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.SymmetricPoleBoundarySurjection : (by
  classical
  exact
    ∀ (E : Type) [Field E] (a b c d h k l m n p q s t u : ℕ),
      let V := fun j : ℕ => Fin j → E
      ∀ (r : V a →ₗ[E] V b) (i : V a →ₗ[E] V c) (j : V c →ₗ[E] V d)
        (sp : V b →ₗ[E] V d)
        (R : V h →ₗ[E] V k) (e : V k →ₗ[E] V l) (o : V k →ₗ[E] V m)
        (I : V h →ₗ[E] V n) (J : V n →ₗ[E] V p) (Sp : V l →ₗ[E] V p)
        (δ : V b →ₗ[E] V q) (f : V q →ₗ[E] V k)
        (G : Module.End E (V q)) (g : Module.End E (V k))
        (x : V t →ₗ[E] V u) (y : V u →ₗ[E] V t)
        (w : V u →ₗ[E] V q) (π : V q →ₗ[E] V t)
        (P : Module.End E (V u))
        (z : V a →ₗ[E] V s)
        (adj : V b →ₗ[E] (V s × V t)),
        Function.Injective i → Function.Injective j → sp.comp r = j.comp i →
        Function.Injective I → Function.Injective J → Sp.comp (e.comp R) = J.comp I →
        LinearMap.ker o = LinearMap.range R → o.comp g = 0 →
        LinearMap.range δ = LinearMap.ker f → e.comp f = 0 → δ.comp r = 0 →
        g.comp f = f.comp G →
        y.comp x = LinearMap.id → π.comp w = y → G.comp w = w.comp P → P.comp x = x →
        Function.Surjective z → (∀ a, (adj (r a)).1 = z a) →
        (∀ b, (adj b).2 = π (δ b)) →
        Function.Surjective adj ∧
        Function.Injective r ∧
        LinearMap.range r ≤ LinearMap.ker ((LinearMap.snd E (V s) (V t)).comp adj) ∧
        a + t ≤ b) := by
  classical
  intro E _ a b c d h k l m n p q s t u V r i j sp R e o I J Sp δ f G g x y w π P z adj hi hj
    hr hI hJ hR ho hog hδ hef hδr hgf hy hw hG hP hz hadj hsnd
  have ri : Function.Injective r := by
    intro v v' h
    apply hi
    apply hj
    have h₁ : sp (r v) = j (i v) := DFunLike.congr_fun hr v
    have h₂ : sp (r v') = j (i v') := DFunLike.congr_fun hr v'
    rw [←h₁,←h₂,h]
  have lift (v : V t) : ∃ b : V b, (adj b).2 = v := by
    let a := w (x v)
    have hg : G a = a := by
      have h₁ : G (w (x v)) = w (P (x v)) := DFunLike.congr_fun hG _
      have h₂ : P (x v) = x v := DFunLike.congr_fun hP v
      exact h₁.trans (congrArg w h₂)
    have h : f a ∈ LinearMap.range R := by
      rw [←ho,LinearMap.mem_ker]
      have h₁ : g (f a) = f (G a) := DFunLike.congr_fun hgf a
      rw [hg] at h₁
      have h₂ : o (g (f a)) = 0 := DFunLike.congr_fun hog (f a)
      exact h₁ ▸ h₂
    obtain ⟨v',hv'⟩ := h
    have ez : e (f a) = 0 := DFunLike.congr_fun hef a
    have h₁ : Sp (e (R v')) = J (I v') := DFunLike.congr_fun hR v'
    rw [hv',ez,map_zero] at h₁
    have hv₀ : v' = 0 := by apply hI;apply hJ;rw [map_zero,map_zero,h₁]
    have hd : a ∈ LinearMap.range δ := by
      rw [hδ,LinearMap.mem_ker,←hv',hv₀,map_zero]
    obtain ⟨b,hb⟩ := hd
    refine ⟨b,?_⟩
    rw [hsnd,hb]
    have h₃ : π (w (x v)) = y (x v) := DFunLike.congr_fun hw _
    exact h₃.trans (DFunLike.congr_fun hy v)
  let L := (LinearMap.snd E (V s) (V t)).comp adj
  have hle : LinearMap.range r ≤ LinearMap.ker L := by
    rintro _ ⟨v,rfl⟩
    have h : δ (r v) = 0 := DFunLike.congr_fun hδr v
    change (adj (r v)).2 = 0
    rw [hsnd,h,map_zero]
  refine ⟨?_,ri,hle,?_⟩
  · rintro ⟨c,d⟩
    obtain ⟨b,hb⟩ := lift d
    obtain ⟨a,ha⟩ := hz (c-(adj b).1)
    refine ⟨r a+b,?_⟩
    have h : (adj (r a)).2 = 0 := hle (LinearMap.mem_range_self r a)
    rw [map_add,Prod.ext_iff]
    simp [hadj,ha,h,hb]
  · have h₁ := Submodule.finrank_mono hle
    rw [LinearMap.finrank_range_of_inj ri] at h₁
    have h₂ := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from lift),finrank_top] at h₂
    simp only [V,Module.finrank_fin_fun] at h₁ h₂
    omega
