import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.OpenCellThreePuncturedFourierComparisons : (by
  classical
  exact
    ∀ (k E U : Type) [Field k] [CharP k 3] [Field E] [CharZero E]
      [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      (z : E), z^3 = 1 → z ≠ 1 →
      let X := Module.Dual k U
      let AS := fun u : U => {t : X × k // t.2^3 - t.2 = t.1 u}
      let prod := fun u : U => {l : X // l u = 0} × k
      let deck := fun u (v : AS u) (w : AS u) =>
        w.val.1 = v.val.1 ∧ w.val.2 = v.val.2 + 1
      let chart := fun u =>
        ∃ e : prod u ≃ AS u,
          (∀ p, (e p).val.2 = p.2) ∧
          (∀ p, deck u (e p) (e (p.1,p.2+1))) ∧
          (∀ p q, ((e p).val.1 = (e q).val.1 ↔
            p.1 = q.1 ∧ ∃ a : Fin 3, q.2 = p.2 + (a.val : k)))
      (∀ u : U, (u ≠ 0 → chart u)) ∧
      ∀ (C S : Type) [CategoryTheory.Category.{0} C]
        (dim : C → S → ℤ → ℕ),
        let H := fun A B : C => Quiver.Hom A B
        let c := fun {A B D : C} (f : H A B) (g : H B D) =>
          CategoryTheory.CategoryStruct.comp f g
        let V := fun F s j => Fin (dim F s j) → E
        ∀ (test : ∀ A B : C, H A B → ∀ (s : S) (j : ℤ), V A s j →ₗ[E] V B s j)
          (pt : S → U)
          (F : Fin 3 → C) (G : C)
          (e : CategoryTheory.Iso (F 0) G) (a : H (F 0) (F 1)) (b : H (F 1) (F 2))
          (Z : Fin 2 → C),
          (∀ s, pt s ≠ 0) →
          (∀ A B f, ((∀ s j, Function.Bijective (test A B f s j)) →
            CategoryTheory.IsIso f)) →
          (∀ i s j, (chart (pt s) →
            ∃ (n : ℕ) (u : V (Z i) s j →ₗ[E] (Fin n → E))
              (g : Module.End E (Fin n → E)),
              Function.Injective u ∧ (∀ x, g (u x) = z • u x) ∧ ∀ y, g y = y)) →
          (∀ s j,
            (∃ (l : V (Z 0) s (j-1) →ₗ[E] V (F 0) s j)
              (r : V (F 1) s j →ₗ[E] V (Z 0) s j),
              LinearMap.range l = LinearMap.ker (test _ _ a s j) ∧
              LinearMap.range (test _ _ a s j) = LinearMap.ker r) ∧
            (∃ (l : V (Z 1) s j →ₗ[E] V (F 1) s j)
              (r : V (F 2) s j →ₗ[E] V (Z 1) s (j+1)),
              LinearMap.range l = LinearMap.ker (test _ _ b s j) ∧
              LinearMap.range (test _ _ b s j) = LinearMap.ker r)) →
          (∀ i s j, Subsingleton (V (Z i) s j)) ∧
          CategoryTheory.IsIso a ∧ CategoryTheory.IsIso b ∧
          ∃! f : ∀ i, CategoryTheory.Iso (F i) G,
            f 0 = e ∧ c a (f 1).hom = (f 0).hom ∧ c b (f 2).hom = (f 1).hom) := by
  classical
  intro k E U _ _ _ _ _ _ _ z hz hz' X AS prod deck chart
  have form (u : U) (hu : u ≠ 0) : chart u := by
    have hi : LinearIndepOn k (id : U → U) {u} := (linearIndepOn_singleton_iff k).mpr hu
    obtain ⟨w,hw⟩ := Module.exists_dual_forall_apply_eq_one hi
    have he : w u = 1 := hw u (Set.mem_singleton _)
    let g := fun y : k => y^3-y
    let F : prod u → AS u := fun p =>
      ⟨(p.1.val + g p.2 • w,p.2),by
        rw [LinearMap.add_apply,LinearMap.smul_apply,p.1.property,he,smul_eq_mul,mul_one,zero_add]
        ⟩
    let G : AS u → prod u := fun t =>
      (⟨t.val.1 - g t.val.2 • w,by
        rw [LinearMap.sub_apply,LinearMap.smul_apply,he,smul_eq_mul,mul_one]
        exact sub_eq_zero.mpr t.property.symm⟩,t.val.2)
    let e : prod u ≃ AS u :=
      { toFun := F, invFun := G
        left_inv := by
          intro p
          exact Prod.ext (Subtype.ext (add_sub_cancel_right ..)) rfl
        right_inv := by
          intro t
          exact Subtype.ext (Prod.ext (sub_add_cancel ..) rfl) }
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have shift (y : k) : g (y+1) = g y := by
      unfold g
      rw [add_pow_char]
      ring
    have fiber (a b : k) : g a = g b ↔ ∃ i : Fin 3, b = a + (i.val:k) := by
      constructor
      · intro h
        have h₃ : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
        have hs : (b-a)*(b-a-1)*(b-a+1) = 0 := by
          unfold g at h
          linear_combination -h - a*b*(b-a)*h₃
        rcases mul_eq_zero.mp hs with h|h
        · rcases mul_eq_zero.mp h with h|h
          · exact ⟨0, by simpa using sub_eq_zero.mp h⟩
          · refine ⟨1,?_⟩
            norm_num
            linear_combination h
        · refine ⟨2,?_⟩
          norm_num
          linear_combination h - h₃
      · rintro ⟨i,rfl⟩
        fin_cases i
        · simp
        · simpa using (shift a).symm
        · have h := (shift (a+1)).trans (shift a)
          norm_num
          rw [show a+2=a+1+1 by ring,h]
    refine ⟨e,fun p => rfl,fun p => ⟨?_,rfl⟩,?_⟩
    · change p.1.val + g (p.2+1) • w = p.1.val + g p.2 • w
      rw [shift]
    · intro p q
      change p.1.val + g p.2 • w = q.1.val + g q.2 • w ↔ _
      rw [←fiber]
      constructor
      · intro h
        have hx := congrArg (fun l : X => l u) h
        rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
          p.1.property,q.1.property,he,zero_add,zero_add,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hx
        rw [hx] at h
        exact ⟨Subtype.ext (add_right_cancel h),hx⟩
      · rintro ⟨hp,hg⟩
        rw [hp,hg]
  refine ⟨form,?_⟩
  intro C S _ dim H c V test pt F G e a b Z hpt detect hZ hseq
  have zero (i : Fin 2) (s : S) (j : ℤ) : Subsingleton (V (Z i) s j) := by
    obtain ⟨n,u,g,hu,hg,hy⟩ := hZ i s j (form _ (hpt s))
    have hf (x) : u x = 0 := by
      have h : (z-1) • u x = 0 := by rw [sub_smul,one_smul,←hg,hy,sub_self]
      exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz')
    exact ⟨fun x y => hu ((hf _).trans (hf _).symm)⟩
  have bij {A B L R : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup L]
      [AddCommGroup R] [Module E A] [Module E B] [Module E L] [Module E R]
      (hl : Subsingleton L) (hr : Subsingleton R) (f : A →ₗ[E] B)
      (h : ∃ (l : L →ₗ[E] A) (r : B →ₗ[E] R), LinearMap.range l = LinearMap.ker f ∧
         LinearMap.range f = LinearMap.ker r) : Function.Bijective f := by
    obtain ⟨l,r,h₁,h₂⟩ := h
    constructor
    · rw [←LinearMap.ker_eq_bot,←h₁]
      apply bot_unique
      rintro _ ⟨x,rfl⟩
      rw [hl.elim x 0,map_zero]
      exact Submodule.zero_mem _
    · rw [←LinearMap.range_eq_top,h₂]
      exact top_unique fun x _ => LinearMap.mem_ker.mpr (hr.elim _ _)
  have ha := detect _ _ a fun s j => bij (zero 0 s (j-1)) (zero 0 s j) _ (hseq s j).1
  have hb := detect _ _ b fun s j => bij (zero 1 s j) (zero 1 s (j+1)) _ (hseq s j).2
  let e₁ := (CategoryTheory.asIso a).symm.trans e
  let e₂ := (CategoryTheory.asIso b).symm.trans e₁
  let f : ∀ i, CategoryTheory.Iso (F i) G :=
    Fin.cons e (Fin.cons e₁ (Fin.cons e₂ (fun j => Fin.elim0 j)))
  have hf : f 0 = e ∧ c a (f 1).hom = (f 0).hom ∧ c b (f 2).hom = (f 1).hom :=
    ⟨rfl,CategoryTheory.IsIso.hom_inv_id_assoc a e.hom,
      CategoryTheory.IsIso.hom_inv_id_assoc b e₁.hom⟩
  refine ⟨zero,ha,hb,f,hf,?_⟩
  rintro l ⟨hl,hl₁,hl₂⟩
  have h₀ : l 0 = f 0 := hl.trans hf.1.symm
  have h₁ : l 1 = f 1 := CategoryTheory.Iso.ext ((CategoryTheory.cancel_epi a).mp
    (hl₁.trans ((congrArg CategoryTheory.Iso.hom h₀).trans hf.2.1.symm)))
  have h₂ : l 2 = f 2 := CategoryTheory.Iso.ext ((CategoryTheory.cancel_epi b).mp
    (hl₂.trans ((congrArg CategoryTheory.Iso.hom h₁).trans hf.2.2.symm)))
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
