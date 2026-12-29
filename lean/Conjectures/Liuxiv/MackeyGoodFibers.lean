import Mathlib

theorem Conjectures.Liuxiv.MackeyGoodFibers : (∀ (G K : Type) [Group G] [Field K] (H J : Subgroup G) (ψ : H →* Kˣ)
  (S : Set G) (W : Submodule K (G → K)),
  (∀ x, ∃! s : S, ∃ (h : H) (j : J), x = h.val * s.val * j.val) →
  (∀ f, f ∈ W ↔ ∀ (h : H) (x : G) (j : J), f (h.val * x * j.val) = (ψ h : K) * f x) →
  let good := fun s : S => ∀ h : H, s.val⁻¹ * h.val * s.val ∈ J → ψ h = 1
  (∀ (f : W) (s : S), ¬good s → f.val s.val = 0) ∧
    ∃ e : W ≃ₗ[K] ({s : S // good s} → K), ∀ f s, e f s = f.val s.val.val) := by
  classical
  intro G K _ _ H J ψ S W hu hw good
  have kill : ∀ (f : W) (s : S), ¬good s → f.val s.val = 0 := by
    intro f s hs
    by_contra hn
    apply hs
    intro h hh
    let j : J := ⟨s.val⁻¹ * h.val * s.val, hh⟩
    have eq : h.val * s.val * (j⁻¹ : J).val = s.val := by
      simp [j, mul_assoc]
    have a := (hw _).mp f.property h s.val j⁻¹
    rw [eq] at a
    apply Units.ext
    apply mul_right_cancel₀ hn
    rw [Units.val_one, one_mul, ← a]
  refine ⟨kill, ?_⟩
  let T : W →ₗ[K] ({s : S // good s} → K) :=
    { toFun := fun f s => f.val s.val.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices Function.Bijective T from ⟨LinearEquiv.ofBijective T this, fun _ _ => rfl⟩
  constructor
  · intro f g hfg
    apply Subtype.ext
    funext x
    obtain ⟨s, ⟨h,j,rfl⟩, _⟩ := hu x
    rw [(hw _).mp f.property, (hw _).mp g.property]
    by_cases hs : good s
    · exact congrArg ((ψ h : K) * ·) (congrFun hfg ⟨s,hs⟩)
    · rw [kill f s hs, kill g s hs]
  · intro u
    let val : S → K := fun s => if h : good s then u ⟨s,h⟩ else 0
    have ex : ∀ x, ∃ s : S, ∃ (h : H) (j : J), x = h.val * s.val * j.val :=
      fun x => (hu x).exists
    choose r l p he using ex
    let f : G → K := fun x => (ψ (l x) : K) * val (r x)
    have hf : ∀ (h : H) (s : S) (j : J),
        f (h.val * s.val * j.val) = (ψ h : K) * val s := by
      intro h s j
      let x := h.val * s.val * j.val
      have e : r x = s := (hu x).unique ⟨l x,p x,he x⟩ ⟨h,j,rfl⟩
      change (ψ (l x) : K) * val (r x) = _
      rw [e]
      by_cases hs : good s
      · have aux := he x
        rw [e] at aux
        have hj : s.val⁻¹ * (↑((l x)⁻¹ * h) : G) * s.val = (p x).val * (j.val)⁻¹ := by
          apply (mul_right_cancel (b := j.val))
          change s.val⁻¹ * ((l x).val⁻¹ * h.val) * s.val * j.val = _
          simp only [mul_assoc, inv_mul_cancel, mul_one]
          have ax : h.val * (s.val * j.val) = (l x).val * (s.val * (p x).val) := by
            simpa only [x, mul_assoc] using aux
          rw [ax, inv_mul_cancel_left, inv_mul_cancel_left]
        have a := hs ((l x)⁻¹ * h) (by rw [hj]; exact J.mul_mem (p x).property (J.inv_mem j.property))
        rw [map_mul, map_inv, inv_mul_eq_one] at a
        rw [a]
      · simp [val,hs]
    have ok : f ∈ W := by
      apply (hw f).mpr
      intro h x j
      obtain ⟨s,⟨h',j',rfl⟩,_⟩ := hu x
      rw [hf, show h.val * (h'.val * s.val * j'.val) * j.val =
          (h*h').val * s.val * (j'*j).val by simp [mul_assoc], hf, map_mul, Units.val_mul, mul_assoc]
    refine ⟨⟨f,ok⟩, ?_⟩
    funext s
    change f s.val.val = _
    simpa [val,s.property] using hf 1 s.val 1
