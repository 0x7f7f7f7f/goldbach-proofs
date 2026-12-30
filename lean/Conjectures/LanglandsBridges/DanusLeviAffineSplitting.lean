import Mathlib

theorem Conjectures.LanglandsBridges.DanusLeviAffineSplitting : (by
  classical
  exact
    ∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
      (ρ : Representation k G V) (c : G → V),
      (∀ g h, c (g*h) = c g + ρ g (c h)) →
      (∀ σ : Representation k G (V × k),
        (∀ g (x : V), σ g (x,0) = (ρ g x,0)) →
        (∀ g (x : V × k), (σ g x).2 = x.2) →
        ∃ U : Submodule k (V × k), IsCompl (LinearMap.ker (LinearMap.snd k V k)) U ∧
          ∀ g x, x ∈ U → σ g x ∈ U) →
      ∃ v : V, ∀ g, c g = v - ρ g v) := by
  classical
  intro k G V _ _ _ _ ρ c hc hs
  have h1 : c 1 = 0 := by simpa using (hc 1 1).symm
  let σ : Representation k G (V × k) :=
    { toFun := fun g =>
        { toFun := fun x => (ρ g x.1 + x.2 • c g,x.2)
          map_add' := by intros; simp [add_smul]; abel
          map_smul' := by intros; simp [smul_add,smul_smul] }
      map_one' := by ext x <;> simp [h1]
      map_mul' := by
        intro g h
        ext x <;> simp [hc,smul_add,add_assoc,add_comm,add_left_comm] }
  obtain ⟨U,hU,hu⟩ := hs σ (by intros; simp [σ]) (by intros; rfl)
  have hm : ((0,1) : V × k) ∈ LinearMap.ker (LinearMap.snd k V k) ⊔ U := by
    rw [hU.sup_eq_top]; trivial
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hm
  change x.2 = 0 at hx
  have h2 : y.2 = 1 := by simpa [hx] using congrArg Prod.snd he
  refine ⟨y.1,fun g => ?_⟩
  have hzero : σ g y - y = 0 := Submodule.disjoint_def.mp hU.disjoint _
    (by change (σ g y - y).2 = 0; simp [σ]) (U.sub_mem (hu g y hy) hy)
  have hey := congrArg Prod.fst (sub_eq_zero.mp hzero)
  change ρ g y.1 + y.2 • c g = y.1 at hey
  rw [h2, one_smul] at hey
  exact eq_sub_of_add_eq (by rw [add_comm]; exact hey)
