import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNameAtoms

/-! # Skolem 名字子结构及其内部公式真值

从原极限实际分离有名字的值。在目标极限分离这些名字的复制值。
跨支撑原子比较使此对应成为一张双射图，任意内部公式都能沿图回读。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一对实际极限上，有证书的 Skolem 值与它们的复制值形成同构。
    图的每一行保留原支撑、两侧实际函数和两侧商值的可回读证书。 -/
theoremₛ js_early_skolem_named_iso_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W cC J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W' cC'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (length : Rd_entry_d ℓ ℓ' σ) (fF : Rd_entry_d F F' σ)
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀) (limit : Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀') (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (ambient : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cC C W) (ambient' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cC' C' W')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₁)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π) (nonempty : ∃ H, Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u₀ q H) :
    ∃ U U' B₀ B₁ V V' k,
      Ssub_d (kp_pair_l (ZF.modelsKP Z)) cC B₀ C W U V ∧ Ssub_d (kp_pair_l (ZF.modelsKP Z)) cC' B₁ C' W' U' V' ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U U' ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ B₁ U U' k ∧
      (∀ H, M.mem H U ↔ Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u₀ q H) ∧
      (∀ H H', Rd_entry_d H H' k ↔ M.mem H U ∧
        Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H') := by
  obtainₛ U, names := ⟪H ∈ C | Js_early_skolem_value_d(ω, κ, ℓ, X, A, L, u₀, q, H)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ U', copies := ⟪H' ∈ C' |
    ∃ H ∈ U, Js_early_skolem_match_d(ω, κ, ℓ, X, Y, A, B, L, P, u₀, u₁, q, q', π, σ, H, H')⟫ using (kp_pair_l (ZF.modelsKP Z))
  have named H : M.mem H U ↔ Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u₀ q H := by
    refine (names H).trans ⟨And.right, fun n => ⟨?_, n⟩⟩
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, rep⟩ := n
    obtain_dep ⟨_, _, _, _, edge⟩ := rep
    exact (limit.projection.bound_l edge).2
  have bounds {H H'} (h : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H') :
      M.mem H' C' := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rep⟩ := h
    obtain_dep ⟨_, _, _, _, edge⟩ := rep
    exact (limit'.projection.bound_l edge).2
  have lift {H} (hn : M.mem H U) := js_early_skolem_match_exists_l Z source target mx my root crit
    owner owner' mn mn' map length family family' system limit system' limit'
    oa hx ob hy og hl od hp sx sy skolem uu ((named H).mp hn)
  have atoms {H E H' E'} (h : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H')
      (e : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ E E') :
      (H = E ↔ H' = E') ∧ (Rd_entry_d H E W ↔ Rd_entry_d H' E' W') :=
    js_early_skolem_match_atoms_l Z source target mx my root crit owner owner' mn mn' map
      κfixed low agree agree' length fF family family' system limit system' limit'
      oa hx og hl sx projectum lt uu h e
  obtainₛ k, fn, rows := ⟪H ∈ U ↦ H' ∈ U' |
    Js_early_skolem_match_d(ω, κ, ℓ, X, Y, A, B, L, P, u₀, u₁, q, q', π, σ, H, H')⟫ using (kp_pair_l (ZF.modelsKP Z))
  case unique =>
    intro H _ H' E' h e
    exact (atoms h e).1.mp rfl
  case bound =>
    exact fun H H' hU h => (copies H').mpr ⟨bounds h, H, hU, h⟩
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U U' := by
    refine ⟨⟨fn, fun H E F h e => (atoms ((rows H F).mp h).2 ((rows E F).mp e).2).1.mpr rfl⟩, ?_⟩
    intro H' hU'
    obtain_dep ⟨_, H, hU, h⟩ := (copies H').mp hU'
    exact ⟨H, hU, (rows H H').mpr ⟨hU, h⟩⟩
  obtain_dep ⟨H, h⟩ := nonempty
  have hU := (named H).mpr h
  obtain_dep ⟨H', hU', _⟩ := fn.2.2 H hU
  obtain_dep ⟨B₀, V, sub⟩ := smdl_substructure_l (kp_pair_l (ZF.modelsKP Z)) Z ambient (fun x hx => ((names x).mp hx).1) ⟨H, hU⟩
  obtain_dep ⟨B₁, V', sub'⟩ := smdl_substructure_l (kp_pair_l (ZF.modelsKP Z)) Z ambient' (fun x hx => ((copies x).mp hx).1) ⟨H', hU'⟩
  have relation {E D E' D'} (e : Rd_entry_d E E' k) (d : Rd_entry_d D D' k) :
      Rd_entry_d E D V ↔ Rd_entry_d E' D' V' := by
    have left := (sub.relation E D).trans
      ((and_iff_right (fn.input_mem_of_pairMember e)).trans (and_iff_right (fn.input_mem_of_pairMember d)))
    have right := (sub'.relation E' D').trans
      ((and_iff_right (fn.output_mem_of_pairMember e)).trans (and_iff_right (fn.output_mem_of_pairMember d)))
    exact left.trans ((atoms ((rows E E').mp e).2 ((rows D D').mp d).2).2.trans right.symm)
  exact ⟨U, U', B₀, B₁, V, V', k, sub, sub', bij,
    smap_of_iso_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega sub.target sub'.target bij (fun _ _ _ _ e d => relation e d), named, rows⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
