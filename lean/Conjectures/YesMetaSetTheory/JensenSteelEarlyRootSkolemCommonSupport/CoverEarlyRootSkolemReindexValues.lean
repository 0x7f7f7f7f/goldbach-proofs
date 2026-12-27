import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport.CoverEarlyRootSkolemReindexQuotient

/-! # 已有定向极限中 Skolem 代表的跨支撑值

源内代表的规范拉回与实际背景拉回是同一张函数图。用旧商证书
识别两侧共同分量里的值，并读取原子比较。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_reindex_repr_l
    {ω κ K X R ℓ F J O Z₀ A p T S q C W m l a v Q r f k H : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ ℓ X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A p T S) (limit : Di_limit_d A p T S q C W)
    (hm : M.mem m ω) (hl : M.mem l ω) (hvJ : M.mem v J) (hv : Fn0_d l ℓ v)
    (qs : Ep_space_d κ l Q) (rr : Fn0_d m l r) (ra : Cp0_d m l ℓ r v a)
    (pull : Ep_pull_d κ X m l r f k) (value : Ep_repr_d q a f H) :
    Ep_repr_d q v k H := by
  obtain_dep ⟨D, ds, ff⟩ := pull.1
  have fX := (value.source_l Z family system limit).1
  obtain_dep ⟨k₀, _, _, pull₀, value₀⟩ := ep_repr_reindex_l Z source family system limit
    hm hl rr hvJ hv ra ds qs fX ff value
  have same := ep_pull_unique_l (ZF.modelsKP Z) rr pull₀ pull
  exact same ▸ value₀

private theoremₛ js_reindex_values_l
    {ω κ K K' X R Y S ℓ ℓ' F F' J O Z₀ A p T V q C W J' O' Z₀' A' p' T' V' q' C' W'
      m n l a b a' b' v v' Q r t U V₀ f g f' g' k h k' h' H P H' P' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A p T V) (limit : Di_limit_d A p T V q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A' p' T' V') (limit' : Di_limit_d A' p' T' V' q' C' W')
    (hm : M.mem m ω) (hn : M.mem n ω) (hl : M.mem l ω) (qs : Ep_space_d κ l Q)
    (hvJ : M.mem v J) (hv'J : M.mem v' J') (hv : Fn0_d l ℓ v) (hv' : Fn0_d l ℓ' v')
    (rr : Fn0_d m l r) (tt : Fn0_d n l t)
    (ra : Cp0_d m l ℓ r v a) (tb : Cp0_d n l ℓ t v b)
    (ra' : Cp0_d m l ℓ' r v' a') (tb' : Cp0_d n l ℓ' t v' b')
    (vU : Rd_entry_d v U F) (vV : Rd_entry_d v' V₀ F')
    (fk : Ep_pull_d κ X m l r f k) (gh : Ep_pull_d κ X n l t g h)
    (fk' : Ep_pull_d κ Y m l r f' k') (gh' : Ep_pull_d κ Y n l t g' h')
    (eq : Rp_eq_d X U k h ↔ Rp_eq_d Y V₀ k' h') (rel : Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R k h ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Y V₀ S k' h')
    (fv : Ep_repr_d q a f H) (gv : Ep_repr_d q b g P) (fv' : Ep_repr_d q' a' f' H') (gv' : Ep_repr_d q' b' g' P') :
    (H = P ↔ H' = P') ∧ (Rd_entry_d H P W ↔ Rd_entry_d H' P' W') := by
  have kv := js_reindex_repr_l Z source family system limit hm hl hvJ hv qs rr ra fk fv
  have hw := js_reindex_repr_l Z source family system limit hn hl hvJ hv qs tt tb gh gv
  have kv' := js_reindex_repr_l Z target family' system' limit' hm hl hv'J hv' qs rr ra' fk' fv'
  have hw' := js_reindex_repr_l Z target family' system' limit' hn hl hv'J hv' qs tt tb' gh' gv'
  have old := ep_repr_atoms_l Z family system limit vU kv hw
  have new := ep_repr_atoms_l Z family' system' limit' vV kv' hw'
  exact ⟨old.1.trans (eq.trans new.1.symm), old.2.trans (rel.trans new.2.symm)⟩

/-- 将两份 Skolem 图的实际共同分量比较接入已有的定向极限。 -/
theoremₛ js_cover_early_root_skolem_reindex_values_l
    {ω κ K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ m n D E
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W a₁ a₂ a₁' a₂'
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A α γ L c₀ R₀ ρ u₀ a i h j f g f' g' H P H' P' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀) (limit : Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (length : Rd_entry_d ℓ ℓ' σ) (fF : Rd_entry_d F F' σ)
    (a₁σ : Rd_entry_d a₁ a₁' σ) (a₂σ : Rd_entry_d a₂ a₂' σ)
    (hm : M.mem m ω) (hn : M.mem n ω)
    (ha₁ : Fn0_d m ℓ a₁) (ha₂ : Fn0_d n ℓ a₂)
    (ds : Ep_space_d κ m D) (es : Ep_space_d κ n E)
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uX : M.mem u₀ X) (aX : M.mem a X) (iX : M.mem i X) (hX : M.mem h X) (jX : M.mem j X)
    (ff : Js_early_root_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f)
    (gg : Js_early_root_skolem_graph_d (ZF.modelsKP Z) E A X L u₀ h j g)
    (ff' : Fn0_d D Y f') (gg' : Fn0_d E Y g')
    (fm : ∀ s x y, M.mem s D → Rd_entry_d s x f → Rd_entry_d x y π → Rd_entry_d s y f')
    (gm : ∀ s x y, M.mem s E → Rd_entry_d s x g → Rd_entry_d x y π → Rd_entry_d s y g')
    (fv : Ep_repr_d q a₁ f H) (gv : Ep_repr_d q a₂ g P)
    (fv' : Ep_repr_d q' a₁' f' H') (gv' : Ep_repr_d q' a₂' g' P') :
    (H = P ↔ H' = P') ∧ (Rd_entry_d H P W ↔ Rd_entry_d H' P' W') := by
  obtain_dep ⟨_, v, v', _, _, _, _, _, _, _, _, _, hl, hvJ, _, hvIndex, qs, rr, tt, hv, hv', ra, tb, ra', tb',
      vU, vV, fk, gh, fk', gh', eq, rel, _⟩ :=
    js_cover_early_root_skolem_reindex_quotient_l Z source mx my root owner owner' mn mn' map κfixed low agree agree'
      family family' system length fF (fv.index_l Z system limit) (gv.index_l Z system limit)
      a₁σ a₂σ hm hn ha₁ ha₂ ds es oa hx og order sx projectum lt uX aX iX hX jX ff gg ff' gg' fm gm
  exact js_reindex_values_l Z source target family family' system limit system' limit'
    hm hn hl qs hvJ ((system'.indices v').mpr hvIndex) hv hv' rr tt ra tb ra' tb' vU vV fk gh fk' gh' eq rel fv gv fv' gv'

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
