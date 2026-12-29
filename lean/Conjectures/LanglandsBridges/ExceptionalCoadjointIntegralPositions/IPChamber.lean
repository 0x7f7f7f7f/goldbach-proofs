import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPOperators
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPChevalley
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Bruhat
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Weyl

/-! Apply EIC's abstract negative Bruhat decomposition to the transformations
of IPAffO, and read the middle transformation on root vectors. -/

noncomputable section
namespace IP.Rigidity

variable {k : Type} [Field k]

theorem split_word (M : IPAffO.EndM k)
    (hw : M ∈ EIC.rootWords (IPAffO.T (K := k))) :
    ∃ b ∈ EIC.lower (IPAffO.T (K := k)), ∃ w ∈ EIC.normalizer (IPAffO.T (K := k)),
      ∃ c ∈ EIC.lower (IPAffO.T (K := k)), M = b * w * c := by
  have ids := IPAffO.ids k
  refine EIC.bruhat EIC.bruhatRoots IPAffO.T (fun a _ => ids.zero a)
    (fun a ha => ids.add ((root_iff a).mpr ha)) ?_ ?_ M hw
  · intro a b ha hb _ hne z u
    have ha' := (root_iff a).mpr ha
    have hb' := (root_iff b).mpr hb
    by_cases h : IPMX8.root (a+b)
    · obtain ⟨v,_,he⟩ := ids.braid ha' hb' h z u
      exact Or.inr ⟨(root_iff _).mp h, _, he⟩
    · exact Or.inl (ids.comm ha' hb' hne h z u)
  · intro i t ht a ha z
    obtain ⟨v,_,hv,_⟩ := ids.conj ((root_iff _).mpr (EIC.rt_e i)) ((root_iff a).mpr ha) ht
    rw [← sigma_refl]
    exact ⟨_,hv z⟩

theorem middle_word (M : IPAffO.EndM k) (hw : M ∈ EIC.normalizer (IPAffO.T (K := k))) :
    ∃ l : List N, ∀ a : D, IPMX8.root a → ∃ t : k, t ≠ 0 ∧
      M (IPMX8.E a) = t • IPMX8.E (EIC.weyl l a) := by
  unfold EIC.normalizer at hw
  induction hw using Submonoid.closure_induction_left with
  | one =>
    refine ⟨[], fun a _ => ⟨1,one_ne_zero,?_⟩⟩
    rw [one_smul, EIC.weyl_nil]
    rfl
  | mul_left A hA B _ ih =>
    obtain ⟨i,z,hz,rfl⟩ := hA
    obtain ⟨l,hl⟩ := ih
    refine ⟨i :: l, ?_⟩
    intro a ha
    obtain ⟨t,ht,he⟩ := hl a ha
    have hu := (root_iff _).mpr (EIC.rt_e i)
    have hv := (root_iff _).mpr (EIC.weyl_rt l ((root_iff _).mp ha))
    have heta : (IPAffO.eta (EIC.e i) (EIC.weyl l a) : k) ≠ 0 := by
      rcases IPAffO.eta_sign (K := k) (EIC.e i) (EIC.weyl l a) with h|h <;> simp [h]
    refine ⟨t * (IPAffO.eta (EIC.e i) (EIC.weyl l a) * z ^ (-IPMX8.b (EIC.e i) (EIC.weyl l a))),
      mul_ne_zero ht (mul_ne_zero heta (zpow_ne_zero _ hz)), ?_⟩
    change IPAffO.N (EIC.e i) z (B (IPMX8.E a)) = _
    rw [he, map_smul, IPAffO.N_E hu hv hz, sigma_refl, EIC.weyl_cons, ← mul_smul]

end IP.Rigidity
end

/-! The effect of negative factors on linear tests and on the simple root values. -/

noncomputable section
namespace IP.Rigidity

variable {k : Type} [Field k] {W : Type} [AddCommGroup W] [Module k W]

def vanishes (κ : N → ℕ) (χ : IPMX8.M k →ₗ[k] W) : Prop :=
  ∀ a : D, IPMX8.root a → EIC.wt κ a < 0 → χ (IPMX8.E a) = 0

private theorem negative_step (κ : N → ℕ) (χ : IPMX8.M k →ₗ[k] W) (h : vanishes κ χ)
    {u : D} (hu : IPMX8.root u) (hn : EIC.ht u < 0) (z : k) :
    vanishes κ (χ.comp (IPAffO.T u z)) := by
  have hw : EIC.wt κ u ≤ 0 := Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (EIC.rt_neg_coord ((root_iff _).mp hu) hn i)
      (Int.natCast_nonneg _)
  intro a ha hwa
  have hne : a ≠ -u := by
    rintro rfl
    rw [EIC.wt_neg] at hwa
    omega
  have hz : χ (IPMX8.E (u+a)) = 0 := by
    by_cases hr : IPMX8.root (u+a)
    · exact h _ hr (by rw [EIC.wt_add]; omega)
    rw [IPMX8.E_nonroot _ hr, map_zero]
  rw [LinearMap.comp_apply, IPAffO.T_E hu ha, ite_eq_right hne, map_add, map_smul, hz,
    smul_zero, add_zero, h _ ha hwa]

theorem lower_iff (κ : N → ℕ) (χ : IPMX8.M k →ₗ[k] W) (M : IPAffO.EndM k)
    (hM : M ∈ EIC.lower (IPAffO.T (K := k))) :
    vanishes κ (χ.comp M) ↔ vanishes κ χ := by
  unfold EIC.lower at hM
  induction hM using Submonoid.closure_induction_left generalizing χ with
  | one => exact Iff.rfl
  | mul_left A hA B _ ih =>
    obtain ⟨u,hu,hn,z,rfl⟩ := hA
    have hr := (root_iff u).mpr hu
    refine (ih (χ.comp (IPAffO.T u z))).trans ⟨?_, fun h => negative_step κ χ h hr hn z⟩
    intro h a ha hw
    have hx := negative_step κ _ h hr hn (-z) a ha hw
    rw [LinearMap.comp_apply, LinearMap.comp_apply, IPAffO.T_cancel hr] at hx
    exact hx

theorem lower_character (χ : IPMX8.M k →ₗ[k] k)
    (hc : ∀ a : D, IPMX8.root a → (χ (IPMX8.E a) ≠ 0 ↔ EIC.ht a = 1))
    (hz : ∀ v : D, χ (IPMX8.H v) = 0) (M : IPAffO.EndM k)
    (hM : M ∈ EIC.lower (IPAffO.T (K := k))) :
    (∀ v : D, χ (M (IPMX8.H v)) = 0) ∧
      ∀ a : D, IPMX8.root a → EIC.ht a ≤ 1 → χ (M (IPMX8.E a)) = χ (IPMX8.E a) := by
  unfold EIC.lower at hM
  induction hM using Submonoid.closure_induction_right with
  | one => exact ⟨hz, fun _ _ _ => rfl⟩
  | mul_right A _ B hB ih =>
    obtain ⟨u,hu,hn,z,rfl⟩ := hB
    have hr := (root_iff u).mpr hu
    have hlow (a : D) (ha : EIC.ht a < 1) : χ (A (IPMX8.E a)) = 0 := by
      by_cases h : IPMX8.root a
      · rw [ih.2 a h ha.le]
        by_contra h'
        exact ha.ne ((hc a h).mp h')
      rw [IPMX8.E_nonroot _ h, map_zero, map_zero]
    have hu0 := hlow u (by omega)
    constructor
    · intro v
      change χ (A (IPAffO.T u z (IPMX8.H v))) = 0
      rw [IPAffO.T_H hr, map_sub, map_smul, map_sub, map_smul, ih.1, hu0, smul_zero, sub_zero]
    · intro a ha hht
      change χ (A (IPAffO.T u z (IPMX8.E a))) = _
      rw [IPAffO.T_E hr ha]
      split
      · rw [map_add, map_sub, map_smul, map_smul, map_add, map_sub, map_smul, map_smul,
          ih.2 a ha hht, ih.1, hu0, smul_zero, smul_zero, sub_zero, add_zero]
      · have hne := hlow (u+a) (by rw [EIC.ht_add]; omega)
        rw [map_add, map_smul, map_add, map_smul, ih.2 a ha hht, hne, smul_zero, add_zero]

end IP.Rigidity
end

/-! As in the chamber argument of EIC.Flag, test simple vectors after
removing a lower factor. Here the test is a functional and the conclusion
is vanishing of the Cartan projection. -/

namespace IP
open Rigidity

theorem rigid {k : Type} [Field k] [CharP k 2] (κ : N → ℕ) (M : IPAffO.EndM k)
    (hw : M ∈ EIC.rootWords (IPAffO.T (K := k))) (χ : IPMX8.M k →ₗ[k] k)
    (hc : ∀ a : D, IPMX8.root a → (χ (IPMX8.E a) ≠ 0 ↔ EIC.ht a = 1))
    (hzero : ∀ v : D, χ (IPMX8.H v) = 0)
    (h0 : ∀ a : D, IPMX8.root a → EIC.wt κ a < 0 → χ (M (IPMX8.E a)) = 0) :
    ∀ a : D, IPMX8.root a → EIC.wt κ a < 0 → (M (IPMX8.E a)).1 = 0 := by
  obtain ⟨b,hb,w,hW,c,hC,rfl⟩ := split_word M hw
  have hχ := (lower_iff κ ((χ.comp b).comp w) c hC).mp h0
  obtain ⟨l,hl⟩ := middle_word w hW
  have hpos (i : N) : 0 ≤ EIC.wt κ (EIC.weyl l.reverse (EIC.e i)) := by
    by_contra! hneg
    have hi := (root_iff _).mpr (EIC.rt_e i)
    have hr := (root_iff _).mpr (EIC.weyl_rt l.reverse (EIC.rt_e i))
    obtain ⟨t,ht,he⟩ := hl _ hr
    have hz := hχ _ hr hneg
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he, EIC.weyl_right_inv,
      map_smul, map_smul, smul_eq_mul,
      (lower_character χ hc hzero b hb).2 _ hi (EIC.ht_e i).le] at hz
    exact mul_ne_zero ht ((hc _ hi).mpr (EIC.ht_e i)) hz
  have hp (a : D) : EIC.wt κ (EIC.weyl l a) = EIC.wt κ a := by
    have he := EIC.weyl_chamber κ l.reverse hpos (EIC.weyl l a)
    rw [EIC.weyl_left_inv] at he
    exact he.symm
  let π : IPMX8.M k →ₗ[k] (N → k) := LinearMap.fst k _ _
  have hb0 := (lower_iff κ π b hb).mpr (fun _ _ _ => rfl)
  apply (lower_iff κ ((π.comp b).comp w) c hC).mpr
  intro a ha hn
  obtain ⟨t,_,he⟩ := hl a ha
  have hroot := (root_iff _).mpr (EIC.weyl_rt l ((root_iff a).mp ha))
  rw [LinearMap.comp_apply, he, map_smul, hb0 _ hroot (by rwa [hp]), smul_zero]

end IP

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

/-! The principal character over the residue field and its extension
off the node support. A negative exterior coordinate cannot be removed
by adding any root of the subsystem. -/

variable {n : ℕ}

def basic (k : Type) [Field k] : Dual k :=
  form (fun u => if EIC.ht u = 1 then 1 else 0) 0

theorem basic_E (k : Type) [Field k] {u : D} (hu : IPMX8.root u) :
    basic k (IPMX8.E u) = if EIC.ht u = 1 then 1 else 0 :=
  form_E _ _ hu

theorem basic_test (k : Type) [Field k] (u : D) (hu : IPMX8.root u) :
    basic k (IPMX8.E u) ≠ 0 ↔ EIC.ht u = 1 := by
  simp [basic_E k hu]

theorem basic_H (k : Type) [Field k] (v : D) : basic k (IPMX8.H v) = 0 := by
  simp [basic,form_H]

theorem basic_exterior (w : List (D × k)) (hw : ∀ g ∈ w, pos n g.1)
    (a : D) (ha : IPMX8.root a) {i : N} (hi : i ∉ rootsys n) (hn : a i < 0) :
    basic k (Op w (IPMX8.E a)) = 0 := by
  induction w using List.reverseRecOn generalizing a with
  | nil =>
    have hn' : a ≤ 0 := (IPMX8.root_sign ha).resolve_right fun hp => hn.not_ge (hp i)
    have h : EIC.ht a ≤ 0 := Finset.sum_nonpos fun j _ => hn' j
    change basic k (IPMX8.E a) = 0
    rw [basic_E k ha,ite_eq_right (by omega)]
  | append_singleton w g ih =>
    have hr := hw g (by simp)
    have ho := hr.1 i hi
    have hneq : a ≠ -g.1 := by
      intro he
      simp [he,ho] at hn
    have ht : ∀ g ∈ w, pos n g.1 := fun b hb => hw b (by simp [hb])
    have hz : basic k (Op w (IPMX8.E (g.1+a))) = 0 := by
      by_cases he : IPMX8.root (g.1+a)
      · exact ih ht _ he (by simpa [ho] using hn)
      rw [IPMX8.E_nonroot _ he,map_zero,map_zero]
    rw [Op_append,Op_cons,show Op ([] : List (D × k)) = 1 from rfl,mul_one]
    change basic k (Op w (IPAffO.T g.1 g.2 (IPMX8.E a))) = 0
    rw [IPAffO.T_E (pos_root hr) ha,ite_eq_right hneq,map_add,map_smul,map_add,map_smul,
      ih ht _ ha hn,hz,smul_zero,add_zero]

theorem Op_word (w : List (D × k)) (hw : ∀ g ∈ w, pos n g.1) :
    Op w ∈ EIC.rootWords (IPAffO.T (K := k)) := by
  induction w with
  | nil => exact Submonoid.one_mem _
  | cons g w ih =>
    rw [Op_cons]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure
      ⟨_,pos_rt (hw _ List.mem_cons_self),g.2,rfl⟩)
      (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)))

theorem ht_criterion {s : D} (hs : signed n s) :
    (∃ i ∈ rootsys n, s = -e i) ↔ EIC.ht (-s) = 1 := by
  constructor
  · rintro ⟨i,_,rfl⟩
    rw [neg_neg]
    exact EIC.ht_e i
  intro h
  have ha : IPAffO.rt false (-s) :=
    ⟨(IPMX8.root_neg_iff _).mpr hs.root,fun _ he => (he (.inl rfl)).elim⟩
  obtain ⟨i,_,he⟩ := IPAffO.rt_simple ha h
  have hid : IPMX8.e i = e i := by
    funext j
    simp [IPMX8.e,e,eq_comm]
  rw [hid] at he
  have he' : s = -e i := by rw [← he,neg_neg]
  refine ⟨i,?_,he'⟩
  by_contra hi
  have hv := hs.supp i hi
  simp [he',e] at hv

end IP
end
