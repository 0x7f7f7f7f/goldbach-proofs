import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceRecordRankLimit
import YesMetaZFC.SetTheory.Collection

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}
variable (k : M.Models KP)

private set_predicate Js_rank_property_d / js_rank_property_m (E τ r) in M using k.1 :=
  ⟪∀ a ∈ E, ∀ i ∈ τ, rd_entry0_sat_l(a, i, r) →
      (∀ j ∈ i, ∃ v ∈ E, v ∈ a ∧ rd_entry0_sat_l(v, j, r)) ∧
      (∀ v ∈ E, v ∈ a → ∀ j ∈ τ, rd_entry0_sat_l(v, j, r) → j ∈ i)⟫

private theoremₛ js_rank_property_delta_l {d} (E τ r : Term d) :
    (js_rank_property_m E τ r).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.conj (.forallMem _ (.existsMem _ (.conj (.mem ..) (rd_entry0_delta_l ..))))
      (.forallMem _ (.imp (.mem ..)
        (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))))))))

private set_predicate Js_rank_cert_d / js_rank_cert_m (E τ r) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(τ) ∧ sh_bijection_sat_l(r, E, τ) ∧ Js_rank_property_d(E, τ, r)⟫

private theoremₛ js_rank_cert_delta_l {d} (E τ r : Term d) :
    (js_rank_cert_m E τ r).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (sh_bijection_delta_l ..)
    (js_rank_property_delta_l ..))

private theoremₛ js_rank_cert_iff_l {E τ r : M.Domain} :
    Js_rank_cert_d k E τ r ↔ Or_subset_rank_d (kp_pair_l k) E τ r := by
  constructor
  · rintro ⟨ord, bij, property⟩
    refine ⟨ord, bij, fun a i ai j => ?_⟩
    have step := property a (bij.1.1.input_mem_of_pairMember ai)
      i (bij.1.1.output_mem_of_pairMember ai) ai
    exact ⟨step.1 j, fun ⟨v, hv, va, vj⟩ =>
      step.2 v hv va j (bij.1.1.output_mem_of_pairMember vj) vj⟩
  · rintro ⟨ord, bij, property⟩
    exact ⟨ord, bij, fun a _ i _ ai =>
      ⟨fun j hj => (property a i ai j).mp hj,
        fun v hv va j _ vj => (property a i ai j).mpr ⟨v, hv, va, vj⟩⟩⟩

private set_predicate Js_segment_cut_d / js_segment_cut_m (D β E) in M :=
  ⟪(∀ a ∈ E, a ∈ D ∧ a ∈ β) ∧ (∀ a ∈ D, a ∈ β → a ∈ E)⟫

private theoremₛ js_segment_cut_delta_l {d} (D β E : Term d) :
    (js_segment_cut_m D β E).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.mem ..))) (.forallMem _ (.imp (.mem ..) (.mem ..)))

private theoremₛ js_segment_cut_iff_l {D β E : M.Domain} :
    Js_segment_cut_d D β E ↔ ∀ a, M.mem a E ↔ M.mem a D ∧ M.mem a β := by
  constructor
  · intro h a
    exact ⟨h.1 a, fun ⟨ha, hb⟩ => h.2 a ha hb⟩
  · intro h
    exact ⟨fun a => (h a).mp, fun a ha hb => (h a).mpr ⟨ha, hb⟩⟩

private set_predicate Js_cert_packet_d / js_cert_packet_m (D β γ p) in M using k, k.1 :=
  ⟪∃ E ∈ p, ∃ τ ∈ p, ∃ r ∈ p, ∃ q ∈ p, ∃ s ∈ p,
      kpair0_sat_l(q, E, s) ∧ kpair0_sat_l(s, τ, r) ∧
      Js_segment_cut_d(D, β, E) ∧ τ ∈ γ ∧ Js_rank_cert_d(E, τ, r)⟫

private theoremₛ js_cert_packet_delta_l {d} (D β γ p : Term d) :
    (js_cert_packet_m D β γ p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..)
      (.conj (js_segment_cut_delta_l ..)
        (.conj (.mem ..) (js_rank_cert_delta_l ..)))))))))

private noncomputable def js_cert_packet_schema : Delta0BinarySchema 2 where
  code := closedₛ js_cert_packet_m (.bound 2) (.bound 1) (.bound 3) .newest
  delta0 := deltaₛ js_cert_packet_delta_l ..

private theoremₛ js_cert_packet_denote_l (h : M.Models KP) (D β γ p : M.Domain) :
    js_cert_packet_schema.toBinarySchema.denote
      (⟨Fin.cases D (fun _ => γ), fun _ => D⟩ : Env M 2) β p ↔
      Js_cert_packet_d h D β γ p := by
  unfold js_cert_packet_schema
  exact readₛ js_cert_packet_sat_l h ..

private theoremₛ js_cert_packet_image_l {code layer relation : M.Domain}
    (pairing : kpair_convention_l.Interpretation M)
    (smem : Smem_d pairing code layer relation) (tr : M.TransitiveSet layer)
    {n : Nat} (φ : Delta0BinarySchema n)
    (ρ : Env (smdl_structure_l pairing (R := relation) smem.1.2.1) n)
    (x y : (smdl_structure_l pairing (R := relation) smem.1.2.1).Domain) :
    φ.toBinarySchema.denote ρ x y ↔
      φ.toBinarySchema.denote (image_env_l Subtype.val ρ) x.val y.val := by
  rw [BinarySchema.denote_iff, BinarySchema.denote_iff]
  let L := smdl_structure_l pairing (R := relation) smem.1.2.1
  let val : L.Domain → M.Domain := Subtype.val
  have pushed : image_env_l val ((ρ.push x).push y) =
      ((image_env_l val ρ).push x.val).push y.val :=
    (image_env_push_l val (ρ.push x) y).trans
      (congrArg (fun η : Env M (n + 1) => η.push y.val) (image_env_push_l val ρ x))
  exact (smem_delta_image_l pairing smem tr φ.delta0 ((ρ.push x).push y)).trans
    (Iff.of_eq (congrArg (fun η => Formula.satisfies η φ.code.erase) pushed))

theoremₛ js_cert_packet_of_rank_l (Z : M.Models ZF) {X D β γ E τ r : M.Domain}
    (algebra : Sc_algebra_d X)
    (hE : M.mem E X) (hτ : M.mem τ X) (hr : M.mem r X)
    (cut : ∀ a, M.mem a E ↔ M.mem a D ∧ M.mem a β)
    (hτγ : M.mem τ γ) (rank : Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) E τ r) :
    ∃ p, M.mem p X ∧ Js_cert_packet_d (ZF.modelsKP Z) D β γ p := by
  let h := ZF.modelsKP Z
  obtain_dep ⟨s, hs, hpairS⟩ := algebra.kpair_l hτ hr
  obtain_dep ⟨q, hq, hpairQ⟩ := algebra.kpair_l hE hs
  obtain_dep ⟨p0, hp0, hp0spec⟩ := algebra.pair q q hq hq
  obtain_dep ⟨p1, hp1, hp1spec⟩ := algebra.insert_l hp0 hs
  obtain_dep ⟨p2, hp2, hp2spec⟩ := algebra.insert_l hp1 hE
  obtain_dep ⟨p3, hp3, hp3spec⟩ := algebra.insert_l hp2 hτ
  obtain_dep ⟨p4, hp4, hp4spec⟩ := algebra.insert_l hp3 hr
  have hq0 : M.mem q p0 := (hp0spec q).mpr (Or.inl rfl)
  have hs1 : M.mem s p1 := (hp1spec s).mpr (Or.inr rfl)
  have hE2 : M.mem E p2 := (hp2spec E).mpr (Or.inr rfl)
  have hτ3 : M.mem τ p3 := (hp3spec τ).mpr (Or.inr rfl)
  have hr4 : M.mem r p4 := (hp4spec r).mpr (Or.inr rfl)
  have hq4 : M.mem q p4 := (hp4spec q).mpr (Or.inl ((hp3spec q).mpr
    (Or.inl ((hp2spec q).mpr (Or.inl ((hp1spec q).mpr (Or.inl hq0)))))))
  have hs4 : M.mem s p4 := (hp4spec s).mpr (Or.inl ((hp3spec s).mpr
    (Or.inl ((hp2spec s).mpr (Or.inl hs1)))))
  have hE4 : M.mem E p4 := (hp4spec E).mpr (Or.inl ((hp3spec E).mpr (Or.inl hE2)))
  have hτ4 : M.mem τ p4 := (hp4spec τ).mpr (Or.inl hτ3)
  refine ⟨p4, hp4, E, hE4, τ, hτ4, r, hr4, q, hq4, s, hs4,
    hpairQ, hpairS, js_segment_cut_iff_l.mpr cut, hτγ, ?_⟩
  exact (js_rank_cert_iff_l h).mpr rank

theoremₛ js_source_cert_packet_collect_l
    (Z : M.Models ZF) {ω code relation predicate height layer boundOrdinal recordSet : M.Domain}
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code layer relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω layer relation)
    (layerValue : Ja_value_d predicate height layer)
    (kp : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := relation) smem.1.2.1).Models KP)
    (boundInLayer : M.mem boundOrdinal layer)
    (recordsInLayer : M.mem recordSet layer)
    (certificates : ∀ β, M.mem β boundOrdinal →
      ∃ E τ r, M.mem E layer ∧ M.mem τ layer ∧ M.mem r layer ∧
        (∀ a, M.mem a E ↔ M.mem a recordSet ∧ M.mem a β) ∧
        M.mem τ boundOrdinal ∧ Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) E τ r) :
    ∃ W, M.mem W layer ∧ ∀ β, M.mem β boundOrdinal →
      ∃ p, M.mem p W ∧
        Js_cert_packet_d (ZF.modelsKP Z)
          recordSet β boundOrdinal p := by
  let h := ZF.modelsKP Z
  let pairing := kp_pair_l h
  let L := smdl_structure_l pairing (R := relation) smem.1.2.1
  have tr : M.TransitiveSet layer := ja_value_trans_l (ZF.models_kpi_l Z) layerValue
  have algebra : Sc_algebra_d layer := theory.algebra_l _ h tr smem
  have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val :=
    smem_member_l pairing smem.1 smem.2 a b
  let φ := js_cert_packet_schema
  let ρ : Env L 2 :=
    ⟨Fin.cases ⟨recordSet, recordsInLayer⟩ (fun _ => ⟨boundOrdinal, boundInLayer⟩),
      fun _ => ⟨recordSet, recordsInLayer⟩⟩
  have ρimage : image_env_l Subtype.val ρ =
      (⟨Fin.cases recordSet (fun _ => boundOrdinal), fun _ => recordSet⟩ : Env M 2) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)), rfl⟩
  have readPacket (x y : L.Domain) :
      φ.toBinarySchema.denote ρ x y ↔ Js_cert_packet_d h recordSet x.val boundOrdinal y.val := by
    rw [js_cert_packet_image_l pairing smem tr φ ρ x y, ρimage]
    exact js_cert_packet_denote_l h recordSet x.val boundOrdinal y.val
  let A : L.Domain := ⟨boundOrdinal, boundInLayer⟩
  have total : ∀ x, L.mem x A → ∃ y, φ.toBinarySchema.denote ρ x y := by
    intro x hx
    have hβ : M.mem x.val boundOrdinal := (mem x A).mp hx
    obtain_dep ⟨E, τ, r, hE, hτ, hr, cut, hτγ, rank⟩ := certificates x.val hβ
    obtain_dep ⟨p, hp, hpacket⟩ :=
      js_cert_packet_of_rank_l Z algebra hE hτ hr cut hτγ rank
    let y : L.Domain := ⟨p, hp⟩
    refine ⟨y, ?_⟩
    exact (readPacket x y).mpr hpacket
  obtain_dep ⟨C, hC⟩ := KP.collection_exists_d kp φ ρ A total
  refine ⟨C.val, C.property, ?_⟩
  intro β hβ
  let x : L.Domain := ⟨β, tr boundOrdinal boundInLayer β hβ⟩
  have hxA : L.mem x A := (mem x A).mpr hβ
  obtain_dep ⟨y, hy, hφ⟩ := hC x hxA
  have hyC : M.mem y.val C.val := (mem y C).mp hy
  refine ⟨y.val, hyC, ?_⟩
  exact (readPacket x y).mp hφ

theoremₛ js_source_cert_packet_function_l
    (Z : M.Models ZF) {ω code relation predicate height layer boundOrdinal recordSet : M.Domain}
    (hω : M.IsOmega ω)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code layer relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω layer relation)
    (layerValue : Ja_value_d predicate height layer)
    (kp : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := relation) smem.1.2.1).Models KP)
    (boundInLayer : M.mem boundOrdinal layer)
    (recordsInLayer : M.mem recordSet layer)
    (certificates : ∀ β, M.mem β boundOrdinal →
      ∃ E τ r, M.mem E layer ∧ M.mem τ layer ∧ M.mem r layer ∧
        (∀ a, M.mem a E ↔ M.mem a recordSet ∧ M.mem a β) ∧
        M.mem τ boundOrdinal ∧ Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) E τ r) :
    ∃ W F, M.mem W layer ∧ M.mem F layer ∧ Fn0_d boundOrdinal W F ∧
      ∀ β p, Rd_entry_d β p F → M.mem β boundOrdinal ∧
        Js_cert_packet_d (ZF.modelsKP Z)
          recordSet β boundOrdinal p := by
  let h := ZF.modelsKP Z
  let pairing := kp_pair_l h
  have tr : M.TransitiveSet layer := ja_value_trans_l (ZF.models_kpi_l Z) layerValue
  obtain_dep ⟨W, hW, hspec⟩ := js_source_cert_packet_collect_l Z smem theory
    layerValue kp boundInLayer recordsInLayer certificates
  let φ := js_cert_packet_schema
  let ρ : Env M 2 := ⟨Fin.cases recordSet (fun _ => boundOrdinal), fun _ => recordSet⟩
  have total : ∀ β, M.mem β boundOrdinal →
      ∃ p, M.mem p W ∧ φ.toBinarySchema.denote ρ β p := by
    intro β hβ
    obtain_dep ⟨p, hpW, hpacket⟩ := hspec β hβ
    refine ⟨p, hpW, ?_⟩
    exact (js_cert_packet_denote_l h recordSet β boundOrdinal p).mpr hpacket
  obtain_dep ⟨F, hF, hfn, hgraph⟩ := sc_uniform_source_l Z hω tr smem theory
    φ.toBinarySchema φ.delta0 ρ (Fin.cases recordsInLayer (fun _ => boundInLayer))
    boundInLayer hW total
  refine ⟨W, F, hW, hF, hfn, ?_⟩
  intro β p hβp
  have hβ : M.mem β boundOrdinal := (hfn.bound_l hβp).1
  have hpacket : Js_cert_packet_d h recordSet β boundOrdinal p := by
    have hvalue : φ.toBinarySchema.denote ρ β p := hgraph β p hβp
    exact (js_cert_packet_denote_l h recordSet β boundOrdinal p).mp hvalue
  exact ⟨hβ, hpacket⟩

theoremₛ js_source_cert_packet_values_l
    (Z : M.Models ZF) {layer boundOrdinal recordSet W F : M.Domain}
    (tr : M.TransitiveSet layer)
    (hW : M.mem W layer) (_hF : M.mem F layer)
    (hfn : Fn0_d boundOrdinal W F)
    (hgraph : ∀ β p, Rd_entry_d β p F → M.mem β boundOrdinal ∧
      Js_cert_packet_d (ZF.modelsKP Z)
        recordSet β boundOrdinal p) :
    ∀ β, M.mem β boundOrdinal →
      ∃ E τ r p, M.mem E layer ∧ M.mem τ layer ∧ M.mem r layer ∧ M.mem p layer ∧
        Rd_entry_d β p F ∧ M.mem E p ∧ M.mem τ p ∧ M.mem r p ∧
        (∀ a, M.mem a E ↔ M.mem a recordSet ∧ M.mem a β) ∧
        M.mem τ boundOrdinal ∧ Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) E τ r := by
  let h := ZF.modelsKP Z
  let pairing := kp_pair_l h
  intro β hβ
  obtain_dep ⟨p, hpW, hβp⟩ := hfn.2.1 β hβ
  have hp : M.mem p layer := tr W hW p hpW
  obtain_dep ⟨_, E, hEp, τ, hτp, r, hrp, q, hqp, s, hsp,
    hpairQ, hpairS, cut, hτγ, hcert⟩ := hgraph β p hβp
  have hE : M.mem E layer := tr p hp E hEp
  have hτ : M.mem τ layer := tr p hp τ hτp
  have hr : M.mem r layer := tr p hp r hrp
  refine ⟨E, τ, r, p, hE, hτ, hr, hp, hβp, hEp, hτp, hrp, js_segment_cut_iff_l.mp cut, hτγ, ?_⟩
  exact (js_rank_cert_iff_l h).mp hcert

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
