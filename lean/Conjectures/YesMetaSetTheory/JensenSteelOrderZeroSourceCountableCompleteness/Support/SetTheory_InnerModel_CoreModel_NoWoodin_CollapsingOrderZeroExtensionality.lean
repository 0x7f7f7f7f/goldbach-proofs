import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingStabilizationWellFoundedStep
import YesMetaZFC.SetTheory.Collapse.RelationIso

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_source_value_envelope_l
    {ω μ K X R : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    {f : M.Domain} (hf : M.mem f X) :
    ∃ B, M.mem B X ∧ ∀ s x, Rd_entry_d s x f → M.mem x B := by
  obtain_dep ⟨B, hB, coords⟩ := (owner.algebra_l (ZF.modelsKP Z)).envelope_l hf
  exact ⟨B, hB, fun s x h => (coords s x h).2⟩

theoremₛ js_source_diagonal_subset_l
    {ω c X R D : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hD : M.mem D X)
    {p : Nat} (φ : BinarySchema p)
    (hd : Formula.IsDelta0 φ.code.erase) (ρ : Env M p)
    (hρ : ∀ i, M.mem (ρ.bound i) X)
    : ∃ A, M.mem A X ∧ ∀ z, M.mem z A ↔ M.mem z D ∧ φ.denote ρ z z := by
  let e : Fin (p+2) → Fin (p+1) := Fin.cases 0 (Fin.cases 0 Fin.succ)
  let ψ : UnarySchema p := {
    code := closedₛ[(Definitional.Formula.freeClosed_rename e φ.code.erase).mpr φ.code.closed]
      (φ.code.erase.rename e) }
  have sat z : ψ.denote ρ z ↔ φ.denote ρ z z := by
    rw [UnarySchema.denote_iff, BinarySchema.denote_iff]
    simp only [schema_read, ψ]
    exact (Formula.satisfies_rename ..).trans (Formula.closed_env_l φ.code.erase φ.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
  obtain_dep ⟨A, hA, read⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω hX hm theory ψ
    (by
      simp only [schema_read, ψ]
      exact hd.rename_l e) ρ hρ hD
  exact ⟨A, hA, fun z => (read z).trans (and_congr_right fun _ => sat z)⟩

structure Js_order_zero_source_separation_d
    (X μ U difference equality selector : M.Domain) (f g : Js_order_zero_rep_m X μ) : Prop where
  difference_mem : M.mem difference X
  equality_mem : M.mem equality X
  selector_mem : M.mem selector X
  selector_function : Fn0_d μ X selector
  difference_large : M.mem difference U
  difference_read : ∀ ξ, M.mem ξ difference ↔ M.mem ξ μ ∧ ∃ x y,
    Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ x ≠ y
  equality_read : ∀ ξ, M.mem ξ equality ↔ M.mem ξ μ ∧ ∃ x y,
    Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ x = y
  selector_read : ∀ ξ z, M.mem ξ μ → Rd_entry_d ξ z selector →
    (∃ x y, Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ x = y ∧ z = μ) ∨
    (∃ x y, Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧
      ((M.mem z x ∧ ¬ M.mem z y) ∨ (¬ M.mem z x ∧ M.mem z y)))

theoremₛ js_order_zero_source_selection_l
    {ω μ K X R : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hμ : M.mem μ X) (f g : Js_order_zero_rep_m X μ) :
    ∃ A E h, M.mem A X ∧ M.mem E X ∧ M.mem h X ∧ Fn0_d μ X h ∧
      (∀ ξ, M.mem ξ A ↔ M.mem ξ μ ∧ ∃ x y,
        Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ x ≠ y) ∧
      (∀ ξ, M.mem ξ E ↔ M.mem ξ μ ∧ ∃ x y,
        Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ x = y) ∧
      (∀ ξ z, M.mem ξ μ → Rd_entry_d ξ z h →
        (∃ x y, Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ x = y ∧ z = μ) ∨
        (∃ x y, Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧
          ((M.mem z x ∧ ¬ M.mem z y) ∨ (¬ M.mem z x ∧ M.mem z y)))) := by
  obtain_dep ⟨_, sourceModel⟩ := owner.code
  obtain_dep ⟨B, hB, boundB⟩ := js_source_value_envelope_l Z owner f.member
  obtain_dep ⟨C, hC, boundC⟩ := js_source_value_envelope_l Z owner g.member
  let ρD : Env M 5 := ⟨Fin.cases μ (Fin.cases f.graph (Fin.cases g.graph
    (Fin.cases B (Fin.cases C (fun _ => μ))))), fun _ => μ⟩
  let φD : BinarySchema 5 := { code := closedₛ
    (Formula.existsMem (.bound 5) (Formula.existsMem (.bound 7)
      (.conj (Formula.extensionalEq (.bound 2) (.bound 3))
        (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 5))
          (.conj (rd_entry0_m (.bound 3) .newest (.bound 6))
            (.neg (Formula.extensionalEq (.bound 1) .newest))))))) }
  have hdD : Formula.IsDelta0 φD.code.erase := by
    simp only [schema_read, φD]
    exact .existsMem _ (.existsMem _ (.conj (.atom ..)
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.neg (.atom ..))))))
  have satD ξ x : φD.denote ρD ξ x ↔
      x = ξ ∧ ∃ u, M.mem u B ∧ ∃ v, M.mem v C ∧
        Rd_entry_d ξ u f.graph ∧ Rd_entry_d ξ v g.graph ∧ u ≠ v := by
    simp only [φD, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]
    exact ⟨fun ⟨u, hu, v, hv, eq, rows⟩ => ⟨eq, u, hu, v, hv, rows⟩,
      fun ⟨eq, u, hu, v, hv, rows⟩ => ⟨u, hu, v, hv, eq, rows⟩⟩
  have hρD : ∀ i, M.mem (ρD.bound i) X :=
    Fin.cases hμ (Fin.cases f.member (Fin.cases g.member
      (Fin.cases hB (Fin.cases hC (fun i => Fin.elim0 i)))))
  obtain_dep ⟨A, hA, readA0⟩ := js_source_diagonal_subset_l Z owner.omega
    owner.transitive (sourceModel) owner.theory hμ φD hdD ρD hρD
  have readA ξ : M.mem ξ A ↔ M.mem ξ μ ∧ ∃ x y,
      Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ x ≠ y := by
    simp only [readA0, satD, true_and]
    constructor
    · rintro ⟨hξ, x, hxB, y, hyC, hx, hy, hne⟩
      exact ⟨hξ, x, y, hx, hy, hne⟩
    · rintro ⟨hξ, x, y, hx, hy, hne⟩
      exact ⟨hξ, x, boundB _ _ hx, y, boundC _ _ hy, hx, hy, hne⟩
  let ρE : Env M 5 := ⟨Fin.cases μ (Fin.cases f.graph (Fin.cases g.graph
    (Fin.cases B (Fin.cases C (fun _ => μ))))), fun _ => μ⟩
  let φE : BinarySchema 5 := { code := closedₛ
    (Formula.existsMem (.bound 5) (Formula.existsMem (.bound 7)
      (.conj (Formula.extensionalEq (.bound 2) (.bound 3))
        (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 5))
          (.conj (rd_entry0_m (.bound 3) .newest (.bound 6))
            (Formula.extensionalEq (.bound 1) .newest)))))) }
  have hdE : Formula.IsDelta0 φE.code.erase := by
    simp only [schema_read, φE]
    exact .existsMem _ (.existsMem _ (.conj (.atom ..)
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.atom ..)))))
  have satE ξ x : φE.denote ρE ξ x ↔
      x = ξ ∧ ∃ u, M.mem u B ∧ ∃ v, M.mem v C ∧
        Rd_entry_d ξ u f.graph ∧ Rd_entry_d ξ v g.graph ∧ u = v := by
    simp only [φE, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    exact ⟨fun ⟨u, hu, v, hv, eq, rows⟩ => ⟨eq, u, hu, v, hv, rows⟩,
      fun ⟨eq, u, hu, v, hv, rows⟩ => ⟨u, hu, v, hv, eq, rows⟩⟩
  have hρE : ∀ i, M.mem (ρE.bound i) X := hρD
  obtain_dep ⟨E, hE, readE0⟩ := js_source_diagonal_subset_l Z owner.omega
    owner.transitive (sourceModel) owner.theory hμ φE hdE ρE hρE
  have readE ξ : M.mem ξ E ↔ M.mem ξ μ ∧ ∃ x y,
      Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ x = y := by
    simp only [readE0, satE, true_and]
    constructor
    · rintro ⟨hξ, x, hxB, y, hyC, hx, hy, hxy⟩
      exact ⟨hξ, x, y, hx, hy, hxy⟩
    · rintro ⟨hξ, x, y, hx, hy, hxy⟩
      exact ⟨hξ, x, boundB _ _ hx, y, boundC _ _ hy, hx, hy, hxy⟩
  obtain_dep ⟨P, hP, pairBC⟩ := (owner.algebra_l (ZF.modelsKP Z)).pair B C hB hC
  obtain_dep ⟨D, hD, unionD⟩ := (owner.algebra_l (ZF.modelsKP Z)).union P hP
  obtain_dep ⟨H, hH, unionH⟩ := (owner.algebra_l (ZF.modelsKP Z)).union D hD
  obtain_dep ⟨V, hV, insertV⟩ := (owner.algebra_l (ZF.modelsKP Z)).insert_l hH hμ
  have valueD {x : M.Domain} (hxB : M.mem x B) : M.mem x D :=
    (unionD x).mpr ⟨B, (pairBC B).mpr (Or.inl rfl), hxB⟩
  have valueD' {x : M.Domain} (hxC : M.mem x C) : M.mem x D :=
    (unionD x).mpr ⟨C, (pairBC C).mpr (Or.inr rfl), hxC⟩
  have memberH {x y : M.Domain} (hxy : M.mem x y) (hyD : M.mem y D) : M.mem x H :=
    (unionH x).mpr ⟨y, hyD, hxy⟩
  have memberV {x : M.Domain} (hxH : M.mem x H) : M.mem x V :=
    (insertV x).mpr (Or.inl hxH)
  let ρH : Env M 5 := ⟨Fin.cases f.graph (Fin.cases g.graph (Fin.cases B
    (Fin.cases C (Fin.cases μ (fun _ => μ))))), fun _ => μ⟩
  let φH : BinarySchema 5 := { code := closedₛ (.disj
    (Formula.existsMem (.bound 4) (Formula.existsMem (.bound 6)
      (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 4))
        (.conj (rd_entry0_m (.bound 3) .newest (.bound 5))
          (.conj (Formula.extensionalEq (.bound 1) .newest)
            (Formula.extensionalEq (.bound 2) (.bound 8)))))))
    (Formula.existsMem (.bound 4) (Formula.existsMem (.bound 6)
      (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 4))
        (.conj (rd_entry0_m (.bound 3) .newest (.bound 5))
          (.disj
            (.conj (.mem (.bound 2) (.bound 1)) (.neg (.mem (.bound 2) .newest)))
            (.conj (.neg (.mem (.bound 2) (.bound 1))) (.mem (.bound 2) .newest)))))))) }
  have hdH : Formula.IsDelta0 φH.code.erase := by
    simp only [schema_read, φH]
    exact .disj
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (.conj (.atom ..) (.atom ..))))))
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (.disj
          (.conj (.mem ..) (.neg (.mem ..)))
          (.conj (.neg (.mem ..)) (.mem ..)))))))
  have satH ξ z : φH.denote ρH ξ z ↔
      (∃ x, M.mem x B ∧ ∃ y, M.mem y C ∧
        Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ x = y ∧ z = μ) ∨
      (∃ x, M.mem x B ∧ ∃ y, M.mem y C ∧
        Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧
        ((M.mem z x ∧ ¬ M.mem z y) ∨ (¬ M.mem z x ∧ M.mem z y))) := by
    simp only [φH, schema_eval, Formula.satisfies_disj_iff,
      Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]; rfl
  have hρH : ∀ i, M.mem (ρH.bound i) X :=
    Fin.cases f.member (Fin.cases g.member (Fin.cases hB
      (Fin.cases hC (Fin.cases hμ (fun i => Fin.elim0 i)))))
  have total ξ (hξ : M.mem ξ μ) : ∃ z, M.mem z V ∧ φH.denote ρH ξ z := by
    obtain_dep ⟨x, _, hξx⟩ := f.function.2.1 ξ hξ
    obtain_dep ⟨y, _, hξy⟩ := g.function.2.1 ξ hξ
    by_cases hxy : x = y
    · refine ⟨μ, (insertV μ).mpr (Or.inr rfl), ?_⟩
      exact (satH ξ μ).mpr (Or.inl ⟨x, boundB _ _ hξx, y, boundC _ _ hξy,
        hξx, hξy, hxy, rfl⟩)
    · have hex : ∃ z, (M.mem z x ∧ ¬ M.mem z y) ∨
          (¬ M.mem z x ∧ M.mem z y) := by
        apply Classical.byContradiction
        intro no
        apply hxy
        apply Z.1.eq_of_same_members
        intro z
        constructor
        · intro hz
          apply Classical.byContradiction
          intro hzy
          exact no ⟨z, Or.inl ⟨hz, hzy⟩⟩
        · intro hz
          apply Classical.byContradiction
          intro hzx
          exact no ⟨z, Or.inr ⟨hzx, hz⟩⟩
      obtain_dep ⟨z, hz⟩ := hex
      refine ⟨z, ?_, (satH ξ z).mpr (Or.inr ⟨x, boundB _ _ hξx,
        y, boundC _ _ hξy, hξx, hξy, hz⟩)⟩
      rcases hz with ⟨hzx, _⟩ | ⟨_, hzy⟩
      · exact memberV (memberH hzx (valueD (boundB _ _ hξx)))
      · exact memberV (memberH hzy (valueD' (boundC _ _ hξy)))
  obtain_dep ⟨h, hh, fn, select⟩ := sc_uniform_source_l Z owner.omega
    owner.transitive (sourceModel) owner.theory φH hdH ρH hρH hμ hV total
  refine ⟨A, E, h, hA, hE, hh, fn.mono_target_l (owner.transitive V hV), readA, readE, ?_⟩
  intro ξ z hξ hξz
  rcases (satH ξ z).mp (select ξ z hξz) with
    ⟨x, _, y, _, hx, hy, hxy, hz⟩ | ⟨x, _, y, _, hx, hy, hxy⟩
  · exact Or.inl ⟨x, y, hx, hy, hxy, hz⟩
  · exact Or.inr ⟨x, y, hx, hy, hxy⟩

theoremₛ js_order_zero_source_separation_l
    {ω μ K X R U : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hμ : M.mem μ X) (ultra : Sf_ultra_d X μ U)
    (f g : Js_order_zero_rep_m X μ)
    (ne : js_order_zero_class_l Z ultra f ≠ js_order_zero_class_l Z ultra g) :
    ∃ A E h, Js_order_zero_source_separation_d X μ U A E h f g := by
  obtain ⟨A, E, h, hA, hE, hh, fn, readA, readE, select⟩ :=
    js_order_zero_source_selection_l Z owner hμ f g
  have hAμ : ∀ ξ, M.mem ξ A → M.mem ξ μ := fun ξ h => ((readA ξ).mp h).1
  have complementary ξ : M.mem ξ E ↔ M.mem ξ μ ∧ ¬ M.mem ξ A := by
    constructor
    · intro hξ
      obtain ⟨hξμ, x, y, hx, hy, eq⟩ := (readE ξ).mp hξ
      refine ⟨hξμ, ?_⟩
      intro hξA
      obtain ⟨_, x', y', hx', hy', ne⟩ := (readA ξ).mp hξA
      have ex := (fn0_function_l (ZF.modelsKP Z) f.function).1.2 ξ x x' hx hx'
      have ey := (fn0_function_l (ZF.modelsKP Z) g.function).1.2 ξ y y' hy hy'
      exact ne (ex.symm.trans (eq.trans ey))
    · rintro ⟨hξ, hξA⟩
      obtain_dep ⟨x, _, hx⟩ := f.function.2.1 ξ hξ
      obtain_dep ⟨y, _, hy⟩ := g.function.2.1 ξ hξ
      have eq : x = y := Classical.byContradiction (fun ne =>
        hξA ((readA ξ).mpr ⟨hξ, x, y, hx, hy, ne⟩))
      exact (readE ξ).mpr ⟨hξ, x, y, hx, hy, eq⟩
  rcases ultra.decides A E hA hAμ hE complementary with hAU | hEU
  · exact ⟨A, E, h, hA, hE, hh, fn, hAU, readA, readE, select⟩
  · exfalso
    apply ne
    apply (js_order_zero_class_eq_l Z ultra f g).mpr
    refine ⟨E, hEU, fun ξ hξ => ?_⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := ((readE ξ).mp hξ).2
    exact ⟨x, y, hx, hy, hxy⟩

theoremₛ js_order_zero_separating_set_l
    {ω μ K X R U : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hμ : M.mem μ X) (ultra : Sf_ultra_d X μ U)
    (f g : Js_order_zero_rep_m X μ)
    (ne : js_order_zero_class_l Z ultra f ≠ js_order_zero_class_l Z ultra g) :
    ∃ A, M.mem A X ∧ M.mem A U ∧ ∀ ξ, M.mem ξ A → ∃ x y,
      Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ x ≠ y := by
  obtain ⟨A, _, _, s⟩ := js_order_zero_source_separation_l Z owner hμ ultra f g ne
  exact ⟨A, s.difference_mem, s.difference_large,
    fun ξ hξ => ((s.difference_read ξ).mp hξ).2⟩

theoremₛ js_order_zero_pointwise_membership_relation_l
    {ω μ K X R : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hμ : M.mem μ X) {f g : M.Domain} (hf : M.mem f X) (hg : M.mem g X) :
    ∃ Q, M.mem Q X ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) Q ∧
      ∀ ξ x, Rd_entry_d ξ x Q ↔ M.mem ξ μ ∧ M.mem x μ ∧ x = ξ ∧
        ∃ u v, Rd_entry_d ξ u f ∧ Rd_entry_d ξ v g ∧ M.mem u v := by
  obtain_dep ⟨_, sourceModel⟩ := owner.code
  obtain_dep ⟨B, hB, boundB⟩ := js_source_value_envelope_l Z owner hf
  obtain_dep ⟨C, hC, boundC⟩ := js_source_value_envelope_l Z owner hg
  let ρ : Env M 5 := ⟨Fin.cases μ (Fin.cases f (Fin.cases g
    (Fin.cases B (Fin.cases C (fun _ => μ))))), fun _ => μ⟩
  let φ : BinarySchema 5 := { code := closedₛ
    (Formula.existsMem (.bound 5) (Formula.existsMem (.bound 7)
      (.conj (Formula.extensionalEq (.bound 2) (.bound 3))
        (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 5))
          (.conj (rd_entry0_m (.bound 3) .newest (.bound 6))
            (.mem (.bound 1) .newest)))))) }
  have hd : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.existsMem _ (.conj (.atom ..)
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))))
  have sat ξ x : φ.denote ρ ξ x ↔
      x = ξ ∧ ∃ u, M.mem u B ∧ ∃ v, M.mem v C ∧
        Rd_entry_d ξ u f ∧ Rd_entry_d ξ v g ∧ M.mem u v := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]
    exact ⟨fun ⟨u, hu, v, hv, eq, rows⟩ => ⟨eq, u, hu, v, hv, rows⟩,
      fun ⟨eq, u, hu, v, hv, rows⟩ => ⟨u, hu, v, hv, eq, rows⟩⟩
  have hρ : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases hμ (Fin.cases hf (Fin.cases hg (Fin.cases hB
      (Fin.cases hC (fun i => Fin.elim0 i)))))
  obtain_dep ⟨Q, hQ, rel, entries⟩ := sc_relation_source_l Z owner.omega
    owner.transitive sourceModel owner.theory φ hd ρ hρ hμ hμ
  refine ⟨Q, hQ, rel, ?_⟩
  intro ξ x
  constructor
  · intro h
    obtain ⟨hξ, hx, hv⟩ := (entries ξ x).mp h
    obtain ⟨eq, u, _, v, _, hu, hv, huv⟩ := (sat ξ x).mp hv
    exact ⟨hξ, hx, eq, u, v, hu, hv, huv⟩
  · rintro ⟨hξ, _, rfl, u, v, hu, hv, huv⟩
    exact (entries x x).mpr ⟨hξ, hξ,
      (sat x x).mpr ⟨rfl, u, boundB _ _ hu, v, boundC _ _ hv, hu, hv, huv⟩⟩

theoremₛ js_order_zero_ultrafilter_extensional_l
    {ω μ K X R U : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hμ : M.mem μ X) (ultra : Sf_ultra_d X μ U)
    {f g : Js_order_zero_rep_m X μ}
    (hsep : ∀ h : Js_order_zero_rep_m X μ,
      Js_order_zero_mem_d X μ U h f ↔ Js_order_zero_mem_d X μ U h g) :
    js_order_zero_class_l Z ultra f = js_order_zero_class_l Z ultra g := by
  classical
  apply Classical.byContradiction
  intro ne
  obtain ⟨A, E, selector, s⟩ := js_order_zero_source_separation_l Z owner hμ ultra f g ne
  let h : Js_order_zero_rep_m X μ :=
    ⟨selector, s.selector_mem, s.selector_function⟩
  obtain_dep ⟨Qf, hQf, _, readQf⟩ :=
    js_order_zero_pointwise_membership_relation_l Z owner hμ h.member f.member
  obtain_dep ⟨Qg, hQg, _, readQg⟩ :=
    js_order_zero_pointwise_membership_relation_l Z owner hμ h.member g.member
  have qfMem (ξ : M.Domain) (hξ : M.mem ξ μ) :
      Rd_entry_d ξ ξ Qf ↔ ∃ u v, Rd_entry_d ξ u h.graph ∧
        Rd_entry_d ξ v f.graph ∧ M.mem u v := by
    constructor
    · intro hq
      obtain ⟨_, _, _, u, v, hu, hv, huv⟩ := (readQf ξ ξ).mp hq
      exact ⟨u, v, hu, hv, huv⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      exact (readQf ξ ξ).mpr ⟨hξ, hξ, rfl, u, v, hu, hv, huv⟩
  have qgMem (ξ : M.Domain) (hξ : M.mem ξ μ) :
      Rd_entry_d ξ ξ Qg ↔ ∃ u v, Rd_entry_d ξ u h.graph ∧
        Rd_entry_d ξ v g.graph ∧ M.mem u v := by
    constructor
    · intro hq
      obtain ⟨_, _, _, u, v, hu, hv, huv⟩ := (readQg ξ ξ).mp hq
      exact ⟨u, v, hu, hv, huv⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      exact (readQg ξ ξ).mpr ⟨hξ, hξ, rfl, u, v, hu, hv, huv⟩
  have orientation (ξ : M.Domain) (hξ : M.mem ξ μ) (hξA : M.mem ξ A) :
      (Rd_entry_d ξ ξ Qf ∧ ¬ Rd_entry_d ξ ξ Qg) ∨
      (¬ Rd_entry_d ξ ξ Qf ∧ Rd_entry_d ξ ξ Qg) := by
    obtain_dep ⟨z, _, hξz⟩ := s.selector_function.2.1 ξ hξ
    rcases s.selector_read ξ z hξ hξz with heq | hdiff
    · exfalso
      obtain ⟨x, y, hx, hy, hxy, _⟩ := heq
      obtain ⟨x', y', hx', hy', hne⟩ := ((s.difference_read ξ).mp hξA).2
      have hxx' : x = x' := (fn0_function_l (ZF.modelsKP Z) f.function).1.2 ξ x x' hx hx'
      have hyy' : y = y' := (fn0_function_l (ZF.modelsKP Z) g.function).1.2 ξ y y' hy hy'
      exact hne (hxx'.symm.trans (hxy.trans hyy'))
    · obtain ⟨x, y, hx, hy, hxy⟩ := hdiff
      rcases hxy with ⟨hzx, hzy⟩ | ⟨hzx, hzy⟩
      · left
        refine ⟨(qfMem ξ hξ).mpr ⟨z, x, hξz, hx, hzx⟩, ?_⟩
        intro hqg
        obtain ⟨u, v, hu, hv, huv⟩ := (qgMem ξ hξ).mp hqg
        have hux : u = z := (fn0_function_l (ZF.modelsKP Z) h.function).1.2 ξ u z hu hξz
        have hvy : v = y := (fn0_function_l (ZF.modelsKP Z) g.function).1.2 ξ v y hv hy
        exact hzy (hux ▸ hvy ▸ huv)
      · right
        refine ⟨?_, (qgMem ξ hξ).mpr ⟨z, y, hξz, hy, hzy⟩⟩
        intro hqf
        obtain ⟨u, v, hu, hv, huv⟩ := (qfMem ξ hξ).mp hqf
        have hux : u = z := (fn0_function_l (ZF.modelsKP Z) h.function).1.2 ξ u z hu hξz
        have hvx : v = x := (fn0_function_l (ZF.modelsKP Z) f.function).1.2 ξ v x hv hx
        exact hzx (hux ▸ hvx ▸ huv)
  obtain_dep ⟨_, sourceModel⟩ := owner.code
  let ρL : Env M 5 := ⟨Fin.cases μ (Fin.cases A
    (Fin.cases E (Fin.cases Qf (Fin.cases Qg (fun _ => μ))))), fun _ => μ⟩
  let φL : BinarySchema 5 := { code := closedₛ
    (.conj (Formula.extensionalEq .newest (.bound 1))
      (.conj (.mem (.bound 1) (.bound 3))
        (.conj (rd_entry0_m (.bound 1) .newest (.bound 5))
          (.neg (rd_entry0_m (.bound 1) .newest (.bound 6)))))) }
  have hdL : Formula.IsDelta0 φL.code.erase := by
    simp only [schema_read, φL]
    exact .conj (.atom ..) (.conj (.mem ..)
      (.conj (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..))))
  have satL ξ x : φL.denote ρL ξ x ↔ x = ξ ∧ M.mem ξ A ∧
      Rd_entry_d ξ x Qf ∧ ¬ Rd_entry_d ξ x Qg := by
    simp only [φL, schema_eval, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_neg_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]; rfl
  have hρL : ∀ i, M.mem (ρL.bound i) X :=
    Fin.cases hμ (Fin.cases s.difference_mem (Fin.cases s.equality_mem
      (Fin.cases hQf (Fin.cases hQg (fun i => Fin.elim0 i)))))
  obtain_dep ⟨L, hL, readL0⟩ := js_source_diagonal_subset_l Z owner.omega
    owner.transitive (sourceModel) owner.theory hμ φL hdL ρL hρL
  have readL ξ : M.mem ξ L ↔ M.mem ξ μ ∧ M.mem ξ A ∧
      Rd_entry_d ξ ξ Qf ∧ ¬ Rd_entry_d ξ ξ Qg := by
    simp only [readL0, satL, true_and]
  let ρR : Env M 5 := ⟨Fin.cases μ (Fin.cases A
    (Fin.cases E (Fin.cases Qf (Fin.cases Qg (fun _ => μ))))), fun _ => μ⟩
  let φR : BinarySchema 5 := { code := closedₛ
    (.conj (Formula.extensionalEq .newest (.bound 1))
      (.disj (.mem (.bound 1) (.bound 4))
        (.conj (.mem (.bound 1) (.bound 3))
          (.conj (.neg (rd_entry0_m (.bound 1) .newest (.bound 5)))
            (rd_entry0_m (.bound 1) .newest (.bound 6)))))) }
  have hdR : Formula.IsDelta0 φR.code.erase := by
    simp only [schema_read, φR]
    exact .conj (.atom ..) (.disj (.mem ..) (.conj (.mem ..)
      (.conj (.neg (rd_entry0_delta_l ..)) (rd_entry0_delta_l ..))))
  have satR ξ x : φR.denote ρR ξ x ↔ x = ξ ∧
      (M.mem ξ E ∨ (M.mem ξ A ∧
        ¬ Rd_entry_d ξ x Qf ∧ Rd_entry_d ξ x Qg)) := by
    simp only [φR, schema_eval, Formula.satisfies_conj_iff,
      Formula.satisfies_disj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_neg_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]; rfl
  have hρR : ∀ i, M.mem (ρR.bound i) X := hρL
  obtain_dep ⟨R, hR, readR0⟩ := js_source_diagonal_subset_l Z owner.omega
    owner.transitive (sourceModel) owner.theory hμ φR hdR ρR hρR
  have readR ξ : M.mem ξ R ↔ M.mem ξ μ ∧
      (M.mem ξ E ∨ (M.mem ξ A ∧
        ¬ Rd_entry_d ξ ξ Qf ∧ Rd_entry_d ξ ξ Qg)) := by
    simp only [readR0, satR, true_and]
  have disjoint (ξ : M.Domain) (hξA : M.mem ξ A) (hξE : M.mem ξ E) : False := by
    obtain ⟨x, y, hx, hy, hxy⟩ := ((s.equality_read ξ).mp hξE).2
    obtain ⟨x', y', hx', hy', hne⟩ := ((s.difference_read ξ).mp hξA).2
    have hxx' : x = x' := (fn0_function_l (ZF.modelsKP Z) f.function).1.2 ξ x x' hx hx'
    have hyy' : y = y' := (fn0_function_l (ZF.modelsKP Z) g.function).1.2 ξ y y' hy hy'
    exact hne (hxx'.symm.trans (hxy.trans hyy'))
  have complementary ξ : M.mem ξ R ↔ M.mem ξ μ ∧ ¬ M.mem ξ L := by
    constructor
    · intro hξR
      have hr := (readR ξ).mp hξR
      refine ⟨hr.1, ?_⟩
      intro hξL
      have hl := (readL ξ).mp hξL
      rcases hr.2 with hE | ⟨_, hqf, _⟩
      · exact disjoint ξ hl.2.1 hE
      · exact hqf hl.2.2.1
    · rintro ⟨hξ, hξL⟩
      by_cases hξA : M.mem ξ A
      · rcases orientation ξ hξ hξA with ⟨hqf, hqg⟩ | ⟨hqf, hqg⟩
        · exact (hξL ((readL ξ).mpr ⟨hξ, hξA, hqf, hqg⟩)).elim
        · exact (readR ξ).mpr ⟨hξ, Or.inr ⟨hξA, hqf, hqg⟩⟩
      · obtain_dep ⟨x, _, hx⟩ := f.function.2.1 ξ hξ
        obtain_dep ⟨y, _, hy⟩ := g.function.2.1 ξ hξ
        have eq : x = y := Classical.byContradiction (fun ne =>
          hξA ((s.difference_read ξ).mpr ⟨hξ, x, y, hx, hy, ne⟩))
        exact (readR ξ).mpr ⟨hξ, Or.inl ((s.equality_read ξ).mpr ⟨hξ, x, y, hx, hy, eq⟩)⟩
  have hLμ : ∀ ξ, M.mem ξ L → M.mem ξ μ := fun ξ h => ((readL ξ).mp h).1
  rcases ultra.decides L R hL hLμ hR complementary with hLU | hRU
  · have hmemF : Js_order_zero_mem_d X μ U h f := by
      refine ⟨L, hLU, fun ξ hξ => ?_⟩
      have hl := (readL ξ).mp hξ
      obtain ⟨u, v, hu, hv, huv⟩ := (qfMem ξ hl.1).mp hl.2.2.1
      exact ⟨u, v, hu, hv, huv⟩
    obtain ⟨B, hB, hBG⟩ := (hsep h).mp hmemF
    obtain_dep ⟨C, hC, hCL, hCB⟩ := ultra.base.meet L B hLU hB
    obtain_dep ⟨ξ, hξ⟩ := ultra.proper C hC
    have hl := (readL ξ).mp (hCL ξ hξ)
    obtain ⟨u, v, hu, hv, huv⟩ := hBG ξ (hCB ξ hξ)
    have hqg : Rd_entry_d ξ ξ Qg := (qgMem ξ hl.1).mpr ⟨u, v, hu, hv, huv⟩
    exact hl.2.2.2 hqg
  · obtain_dep ⟨S, hS, hSR, hSA⟩ := ultra.base.meet R A hRU s.difference_large
    have hmemG : Js_order_zero_mem_d X μ U h g := by
      refine ⟨S, hS, fun ξ hξ => ?_⟩
      have hr := (readR ξ).mp (hSR ξ hξ)
      rcases hr.2 with hξE | ⟨hξA, hqf, hqg⟩
      · exact (disjoint ξ (hSA ξ hξ) hξE).elim
      · obtain ⟨u, v, hu, hv, huv⟩ := (qgMem ξ hr.1).mp hqg
        exact ⟨u, v, hu, hv, huv⟩
    obtain ⟨B, hB, hBF⟩ := (hsep h).mpr hmemG
    obtain_dep ⟨C, hC, hCS, hCB⟩ := ultra.base.meet S B hS hB
    obtain_dep ⟨ξ, hξ⟩ := ultra.proper C hC
    have hr := (readR ξ).mp (hSR ξ (hCS ξ hξ))
    rcases hr.2 with hξE | ⟨hξA, hqf, hqg⟩
    · exact (disjoint ξ (hSA ξ (hCS ξ hξ)) hξE).elim
    · obtain ⟨u, v, hu, hv, huv⟩ := hBF ξ (hCB ξ hξ)
      exact hqf ((qfMem ξ hr.1).mpr ⟨u, v, hu, hv, huv⟩)

theoremₛ js_order_zero_stage_extensional_l
    {ω μ K X R U E c G p C T : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hμ : M.mem μ X)
    (stage : Js_order_zero_stage_d Z μ U X E c G p C T)
    (ultra : Sf_ultra_d X μ U) : Wc_ext_d C T := by
  intro b hb d hd same
  obtain_dep ⟨f, fb⟩ := (stage.model.map.range b).mp hb
  obtain_dep ⟨g, gd⟩ := (stage.model.map.range d).mp hd
  have hf := (stage.functions f).mp
    (stage.model.map.projection.input_mem_of_pairMember fb)
  have hg := (stage.functions g).mp
    (stage.model.map.projection.input_mem_of_pairMember gd)
  let F : Js_order_zero_rep_m X μ := ⟨f, hf.1, hf.2⟩
  let G : Js_order_zero_rep_m X μ := ⟨g, hg.1, hg.2⟩
  apply (stage.entry_eq_l Z ultra (f := F) (g := G) fb gd).mpr
  apply js_order_zero_ultrafilter_extensional_l Z owner hμ ultra
  intro h
  obtain_dep ⟨e, he, hep⟩ := stage.model.map.projection.2.2 h.graph
    ((stage.functions h.graph).mpr ⟨h.member, h.function⟩)
  exact (stage.entry_mem_l Z (f := h) (g := F) hep fb).symm.trans
    ((same e he).trans (stage.entry_mem_l Z (f := h) (g := G) hep gd))

include Z in
theoremₛ js_wc_graph_iso_l
    {C T Y F : M.Domain} (hw : Wf_rel_d C T) (ext : Wc_ext_d C T)
    (trans : M.TransitiveSet Y) (fn : Fn0_d C Y F)
    (graph : Wc_graph_d C T F)
    (range : ∀ y, M.mem y Y ↔ ∃ a, M.mem a C ∧ Rd_entry_d a y F) :
    Wc_iso_d C T Y F := by
  have inj a b y (ha : Rd_entry_d a y F) (hb : Rd_entry_d b y F) : a = b :=
    wc_value_injective_l (ZF.modelsKP Z) (ZF.separates_l Z) hw ext
      (fn.bound_l ha).1 (fn.bound_l hb).1 ⟨F, graph, ha⟩ ⟨F, graph, hb⟩
  exact ⟨trans, fn, fun y hy => (range y).mp hy,
    fun a _ b _ y _ => inj a b y,
    fun _ _ _ _ _ _ _ _ ha hb => Wc_graph_d.member_l graph fn inj ha hb⟩

theoremₛ js_order_zero_round84_graph_iso_l
    {ω μ K X R U E c G p C T : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hμ : M.mem μ X)
    (stage : Js_order_zero_stage_d Z μ U X E c G p C T)
    (ultra : Sf_ultra_d X μ U) {Y F : M.Domain}
    (trans : M.TransitiveSet Y) (fn : Fn0_d C Y F)
    (graph : Wc_graph_d C T F)
    (range : ∀ y, M.mem y Y ↔ ∃ a, M.mem a C ∧ Rd_entry_d a y F) :
    Wc_iso_d C T Y F := by
  exact js_wc_graph_iso_l Z stage.wellFounded
    (js_order_zero_stage_extensional_l Z owner hμ stage ultra) trans fn graph range

theoremₛ js_order_zero_stage_collapse_iso_l
    {ω μ K X R U E c G p C T : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hμ : M.mem μ X)
    (stage : Js_order_zero_stage_d Z μ U X E c G p C T)
    (ultra : Sf_ultra_d X μ U) :
    ∃ Y F, Wc_iso_d C T Y F := by
  obtain_dep ⟨Y, F, fn, graph, range, trans⟩ :=
    wc_collapse_l (ZF.modelsKP Z) (ZF.separates_l Z) stage.wellFounded
  have fullRange y : M.mem y Y ↔ ∃ a, M.mem a C ∧ Rd_entry_d a y F :=
    (range y).trans ⟨fun ⟨a, h⟩ => ⟨a, (fn.bound_l h).1, h⟩, fun ⟨a, _, h⟩ => ⟨a, h⟩⟩
  exact ⟨Y, F, js_order_zero_round84_graph_iso_l Z owner hμ stage ultra trans fn graph fullRange⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
