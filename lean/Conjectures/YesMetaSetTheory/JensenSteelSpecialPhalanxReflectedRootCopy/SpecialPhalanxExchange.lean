import Conjectures.YesMetaSetTheory.JensenSteelCoveringFirstCrossingAndPredecessor.CoveringFirstCrossing
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.SetTheory.Ord.Normal

/-! # 反射后的 phalanx 交换界

Jensen–Steel 5.13、5.16。由实际反射图和原下一基数表构造
`Λγ = sup (π″λγ)` 的内部表。临界点 `π(κβ)` 首次严格小于第
`β` 个交换界。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_cover_exchange_member_d / js_cover_exchange_member_m (r lam x) in M :=
  ⟪∃ y ∈ lam, ∃ z, rd_entry0_sat_l(y, z, r) ∧ x ∈ z⟫

set_predicate Js_cover_exchange_sup_d / js_cover_exchange_sup_m (r lam L) in M :=
  ⟪∀ x, x ∈ L ↔ Js_cover_exchange_member_d(r, lam, x)⟫

/-- 反射上确界表中的每一行都来自同一张原交换界表及同一反射图。 -/
structure Js_cover_exchange_table_d (α A r U : M.Domain) : Prop where
  graph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) U
  domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α U
  rows : ∀ γ L, Rd_entry_d γ L U ↔ M.mem γ α ∧
    ∃ lam, Rd_entry_d γ lam A ∧ Js_cover_exchange_sup_d r lam L

/-- 对原下一基数逐行取反射像的并。反射目标的传递性给出实际分离上界。 -/
theoremₛ Js_cover_cut_tables_d.reflected_exchange_l
    {α s t C E N Q H A B ω X P Y R r : M.Domain}
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (reflection : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y R r) (transTarget : M.TransitiveSet Y) :
    ∃ U, Js_cover_exchange_table_d Z α A r U := by
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) r X Y := by
    obtain ⟨_, _, _, _, _, _, map⟩ := reflection
    exact map.1.1
  obtainₛ _V, _range, U, uf, ur := ⟪γ ∈ α ↦ L |
    ∃ lam, rd_entry0_sat_l(γ, lam, A) ∧ Js_cover_exchange_sup_d(r, lam, L)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro γ γα
    obtain_dep ⟨lam, row⟩ := (cuts.next_domain γ).mp γα
    obtainₛ L, read := ⟪x ∈ Y | Js_cover_exchange_member_d(r, lam, x)⟫
    have sup : Js_cover_exchange_sup_d r lam L := by
      intro x
      refine (read x).trans ⟨And.right, ?_⟩
      intro h
      obtain ⟨y, ylam, z, yz, xz⟩ := h
      exact ⟨transTarget z (fn.output_mem_of_pairMember yz) x xz, y, ylam, z, yz, xz⟩
    exact ⟨L, lam, row, sup⟩
  case unique =>
    rintro γ _ L L' ⟨lam, row, sup⟩ ⟨lam', row', sup'⟩
    have same := cuts.next_table.2 γ lam lam' row row'
    subst lam'
    exact Z.1.eq_of_same_members L L' (fun x => (sup x).trans (sup' x).symm)
  exact ⟨U, uf.1, uf.2.1, ur⟩

/-- 在上树的早根中，`β` 是首个交换界严格超过 `π(κβ)` 的根。
    上方的值来自原 `λβ` 的像之并；先前各行逐点包含于 `π(κβ)`。 -/
theoremₛ Js_cover_exchange_table_d.first_root_l
    {α α' s t C E N Q H A B U ω X P Y R r β κ κ' lam : M.Domain}
    (upper : Js_cover_exchange_table_d Z α A r U)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (cards : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) C α')
    (hω : M.IsOmega ω) (transSource : M.TransitiveSet X) (transTarget : M.TransitiveSet Y)
    (reflection : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y R r)
    (βα : M.mem β α) (card : Rd_entry_d β κ C) (image : Rd_entry_d κ κ' r)
    (lamRow : Rd_entry_d β lam A) (limit : M.IsLimitOrdinal lam) (inSource : M.MemberSubset lam X) :
    M.mem κ lam ∧ ∃ L, Rd_entry_d β L U ∧ M.mem κ' L ∧
      ∀ γ L', M.mem γ β → Rd_entry_d γ L' U → M.MemberSubset L' κ' := by
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) r X Y := by
    obtain ⟨_, _, _, _, _, _, map⟩ := reflection
    exact map.1.1
  have βC := (cards.1.1.2.2 β).mpr ⟨κ, card⟩
  obtain_dep ⟨L, upperRow⟩ := (upper.domain β).mp βα
  obtain_dep ⟨_, lam₀, lam₀Row, sup⟩ := (upper.rows β L).mp upperRow
  have eqLam := cuts.next_table.2 β lam₀ lam lam₀Row lamRow
  subst lam₀
  obtain_dep ⟨j, next, jCard⟩ := ((cuts.next_cardinal β lam).mp lamRow).2
  have jC := (cards.1.1.2.2 j).mpr ⟨lam, jCard⟩
  have κlam := cards.2 β βC j jC next.predecessor_mem κ lam card jCard
  obtain_dep ⟨y, ylam, κy⟩ := limit.2.2 κ κlam
  obtain_dep ⟨z, _, yz⟩ := fn.2.2 y (inSource y ylam)
  have hit := (sup κ').mpr ⟨y, ylam, z, yz,
    (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z hω reflection transSource transTarget image yz).mp κy⟩
  refine ⟨κlam, L, upperRow, hit, ?_⟩
  intro γ L' γβ row x hx
  obtain_dep ⟨_, lam', lam'Row, sup'⟩ := (upper.rows γ L').mp row
  obtain_dep ⟨i, succ, iCard⟩ := ((cuts.next_cardinal γ lam').mp lam'Row).2
  have oi := KP.successor_isOrdinal (ZF.modelsKP Z) ((cards.1.1.1.mem βC).mem γβ) succ
  have oβ := cards.1.1.1.mem βC
  have within : i = β ∨ M.mem i β := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oi oβ with eq | lt | gt
    · exact Or.inl eq
    · exact Or.inr lt
    · rcases (succ β).mp gt with βγ | same
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) β (oβ.transitive γ γβ β βγ)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) β ((Z.1.eq_of_same_members β γ same).symm ▸ γβ)).elim
  have low : M.MemberSubset lam' κ := by
    rcases within with eq | lt
    · have same := cards.1.1.2.1.2 β lam' κ (eq ▸ iCard) card
      exact fun z hz => same ▸ hz
    · have iC := (cards.1.1.2.2 i).mpr ⟨lam', iCard⟩
      have smaller := cards.2 i iC β βC lt lam' κ iCard card
      exact (cards.1.2 β βC κ card).transitive lam' smaller
  obtain_dep ⟨a, alam, b, ab, xb⟩ := (sup' x).mp hx
  have bκ := (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z hω reflection transSource transTarget ab image).mp (low a alam)
  have movedOrdinal := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω reflection transSource transTarget
    (n := 1) (KP.ord0_m .newest) (by simp -implicitDefEqProofs) (KP.ord0_delta_l ..)
    ⟨fun _ => κ, fun _ => κ⟩ ⟨fun _ => κ', fun _ => κ'⟩ (fun _ => image)
  have oκ' := (KP.ord0_sat_l (ZF.modelsKP Z) ..).mp
    (movedOrdinal.mp ((KP.ord0_sat_l (ZF.modelsKP Z) ..).mpr (cards.1.2 β βC κ card)))
  exact oκ'.transitive b bκ x xb

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
