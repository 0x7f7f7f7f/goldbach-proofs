import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate

/-! # 秩后继中的实际测试集回拉

定义域的每个子集重新进入同一个目标秩后继。沿原反射嵌入回拉这一实际分离集，
保留定义域、整个成员方程及指定上侧种子的命中。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 秩后继可以容纳在像定义域上的每个实际有界分离集。反射得到原集合及其像。 -/
theoremₛ js_cover_countable_separate_l
    {ω N V V₀ P P' π D D' : M.Domain} (hw : M.IsOmega ω)
    (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (power : M.IsPowerSetOf V V₀)
    (imageD : Rd_entry_d D D' π) {n : Nat} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (params : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) π) :
    ∃ T T', Rd_entry_d T T' π ∧
      (∀ s, M.mem s T ↔ M.mem s D ∧ φ.toUnarySchema.denote ρ s) ∧
      (∀ s, M.mem s T' ↔ M.mem s D' ∧ φ.toUnarySchema.denote η s) := by
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  obtain_dep ⟨T', target⟩ := ZF.separation_exists_d Z φ.toUnarySchema η D'
  have targetV : M.mem T' V := (power T').mpr fun s hs =>
    (power D').mp (map.output_mem_of_pairMember imageD) s ((target s).mp hs).1
  let e : Fin (n + 1) → Fin (n + 3) := Fin.cases 0 (fun i => ⟨i.val + 3, by omega⟩)
  let ψ : Formula 1 (n + 2) := .conj (Formula.subset .newest (.bound 1))
    (Formula.forallMem (.bound 1) (.iff (.mem .newest (.bound 1)) (φ.code.erase.rename e)))
  have ec (r : Env M n) B T s : (((r.push B).push T).push s).reindex e = r.push s := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)), rfl⟩
  have cp : ψ.FreeClosed := by
    simp -implicitDefEqProofs [ψ, Definitional.Formula.FreeClosed, φ.code.closed]
  have dp : ψ.IsDelta0 :=
    .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (φ.delta0.rename_l e)))
  have sat (r : Env M n) B T : Formula.satisfies ((r.push B).push T) ψ ↔
      M.MemberSubset T B ∧ ∀ s, M.mem s B → (M.mem s T ↔ φ.toUnarySchema.denote r s) := by
    simp only [ψ, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_rename, ec, UnarySchema.denote_iff] <;> rfl
  have member (r : Env M n) B T (h : Formula.satisfies ((r.push B).push T) ψ) :
      ∀ s, M.mem s T ↔ M.mem s B ∧ φ.toUnarySchema.denote r s := by
    obtain ⟨sub, read⟩ := (sat r B T).mp h
    intro s
    exact ⟨fun hs => ⟨sub s hs, (read s (sub s hs)).mp hs⟩,
      fun ⟨hs, yes⟩ => (read s hs).mpr yes⟩
  have targetSat : Formula.satisfies ((η.push D').push T') ψ :=
    (sat η D' T').mpr ⟨fun s hs => ((target s).mp hs).1,
      fun s hs => (target s).trans ⟨And.right, fun yes => ⟨hs, yes⟩⟩⟩
  have transfer := spred_forall_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV (.neg ψ)
    (by simpa only [Definitional.Formula.FreeClosed] using cp) (.neg dp)
    (ρ.push D) (η.push D') (Fin.cases imageD params)
  have pull : ∃ T, M.mem T N ∧ Formula.satisfies ((ρ.push D).push T) ψ := by
    apply Classical.byContradiction
    intro missing
    have noSource T (hT : M.mem T N) : Formula.satisfies ((ρ.push D).push T) (.neg ψ) :=
      (Formula.satisfies_neg_iff ..).mpr fun yes => missing ⟨T, hT, yes⟩
    exact (Formula.satisfies_neg_iff ..).mp (transfer.mp noSource T' targetV) targetSat
  obtain_dep ⟨T, TN, sourceSat⟩ := pull
  obtain_dep ⟨S, _, imageT⟩ := map.2.2 T TN
  have moved := (spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tN tV ψ cp dp ((ρ.push D).push T)
    ((η.push D').push S) (Fin.cases imageT (Fin.cases imageD params))).mp sourceSat
  have eq : S = T' := Z.1.eq_of_same_members S T' fun s => (member η D' S moved s).trans (target s).symm
  exact ⟨T, T', eq ▸ imageT, member ρ D T sourceSat, target⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
