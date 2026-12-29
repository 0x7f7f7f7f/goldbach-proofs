import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.PairBase
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.OnSimple
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Multiplicity

noncomputable section
open scoped Classical Matrix
namespace UPEC

variable {k H : Type} [Field k] [Group H] {n m : ℕ} {τ : H →* H} {u : H} {ε : k}
  {r : H →* Mat k n} {a : H →* Mat k m} {E F B : Mat k n} {D : Mat k m}
  {i j : RecMat k n m} {p q : RecMat k m n}

private theorem extend_pair_on (hE : Proj r E) (hF : Proj r F)
    (hef : E * F = F) (hfe : F * E = F) (hB : PairOn τ u r ε F B)
    {A : Mat k n} (hA : PairOn τ u r ε (E - F) A) :
    ∃ C, PairOn τ u r ε E C := by
  have hG : Proj r (E - F) := by
    refine ⟨(HomSpace r r).sub_mem hE.hom hF.hom, ?_⟩
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hE.sq, hef, hfe, hF.sq,
      sub_self, sub_zero]
  have hgf : (E - F) * F = 0 := by rw [Matrix.sub_mul, hef, hF.sq, sub_self]
  have hfg : F * (E - F) = 0 := by rw [Matrix.mul_sub, hfe, hF.sq, sub_self]
  have hfa : Fᵀ * A = 0 := by
    calc Fᵀ * A = Fᵀ * ((E - F)ᵀ * A) := by rw [hA.transpose_supp hG]
         _ = 0 := by rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hgf,
           Matrix.transpose_zero, Matrix.zero_mul]
  have hgb : (E - F)ᵀ * B = 0 := by
    calc (E - F)ᵀ * B = (E - F)ᵀ * (Fᵀ * B) := by rw [hB.transpose_supp hF]
         _ = 0 := by rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hfg,
           Matrix.transpose_zero, Matrix.zero_mul]
  refine ⟨B + A, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [Matrix.mul_add, Matrix.add_mul, hB.inv, hA.inv]
  · rw [Matrix.transpose_add, hB.sym, hA.sym, Matrix.add_mul, smul_add]
  · have hb : B * E = B := by
      calc B * E = B * F * E := by rw [hB.supp]
           _ = B := by rw [Matrix.mul_assoc, hfe, hB.supp]
    have ha : A * E = A := by
      calc A * E = A * (E - F) * E := by rw [hA.supp]
           _ = A := by rw [Matrix.mul_assoc, Matrix.sub_mul, hE.sq, hfe, hA.supp]
    rw [Matrix.add_mul, hb, ha]
  · obtain ⟨Y, hy⟩ := hB.left
    obtain ⟨Z, hz⟩ := hA.left
    refine ⟨Y * Fᵀ + Z * (E - F)ᵀ, ?_⟩
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_add, hB.transpose_supp hF, hfa]
    rw [add_zero, hy, Matrix.mul_assoc, Matrix.mul_add, hgb, hA.transpose_supp hG,
      zero_add, hz, add_sub_cancel]

private theorem pull_pair_inv {b : H →* Mat k m}
    (hp : p ∈ HomSpace a r) (hq : q ∈ HomSpace b r)
    (hd : ∀ h, (a h)ᵀ * D * b (τ h) = D) (h : H) :
    (r h)ᵀ * (pᵀ * D * q) * r (τ h) = pᵀ * D * q := by
  have hp' : (r h)ᵀ * pᵀ = pᵀ * (a h)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, mem_homSpace.mp hp h]
  calc (r h)ᵀ * (pᵀ * D * q) * r (τ h)
      = (r h)ᵀ * pᵀ * D * (q * r (τ h)) := by simp only [Matrix.mul_assoc]
    _ = pᵀ * ((a h)ᵀ * D * b (τ h)) * q := by
      rw [hp', ← mem_homSpace.mp hq (τ h)]
      simp only [Matrix.mul_assoc]
    _ = pᵀ * D * q := by rw [hd]

private theorem pair_on_single (hc : Cut r E a i p) (hD : Pair τ u a ε D) :
    PairOn τ u r ε (i * p) (pᵀ * D * p) := by
  refine ⟨pull_pair_inv hc.proj hc.proj hD.inv, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hD.sym, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc, mem_homSpace.mp hc.proj]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc _ p i, hc.retract, Matrix.mul_one]
  · obtain ⟨Y, hy⟩ := isUnit_iff_exists_inv'.mp hD.unit
    have h : iᵀ * pᵀ = 1 := by
      rw [← Matrix.transpose_mul, hc.retract, Matrix.transpose_one]
    refine ⟨i * Y * iᵀ, ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ iᵀ pᵀ,
      h, Matrix.mul_one, Matrix.mul_assoc _ Y D, hy, Matrix.mul_one]

private theorem pair_extend_single (hE : Proj r E) (hc : Cut r E a i p)
    (hB : PairOn τ u r ε (E - i * p) B) (hD : Pair τ u a ε D) :
    ∃ C, PairOn τ u r ε E C := by
  refine extend_pair_on hE (hc.rem hE) (hc.left_rem hE) (hc.right_rem hE) hB
    (A := pᵀ * D * p) ?_
  rw [sub_sub_cancel]
  exact pair_on_single hc hD

private theorem pair_cross_inv (ht : Twist τ u)
    (hp : p ∈ HomSpace a r) (hq : q ∈ HomSpace (Dual τ a) r) (h : H) :
    (r h)ᵀ * (qᵀ * p + ε • (pᵀ * (a u)ᵀ * q)) * r (τ h) =
      qᵀ * p + ε • (pᵀ * (a u)ᵀ * q) := by
  have hd₁ : ∀ g, (Dual τ a g)ᵀ * (1 : Mat k m) * a (τ g) = 1 := by
    intro g
    change ((a ((τ g)⁻¹))ᵀ)ᵀ * 1 * a (τ g) = 1
    rw [Matrix.transpose_transpose, Matrix.mul_one, ← map_mul, inv_mul_cancel, map_one]
  have hd₂ : ∀ g, (a g)ᵀ * (a u)ᵀ * Dual τ a (τ g) = (a u)ᵀ := by
    intro g
    have hg : (τ (τ g))⁻¹ * (u * g) = u := by rw [ht.sq]; group
    change (a g)ᵀ * (a u)ᵀ * (a ((τ (τ g))⁻¹))ᵀ = (a u)ᵀ
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← map_mul, ← map_mul, hg]
  have h₁ := pull_pair_inv hq hp hd₁ h
  rw [Matrix.mul_one] at h₁
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h₁,
    pull_pair_inv hp hq hd₂]

private theorem pair_cross_sym (ht : Twist τ u) (he : ε * ε = 1)
    (hp : p ∈ HomSpace a r) (hq : q ∈ HomSpace (Dual τ a) r) :
    (qᵀ * p + ε • (pᵀ * (a u)ᵀ * q))ᵀ =
      ε • ((qᵀ * p + ε • (pᵀ * (a u)ᵀ * q)) * r u) := by
  have hu : (a u)ᵀ * Dual τ a u = 1 := by
    change (a u)ᵀ * (a ((τ u)⁻¹))ᵀ = 1
    rw [← Matrix.transpose_mul, ← map_mul, ht.fix, inv_mul_cancel, map_one, Matrix.transpose_one]
  have hs : (qᵀ * p)ᵀ = pᵀ * (a u)ᵀ * q * r u := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← mem_homSpace.mp hq u, ← Matrix.mul_assoc, Matrix.mul_assoc _ (a u)ᵀ,
      hu, Matrix.mul_one]
  have ht' : (pᵀ * (a u)ᵀ * q)ᵀ = qᵀ * p * r u := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, mem_homSpace.mp hp u, Matrix.mul_assoc]
  rw [Matrix.transpose_add, Matrix.transpose_smul, hs, ht', Matrix.add_mul,
    Matrix.smul_mul, smul_add, smul_smul, he, one_smul, add_comm]

private theorem pair_on_cross (ht : Twist τ u) (he : ε * ε = 1)
    (hc : Cut r E a i p) (hd : Cut r (E - i * p) (Dual τ a) j q) :
    PairOn τ u r ε (i * p + j * q) (qᵀ * p + ε • (pᵀ * (a u)ᵀ * q)) := by
  have hpj : p * j = 0 := by
    calc p * j = p * ((E - i * p) * j) := by rw [hd.fixed]
         _ = 0 := by rw [← Matrix.mul_assoc, hc.proj_rem, Matrix.zero_mul]
  have hqi : q * i = 0 := by
    calc q * i = q * (E - i * p) * i := by rw [hd.supp]
         _ = 0 := by rw [Matrix.mul_assoc, hc.rem_incl, Matrix.mul_zero]
  refine ⟨pair_cross_inv ht hc.proj hd.proj, pair_cross_sym ht he hc.proj hd.proj, ?_, ?_⟩
  · have hp : p * (i * p + j * q) = p := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.retract,
        hpj, Matrix.one_mul, Matrix.zero_mul, add_zero]
    have hq : q * (i * p + j * q) = q := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd.retract,
        hqi, Matrix.one_mul, Matrix.zero_mul, zero_add]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc _ p, Matrix.mul_assoc _ q,
      hp, hq]
  · have hjp : jᵀ * pᵀ = 0 := by rw [← Matrix.transpose_mul, hpj, Matrix.transpose_zero]
    have hiq : iᵀ * qᵀ = 0 := by rw [← Matrix.transpose_mul, hqi, Matrix.transpose_zero]
    have hip : iᵀ * pᵀ = 1 := by rw [← Matrix.transpose_mul, hc.retract, Matrix.transpose_one]
    have hjq : jᵀ * qᵀ = 1 := by rw [← Matrix.transpose_mul, hd.retract, Matrix.transpose_one]
    have hj : jᵀ * (qᵀ * p + ε • (pᵀ * (a u)ᵀ * q)) = p := by
      simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hjq, hjp,
        Matrix.one_mul, Matrix.zero_mul, smul_zero, add_zero]
    have hi : iᵀ * (qᵀ * p + ε • (pᵀ * (a u)ᵀ * q)) = ε • ((a u)ᵀ * q) := by
      simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hip, hiq,
        Matrix.one_mul, Matrix.zero_mul, zero_add]
    have hu : Dual τ a u * (a u)ᵀ = 1 := by
      change (a ((τ u)⁻¹))ᵀ * (a u)ᵀ = 1
      rw [← Matrix.transpose_mul, ← map_mul, ht.fix, mul_inv_cancel, map_one,
        Matrix.transpose_one]
    refine ⟨i * jᵀ + ε • (j * Dual τ a u * iᵀ), ?_⟩
    rw [Matrix.add_mul, Matrix.mul_assoc _ jᵀ, hj, Matrix.smul_mul, Matrix.mul_assoc _ iᵀ,
      hi, Matrix.mul_smul, smul_smul, he, one_smul, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (Dual τ a u), hu, Matrix.mul_one]

private theorem pair_extend_cross (ht : Twist τ u) (he : ε * ε = 1)
    (hE : Proj r E) (hc : Cut r E a i p) (hd : Cut r (E - i * p) (Dual τ a) j q)
    (hB : PairOn τ u r ε (E - i * p - j * q) B) :
    ∃ C, PairOn τ u r ε E C := by
  have hF := hc.rem hE
  have hef : E * (E - i * p - j * q) = E - i * p - j * q := by
    calc E * (E - i * p - j * q) = E * ((E - i * p) * (E - i * p - j * q)) := by
           rw [hd.left_rem hF]
         _ = _ := by rw [← Matrix.mul_assoc, hc.left_rem hE, hd.left_rem hF]
  have hfe : (E - i * p - j * q) * E = E - i * p - j * q := by
    calc (E - i * p - j * q) * E = (E - i * p - j * q) * (E - i * p) * E := by
           rw [hd.right_rem hF]
         _ = _ := by rw [Matrix.mul_assoc, hc.right_rem hE, hd.right_rem hF]
  refine extend_pair_on hE (hd.rem hF) hef hfe hB
    (A := qᵀ * p + ε • (pᵀ * (a u)ᵀ * q)) ?_
  rw [show E - (E - i * p - j * q) = i * p + j * q by abel]
  exact pair_on_cross ht he hc hd

variable [CharZero k] [IsAlgClosed k]

omit [CharZero k] in
private theorem dual_remaining (ht : Twist τ u) (he : ε * ε = 1)
    (hE : Proj r E) (hb : BalanceOn τ u r ε E) (hm : 0 < m) (ha : Irr a)
    (hc : Cut r E a i p) (hi : i ≠ 0) (hn : ¬ Sign τ u a ε) :
    MultOn r (E - i * p) (Dual τ a) ≠ 0 := by
  intro h0
  have hpos : MultOn r E a ≠ 0 := multOn_ne_zero_iff.mpr ⟨i, hc.incl, hi⟩
  obtain ⟨hdual, heven⟩ := hb m hm a ha
  rw [hc.mult hE (Dual τ a), h0, zero_add] at hdual
  have hnz : Mult a (Dual τ a) ≠ 0 := hdual ▸ hpos
  have hs := (sign_of_mult_dual_ne_zero ht he hm ha hnz).resolve_left hn
  have hle := mult_le_one ha (irr_dual ht ha)
  obtain ⟨d, hd⟩ := heven hs
  omega

private theorem pair_on_of_balance_on (ht : Twist τ u) (he : ε * ε = 1) (hs : SS r)
    (d : ℕ) : ∀ E : Mat k n, MultOn r E r = d → Proj r E → BalanceOn τ u r ε E →
      ∃ B, PairOn τ u r ε E B := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro E hdim hE hbal
    by_cases h0 : E = 0
    · subst E
      exact ⟨0, by simp, by simp, by simp, ⟨0, by simp⟩⟩
    obtain ⟨m, hm, a, ha, i, hi, hi0⟩ := exists_simple_on hE h0
    obtain ⟨p, hc⟩ := exists_cut hs hE ha hi hi0
    have hF := hc.rem hE
    have hlt := (hc.lt hE hm).trans_eq hdim
    by_cases hsign : Sign τ u a ε
    · have hb := (balance_cut_iff ht he hE hm ha hc hsign).mp hbal
      obtain ⟨B, hB⟩ := ih _ hlt _ rfl hF hb
      obtain ⟨D, hD⟩ := hsign
      exact pair_extend_single hE hc hB hD
    have hpos := dual_remaining ht he hE hbal hm ha hc hi0 hsign
    obtain ⟨j, hj, hj0⟩ := multOn_ne_zero_iff.mp hpos
    obtain ⟨q, hd⟩ := exists_cut hs hF (irr_dual ht ha) hj hj0
    have hb := (balance_two_iff ht he hE hm ha hc hd).mp hbal
    obtain ⟨B, hB⟩ := ih _ ((hd.lt hF hm).trans hlt) _ rfl (hd.rem hF) hb
    exact pair_extend_cross ht he hE hc hd hB

theorem sign_of_balance (ht : Twist τ u) (he : ε * ε = 1) (hs : SS r)
    (hb : Balance τ u r ε) : Sign τ u r ε := by
  obtain ⟨B, hB⟩ := pair_on_of_balance_on ht he hs _ 1 rfl (Proj.one r) (balanceOn_one.mpr hb)
  exact ⟨B, pairOn_one.mp hB⟩

end UPEC
