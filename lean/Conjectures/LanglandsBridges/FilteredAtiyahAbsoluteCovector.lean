import Mathlib

namespace AtiyahSeat

theorem step {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    (der : K →ₗ[k] K) (n : ℕ) (hd : ∀ x y, der (x*y) = x*der y + y*der x)
    (S T : Submodule K (Fin n → K)) (C : Module.End K (Fin n → K))
    (h : ∀ v ∈ S ⊓ T, (fun j => der (v j)) + C v ∈ S ⊓ T) :
    ∃ B : Module.End K (Fin n → K), (∀ v ∈ S, B v = C v) ∧
      ∀ v ∈ T, (fun j => der (v j)) + B v ∈ T := by
  obtain ⟨H, hdis, hsup⟩ :=
    IsModularLattice.exists_disjoint_and_sup_eq (show S ⊓ T ≤ T from inf_le_right)
  have hHT : H ≤ T := hsup ▸ (le_sup_right : H ≤ (S ⊓ T) ⊔ H)
  have hSH : Disjoint S H := Submodule.disjoint_def.mpr fun _ hs hh =>
    Submodule.disjoint_def.mp hdis _ ⟨hs, hHT hh⟩ hh
  obtain ⟨L, hSL, hLH⟩ := hSH.exists_isCompl
  let P := H.projection L hLH.symm
  have hzero {v} (hv : v ∈ S) : P v = 0 :=
    Submodule.projection_apply_of_mem_right hLH.symm (hSL hv)
  have hfix {v} (hv : v ∈ H) : P v = v :=
    Submodule.projection_apply_of_mem_left hLH.symm hv
  have hmem (v) : P v ∈ H := Submodule.projection_apply_mem hLH.symm v
  have hsub (v) (hv : v ∈ T) : v - P v ∈ S ⊓ T := by
    rw [← hsup] at hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, hzero ha.1, hfix hb, zero_add, add_sub_cancel_right]
    exact ha
  let D (v : Fin n → K) := (fun j => der (v j)) + C v
  have da (v w) : D (v + w) = D v + D w := by
    ext j
    simp [D]
    abel
  have ds (a : K) (v) : D (a • v) = a • D v + der a • v := by
    ext j
    simp [D, hd]
    ring
  have d0 : D 0 = 0 := by ext j; simp [D]
  let τ : Module.End K (Fin n → K) := {
    toFun := fun v => D (P v) - P (D (P v))
    map_add' := by
      intro v w
      rw [map_add, da, map_add]
      abel
    map_smul' := by
      intro a v
      change D (P (a • v)) - P (D (P (a • v))) = a • (D (P v) - P (D (P v)))
      rw [map_smul, ds, map_add, map_smul, map_smul, hfix (hmem v), add_sub_add_right_eq_sub, smul_sub]
  }
  refine ⟨C - τ, ?_, ?_⟩
  · intro v hv
    change C v - (D (P v) - P (D (P v))) = C v
    rw [hzero hv, d0, map_zero, sub_zero, sub_zero]
  · intro v hv
    have hh : D (v - P v) ∈ T := (h _ (hsub v hv)).2
    have e : D v = D (v - P v) + D (P v) := by rw [← da, sub_add_cancel]
    change (fun j => der (v j)) + (C v - (D (P v) - P (D (P v)))) ∈ T
    rw [← add_sub_assoc]
    change D v - (D (P v) - P (D (P v))) ∈ T
    rw [e, sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right]
    exact T.add_mem hh (hHT (hmem _))

end AtiyahSeat

namespace AtiyahSeat

theorem joint {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    (der : K →ₗ[k] K) (n : ℕ) (hd : ∀ x y, der (x*y) = x*der y + y*der x)
    (F G : ℕ → Submodule K (Fin n → K)) (hf : F 0 = ⊥) (mf : Monotone F)
    (tf : ∃ m, F m = ⊤) (hg : G 0 = ⊥) (mg : Monotone G) (tg : ∃ m, G m = ⊤) :
    ∃ C : Module.End K (Fin n → K),
      (∀ i, ∀ v ∈ F i, (fun j => der (v j)) + C v ∈ F i) ∧
      (∀ i, ∀ v ∈ G i, (fun j => der (v j)) + C v ∈ G i) := by
  let V := Fin n → K
  let D : V → V := fun v j => der (v j)
  have d0 : D 0 = 0 := by ext j; exact map_zero der
  have da (x y : V) : D (x + y) = D x + D y := by
    ext j
    exact map_add der (x j) (y j)
  let good := fun (C : Module.End K V) (U : Submodule K V) =>
    ∀ v ∈ U, D v + C v ∈ U
  have gz (C : Module.End K V) : good C ⊥ := by
    intro v hv
    rw [Submodule.mem_bot] at hv
    simp [hv, d0]
  let rows := fun (i : ℕ) (C : Module.End K V) =>
    ∀ a ≤ i, ∀ b, good C (F a ⊓ G b)
  obtain ⟨r, hr⟩ := tf
  obtain ⟨s, hs⟩ := tg
  have allrows (i : ℕ) : ∃ C, rows i C := by
    induction i with
    | zero =>
      refine ⟨0, ?_⟩
      intro a ha b
      rw [Nat.eq_zero_of_le_zero ha, hf, bot_inf_eq]
      exact gz _
    | succ i ih =>
      obtain ⟨C, hC⟩ := ih
      have nextrow (j : ℕ) : ∃ B, rows i B ∧ ∀ b ≤ j, good B (F (i+1) ⊓ G b) := by
        induction j with
        | zero =>
          refine ⟨C, hC, ?_⟩
          intro b hb
          rw [Nat.eq_zero_of_le_zero hb, hg, inf_bot_eq]
          exact gz _
        | succ j hj =>
          obtain ⟨A, ha, hj'⟩ := hj
          let S := F i ⊔ (F (i+1) ⊓ G j)
          let T := F (i+1) ⊓ G (j+1)
          have hst : good A (S ⊓ T) := by
            intro v hv
            have hvt : v ∈ T := hv.2
            obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv.1
            have hxg : x ∈ G (j+1) := by
              have hs' := (G (j+1)).sub_mem hvt.2 (mg (Nat.le_succ j) hy.2)
              simpa using hs'
            have hu := ha i le_rfl (j+1) x ⟨hx, hxg⟩
            have hw := hj' j le_rfl y hy
            rw [da, map_add, add_add_add_comm]
            exact ⟨Submodule.add_mem_sup hu.1 hw,
              ⟨(F (i+1)).add_mem (mf (Nat.le_succ i) hu.1) hw.1,
                (G (j+1)).add_mem hu.2 (mg (Nat.le_succ j) hw.2)⟩⟩
          obtain ⟨B, hB, ht⟩ := AtiyahSeat.step der n hd S T A hst
          refine ⟨B, ?_, ?_⟩
          · intro a h b v hv
            rw [hB v (Submodule.mem_sup_left (mf h hv.1))]
            exact ha a h b v hv
          · intro b h
            rcases Nat.eq_or_lt_of_le h with rfl | hb
            · exact ht
            · have hbj : b ≤ j := Nat.le_of_lt_succ hb
              intro v hv
              have hvs : v ∈ S := Submodule.mem_sup_right
                (show v ∈ F (i+1) ⊓ G j from ⟨hv.1, mg hbj hv.2⟩)
              rw [hB v hvs]
              exact hj' b hbj v hv
      obtain ⟨B, hB, hb⟩ := nextrow s
      refine ⟨B, ?_⟩
      intro a ha b
      rcases Nat.eq_or_lt_of_le ha with rfl | h
      · rcases le_total b s with hbs | hsb
        · exact hb b hbs
        · have hb' : G b = ⊤ := top_unique (hs ▸ mg hsb)
          rw [hb', ← hs]
          exact hb s le_rfl
      · exact hB a (Nat.le_of_lt_succ h) b
  obtain ⟨C, hC⟩ := allrows r
  refine ⟨C, ?_, ?_⟩
  · intro a
    rcases le_total a r with ha | ha
    · simpa only [hs, inf_top_eq] using hC a ha s
    · have ha' : F a = ⊤ := top_unique (hr ▸ mf ha)
      rw [ha']
      exact fun _ _ => Submodule.mem_top
  · intro b
    simpa only [hr, top_inf_eq] using hC r le_rfl b

end AtiyahSeat

namespace AtiyahSeat

theorem localForm : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
      (der : K →ₗ[k] K) (n : ℕ),
      let V := Fin n → K
      let M := Module.End K V
      let A := K × M
      let Fil := ℕ → Submodule K V
      ∀ (b : M) (F : Fil),
        let lower := fun G : Fil => G 0 = ⊥ ∧ Monotone G ∧
          (∃ m, G m = ⊤) ∧ ∀ i, ∀ v ∈ G (i+1), b v ∈ G i
        let pres := fun (G : Fil) (a : A) =>
          ∀ i, ∀ v ∈ G i, a.1 • (fun j => der (v j)) + a.2 v ∈ G i
        let rel := fun x : M => LinearMap.trace K V (b*x)
        let localLift := fun (G : Fil) (l : Module.Dual K A) =>
          (∀ x : M, l (0,x) = rel x) ∧ (∀ a, (pres G a → l a = 0))
        lower F →
        (∀ G : Fil, lower G → ∃ C : M, pres F (1,C) ∧ pres G (1,C)) →
        ∃ l : Module.Dual K A, ∀ G : Fil, (lower G → localLift G l ∧
          ∀ l', (localLift G l' → l' = l))) := by
  classical
  intro k K _ _ _ _ der n V M A Fil b F lower pres rel localLift hF hboth
  have traceZero (G : Fil) (hG : lower G) (u : M)
      (hu : ∀ i, ∀ v ∈ G i, u v ∈ G i) : rel u = 0 := by
    have hpow (i : ℕ) : ∀ v ∈ G i, ((b*u)^i) v = 0 := by
      induction i with
      | zero =>
        intro v hv
        rw [hG.1] at hv
        simpa using hv
      | succ i ih =>
        intro v hv
        rw [pow_succ, mul_apply_eq_comp]
        exact ih _ (hG.2.2.2 i _ (hu _ _ hv))
    obtain ⟨m, hm⟩ := hG.2.2.1
    have hn : IsNilpotent (b * u) := by
      refine ⟨m, LinearMap.ext fun v => ?_⟩
      exact hpow m v (by rw [hm]; exact Submodule.mem_top)
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero
  let make (C : M) : Module.Dual K A :=
    (LinearMap.trace K V).comp ((LinearMap.mulLeft K b).comp
      (LinearMap.snd K K M - (LinearMap.fst K K M).smulRight C))
  have lifts (G : Fil) (hG : lower G) (C : M) (hC : pres G (1,C)) :
      localLift G (make C) := by
    constructor
    · intro x
      change rel (x - (0 : K) • C) = rel x
      rw [zero_smul, sub_zero]
    · intro a ha
      change rel (a.2 - a.1 • C) = 0
      apply traceZero G hG
      intro i v hv
      have hsub := (G i).sub_mem (ha i v hv) ((G i).smul_mem a.1 (hC i v hv))
      change a.2 v - a.1 • C v ∈ G i
      simpa only [one_smul, smul_add, add_sub_add_left_eq_sub] using hsub
  have uniq (G : Fil) (C : M) (hC : pres G (1,C)) (l : Module.Dual K A)
      (hl : localLift G l) : l = make C := by
    apply LinearMap.ext
    intro a
    have he : a - a.1 • ((1,C) : A) = (0, a.2 - a.1 • C) := by
      apply Prod.ext
      · change a.1 - a.1 * 1 = 0
        rw [mul_one, sub_self]
      · rfl
    have he' := congrArg l he
    rw [map_sub, map_smul, hl.2 (1,C) hC, smul_zero, sub_zero, hl.1] at he'
    exact he'
  obtain ⟨C, hC, _⟩ := hboth F hF
  refine ⟨make C, ?_⟩
  intro G hG
  obtain ⟨D, hDF, hDG⟩ := hboth G hG
  rw [uniq F D hDF (make C) (lifts F hF C hC)]
  exact ⟨lifts G hG D hDG, uniq G D hDG⟩

end AtiyahSeat

namespace AtiyahSeat

theorem descent : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
      (der : K →ₗ[k] K) (n : ℕ),
      let V := Fin n → K
      let M := Module.End K V
      let A := K × M
      let Fil := ℕ → Submodule K V
      ∀ (b : M) (F : Fil),
        let lower := fun G : Fil => G 0 = ⊥ ∧ Monotone G ∧
          (∃ m, G m = ⊤) ∧ ∀ i, ∀ v ∈ G (i+1), b v ∈ G i
        let pres := fun (G : Fil) (a : A) =>
          ∀ i, ∀ v ∈ G i, a.1 • (fun j => der (v j)) + a.2 v ∈ G i
        let rel := fun x : M => LinearMap.trace K V (b*x)
        let localLift := fun (G : Fil) (l : Module.Dual K A) =>
          (∀ x : M, l (0,x) = rel x) ∧ (∀ a, (pres G a → l a = 0))
        lower F → ∀ l : Module.Dual K A,
          (∀ G : Fil, lower G → localLift G l) →
          ∀ (W T S : Type) [AddCommGroup W] [Module k W]
            [AddCommGroup T] [Module k T] [AddCommGroup S] [Module k S]
            (p : W →ₗ[k] T) (base : T →ₗ[k] S) (a : W →ₗ[k] A)
            (tr : K →ₗ[k] k),
            Function.Surjective p →
            (∀ w, (base (p w) = 0 → (a w).1 = 0)) →
            (∀ w, (p w = 0 → tr (rel (a w).2) = 0)) →
            (∀ (G : Fil), (lower G → ∀ s : S,
              ∃ w, base (p w) = s ∧ pres G (a w))) →
            ∃ h : Module.Dual k T,
              (∀ w, h (p w) = tr (l (a w))) ∧
              ∀ G : Fil, (lower G →
                (∀ w, (base (p w) = 0 → h (p w) = tr (rel (a w).2))) ∧
                (∀ w, (pres G (a w) → h (p w) = 0)) ∧
                (∀ h' : Module.Dual k T,
                  ((∀ w, (base (p w) = 0 → h' (p w) = tr (rel (a w).2))) →
                    (∀ w, (pres G (a w) → h' (p w) = 0)) → h' = h)) ∧
                ∀ (R : Type) [AddCommGroup R] [Module k R] (g : R →ₗ[k] S),
                  let T' := LinearMap.ker
                    (base.comp (LinearMap.fst k T R) - g.comp (LinearMap.snd k T R))
                  let proj := (LinearMap.fst k T R).comp T'.subtype
                  let lift := fun h' : Module.Dual k ↥T' =>
                    (∀ t : ↥T', ∀ w, (p w = t.val.1 → t.val.2 = 0 →
                      h' t = tr (rel (a w).2))) ∧
                    (∀ t : ↥T', ∀ w, (p w = t.val.1 → pres G (a w) → h' t = 0))
                  lift (h.comp proj) ∧
                  (∀ h', (lift h' → h' = h.comp proj)) ∧
                  (∀ (U U' : Type) [AddCommGroup U] [Module k U]
                    [AddCommGroup U'] [Module k U']
                    (adj : U →ₗ[k] T) (adj' : U' →ₗ[k] ↥T') (r : U' →ₗ[k] U),
                    (adj.comp r = proj.comp adj' →
                      (h.comp adj).comp r = (h.comp proj).comp adj')))) := by
  classical
  intro k K _ _ _ _ der n V M A Fil b F lower pres rel localLift hF l hloc
    W T S _ _ _ _ _ _ p base a tr hp hbase hker hlift
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hs' : Function.RightInverse s p := LinearMap.ext_iff.mp hs
  let L : Module.Dual k W := tr.comp ((l.restrictScalars k).comp a)
  have hz (w : W) (hw : base (p w) = 0) : L w = tr (rel (a w).2) := by
    have hx : a w = (0, (a w).2) := Prod.ext (hbase w hw) rfl
    change tr (l (a w)) = _
    rw [hx, (hloc F hF).1]
  let h := L.comp s
  have hh (w : W) : h (p w) = L w := by
    have hw : p (s (p w) - w) = 0 := by rw [map_sub, hs' (p w), sub_self]
    change L (s (p w)) = L w
    apply sub_eq_zero.mp
    rw [← map_sub, hz _ (by rw [hw, map_zero]), hker _ hw]
  refine ⟨h, hh, ?_⟩
  intro G hG
  have hbase0 (w : W) (hw : base (p w) = 0) : h (p w) = tr (rel (a w).2) :=
    (hh w).trans (hz w hw)
  have hpres (w : W) (hw : pres G (a w)) : h (p w) = 0 := by
    rw [hh]
    change tr (l (a w)) = 0
    rw [(hloc G hG).2 _ hw, map_zero]
  refine ⟨hbase0, hpres, ?_, ?_⟩
  · intro h' hbase' hpres'
    apply LinearMap.ext
    intro t
    obtain ⟨w, rfl⟩ := hp t
    obtain ⟨v, hv, hv'⟩ := hlift G hG (base (p w))
    have hw : base (p (w - v)) = 0 := by rw [map_sub, map_sub, hv, sub_self]
    have hdiff := (hbase' _ hw).trans (hbase0 _ hw).symm
    simpa only [map_sub, hpres v hv', hpres' v hv', sub_zero] using hdiff
  intro R _ _ g T' proj lift
  have hbal (t : ↥T') : base t.val.1 = g t.val.2 := by
    exact sub_eq_zero.mp (show base t.val.1 - g t.val.2 = 0 from t.property)
  have hl : lift (h.comp proj) := by
    constructor
    · intro t w he ht
      change h (t.val.1) = _
      rw [← he]
      apply hbase0
      rw [he, hbal t, ht, map_zero]
    · intro t w he ht
      change h (t.val.1) = _
      rw [← he]
      exact hpres w ht
  refine ⟨hl, ?_, ?_⟩
  · intro h' hl'
    apply LinearMap.ext
    intro t
    obtain ⟨w, hw⟩ := hp t.val.1
    obtain ⟨v, hv, hv'⟩ := hlift G hG (g t.val.2)
    let y : ↥T' := ⟨(p v, t.val.2), show base (p v) - g t.val.2 = 0 from sub_eq_zero.mpr hv⟩
    have hpw : p (w - v) = (t - y).val.1 := by
      change p (w - v) = t.val.1 - p v
      rw [map_sub, hw]
    have hty : (t - y).val.2 = 0 := sub_self _
    have hdiff := (hl'.1 (t - y) (w - v) hpw hty).trans (hl.1 (t - y) (w - v) hpw hty).symm
    simpa only [map_sub, hl'.2 y v rfl hv', hl.2 y v rfl hv', sub_zero] using hdiff
  · intro U U' _ _ _ _ adj adj' r he
    exact congrArg (fun m => h.comp m) he

end AtiyahSeat

theorem Conjectures.LanglandsBridges.FilteredAtiyahAbsoluteCovector : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
      (der : K →ₗ[k] K) (n : ℕ),
      let V := Fin n → K
      let M := Module.End K V
      let A := K × M
      let Fil := ℕ → Submodule K V
      ∀ (b : M) (F : Fil),
        let lower := fun G : Fil => G 0 = ⊥ ∧ Monotone G ∧
          (∃ m, G m = ⊤) ∧ ∀ i, ∀ v ∈ G (i+1), b v ∈ G i
        let pres := fun (G : Fil) (a : A) =>
          ∀ i, ∀ v ∈ G i, a.1 • (fun j => der (v j)) + a.2 v ∈ G i
        let rel := fun x : M => LinearMap.trace K V (b*x)
        let localLift := fun (G : Fil) (l : Module.Dual K A) =>
          (∀ x : M, l (0,x) = rel x) ∧ (∀ a, (pres G a → l a = 0))
        (∀ x y, der (x*y) = x*der y + y*der x) →
        lower F →
        ∃ l : Module.Dual K A,
          (∀ G : Fil, (lower G → localLift G l ∧
            ∀ l', (localLift G l' → l' = l))) ∧
          ∀ (W T S : Type) [AddCommGroup W] [Module k W]
            [AddCommGroup T] [Module k T] [AddCommGroup S] [Module k S]
            (p : W →ₗ[k] T) (base : T →ₗ[k] S) (a : W →ₗ[k] A)
            (tr : K →ₗ[k] k),
            Function.Surjective p →
            (∀ w, (base (p w) = 0 → (a w).1 = 0)) →
            (∀ w, (p w = 0 → tr (rel (a w).2) = 0)) →
            (∀ (G : Fil), (lower G → ∀ s : S,
              ∃ w, base (p w) = s ∧ pres G (a w))) →
            ∃ h : Module.Dual k T,
              (∀ w, h (p w) = tr (l (a w))) ∧
              ∀ G : Fil, (lower G →
                (∀ w, (base (p w) = 0 → h (p w) = tr (rel (a w).2))) ∧
                (∀ w, (pres G (a w) → h (p w) = 0)) ∧
                (∀ h' : Module.Dual k T,
                  ((∀ w, (base (p w) = 0 → h' (p w) = tr (rel (a w).2))) →
                    (∀ w, (pres G (a w) → h' (p w) = 0)) → h' = h)) ∧
                ∀ (R : Type) [AddCommGroup R] [Module k R] (g : R →ₗ[k] S),
                  let T' := LinearMap.ker
                    (base.comp (LinearMap.fst k T R) - g.comp (LinearMap.snd k T R))
                  let proj := (LinearMap.fst k T R).comp T'.subtype
                  let lift := fun h' : Module.Dual k ↥T' =>
                    (∀ t : ↥T', ∀ w, (p w = t.val.1 → t.val.2 = 0 →
                      h' t = tr (rel (a w).2))) ∧
                    (∀ t : ↥T', ∀ w, (p w = t.val.1 → pres G (a w) → h' t = 0))
                  lift (h.comp proj) ∧
                  (∀ h', (lift h' → h' = h.comp proj)) ∧
                  (∀ (U U' : Type) [AddCommGroup U] [Module k U]
                    [AddCommGroup U'] [Module k U']
                    (adj : U →ₗ[k] T) (adj' : U' →ₗ[k] ↥T') (r : U' →ₗ[k] U),
                    (adj.comp r = proj.comp adj' →
                      (h.comp adj).comp r = (h.comp proj).comp adj')))) := by
  classical
  intro k K _ _ _ _ der n V M A Fil b F lower pres rel localLift hd hF
  have hboth (G : Fil) (hG : lower G) : ∃ C : M, pres F (1, C) ∧ pres G (1, C) := by
    obtain ⟨C, hc, hc'⟩ := AtiyahSeat.joint der n hd F G hF.1 hF.2.1 hF.2.2.1
      hG.1 hG.2.1 hG.2.2.1
    refine ⟨C, ?_, ?_⟩
    · simpa only [pres, one_smul] using hc
    · simpa only [pres, one_smul] using hc'
  obtain ⟨l, hl⟩ := AtiyahSeat.localForm k K der n b F hF hboth
  exact ⟨l, hl, AtiyahSeat.descent k K der n b F hF l (fun G hg => (hl G hg).1)⟩
