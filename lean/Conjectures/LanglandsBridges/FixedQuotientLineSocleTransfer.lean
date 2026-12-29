import Mathlib

private theorem short_le : (by
  classical
  exact
    ∀ (k G H V : Type) [Field k] [CharZero k] [Group G] [Group H]
      [TopologicalSpace G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (i : H →* G) (ρ : G →* Module.End k V)
      (g m b l₂ l₅ : ℕ) (err : ℝ),
      let A := Submodule k V
      let fix := fun (U : A) => {s : G | ∀ x ∈ U, ρ s x ∈ U}
      let stable := fun (line : Bool) (U : A) =>
        if line then ∀ h : H, i h ∈ fix U else ∀ s : G, s ∈ fix U
      let atom := fun a (U W : A) => U < W ∧ stable a W ∧
        ∀ Z : A, (stable a Z → U ≤ Z → Z ≤ W → Z = U ∨ Z = W)
      let soc := fun a (j : ℕ) => Nat.rec (motive := fun _ => A) ⊥
        (fun _ U => U ⊔ sSup {W : A | atom a U W}) j
      let layer := fun a (U W : A) =>
        stable a U ∧ stable a W ∧ U ≤ W ∧
        ∀ Z : A, (stable a Z → U ≤ Z → Z ≤ W →
          ∃ Y : A, stable a Y ∧ U ≤ Y ∧ Y ≤ W ∧ Z ⊓ Y = U ∧ Z ⊔ Y = W)
      let short := fun a (j : ℕ) (U : A) =>
        ∃ L : ℕ → A, L 0 = ⊥ ∧ L j = U ∧
          ∀ t : ℕ, (t < j → layer a (L t) (L (t+1)))
      ∀ a j U, short a j U → U ≤ soc a j) := by
  classical
  intro k G H V _ _ _ _ _ _ _ _ i ρ _ _ _ _ _ _ A fix stable atom soc layer short a
  let R : Set G := if a then Set.range i else Set.univ
  have st (U : A) : stable a U ↔ ∀ s ∈ R, U ≤ U.comap (ρ s) := by
    cases a <;> simp [R,stable,fix] <;> exact Iff.rfl
  have supSt (U W : A) (hu : stable a U) (hw : stable a W) : stable a (U ⊔ W) := by
    rw [st]
    intro s hs
    exact sup_le (((st U).mp hu s hs).trans (Submodule.comap_mono le_sup_left))
      (((st W).mp hw s hs).trans (Submodule.comap_mono le_sup_right))
  have infSt (U W : A) (hu : stable a U) (hw : stable a W) : stable a (U ⊓ W) := by
    rw [st]
    intro s hs x hx
    exact ⟨(st U).mp hu s hs hx.1, (st W).mp hw s hs hx.2⟩
  have allSt (Z : Set A) (hz : ∀ U ∈ Z, stable a U) : stable a (sSup Z) := by
    rw [st]
    intro s hs
    refine sSup_le (fun U hu => ?_)
    exact ((st U).mp (hz U hu) s hs).trans (Submodule.comap_mono (le_sSup hu))
  have atomEx (U Y : A) (hy : stable a Y) (huy : U < Y) : ∃ Z : A, atom a U Z ∧ Z ≤ Y := by
    have he : ∃ n : ℕ, ∃ Z : A, stable a Z ∧ U < Z ∧ Z ≤ Y ∧ Module.finrank k Z = n :=
      ⟨_,Y,hy,huy,le_rfl,rfl⟩
    obtain ⟨Z,hz,huz,hzy,hmin⟩ := Nat.find_spec he
    refine ⟨Z,⟨huz,hz,?_⟩,hzy⟩
    intro W hw huw hwz
    rcases huw.eq_or_lt with heq|hlt
    · exact Or.inl heq.symm
    rcases hwz.eq_or_lt with heq|hlt'
    · exact Or.inr heq
    have hm := Nat.find_min' he (m := Module.finrank k W) ⟨W,hw,hlt,hwz.trans hzy,rfl⟩
    exact False.elim ((Submodule.finrank_lt_finrank_of_lt hlt').not_ge (hmin.le.trans hm))
  have step (U W S : A) (hl : layer a U W) (hS : stable a S) (hus : U ≤ S) :
      W ≤ S ⊔ sSup {Z : A | atom a S Z} := by
    let T := S ⊔ sSup {Z : A | atom a S Z}
    have hs : S ≤ T := le_sup_left
    have ht : stable a T := supSt _ _ hS (allSt _ (fun _ h => h.2.1))
    obtain ⟨_,hw,huw,split⟩ := hl
    obtain ⟨Y,hy,huy,hyw,hi,he⟩ := split (W ⊓ T) (infSt W T hw ht)
      (le_inf huw (hus.trans hs)) inf_le_left
    rcases huy.eq_or_lt with h|h
    · change W ≤ T
      rw [← he]
      exact sup_le inf_le_right (h ▸ hus.trans hs)
    obtain ⟨Z,hz,hzy⟩ := atomEx U Y hy h
    have hnot : ¬ Z ≤ T := by
      intro hzt
      exact hz.1.not_ge ((le_inf (le_inf (hzy.trans hyw) hzt) hzy).trans hi.le)
    have hat : atom a S (S ⊔ Z) := by
      refine ⟨lt_of_le_not_ge le_sup_left (fun h => hnot (le_sup_right.trans (h.trans hs))),
        supSt _ _ hS hz.2.1, ?_⟩
      intro B hb hsb hbz
      have heq : B = S ⊔ (Z ⊓ B) := by
        rw [← sup_inf_assoc_of_le _ hsb, inf_eq_right.mpr hbz]
      rcases hz.2.2 (Z ⊓ B) (infSt _ _ hz.2.1 hb)
          (le_inf hz.1.le (hus.trans hsb)) inf_le_left with h₁|h₂
      · exact Or.inl (heq.trans (by rw [h₁,sup_eq_left.mpr hus]))
      · exact Or.inr (heq.trans (by rw [h₂]))
    exact False.elim (hnot (le_sup_right.trans ((le_sSup hat).trans le_sup_right)))
  intro j U hu
  obtain ⟨L,h0,hj,hl⟩ := hu
  suffices hh : ∀ t ≤ j, stable a (soc a t) ∧ L t ≤ soc a t by
    rw [← hj]
    exact (hh j le_rfl).2
  intro t ht
  induction t with
  | zero =>
    change stable a ⊥ ∧ L 0 ≤ ⊥
    rw [st,h0]
    exact ⟨fun _ _ => bot_le,le_rfl⟩
  | succ t ih =>
    obtain ⟨hs,hle⟩ := ih (Nat.le_of_succ_le ht)
    change stable a (soc a t ⊔ sSup {Z : A | atom a (soc a t) Z}) ∧ _
    exact ⟨supSt _ _ hs (allSt _ (fun _ h => h.2.1)), step _ _ _ (hl t ht) hs hle⟩

set_option maxHeartbeats 1200000 in
theorem Conjectures.LanglandsBridges.FixedQuotientLineSocleTransfer : (by
  classical
  exact
    ∀ (k G H V : Type) [Field k] [CharZero k] [Group G] [Group H]
      [TopologicalSpace G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (i : H →* G) (ρ : G →* Module.End k V)
      (g m b l₂ l₅ : ℕ) (err : ℝ),
      let A := Submodule k V
      let fix := fun (U : A) => {s : G | ∀ x ∈ U, ρ s x ∈ U}
      let stable := fun (line : Bool) (U : A) =>
        if line then ∀ h : H, i h ∈ fix U else ∀ s : G, s ∈ fix U
      let atom := fun a (U W : A) => U < W ∧ stable a W ∧
        ∀ Z : A, (stable a Z → U ≤ Z → Z ≤ W → Z = U ∨ Z = W)
      let soc := fun a (j : ℕ) => Nat.rec (motive := fun _ => A) ⊥
        (fun _ U => U ⊔ sSup {W : A | atom a U W}) j
      let layer := fun a (U W : A) =>
        stable a U ∧ stable a W ∧ U ≤ W ∧
        ∀ Z : A, (stable a Z → U ≤ Z → Z ≤ W →
          ∃ Y : A, stable a Y ∧ U ≤ Y ∧ Y ≤ W ∧ Z ⊓ Y = U ∧ Z ⊔ Y = W)
      let short := fun a (j : ℕ) (U : A) =>
        ∃ L : ℕ → A, L 0 = ⊥ ∧ L j = U ∧
          ∀ t : ℕ, (t < j → layer a (L t) (L (t+1)))
      let size := fun U : A => Module.finrank k (V ⧸ U)
      let M := m-g-5
      let p₀ := (M+2)/3
      let p₁ := (M-1)/2
      let low := fun j => b*l₅ * ∑ p ∈ Finset.Icc (p₀+j) p₁,
        l₂^p * 248^(g+(M-2*p))
      let high := fun j => ((2*g-2)*l₅*248^g) *
        ∑ p ∈ Finset.Icc (p₀+j) p₁,
          let u := M-2*p
          247^u * (2*l₂)^p * Nat.choose (u+p) p
      let est := fun j U => low j ≤ size U ∧ (high j : ℝ) ≤ (size U : ℝ)/b + err
      let test := fun (Y : Type) (π : G →* Equiv.Perm Y) =>
        (∀ x y : Y, IsOpen {s | π s x = y}) ∧ (∀ x y : Y, ∃ s, π s x = y)
      1 < g → 30*(2*g-2) < m → 0 < b → 0 < l₂ → 0 < l₅ →
      (∀ U : A, IsClosed (fix U)) →
      (∀ g₀ : G, ∀ W : Set G, (IsOpen W → g₀ ∈ W →
        ∃ (Y : Type) (_ : Fintype Y) (π : G →* Equiv.Perm Y) (x : Y),
          test Y π ∧ ∀ s, (π s x = π g₀ x → s ∈ W))) →
      (∀ (Y : Type) [Fintype Y] (π : G →* Equiv.Perm Y),
        (test Y π → ∀ x y, ∃ h : H, π (i h) x = y)) →
      (∀ j, (j ≤ p₁-p₀ → est j (soc false j))) →
      DenseRange i ∧
      (∀ U, (stable false U ↔ stable true U)) ∧
      (∀ j, soc false j = soc true j) ∧
      (∀ a j, (j ≤ p₁-p₀ → est j (soc a j) ∧
        (∀ U, (short a j U → est j U)) ∧ soc a j ≠ ⊤ ∧ ¬ short a j ⊤)) ∧
      |((p₁-p₀+1 : ℕ) : ℝ) - (m : ℝ)/6| ≤ (g : ℝ)+5) := by
  classical
  intro k G H V _ _ _ _ _ _ _ _ i ρ g m b l₂ l₅ err A fix stable atom soc layer short size M p₀ p₁ low high est test hg hm hb hl2 hl5 hcl hbase htest hest
  have dense : DenseRange i := by
    intro x
    rw [mem_closure_iff]
    intro W hW hx
    obtain ⟨Y,inst,π,y,hπ,hsub⟩ := hbase x W hW hx
    obtain ⟨t,ht⟩ := htest Y π hπ y (π x y)
    exact ⟨i t,hsub _ ht,t,rfl⟩
  have se : stable false = stable true := by
    funext U
    apply propext
    change (∀ x : G, x ∈ fix U) ↔ ∀ t : H, i t ∈ fix U
    refine ⟨fun h _ => h _, fun h x => ?_⟩
    exact closure_minimal (show Set.range i ⊆ fix U by
      rintro _ ⟨t,rfl⟩
      exact h t) (hcl U) (dense x)
  have ae : atom false = atom true := by unfold atom; rw [se]
  have so (j) : soc false j = soc true j := by unfold soc; rw [ae]
  refine ⟨dense,fun U => by rw [se],so,?_,?_⟩
  · intro a j hj
    have e : est j (soc a j) := by
      cases a
      · exact hest j hj
      · rw [← so]; exact hest j hj
    have allU (U : A) (hU : short a j U) : est j U := by
      have sub : U ≤ soc a j := short_le k G H V i ρ g m b l₂ l₅ err a j U hU
      have le : size (soc a j) ≤ size U := by
        have h := Submodule.finrank_mono sub
        have h1 := Submodule.finrank_quotient_add_finrank U
        have h2 := Submodule.finrank_quotient_add_finrank (soc a j)
        unfold size
        omega
      exact ⟨e.1.trans le,e.2.trans (by gcongr)⟩
    have pos : 0 < low j := by
      unfold low
      refine Nat.mul_pos (Nat.mul_pos hb hl5) (Finset.sum_pos (fun p _ => by positivity) ?_)
      exact ⟨p₀+j, Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [p₀,p₁,M] at hj ⊢; omega⟩⟩
    have bad : ¬ est j ⊤ := by
      intro ht
      have h := pos.trans_le ht.1
      have eq := Submodule.finrank_quotient_add_finrank (⊤ : Submodule k V)
      rw [finrank_top] at eq
      unfold size at h
      omega
    exact ⟨e,allU,fun ht => bad (ht ▸ e),fun ht => bad (allU _ ht)⟩
  · have u : 6*(p₁-p₀+1) ≤ m+6*(g+5) := by unfold p₀ p₁ M; omega
    have v : m ≤ 6*(p₁-p₀+1)+6*(g+5) := by unfold p₀ p₁ M; omega
    have u' : 6*((p₁-p₀+1 : ℕ) : ℝ) ≤ m+6*((g : ℝ)+5) := by exact_mod_cast u
    have v' : (m : ℝ) ≤ 6*((p₁-p₀+1 : ℕ) : ℝ)+6*((g : ℝ)+5) := by exact_mod_cast v
    rw [abs_le]
    constructor <;> linarith
