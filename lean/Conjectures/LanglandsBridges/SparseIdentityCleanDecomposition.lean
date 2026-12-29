import Mathlib

theorem Conjectures.LanglandsBridges.SparseIdentityCleanDecomposition : (by
  classical
  exact
    ∀ (k R I : Type) [Field k] [CharZero k] [Ring R] [Algebra k R]
      (n N : ℕ) (z : I → Fin n → Fin 3)
      (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      (T : ∀ i, R →ₐ[k] Module.End k (V i)),
      let D := Finset (Fin n)
      let hom := fun (x y f : R) => y * f * x = f
      let iso := fun x y f : R =>
        hom x y f ∧ ∃ g : R, hom y x g ∧ g * f = x ∧ f * g = y
      let test := fun {W : Type} [AddCommGroup W] [Module k W]
          (P : R →ₐ[k] Module.End k W) (x y f : R) =>
        Set.BijOn (P f) {v | P x v = v} {v | P y v = v}
      let sparse := fun i => (Finset.univ.filter (fun j => z i j ≠ 0)).card < N
      let onStratum := fun i (d : D) => ∀ j, z i j = if j ∈ d then 1 else 2
      let inClosure := fun i (d : D) => ∀ j, (j ∉ d → z i j = 2)
      let oneBoundary := fun i (b : R) =>
        ∃ (l m : ℕ) (f : ((Fin l → k) × (Fin m → k)) →ₗ[k] V i),
          (∀ y, f (0, -y - y) = 0) ∧
          ∀ v, ∃ x y, -x = x ∧ f (x,y) = T i b v
      0 < N → N ≤ n →
      (∀ x y f, (x*x = x → y*y = y → hom x y f →
        (∀ i, test (T i) x y f) → iso x y f)) →
      ∀ (x c u : R) (a b d s : D → R),
        let pr : Option D → R := fun i => Option.elim i c b
        let pl : Option D → R := fun i => Option.elim i c a
        x*x = x → c*c = c →
        (∀ i j, pr i * pr j = if i = j then pr i else 0) →
        (∀ i j, pl i * pl j = if i = j then pl i else 0) →
        hom x c u → (∀ h, hom (a h) (b h) (d h)) → (∀ h, hom x (b h) (s h)) →
        (∀ i, (sparse i → test (T i) x c u)) →
        (∀ i, (¬ sparse i → T i c = 0)) →
        (∀ i, (¬ sparse i → (∃ j, z i j = 0) → T i x = 0)) →
        (∀ i h, (onStratum i h →
          test (T i) (a h) (b h) (d h) ∧ test (T i) x (b h) (s h))) →
        (∀ i h, (¬ onStratum i h → T i (a h) = 0)) →
        (∀ i h, (¬ inClosure i h → T i (b h) = 0)) →
        (∀ i h, (inClosure i h → ¬ onStratum i h → oneBoundary i (b h))) →
        let A := c + ∑ h, a h
        let B := c + ∑ h, b h
        let U := u + ∑ h, s h
        let delta := c + ∑ h, d h
        (∀ h, iso (a h) (b h) (d h)) ∧ iso x B U ∧
        (∃! f : R, iso x A f ∧ delta * f = U) ∧
        ∀ (W : Type) [AddCommGroup W] [Module k W]
            (P : R →ₐ[k] Module.End k W),
          (∀ h, (h ≠ ∅ → P (a h) = 0)) →
          test P x (c + b ∅) (u + s ∅)) := by
  classical
  intro k R I _ _ _ _ n N z V _ _ T D hom iso test sparse onStratum inClosure oneBoundary
    _ hN detect x c u a b d s pr pl hx hc hr hl hu hd hs huTest hc0 hx0 hstr ha0 hb0
    boundary A B U delta

  -- The characteristic zero boundary complex has zero image.
  have vanish (i : I) (h : D) (hoff : ¬ onStratum i h) : T i (b h) = 0 := by
    by_cases hcl : inClosure i h
    · obtain ⟨l, m, f, hf, hv⟩ := boundary i h hcl hoff
      ext v
      obtain ⟨p, y, hp, hy⟩ := hv v
      have hp0 : p = 0 := by
        apply (smul_eq_zero.mp (show (2 : k) • p = 0 by
          rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp hp)).resolve_left
        exact two_ne_zero
      rw [hp0] at hy
      have hz : (2 : k) • f (0, y) = 0 := by
        rw [two_smul, ← map_add]
        simpa [neg_sub_left] using hf (-y)
      exact hy.symm.trans ((smul_eq_zero.mp hz).resolve_left two_ne_zero)
    · exact hb0 i h hcl

  have testZero (i : I) (p q r : R) (hp : T i p = 0) (hq : T i q = 0) :
      test (T i) p q r := by
    simp [test, hp, hq, Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]
  have testInv {p q f g : R} (hgf : g * f = p) (hfg : f * g = q)
      {W : Type} [AddCommGroup W] [Module k W] (P : R →ₐ[k] Module.End k W) :
      test P p q f := by
    subst p q
    simp only [test, map_mul, Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn,
      Set.mem_ofPred_eq, mul_apply_eq_comp]
    refine ⟨fun v hv => congrArg (P f) hv, ?_, fun v hv => ⟨P g v, congrArg (P g) hv, hv⟩⟩
    intro v hv w hw hvw
    exact hv.symm.trans ((congrArg (P g) hvw).trans hw)

  have block (h : D) : iso (a h) (b h) (d h) := by
    apply detect _ _ _ (by simpa [pl] using hl (some h) (some h))
      (by simpa [pr] using hr (some h) (some h)) (hd h)
    intro i
    by_cases hon : onStratum i h
    · exact (hstr i h hon).1
    · exact testZero i _ _ _ (ha0 i h hon) (vanish i h hon)

  -- Sum orthogonal components, with the common component indexed by none.
  let v : Option D → R := fun j => Option.elim j u s
  let w : Option D → R := fun j => Option.elim j c d
  have hA : A = ∑ j, pl j := (Fintype.sum_option pl).symm
  have hB : B = ∑ j, pr j := (Fintype.sum_option pr).symm
  have hU : U = ∑ j, v j := (Fintype.sum_option v).symm
  have hDelta : delta = ∑ j, w j := (Fintype.sum_option w).symm
  have sum_proj (p : Option D → R)
      (hp : ∀ i j, p i * p j = if i = j then p i else 0) (j) :
      (∑ i, p i) * p j = p j ∧ p j * (∑ i, p i) = p j := by
    simp [-Fintype.sum_option, Finset.sum_mul, Finset.mul_sum, hp]
  have sum_idemp (p : Option D → R)
      (hp : ∀ i j, p i * p j = if i = j then p i else 0) :
      (∑ i, p i) * (∑ i, p i) = ∑ i, p i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (sum_proj p hp j).1
  have hv (j) : hom x (pr j) (v j) := by
    cases j with
    | none => exact hu
    | some h => exact hs h
  have hw (j) : hom (pl j) (pr j) (w j) := by
    cases j with
    | none => change c * c * c = c; rw [hc, hc]
    | some h => exact hd h
  have absorb {p q f a' b' : R} (h : hom p q f)
      (hl' : b' * q = q) (hr' : p * a' = p) : hom a' b' f := by
    change q * f * p = f at h
    change b' * f * a' = f
    calc
      _ = b' * (q * f * p) * a' := by rw [h]
      _ = f := by rw [← mul_assoc, ← mul_assoc, hl', mul_assoc, hr', h]
  have homU : hom x B U := by
    change B * U * x = U
    rw [hB, hU, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => absorb (hv j) (sum_proj pr hr j).1 hx
  have homDelta : hom A B delta := by
    change B * delta * A = delta
    rw [hDelta, Finset.mul_sum, Finset.sum_mul, hA, hB]
    exact Finset.sum_congr rfl fun j _ =>
      absorb (hw j) (sum_proj pr hr j).1 (sum_proj pl hl j).2

  -- At each test point only one of the indexed projections can survive.
  have supportAt (i : I) : ∃ j,
      (∀ r, r ≠ j → T i (pl r) = 0 ∧ T i (pr r) = 0) ∧
      test (T i) x (pr j) (v j) ∧ test (T i) (pl j) (pr j) (w j) := by
    by_cases hz : ∃ j, z i j = 0
    · refine ⟨none, ?_, ?_, testInv hc hc _⟩
      · rintro (_ | h) hn
        · exact (hn rfl).elim
        obtain ⟨j, hj⟩ := hz
        have hoff : ¬ onStratum i h := by
          intro hon
          have ht := hon j
          rw [hj] at ht
          split at ht <;> contradiction
        exact ⟨ha0 i h hoff, vanish i h hoff⟩
      · by_cases hsp : sparse i
        · exact huTest i hsp
        · exact testZero i _ _ _ (hx0 i hsp hz) (hc0 i hsp)
    · push Not at hz
      let h : D := Finset.univ.filter fun j => z i j = 1
      have hmem (j : Fin n) : j ∈ h ↔ z i j = 1 := by
        change j ∈ (Finset.univ.filter fun j => z i j = 1) ↔ _
        simp
      have hon : onStratum i h := by
        intro j
        by_cases hj : j ∈ h
        · rw [ite_eq_left hj]; exact (hmem j).mp hj
        · rw [ite_eq_right hj]
          exact (show ∀ a : Fin 3, a ≠ 0 → a ≠ 1 → a = 2 by decide) _
            (hz j) (mt (hmem j).mpr hj)
      refine ⟨some h, ?_, (hstr i h hon).2, (hstr i h hon).1⟩
      rintro (_ | r) hn
      · have hsp : ¬ sparse i := by
          unfold sparse
          rw [Finset.filter_eq_self.mpr (fun j _ => hz j), Finset.card_univ, Fintype.card_fin]
          exact not_lt.mpr hN
        exact ⟨hc0 i hsp, hc0 i hsp⟩
      · have hoff : ¬ onStratum i r := by
          intro hr'
          apply hn
          congr 1
          ext j
          have hh := hr' j
          rw [hmem j, hh]
          by_cases hj : j ∈ r <;> simp [hj, show (2 : Fin 3) ≠ 1 by decide]
        exact ⟨ha0 i r hoff, vanish i r hoff⟩

  have killed {W : Type} [AddCommGroup W] [Module k W] (P : R →ₐ[k] Module.End k W)
      {p q f : R} (hf : hom p q f) (h : P q = 0 ∨ P p = 0) : P f = 0 := by
    have he := congrArg P (show q * f * p = f from hf)
    rw [map_mul, map_mul] at he
    rcases h with h | h <;> simp [h] at he <;> exact he.symm
  have point (i : I) : test (T i) x B U ∧ test (T i) A B delta := by
    obtain ⟨j, ho, hj⟩ := supportAt i
    have reduce (p : Option D → R) (hp : ∀ r, r ≠ j → T i (p r) = 0) :
        T i (∑ r, p r) = T i (p j) := by
      rw [map_sum]
      exact Finset.sum_eq_single j (fun r _ h => hp r h) (by simp)
    rw [hB, hU, hA, hDelta]
    unfold test
    rw [reduce pr (fun r h => (ho r h).2), reduce pl (fun r h => (ho r h).1),
      reduce v (fun r h => killed _ (hv r) (.inl (ho r h).2)),
      reduce w (fun r h => killed _ (hw r) (.inl (ho r h).2))]
    exact hj
  have hAA : A * A = A := by rw [hA]; exact sum_idemp pl hl
  have hBB : B * B = B := by rw [hB]; exact sum_idemp pr hr
  have isoU := detect _ _ _ hx hBB homU (fun i => (point i).1)
  have isoD := detect _ _ _ hAA hBB homDelta (fun i => (point i).2)
  refine ⟨block, isoU, ?_, ?_⟩
  · -- Compose U with the inverse of delta to obtain the unique factorization.
    obtain ⟨g, hg, hgd, hdg⟩ := isoD.2
    obtain ⟨l, hl', hlu, hul⟩ := isoU.2
    have sides {p q f : R} (hp : p * p = p) (hq : q * q = q) (hf : hom p q f) :
        q * f = f ∧ f * p = f := by
      change q * f * p = f at hf
      constructor
      · calc
          q * f = q * (q * f * p) := by rw [hf]
          _ = f := by rw [← mul_assoc, ← mul_assoc, hq, hf]
      · calc
          f * p = (q * f * p) * p := by rw [hf]
          _ = f := by rw [mul_assoc, hp, hf]
    obtain ⟨hbu, hux⟩ := sides hx hBB homU
    obtain ⟨hbd, hda⟩ := sides hAA hBB homDelta
    have hag := (sides hBB hAA hg).1
    have hxl := (sides hBB hx hl').1
    refine ⟨g * U, ⟨⟨?_, l * delta, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · change A * (g * U) * x = g * U
      rw [← mul_assoc, hag, mul_assoc, hux]
    · change x * (l * delta) * A = l * delta
      rw [← mul_assoc, hxl, mul_assoc, hda]
    · rw [mul_assoc, ← mul_assoc delta, hdg, hbu, hlu]
    · rw [mul_assoc, ← mul_assoc U, hul, hbd, hgd]
    · rw [← mul_assoc, hdg, hbu]
    · rintro f ⟨hf, hf'⟩
      rw [← hf', ← mul_assoc, hgd, (sides hx hAA hf.1).1]
  · intro W _ _ P hP
    -- The vanished source projections force both corresponding target maps to vanish.
    have hPb (h : D) (hh : h ≠ ∅) : P (b h) = 0 := by
      obtain ⟨g, _, _, hdg⟩ := (block h).2
      rw [← hdg, map_mul, killed P (hd h) (.inr (hP h hh)), zero_mul]
    have hPs (h : D) (hh : h ≠ ∅) : P (s h) = 0 :=
      killed P (hs h) (.inl (hPb h hh))
    have collapse (p : D → R) (h : ∀ j, j ≠ ∅ → P (p j) = 0) :
        P (∑ j, p j) = P (p ∅) := by
      rw [map_sum]
      exact Finset.sum_eq_single ∅ (fun j _ hj => h j hj) (by simp)
    obtain ⟨l, _, hlu, hul⟩ := isoU.2
    have h := testInv hlu hul P
    simpa only [test, U, B, map_add, collapse b hPb, collapse s hPs] using h
