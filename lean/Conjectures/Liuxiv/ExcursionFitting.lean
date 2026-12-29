import Mathlib

private lemma fitting_isCompl {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    IsCompl (LinearMap.ker (f ^ Module.finrank K V))
      (LinearMap.range (f ^ Module.finrank K V)) := by
  set d := Module.finrank K V
  have hmono : ∀ k, LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (k + 1)) := by
    intro k x hx
    change (f ^ (k + 1)) x = 0
    rw [pow_succ', Module.End.mul_apply, hx, map_zero]
  have hstab : ∀ k, LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1)) →
      ∀ m, k ≤ m → LinearMap.ker (f ^ m) = LinearMap.ker (f ^ k) := by
    intro k hk m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
      apply le_antisymm _ (by
        rw [← ih]
        exact hmono m)
      intro x hx
      have hx' : (f ^ m) (f x) = 0 := by
        change (f ^ (m + 1)) x = 0 at hx
        rwa [pow_succ, Module.End.mul_apply] at hx
      have hfx : f x ∈ LinearMap.ker (f ^ k) := by
        rw [← ih]
        exact hx'
      have hx1 : x ∈ LinearMap.ker (f ^ (k + 1)) := by
        change (f ^ (k + 1)) x = 0
        rw [pow_succ, Module.End.mul_apply]
        exact hfx
      rwa [← hk] at hx1
  have hex : ∃ k ≤ d, LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1)) := by
    by_contra h
    push Not at h
    have hlt : ∀ k ≤ d, k ≤ Module.finrank K (LinearMap.ker (f ^ k)) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk_lt : LinearMap.ker (f ^ k) < LinearMap.ker (f ^ (k + 1)) :=
          lt_of_le_of_ne (hmono k) (h k (Nat.le_of_succ_le hk))
        have hfr : Module.finrank K (LinearMap.ker (f ^ k)) <
            Module.finrank K (LinearMap.ker (f ^ (k + 1))) :=
          Submodule.finrank_lt_finrank_of_lt hk_lt
        have := ih (Nat.le_of_succ_le hk)
        omega
    have hd_eq : Module.finrank K (LinearMap.ker (f ^ d)) = d :=
      le_antisymm (Submodule.finrank_le _) (hlt d le_rfl)
    have htop : LinearMap.ker (f ^ d) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hd_eq
    have htop' : LinearMap.ker (f ^ (d + 1)) = ⊤ :=
      top_unique (htop ▸ hmono d)
    exact h d le_rfl (htop.trans htop'.symm)
  obtain ⟨k, hk, heq⟩ := hex
  have h2d : LinearMap.ker (f ^ (d + d)) = LinearMap.ker (f ^ d) := by
    rw [hstab k heq (d + d) (by omega), hstab k heq d hk]
  have hdisj : Disjoint (LinearMap.ker (f ^ d)) (LinearMap.range (f ^ d)) := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨w, rfl⟩ := hy
    have hw : w ∈ LinearMap.ker (f ^ (d + d)) := by
      change (f ^ (d + d)) w = 0
      rw [pow_add, Module.End.mul_apply]
      exact hx
    rw [h2d] at hw
    exact hw
  have hsum : Module.finrank K (LinearMap.ker (f ^ d) ⊔ LinearMap.range (f ^ d) : Submodule K V) = d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (f ^ d)) (LinearMap.range (f ^ d))
    have h2 : Module.finrank K (LinearMap.ker (f ^ d) ⊓ LinearMap.range (f ^ d) : Submodule K V) = 0 := by
      rw [hdisj.eq_bot, finrank_bot]
    have h3 := LinearMap.finrank_range_add_finrank_ker (f ^ d)
    omega
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hsum)⟩

private lemma commute_proj_of_inv {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {A B : Submodule K V} (h : IsCompl A B) (g : Module.End K V)
    (hA : ∀ x ∈ A, g x ∈ A) (hB : ∀ x ∈ B, g x ∈ B) :
    let p : Module.End K V := A.subtype.comp (A.projectionOnto B h)
    Commute p g := by
  intro p
  ext v
  have hv : v ∈ A ⊔ B := by rw [h.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  have hpA : ∀ x ∈ A, p x = x := fun x hx => by
    change (A.projectionOnto B h x : V) = x
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨x, hx⟩)
  have hpB : ∀ x ∈ B, p x = 0 := fun x hx => by
    change (A.projectionOnto B h x : V) = 0
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_right h ⟨x, hx⟩)
  change p (g (a + b)) = g (p (a + b))
  rw [map_add, map_add, map_add, map_add, hpA (g a) (hA a ha), hpB (g b) (hB b hb),
      hpA a ha, hpB b hb, add_zero, map_zero, add_zero]

theorem Conjectures.Liuxiv.ExcursionFitting : (∀ (K V I : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : I → Module.End K V) (χ : I → K) (L : V →ₗ[K] K),
  (∀ i j, Commute (T i) (T j)) → L ≠ 0 →
  (∀ i v, L (T i v) = χ i * L v) →
  let N := fun i => T i - χ i • (1 : Module.End K V)
  let d := Module.finrank K V
  ∃ P : Module.End K V, P * P = P ∧ (∀ i, Commute P (T i)) ∧ L.comp P = L ∧
    LinearMap.range P = (⨅ i, LinearMap.ker (N i ^ d)) ∧
    LinearMap.ker P = (⨆ i, LinearMap.range (N i ^ d)) ∧
    ∃ v : V, v ≠ 0 ∧ P v = v ∧ ∀ i, T i v = χ i • v) := by
  classical
  intro K V I _ _ _ _ T χ L hcomm hL hLT N d
  have hL_ne : ∃ w : V, L w ≠ 0 := by
    by_contra h
    apply hL
    ext w
    exact not_not.mp fun hw => h ⟨w, hw⟩
  have hd_pos : 0 < d := by
    obtain ⟨w, hw⟩ := hL_ne
    have hwnz : w ≠ 0 := fun h0 => hw (h0 ▸ map_zero L)
    exact Module.finrank_pos_iff.mpr ⟨⟨w, 0, hwnz⟩⟩
  have hNT : ∀ i j, Commute (N i) (T j) := fun i j => by
    change Commute (T i - χ i • 1) (T j)
    exact (hcomm i j).sub_left ((Commute.one_left (T j)).smul_left (χ i))
  have hNN : ∀ i j, Commute (N i) (N j) := fun i j => by
    change Commute (N i) (T j - χ j • 1)
    exact (hNT i j).sub_right ((Commute.one_right (N i)).smul_right (χ j))
  have hNdT : ∀ i j, Commute (N i ^ d) (T j) := fun i j => (hNT i j).pow_left d
  have hLN : ∀ i v, L (N i v) = 0 := fun i v => by
    change L (T i v - χ i • v) = 0
    rw [map_sub, map_smul, hLT, smul_eq_mul, sub_self]
  have hLNd : ∀ i v, L ((N i ^ d) v) = 0 := by
    intro i v
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    rw [he, pow_succ', Module.End.mul_apply]
    exact hLN i _
  -- Fitting projection for each i
  let hcompl := fun i => fitting_isCompl (N i)
  let p : I → Module.End K V := fun i =>
    (LinearMap.ker (N i ^ d)).subtype.comp
      ((LinearMap.ker (N i ^ d)).projectionOnto (LinearMap.range (N i ^ d)) (hcompl i))
  have hp_left : ∀ i x, x ∈ LinearMap.ker (N i ^ d) → p i x = x := fun i x hx => by
    change ((LinearMap.ker (N i ^ d)).projectionOnto _ (hcompl i) x : V) = x
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left (hcompl i) ⟨x, hx⟩)
  have hp_right : ∀ i x, x ∈ LinearMap.range (N i ^ d) → p i x = 0 := fun i x hx => by
    change ((LinearMap.ker (N i ^ d)).projectionOnto _ (hcompl i) x : V) = 0
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_right (hcompl i) ⟨x, hx⟩)
  have hp_range : ∀ i, LinearMap.range (p i) = LinearMap.ker (N i ^ d) := fun i => by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ((LinearMap.ker (N i ^ d)).projectionOnto _ (hcompl i) v).2
    · intro x hx
      exact ⟨x, hp_left i x hx⟩
  have hp_ker : ∀ i, LinearMap.ker (p i) = LinearMap.range (N i ^ d) := fun i => by
    apply le_antisymm
    · intro v hv
      have hv_sup : v ∈ LinearMap.ker (N i ^ d) ⊔ LinearMap.range (N i ^ d) := by
        rw [(hcompl i).sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv_sup
      have hpv : p i (a + b) = a := by
        rw [map_add, hp_left i a ha, hp_right i b hb, add_zero]
      have ha0 : a = 0 := hpv.symm.trans hv
      rw [ha0, zero_add]
      exact hb
    · intro x hx
      exact hp_right i x hx
  have hp_idem : ∀ i, p i * p i = p i := fun i => by
    ext v
    change p i (p i v) = p i v
    exact hp_left i (p i v) (by rw [← hp_range i]; exact ⟨v, rfl⟩)
  have hp_commT : ∀ i j, Commute (p i) (T j) := fun i j =>
    commute_proj_of_inv (hcompl i) (T j)
      (fun x hx => by
        change (N i ^ d) (T j x) = 0
        have := congrArg (fun f : Module.End K V => f x) (hNdT i j).eq
        change (N i ^ d) (T j x) = T j ((N i ^ d) x) at this
        rw [this, hx, map_zero])
      (fun x hx => by
        obtain ⟨w, rfl⟩ := hx
        refine ⟨T j w, ?_⟩
        have := congrArg (fun f : Module.End K V => f w) (hNdT i j).eq
        change (N i ^ d) (T j w) = T j ((N i ^ d) w) at this
        exact this)
  have hp_L : ∀ i, L.comp (p i) = L := fun i => by
    ext v
    have hv_sup : v ∈ LinearMap.ker (N i ^ d) ⊔ LinearMap.range (N i ^ d) := by
      rw [(hcompl i).sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv_sup
    obtain ⟨w, hw⟩ := hb
    change L (p i (a + b)) = L (a + b)
    rw [map_add, hp_left i a ha, hp_right i b ⟨w, hw⟩, add_zero, map_add, ← hw, hLNd i w, add_zero]
  -- Choose finite S minimizing finrank of finite intersection
  let hexS : ∃ n : ℕ, ∃ S : Finset I,
      Module.finrank K (⨅ i ∈ S, LinearMap.ker (N i ^ d) : Submodule K V) = n :=
    ⟨_, ∅, rfl⟩
  let m := Nat.find hexS
  obtain ⟨S, hS⟩ := Nat.find_spec hexS
  have hS_min : ∀ j : I, (⨅ i ∈ S, LinearMap.ker (N i ^ d)) ≤ LinearMap.ker (N j ^ d) := by
    intro j
    have hle : (⨅ i ∈ insert j S, LinearMap.ker (N i ^ d)) ≤
        (⨅ i ∈ S, LinearMap.ker (N i ^ d)) := by
      rw [Finset.iInf_insert]
      exact inf_le_right
    have hm_le : m ≤ Module.finrank K (⨅ i ∈ insert j S, LinearMap.ker (N i ^ d) : Submodule K V) :=
      Nat.find_min' hexS ⟨insert j S, rfl⟩
    have hfr_eq : Module.finrank K (⨅ i ∈ insert j S, LinearMap.ker (N i ^ d) : Submodule K V) =
        Module.finrank K (⨅ i ∈ S, LinearMap.ker (N i ^ d) : Submodule K V) :=
      le_antisymm (Submodule.finrank_mono hle) (hS ▸ hm_le)
    have heq := Submodule.eq_of_le_of_finrank_eq hle hfr_eq
    have : (⨅ i ∈ S, LinearMap.ker (N i ^ d)) = (⨅ i ∈ insert j S, LinearMap.ker (N i ^ d)) :=
      heq.symm
    rw [this]
    exact biInf_le _ (Finset.mem_insert_self j S)
  -- Build P by induction on S
  have hbuild : ∀ s : Finset I, ∃ P : Module.End K V,
      P * P = P ∧ (∀ j, Commute P (T j)) ∧ L.comp P = L ∧
      LinearMap.range P = (⨅ i ∈ s, LinearMap.ker (N i ^ d)) ∧
      LinearMap.ker P = (⨆ i ∈ s, LinearMap.range (N i ^ d)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, mul_one 1, fun j => Commute.one_left _, LinearMap.comp_id L, ?_, ?_⟩
      · simp [LinearMap.range_eq_top]
        intro x; exact ⟨x, rfl⟩
      · simp; ext x; simp
    | @insert a s ha ih =>
      obtain ⟨Q, hQidem, hQcomm, hQL, hQrange, hQker⟩ := ih
      have hcomm_pQ : Commute (p a) Q := by
        apply commute_proj_of_inv (hcompl a) Q
        · intro x hx
          have : Commute Q (N a ^ d) := (hQcomm a).sub_right
            ((Commute.one_right Q).smul_right (χ a)) |>.pow_right d
          change (N a ^ d) (Q x) = 0
          have := congrArg (fun f : Module.End K V => f x) this.eq
          change Q ((N a ^ d) x) = (N a ^ d) (Q x) at this
          rw [← this, hx, map_zero]
        · intro x hx
          obtain ⟨w, rfl⟩ := hx
          refine ⟨Q w, ?_⟩
          have : Commute Q (N a ^ d) := (hQcomm a).sub_right
            ((Commute.one_right Q).smul_right (χ a)) |>.pow_right d
          have := congrArg (fun f : Module.End K V => f w) this.eq
          change Q ((N a ^ d) w) = (N a ^ d) (Q w) at this
          exact this.symm
      refine ⟨p a * Q, ?_, ?_, ?_, ?_, ?_⟩
      · calc (p a * Q) * (p a * Q) = p a * (Q * p a) * Q := by simp only [mul_assoc]
          _ = p a * (p a * Q) * Q := by rw [hcomm_pQ.eq]
          _ = (p a * p a) * (Q * Q) := by simp only [mul_assoc]
          _ = p a * Q := by rw [hp_idem, hQidem]
      · intro j; exact (hp_commT a j).mul_left (hQcomm j)
      · change (L.comp (p a)).comp Q = L
        rw [hp_L, hQL]
      · rw [Finset.iInf_insert, ← hp_range a, ← hQrange]
        apply le_antisymm
        · rintro _ ⟨v, rfl⟩
          refine ⟨⟨Q v, rfl⟩, ?_⟩
          have := congrArg (fun f : Module.End K V => f v) hcomm_pQ.eq
          change p a (Q v) = Q (p a v) at this
          exact ⟨p a v, this.symm⟩
        · rintro v ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
          refine ⟨v, ?_⟩
          change p a (Q v) = v
          have hQv : Q v = v := by
            rw [← hw]
            exact congrArg (fun f : Module.End K V => f w) hQidem
          have hpav : p a v = v := by
            rw [← hu]
            exact congrArg (fun f : Module.End K V => f u) (hp_idem a)
          rw [hQv, hpav]
      · rw [Finset.iSup_insert, ← hp_ker a, ← hQker]
        apply le_antisymm
        · intro v hv
          have hv' : p a (Q v) = 0 := hv
          have h1 : Q v ∈ LinearMap.ker (p a) := hv'
          have h2 : v - Q v ∈ LinearMap.ker Q := by
            change Q (v - Q v) = 0
            rw [map_sub]
            have : Q (Q v) = Q v := congrArg (fun f : Module.End K V => f v) hQidem
            rw [this, sub_self]
          have : v = Q v + (v - Q v) := by abel
          rw [this]
          exact Submodule.add_mem_sup h1 h2
        · apply sup_le
          · intro v hv
            change p a (Q v) = 0
            have := congrArg (fun f : Module.End K V => f v) hcomm_pQ.eq
            change p a (Q v) = Q (p a v) at this
            rw [this, hv, map_zero]
          · intro v hv
            change p a (Q v) = 0
            rw [hv, map_zero]
  obtain ⟨P, hPidem, hPcomm, hPL, hPrange, hPker⟩ := hbuild S
  have hPrange_all : LinearMap.range P = ⨅ i, LinearMap.ker (N i ^ d) := by
    rw [hPrange]
    exact le_antisymm (le_iInf hS_min) (le_iInf₂ fun i _ => iInf_le _ i)
  have hPker_all : LinearMap.ker P = ⨆ i, LinearMap.range (N i ^ d) := by
    apply le_antisymm
    · rw [hPker]
      exact iSup₂_le fun i _ => le_iSup (fun j => LinearMap.range (N j ^ d)) i
    · apply iSup_le
      intro j v hv
      have hcomm_pjP : Commute (p j) P :=
        commute_proj_of_inv (hcompl j) P
          (fun x hx => by
            have : Commute P (N j ^ d) := (hPcomm j).sub_right
              ((Commute.one_right P).smul_right (χ j)) |>.pow_right d
            change (N j ^ d) (P x) = 0
            have := congrArg (fun f : Module.End K V => f x) this.eq
            change P ((N j ^ d) x) = (N j ^ d) (P x) at this
            rw [← this, hx, map_zero])
          (fun x hx => by
            obtain ⟨w, rfl⟩ := hx
            refine ⟨P w, ?_⟩
            have : Commute P (N j ^ d) := (hPcomm j).sub_right
              ((Commute.one_right P).smul_right (χ j)) |>.pow_right d
            have := congrArg (fun f : Module.End K V => f w) this.eq
            change P ((N j ^ d) w) = (N j ^ d) (P w) at this
            exact this.symm)
      have hPv_ker : P v ∈ LinearMap.ker (N j ^ d) := by
        have hmem : P v ∈ LinearMap.range P := ⟨v, rfl⟩
        rw [hPrange_all] at hmem
        exact (Submodule.mem_iInf _).mp hmem j
      change P v = 0
      rw [← hp_left j (P v) hPv_ker]
      have := congrArg (fun f : Module.End K V => f v) hcomm_pjP.eq
      change p j (P v) = P (p j v) at this
      rw [this, hp_right j v hv, map_zero]
  -- Find common eigenvector inside range P
  have hP_ne_bot : LinearMap.range P ≠ ⊥ := by
    intro hbot
    obtain ⟨w, hw⟩ := hL_ne
    have hPw : P w ∈ LinearMap.range P := ⟨w, rfl⟩
    rw [hbot, Submodule.mem_bot] at hPw
    have : L w = L (P w) := (congrArg (fun f : V →ₗ[K] K => f w) hPL).symm
    rw [hPw, map_zero] at this
    exact hw this
  let Inv : Submodule K V → Prop := fun W =>
    W ≠ ⊥ ∧ W ≤ LinearMap.range P ∧ ∀ j, ∀ x ∈ W, N j x ∈ W
  have hrange_inv : Inv (LinearMap.range P) := by
    refine ⟨hP_ne_bot, le_rfl, ?_⟩
    rintro j _ ⟨w, rfl⟩
    refine ⟨N j w, ?_⟩
    have : Commute P (N j) := (hPcomm j).sub_right ((Commute.one_right P).smul_right (χ j))
    have := congrArg (fun f : Module.End K V => f w) this.eq
    exact this
  have hexW : ∃ n : ℕ, ∃ W : Submodule K V, Inv W ∧ Module.finrank K W = n :=
    ⟨_, LinearMap.range P, hrange_inv, rfl⟩
  let mW := Nat.find hexW
  obtain ⟨W, ⟨hW_ne, hW_le, hW_inv⟩, hW_fr⟩ := Nat.find_spec hexW
  have hW_ker : ∀ i, W ≤ LinearMap.ker (N i) := by
    intro i
    let W' := W ⊓ LinearMap.ker (N i)
    have hW'_le : W' ≤ W := inf_le_left
    have hW'_inv : Inv W' := by
      refine ⟨?_, hW'_le.trans hW_le, ?_⟩
      · have hne : ∃ x ∈ W, x ≠ 0 := by
          by_contra h
          apply hW_ne
          rw [Submodule.eq_bot_iff]
          intro x hx
          exact not_not.mp fun hx0 => h ⟨x, hx, hx0⟩
        obtain ⟨x, hxW, hx0⟩ := hne
        have hx_nil : ∃ k : ℕ, (N i ^ k) x = 0 := by
          refine ⟨d, ?_⟩
          have hmem : x ∈ LinearMap.range P := hW_le hxW
          rw [hPrange_all] at hmem
          exact (Submodule.mem_iInf _).mp hmem i
        let k0 := Nat.find hx_nil
        have hk0 : (N i ^ k0) x = 0 := Nat.find_spec hx_nil
        have hk0_ne : k0 ≠ 0 := fun h0 => by
          rw [h0, pow_zero, Module.End.one_apply] at hk0
          exact hx0 hk0
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0_ne
        have hpow_mem : ∀ r, (N i ^ r) x ∈ W := by
          intro r
          induction r with
          | zero => rwa [pow_zero, Module.End.one_apply]
          | succ r ih =>
            rw [pow_succ', Module.End.mul_apply]
            exact hW_inv i _ ih
        have hy_ne : (N i ^ k) x ≠ 0 := Nat.find_min hx_nil (by omega)
        have hy_W' : (N i ^ k) x ∈ W' := by
          refine ⟨hpow_mem k, ?_⟩
          change N i ((N i ^ k) x) = 0
          rw [← Module.End.mul_apply, ← pow_succ']
          change (N i ^ k.succ) x = 0
          rw [← hk]
          exact hk0
        intro hbot
        rw [hbot, Submodule.mem_bot] at hy_W'
        exact hy_ne hy_W'
      · rintro j x ⟨hxW, hxker⟩
        refine ⟨hW_inv j x hxW, ?_⟩
        change N i (N j x) = 0
        have := congrArg (fun f : Module.End K V => f x) (hNN i j).eq
        change N i (N j x) = N j (N i x) at this
        rw [this, hxker, map_zero]
    have hm_le : mW ≤ Module.finrank K W' := Nat.find_min' hexW ⟨W', hW'_inv, rfl⟩
    have hfr_eq : Module.finrank K W' = Module.finrank K W :=
      le_antisymm (Submodule.finrank_mono hW'_le) (hW_fr ▸ hm_le)
    have hW'_eq : W' = W := Submodule.eq_of_le_of_finrank_eq hW'_le hfr_eq
    rw [← hW'_eq]
    exact inf_le_right
  have hv_ex : ∃ v ∈ W, v ≠ 0 := by
    by_contra h
    apply hW_ne
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact not_not.mp fun hx0 => h ⟨x, hx, hx0⟩
  obtain ⟨v, hvW, hv0⟩ := hv_ex
  have hPv : P v = v := by
    obtain ⟨u, hu⟩ := hW_le hvW
    rw [← hu]
    exact congrArg (fun f : Module.End K V => f u) hPidem
  have hTv : ∀ i, T i v = χ i • v := by
    intro i
    have h0 : N i v = 0 := hW_ker i hvW
    change T i v - χ i • v = 0 at h0
    exact sub_eq_zero.mp h0
  exact ⟨P, hPidem, hPcomm, hPL, hPrange_all, hPker_all, v, hv0, hPv, hTv⟩
