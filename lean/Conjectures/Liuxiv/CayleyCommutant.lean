import Mathlib

theorem Conjectures.Liuxiv.CayleyCommutant : (∀ (K V G : Type) [Field K] [CharZero K] [Group G] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] (ρ : Representation K G V)
  (B : LinearMap.BilinForm K V), B.Nondegenerate → (B.IsSymm ∨ B.IsAlt) →
  (∀ g x y, B (ρ g x) (ρ g y) = B x y) →
  let C := fun u : Module.End K V => ∀ g, Commute u (ρ g)
  Set.Finite {u : Module.End K V | C u ∧ ∀ x y, B (u x) (u y) = B x y} →
  ∀ u, C u → (∀ x y, B (u x) y = B x (u y)) ∧
    ∀ v, C v → Commute u v) := by
  intro K V G _ _ _ _ _ _ ρ B hnd hsymm hρ C hfin
  classical
  have hε : ∃ ε : K, ε * ε = 1 ∧ ∀ x y, B y x = ε * B x y := by
    rcases hsymm with hs | ha
    · refine ⟨1, by ring, fun x y => ?_⟩
      simpa using (hs.eq y x)
    · refine ⟨-1, by ring, fun x y => ?_⟩
      have h0 : B (x + y) (x + y) = 0 := ha.self_eq_zero (x + y)
      simp only [map_add, LinearMap.add_apply, ha.self_eq_zero, zero_add, add_zero] at h0
      linear_combination h0
  rcases hε with ⟨ε, hε2, hBsym⟩
  have hφ_inj : Function.Injective B.flip := by
    intro y₁ y₂ h
    have h0 : ∀ x, B x (y₁ - y₂) = 0 := by
      intro x
      have hx := congrArg (fun f : Module.Dual K V => f x) h
      change B x y₁ = B x y₂ at hx
      rw [map_sub, hx, sub_self]
    exact sub_eq_zero.mp (hnd.2 (y₁ - y₂) h0)
  have hdim : Module.finrank K V = Module.finrank K (Module.Dual K V) :=
    (Subspace.dual_finrank_eq (K := K) (V := V)).symm
  have hφ_bij : Function.Bijective B.flip :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hφ_inj⟩
  let e : V ≃ₗ[K] Module.Dual K V := LinearEquiv.ofBijective B.flip hφ_bij
  let adj : Module.End K V → Module.End K V :=
    fun u => e.symm.toLinearMap ∘ₗ (u.dualMap ∘ₗ e.toLinearMap)
  have adj_apply : ∀ u x y, B x (adj u y) = B (u x) y := by
    intro u x y
    change B.flip (e.symm (u.dualMap (e y))) x = B (u x) y
    have : B.flip (e.symm (u.dualMap (e y))) = u.dualMap (e y) := e.apply_symm_apply _
    rw [this]
    rfl
  have adj_eq : ∀ u v, (∀ x y, B (u x) y = B x (v y)) → adj u = v := by
    intro u v h
    ext y
    apply hφ_inj
    ext x
    change B x (adj u y) = B x (v y)
    rw [adj_apply, h]
  have adj_one : adj 1 = 1 := adj_eq 1 1 fun _ _ => rfl
  have adj_mul : ∀ u v, adj (u * v) = adj v * adj u := fun u v =>
    adj_eq (u * v) (adj v * adj u) fun x y => by
      change B (u (v x)) y = B x (adj v (adj u y))
      rw [← adj_apply u, ← adj_apply v]
  have adj_add : ∀ u v, adj (u + v) = adj u + adj v := fun u v =>
    adj_eq (u + v) (adj u + adj v) fun x y => by
      simp [map_add, LinearMap.add_apply, adj_apply]
  have adj_sub : ∀ u v, adj (u - v) = adj u - adj v := fun u v =>
    adj_eq (u - v) (adj u - adj v) fun x y => by
      simp [map_sub, LinearMap.sub_apply, adj_apply]
  have adj_neg : ∀ u, adj (-u) = -adj u := fun u =>
    adj_eq (-u) (-adj u) fun x y => by
      simp [adj_apply]
  have adj_smul : ∀ (t : K) u, adj (t • u) = t • adj u := fun t u =>
    adj_eq (t • u) (t • adj u) fun x y => by
      simp [map_smul, adj_apply]
  have adj_adj : ∀ u, adj (adj u) = u := fun u =>
    adj_eq (adj u) u fun x y => by
      rw [hBsym y (adj u x), adj_apply, hBsym x (u y), ← mul_assoc, hε2, one_mul]
  have adj_rho : ∀ g, adj (ρ g) = ρ g⁻¹ := fun g =>
    adj_eq (ρ g) (ρ g⁻¹) fun x y => by
      have h := hρ g x (ρ g⁻¹ y)
      change B ((ρ g) x) ((ρ g * ρ g⁻¹) y) = B x ((ρ g⁻¹) y) at h
      rw [← map_mul, mul_inv_cancel, map_one] at h
      exact h
  have adj_mem_C : ∀ u, C u → C (adj u) := by
    intro u hu g
    have hg := hu g⁻¹
    rw [Commute, SemiconjBy]
    have h1 := congrArg adj hg.eq
    rw [adj_mul, adj_mul, adj_rho] at h1
    simpa using h1.symm
  have skew_zero : ∀ w : Module.End K V, C w → adj w = -w → w = 0 := by
    intro w hwC hskew
    have h_eigen_li : ∀ (s : Finset K) (v : K → V),
        (∀ a ∈ s, v a ≠ 0 ∧ w (v a) = a • v a) →
        LinearIndependent K (fun i : s => v i.1) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro v _
        exact linearIndependent_empty_type
      · intro a s ha ih v hv
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : c ⟨a, Finset.mem_insert_self a s⟩ • v a +
            ∑ x : s, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1 = 0 := by
          let f : K → V := fun x => if hx : x ∈ insert a s then c ⟨x, hx⟩ • v x else 0
          have h1 : ∑ i : ↥(insert a s), c i • v i.1 = ∑ x ∈ insert a s, f x := by
            rw [← Finset.sum_coe_sort (insert a s) f]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [f, dite_eq_left i.2]
          have h2 : ∑ x ∈ s, f x = ∑ x : s, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1 := by
            rw [← Finset.sum_coe_sort s f]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [f, Finset.mem_insert_of_mem x.2]
          have h3 : f a = c ⟨a, Finset.mem_insert_self a s⟩ • v a := by simp [f]
          rw [← h3, ← h2, ← Finset.sum_insert ha, ← h1, hc]
        have h1 := congrArg w hsum
        simp only [map_add, map_sum, map_smul, map_zero] at h1
        have ha_eig := (hv a (Finset.mem_insert_self a s)).2
        rw [ha_eig] at h1
        have h2 : ∑ x : s, ((x.1 - a) * c ⟨x.1, Finset.mem_insert_of_mem x.2⟩) • v x.1 = 0 := by
          have hsub : w (c ⟨a, Finset.mem_insert_self a s⟩ • v a +
              ∑ x : s, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1) -
              a • (c ⟨a, Finset.mem_insert_self a s⟩ • v a +
              ∑ x : s, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1) = 0 := by
            rw [hsum, map_zero, smul_zero, sub_self]
          simp only [map_add, map_sum, map_smul, smul_add, Finset.smul_sum, ha_eig] at hsub
          have heq : ∑ x : s, (c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • w (v x.1) -
              a • (c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1)) = 0 := by
            rw [Finset.sum_sub_distrib]
            have : (c ⟨a, Finset.mem_insert_self a s⟩ • (a • v a) +
                ∑ x : s, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • w (v x.1)) -
                (a • (c ⟨a, Finset.mem_insert_self a s⟩ • v a) +
                ∑ x : s, a • (c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1)) =
                ∑ x : s, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • w (v x.1) -
                ∑ x : s, a • (c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1) := by
              rw [smul_comm]
              abel
            exact this.symm.trans hsub
          convert heq using 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [(hv x.1 (Finset.mem_insert_of_mem x.2)).2, sub_mul, sub_smul, mul_smul, mul_smul,
            smul_comm a, smul_comm x.1]
        have ih' := ih v fun b hb => hv b (Finset.mem_insert_of_mem hb)
        rw [Fintype.linearIndependent_iff] at ih'
        have hcz : ∀ x : s, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ = 0 := by
          intro x
          have hx := ih' (fun y => (y.1 - a) * c ⟨y.1, Finset.mem_insert_of_mem y.2⟩) h2 x
          have hne : x.1 - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ x.2))
          exact (mul_eq_zero.mp hx).resolve_left hne
        have hca : c ⟨a, Finset.mem_insert_self a s⟩ = 0 := by
          have hs0 : ∑ x : s, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1 = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [hcz x, zero_smul]
          rw [hs0, add_zero] at hsum
          exact (smul_eq_zero.mp hsum).resolve_right (hv a (Finset.mem_insert_self a s)).1
        intro i
        by_cases hi : i.1 = a
        · have : i = ⟨a, Finset.mem_insert_self a s⟩ := Subtype.ext hi
          rw [this, hca]
        · have hmem : i.1 ∈ s := (Finset.mem_insert.mp i.2).resolve_left hi
          exact hcz ⟨i.1, hmem⟩
    let bad : Set K := {t : K | ¬ IsUnit (1 - t • w)}
    have hbad_fin : bad.Finite := by
      by_contra hinf
      rw [Set.not_finite] at hinf
      obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq (Module.finrank K V + 1)
      have hv_ex : ∀ t ∈ s, ∃ v : V, v ≠ 0 ∧ w v = t⁻¹ • v := by
        intro t ht
        have hnu : ¬ IsUnit (1 - t • w) := hs_sub ht
        have ht0 : t ≠ 0 := by
          rintro rfl
          apply hnu
          simp
        have hni : ¬ Function.Injective ⇑(1 - t • w) := by
          intro hinj
          have hbij : Function.Bijective ⇑(1 - t • w) :=
            ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
          let eu : V ≃ₗ[K] V := LinearEquiv.ofBijective (1 - t • w) hbij
          exact hnu ⟨⟨eu.toLinearMap, eu.symm.toLinearMap, by ext x; simp, by ext x; simp⟩, rfl⟩
        rw [injective_iff_map_eq_zero] at hni
        push Not at hni
        obtain ⟨v, hv0, hvn⟩ := hni
        refine ⟨v, hvn, ?_⟩
        simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, sub_eq_zero] at hv0
        have := congrArg (fun x => t⁻¹ • x) hv0
        simp only [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
        exact this.symm
      have hv_ex' : ∀ t : s, ∃ v : V, v ≠ 0 ∧ w v = t.1⁻¹ • v := fun t => hv_ex t.1 t.2
      choose v hv using hv_ex'
      let vext : K → V := fun a =>
        if h : a⁻¹ ∈ s then v ⟨a⁻¹, h⟩ else 0
      have hli : LinearIndependent K (fun i : s.image (fun t : K => t⁻¹) => vext i.1) := by
        apply h_eigen_li
        intro a ha
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
        simpa [vext, inv_inv, dif_pos ht] using hv ⟨t, ht⟩
      have hcard_le : (s.image (fun t : K => t⁻¹)).card ≤ Module.finrank K V := by
        simpa using hli.fintype_card_le_finrank
      have hcard_eq : (s.image (fun t : K => t⁻¹)).card = s.card :=
        Finset.card_image_of_injective s inv_injective
      omega
    let good : Set K := badᶜ
    have hgood_inf : good.Infinite := by
      have huniv : (Set.univ : Set K).Infinite := Set.infinite_univ
      change badᶜ.Infinite
      rw [Set.compl_eq_univ_diff]
      exact huniv.sdiff hbad_fin
    let c : K → Module.End K V := fun t => (1 + t • w) * Ring.inverse (1 - t • w)
    have hcomm_sub_add : ∀ s t : K, Commute (1 + s • w) (1 - t • w) := fun s t => by
      simp [Commute, SemiconjBy, mul_sub, sub_mul, add_mul, mul_add, smul_add, smul_sub,
        smul_smul, mul_comm t s]
      abel
    have hcomm_sub_sub : ∀ s t : K, Commute (1 - s • w) (1 - t • w) := fun s t => by
      simp [Commute, SemiconjBy, mul_sub, sub_mul, smul_add, smul_sub, smul_smul, mul_comm t s]
      abel
    have hmaps : Set.MapsTo c good {u : Module.End K V | C u ∧ ∀ x y, B (u x) (u y) = B x y} := by
      intro t ht
      have hunit : IsUnit (1 - t • w) := not_not.mp ht
      have hR : (1 - t • w) * Ring.inverse (1 - t • w) = 1 := Ring.mul_inverse_cancel _ hunit
      have hL : Ring.inverse (1 - t • w) * (1 - t • w) = 1 := Ring.inverse_mul_cancel _ hunit
      have hinv_comm : ∀ a : Module.End K V, Commute a (1 - t • w) →
          Commute a (Ring.inverse (1 - t • w)) := by
        intro a ha
        rw [Commute, SemiconjBy]
        calc
          a * Ring.inverse (1 - t • w)
              = (Ring.inverse (1 - t • w) * (1 - t • w)) * a * Ring.inverse (1 - t • w) := by
                rw [hL, one_mul]
          _ = Ring.inverse (1 - t • w) * ((1 - t • w) * a) * Ring.inverse (1 - t • w) := by
                simp only [mul_assoc]
          _ = Ring.inverse (1 - t • w) * (a * (1 - t • w)) * Ring.inverse (1 - t • w) := by
                rw [ha.eq]
          _ = Ring.inverse (1 - t • w) * a * ((1 - t • w) * Ring.inverse (1 - t • w)) := by
                simp only [mul_assoc]
          _ = Ring.inverse (1 - t • w) * a := by rw [hR, mul_one]
      have hC : C (c t) := by
        intro g
        have h1 : Commute (1 + t • w) (ρ g) := by
          simp [Commute, SemiconjBy, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (hwC g).eq]
        have h2 : Commute (1 - t • w) (ρ g) := by
          simp [Commute, SemiconjBy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, (hwC g).eq]
        exact h1.mul_left (hinv_comm (ρ g) h2.symm).symm
      have hadj_sub_w : adj (1 - t • w) = 1 + t • w := by
        rw [adj_sub, adj_one, adj_smul, hskew, smul_neg, sub_neg_eq_add]
      have hadj_add_w : adj (1 + t • w) = 1 - t • w := by
        rw [adj_add, adj_one, adj_smul, hskew, smul_neg, sub_eq_add_neg]
      have hunit_add : IsUnit (1 + t • w) := by
        refine ⟨⟨1 + t • w, adj (Ring.inverse (1 - t • w)), ?_, ?_⟩, rfl⟩
        · rw [← hadj_sub_w, ← adj_mul, hL, adj_one]
        · rw [← hadj_sub_w, ← adj_mul, hR, adj_one]
      have hadj_inv : adj (Ring.inverse (1 - t • w)) * (1 + t • w) = 1 := by
        rw [← hadj_sub_w, ← adj_mul, hR, adj_one]
      have horth : adj (c t) * c t = 1 := by
        dsimp [c]
        rw [adj_mul, hadj_add_w]
        calc
          adj (Ring.inverse (1 - t • w)) * (1 - t • w) * ((1 + t • w) * Ring.inverse (1 - t • w))
              = adj (Ring.inverse (1 - t • w)) * ((1 - t • w) * (1 + t • w)) *
                Ring.inverse (1 - t • w) := by simp only [mul_assoc]
          _ = adj (Ring.inverse (1 - t • w)) * ((1 + t • w) * (1 - t • w)) *
                Ring.inverse (1 - t • w) := by rw [(hcomm_sub_add t t).symm.eq]
          _ = (adj (Ring.inverse (1 - t • w)) * (1 + t • w)) *
                ((1 - t • w) * Ring.inverse (1 - t • w)) := by simp only [mul_assoc]
          _ = 1 * 1 := by rw [hadj_inv, hR]
          _ = 1 := one_mul 1
      refine ⟨hC, fun x y => ?_⟩
      rw [← adj_apply (c t) x (c t y)]
      have := congrArg (fun f : Module.End K V => f y) horth
      simp only [Module.End.mul_apply, one_apply_eq_self] at this
      rw [this]
    by_contra hw0
    have hinj : Set.InjOn c good := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hunit₁ : IsUnit (1 - t₁ • w) := not_not.mp ht₁
      have hunit₂ : IsUnit (1 - t₂ • w) := not_not.mp ht₂
      have hR₁ : (1 - t₁ • w) * Ring.inverse (1 - t₁ • w) = 1 := Ring.mul_inverse_cancel _ hunit₁
      have hR₂ : (1 - t₂ • w) * Ring.inverse (1 - t₂ • w) = 1 := Ring.mul_inverse_cancel _ hunit₂
      have hL₁ : Ring.inverse (1 - t₁ • w) * (1 - t₁ • w) = 1 := Ring.inverse_mul_cancel _ hunit₁
      have hL₂ : Ring.inverse (1 - t₂ • w) * (1 - t₂ • w) = 1 := Ring.inverse_mul_cancel _ hunit₂
      have hinv₂_comm : Commute (1 - t₁ • w) (Ring.inverse (1 - t₂ • w)) := by
        rw [Commute, SemiconjBy]
        calc
          (1 - t₁ • w) * Ring.inverse (1 - t₂ • w)
              = (Ring.inverse (1 - t₂ • w) * (1 - t₂ • w)) * (1 - t₁ • w) *
                Ring.inverse (1 - t₂ • w) := by rw [hL₂, one_mul]
          _ = Ring.inverse (1 - t₂ • w) * ((1 - t₂ • w) * (1 - t₁ • w)) *
                Ring.inverse (1 - t₂ • w) := by simp only [mul_assoc]
          _ = Ring.inverse (1 - t₂ • w) * ((1 - t₁ • w) * (1 - t₂ • w)) *
                Ring.inverse (1 - t₂ • w) := by rw [(hcomm_sub_sub t₂ t₁).eq]
          _ = Ring.inverse (1 - t₂ • w) * (1 - t₁ • w) *
                ((1 - t₂ • w) * Ring.inverse (1 - t₂ • w)) := by simp only [mul_assoc]
          _ = Ring.inverse (1 - t₂ • w) * (1 - t₁ • w) := by rw [hR₂, mul_one]
      have hcross := congrArg (fun f => f * ((1 - t₁ • w) * (1 - t₂ • w))) heq
      dsimp [c] at hcross
      have hLsimp : (1 + t₁ • w) * Ring.inverse (1 - t₁ • w) * ((1 - t₁ • w) * (1 - t₂ • w)) =
          (1 + t₁ • w) * (1 - t₂ • w) := by
        rw [mul_assoc, ← mul_assoc (Ring.inverse (1 - t₁ • w)), hL₁, one_mul]
      have hRsimp : (1 + t₂ • w) * Ring.inverse (1 - t₂ • w) * ((1 - t₁ • w) * (1 - t₂ • w)) =
          (1 + t₂ • w) * (1 - t₁ • w) := by
        rw [mul_assoc, ← mul_assoc (Ring.inverse (1 - t₂ • w)), ← hinv₂_comm.eq,
          mul_assoc (1 - t₁ • w), hL₂, mul_one]
      rw [hLsimp, hRsimp] at hcross
      have hdiff : (2 * (t₁ - t₂)) • w = 0 := by
        have hsub : (1 + t₁ • w) * (1 - t₂ • w) - (1 + t₂ • w) * (1 - t₁ • w) = 0 :=
          sub_eq_zero.mpr hcross
        have hexp : (1 + t₁ • w) * (1 - t₂ • w) - (1 + t₂ • w) * (1 - t₁ • w) =
            (2 * (t₁ - t₂)) • w := by
          simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
            smul_add, sub_smul, two_mul, add_smul, mul_comm t₁ t₂]
          abel
        exact hexp.symm.trans hsub
      have hscal : 2 * (t₁ - t₂) = 0 := (smul_eq_zero.mp hdiff).resolve_right hw0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hscal).resolve_left two_ne_zero)
    exact hgood_inf (hfin.of_injOn hmaps hinj)
  have hself : ∀ u, C u → adj u = u := by
    intro u hu
    have hsubC : C (u - adj u) := fun g => by
      simp [Commute, SemiconjBy, sub_mul, mul_sub, (hu g).eq, (adj_mem_C u hu g).eq]
    have hskew : adj (u - adj u) = -(u - adj u) := by
      rw [adj_sub, adj_adj, neg_sub]
    exact (sub_eq_zero.mp (skew_zero (u - adj u) hsubC hskew)).symm
  intro u hu
  refine ⟨fun x y => ?_, fun v hv => ?_⟩
  · rw [← adj_apply u, hself u hu]
  · have huvC : C (u * v) := fun g => (hu g).mul_left (hv g)
    rw [Commute, SemiconjBy]
    have h := hself (u * v) huvC
    rw [adj_mul, hself u hu, hself v hv] at h
    exact h.symm
