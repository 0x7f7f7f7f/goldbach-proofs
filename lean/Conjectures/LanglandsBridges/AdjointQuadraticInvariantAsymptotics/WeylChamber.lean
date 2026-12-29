import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylCartan

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
Move the image of the Weyl vector into the dominant chamber.
Distinct simple-root coefficients of this vector give the rigidity of the E8 diagram.
-/

variable {K : Type} [Field K] [CharZero K] {a b : L} {g : Op K}

def rho : L := ![135,68,91,46,110,84,57,29]

theorem rho_simple : ∀ i, ip (e i) rho = 1 := by decide +kernel

theorem rho_pos : ∀ i, 0 < rho i := by decide +kernel

theorem rho_inj : ∀ i j, rho i = rho j → i = j := by decide +kernel

theorem ip_rho (a : L) : ip a rho = ht a := by
  rw [ip_expand]
  simp [rho_simple, ht]

theorem root_ht_ne (ha : Rt a) : ht a ≠ 0 := by
  rcases root_sign ha with h | h
  · exact ne_of_gt h.ht_pos
  have := h.ht_pos
  rw [ht_neg] at this
  omega

theorem ht_one (ha : Rt a) (hh : ht a = 1) : ∃ i, a = e i := by
  have hp := (root_pos_iff ha).mpr (by omega)
  by_contra! hn
  obtain ⟨i, _, hi⟩ := simple_sub ha hp hn
  have := hi.ht_pos
  rw [ht_sub_simple] at this
  omega

theorem rho_unique (hn : ip a a = ip rho rho) (hd : ∀ i, 0 < ip (e i) a) : a = rho := by
  have h : 0 ≤ ip rho (a - rho) := by
    rw [ip_expand]
    apply Finset.sum_nonneg
    intro i _
    refine mul_nonneg (rho_pos i).le ?_
    rw [ip_sub_right, rho_simple]
    have := hd i
    omega
  by_contra he
  have hm := ip_pos (sub_ne_zero.mpr he)
  rw [ip_sub_left, ip_sub_right a, ip_sub_right rho, ip_comm a rho] at hm
  rw [ip_sub_right] at h
  omega

def flip (K : Type) [Field K] (a : L) : Op K := x a 1 * (x (-a) 1 * x a 1)

omit [CharZero K] in
theorem flip_cart (ha : Rt a) (h : I → K) :
    flip K a (cart h) = cart h - charge a h • cor K a := by
  have hx (b : L) : x b (1 : K) (cart h) = cart h - charge b h • rv K b := by
    rw [x_apply, rootOp_cart, coord_cart]
    simp [sub_eq_add_neg]
  have hr : x (-a) (1 : K) (rv K a) = rv K a + cor K a + rv K (-a) := by
    rw [x_apply, rootOp_rv K (rt_neg ha) ha, neg_neg, ite_eq_left rfl,
      coord_rv K _ ha, ite_eq_left rfl, cor_neg]
    simp
  have he : x a (1 : K) (rv K a) = rv K a := by
    have hn : a ≠ -a := by
      intro e
      have h := ip_neg_right a a
      rw [← e, ip_self ha] at h
      omega
    have hi : ¬Rt (a + a) := by rw [rt_add_iff ha ha, ip_self ha]; omega
    rw [x_apply, rootOp_rv K ha ha, ite_eq_right hn, ite_eq_right hi,
      coord_rv K _ (rt_neg ha), ite_eq_right (Ne.symm hn)]
    simp
  have hc : x a (1 : K) (cor K a) = cor K a - (2 : K) • rv K a := by
    rw [x_apply, rootOp_cor, ip_self ha, Int.cast_ofNat]
    simp [cor,sub_eq_add_neg]
  have hm : x (-a) (1 : K) (x a (1 : K) (cart h)) =
      cart h - charge a h • rv K a - charge a h • cor K a := by
    rw [hx, map_sub, map_smul, hx, hr, charge_neg_left, neg_smul, smul_add, smul_add]
    abel
  rw [flip, mul_apply_eq_comp, mul_apply_eq_comp, hm, map_sub, map_sub, map_smul, map_smul,
    hx, he, hc, smul_sub, two_smul, smul_add]
  abel

omit [CharZero K] in
theorem flip_cor (ha : Rt a) (b : L) :
    flip K a (cor K b) = cor K (EIC.refl a b) := by
  have h := flip_cart ha (cor K b).1
  rw [charge_cor] at h
  rw [EIC.refl, sub_eq_add_neg, cor_add, cor_neg, cor_smul, ← sub_eq_add_neg]
  exact h

omit [CharZero K] in
theorem tor_flip (ht : Tor g) (ha : Rt a) : Tor (flip K a * g) := by
  intro h
  rw [mul_apply_eq_comp, tor_apply ht h, flip_cart ha]
  simp [cor,cart]

omit [CharZero K] in
theorem stable_flip {P : Op K → Prop}
    (hx : ∀ h, P h → ∀ c, Rt c → ∀ t, P (x c t * h)) (hg : P g) (ha : Rt a) :
    P (flip K a * g) := by
  rw [flip, mul_assoc, mul_assoc]
  exact hx _ (hx _ (hx _ hg a ha 1) _ (rt_neg ha) 1) _ ha 1

theorem chamber (P : Op K → Prop)
    (hP : ∀ h, P h → Aut h) (hx : ∀ h, P h → ∀ c, Rt c → ∀ t, P (x c t * h))
    (hg : P g) (ht : Tor g) :
    ∃ h, P h ∧ Tor h ∧ h (cor K rho) = cor K rho := by
  let s := Finset.univ.filter fun w : Root → Root => ∃ h, P h ∧ Tor h ∧ Roots h w
  have hs : s.Nonempty := by
    obtain ⟨w,hw⟩ := tor_roots (hP g hg) ht
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, ht, hw⟩⟩
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image s (fun w => EIC.ht (extend w rho)) hs
  obtain ⟨h,hh,ht',hw'⟩ := (Finset.mem_filter.mp hw).2
  have he := hw'.extend_cor rho
  refine ⟨h,hh,ht',he.trans (congrArg (cor K) ?_)⟩
  refine rho_unique (hw'.extend_norm (hP _ hh) ht' rho) ?_
  intro i
  have hp := stable_flip hx hh (rt_e i)
  have ht'' := tor_flip ht' (rt_e i)
  obtain ⟨v,hv⟩ := tor_roots (hP _ hp) ht''
  have H := hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hp, ht'', hv⟩)
  have H' : extend v rho = EIC.refl (e i) (extend w rho) := by
    apply cor_inj K
    rw [← hv.extend_cor, mul_apply_eq_comp, he, flip_cor (rt_e i)]
  change EIC.ht (extend v rho) ≤ EIC.ht (extend w rho) at H
  rw [H', EIC.refl, sub_eq_add_neg, ht_add, ht_neg, ht_smul, ht_simple, mul_one] at H
  obtain ⟨r,hr⟩ := hw'.onto (hP _ hh) (simple i)
  have hj := hw'.extend_ip (hP _ hh) ht' rho r
  rw [hr, ip_comm rho, ip_rho, ip_comm] at hj
  change ip (e i) (extend w rho) = EIC.ht r.val at hj
  have := root_ht_ne r.property
  omega


theorem fixes_simple (hg : Aut g) (ht : Tor g) (he : g (cor K rho) = cor K rho)
    (i : I) : g (cor K (e i)) = cor K (e i) := by
  obtain ⟨w, hw⟩ := tor_roots hg ht
  have hr : extend w rho = rho := cor_inj K ((hw.extend_cor rho).symm.trans he)
  have hs (k : I) : ∃ j, (w (simple k)).val = e j := by
    apply ht_one (w (simple k)).property
    have hu := hw.extend_ip hg ht rho (simple k)
    rw [hr, ip_comm rho, ip_rho, ip_comm rho, ip_rho] at hu
    exact hu.trans (ht_simple _)
  obtain ⟨j,hj⟩ := hs i
  have hc := congrFun hr j
  rw [extend, Finset.sum_apply, Finset.sum_eq_single i] at hc
  · have eq : i = j := rho_inj i j (by simpa [hj, e] using hc)
    rw [← eq] at hj
    exact (hw (simple i)).trans (congrArg (cor K) hj)
  · intro k _ hki
    obtain ⟨l,hl⟩ := hs k
    have hlj : l ≠ j := by
      intro h
      have h' : w (simple k) = w (simple i) := Subtype.ext (hl.trans ((congrArg e h).trans hj.symm))
      have h'' := (Finite.injective_iff_surjective.mpr (hw.onto hg)) h'
      apply hki
      have hij : e k = e i := congrArg Subtype.val h''
      by_contra hn
      have ht := congrFun hij i
      simp [e, hn] at ht
    simp [hl, e, hlj]
  · simp

theorem fixes_cartan (hg : Aut g) (ht : Tor g) (he : g (cor K rho) = cor K rho)
    (a : L) : g (cor K a) = cor K a := by
  rw [← decomp a, cor_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cor_smul, map_smul, fixes_simple hg ht he]

theorem stable_cartan (P : Op K → Prop)
    (hP : ∀ h, P h → Aut h) (hx : ∀ h, P h → ∀ c, Rt c → ∀ t, P (x c t * h))
    (hg : P g) :
    ∃ h, P h ∧ Tor h ∧ ∀ a : L, h (cor K a) = cor K a := by
  obtain ⟨f,hf,hm⟩ := place_frame P hP hx hg Finset.univ
  obtain ⟨h,hh,ht,he⟩ := chamber P hP hx hf (tor_of_matches hm)
  exact ⟨h,hh,ht,fixes_cartan (hP _ hh) ht he⟩

end AQ.Weyl
