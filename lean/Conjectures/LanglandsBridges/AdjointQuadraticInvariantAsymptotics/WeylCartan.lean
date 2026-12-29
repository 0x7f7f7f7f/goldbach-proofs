import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylFrame

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

variable {K : Type} [Field K] [CharZero K] {a b : L} {g : Op K}

theorem cor_inj (K : Type) [Field K] [CharZero K] : Function.Injective (cor K) := by
  intro a b h
  funext i
  exact Int.cast_injective (α := K) (congrArg (fun v : Space K => v.1 i) h)

theorem ip_pos (h : a ≠ 0) : 0 < ip a a := by
  have := norm_pos a h
  unfold ip
  omega

theorem ip_ext (h : ∀ d, ip a d = ip b d) : a = b := by
  by_contra hn
  have hpos := ip_pos (sub_ne_zero.mpr hn)
  rw [ip_sub_left, h, sub_self] at hpos
  omega

theorem cor_sum {J : Type} (K : Type) [Field K] (s : Finset J) (v : J → L) :
    cor K (∑ j ∈ s, v j) = ∑ j ∈ s, cor K (v j) := by
  induction s using Finset.induction_on with
  | empty => simp [cor,cart]; rfl
  | insert j s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, cor_add, ih]

theorem cor_smul (K : Type) [Field K] (m : ℤ) (a : L) :
    cor K (m • a) = (m : K) • cor K a := by
  apply space_ext
  · intro i
    simp [cor, cart]
  · intro d _
    simp [cor]

theorem decomp (a : L) : ∑ i, a i • e i = a := by
  funext i
  simp [Finset.sum_apply, e]

theorem ip_sum_left {J : Type} (s : Finset J) (v : J → L) (b : L) :
    ip (∑ j ∈ s, v j) b = ∑ j ∈ s, ip (v j) b := by
  induction s using Finset.induction_on with
  | empty => simp [ip_zero_left]
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ip_add_left, ih]

theorem ip_expand (a b : L) : ip a b = ∑ i, a i * ip (e i) b := by
  conv_lhs => rw [← decomp a, ip_sum_left]
  simp_rw [ip_smul_left]

def Tor (g : Op K) : Prop := ∀ h : I → K, (g (cart h)).2 = 0

omit [CharZero K] in
theorem tor_apply (ht : Tor g) (h : I → K) : g (cart h) = cart (g (cart h)).1 :=
  Prod.ext rfl (ht h)

set_option maxHeartbeats 50000000 in
private theorem frame_span : ∀ i j : I,
    ∑ k, ip (e i) (frame k) * frame k j = 2 * e i j := by decide +kernel

theorem tor_of_matches (hm : Matches (Finset.univ.image frame) g) : Tor g := by
  have hzero (k : I) : (g (cor K (frame k))).2 = 0 := by
    obtain ⟨b, _, he⟩ := hm _ (Finset.mem_image_of_mem frame (Finset.mem_univ k))
    rw [he]
    rfl
  have hs (i : I) : (g (cor K (e i))).2 = 0 := by
    have h : ∑ k, ip (e i) (frame k) • frame k = (2 : ℤ) • e i := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply]
      simpa only [zsmul_eq_mul, Int.cast_id] using frame_span i j
    have he := congrArg (fun a => (g (cor K a)).2) h
    simp only [cor_sum, cor_smul, map_sum, map_smul, Prod.snd_sum,
      Prod.smul_snd, hzero, smul_zero, Finset.sum_const_zero, Int.cast_ofNat] at he
    exact (smul_eq_zero.mp he.symm).resolve_left two_ne_zero
  intro h
  have hh : cart h = ∑ i, h i • cor K (e i) := by
    apply space_ext
    · intro j
      simp [Prod.fst_sum, cor, cart, e]
    · intro d _
      simp [cor, coord_sum]
  rw [hh, map_sum, Prod.snd_sum]
  simp only [map_smul, Prod.smul_snd, hs, smul_zero, Finset.sum_const_zero]

def torMap (g : Op K) : Module.End K (I → K) where
  toFun h := (g (cart h)).1
  map_add' h k := by
    rw [show cart (h + k) = cart h + cart k by simp [cart], map_add]
    rfl
  map_smul' s h := by
    rw [show cart (s • h) = s • cart h by simp [cart], map_smul]
    rfl

omit [CharZero K] in
theorem tor_onto (hg : Aut g) (ht : Tor g) (d : L) :
    ∃ h, g (cart h) = cor K d := by
  have hi : Function.Injective (torMap g) := by
    intro h k he
    have e : g (cart h) = g (cart k) := by
      rw [tor_apply ht h, tor_apply ht k]
      exact congrArg cart he
    exact congrArg Prod.fst (hg.bij.1 e)
  obtain ⟨h,hh⟩ := (LinearMap.injective_iff_surjective.mp hi) (cor K d).1
  exact ⟨h, (tor_apply ht h).trans (congrArg cart hh)⟩

omit [CharZero K] in
theorem image_pairing (hg : Aut g) (hd : Rt b) (hne : coord (g (rv K a)) b ≠ 0)
    {h : I → K} {d : L} (he : g (cart h) = cor K d) :
    (ip b d : K) = charge a h := by
  have hh := coord_tor (b := d) (g (rv K a)) hd
  rw [← he, ← hg.br, ad_cart, torOp_rv, map_smul, coord_smul] at hh
  exact mul_right_cancel₀ hne hh.symm

theorem image_root (hg : Aut g) (ht : Tor g) (ha : Rt a) :
    ∃ b, Rt b ∧ ∃ z : K, z ≠ 0 ∧ g (rv K a) = z • rv K b := by
  obtain ⟨b,hb,hz⟩ := hg.nonzero ha
  have hh := congrArg g (cor_rv_self K ha)
  rw [hg.br, map_smul] at hh
  refine ⟨b,hb,_,hz,?_⟩
  apply space_ext
  · intro i
    have h := tor_apply ht (cor K a).1
    change g (cor K a) = cart (g (cor K a)).1 at h
    rw [h, ad_cart] at hh
    have h₀ := congrArg (fun v => v.1 i) hh
    change 0 = (2 : K) * (g (rv K a)).1 i at h₀
    change (g (rv K a)).1 i = coord (g (rv K a)) b * 0
    rw [mul_zero]
    exact (mul_eq_zero.mp h₀.symm).resolve_left two_ne_zero
  · intro c hc
    rw [coord_smul, coord_rv _ _ hc]
    by_cases he : c = b
    · rw [ite_eq_left he, mul_one, he]
    rw [ite_eq_right he, mul_zero]
    by_contra hn
    apply he
    apply ip_ext
    intro d
    obtain ⟨h,eh⟩ := tor_onto hg ht d
    exact Int.cast_injective (α := K) ((image_pairing hg hc hn eh).trans
      (image_pairing hg hb hz eh).symm)


theorem image_cor (hg : Aut g) (ht : Tor g) (ha : Rt a) (hb : Rt b)
    {z : K} (hz : z ≠ 0) (hu : g (rv K a) = z • rv K b) :
    g (cor K a) = cor K b := by
  obtain ⟨c,hc,y,hy,hv⟩ := image_root hg ht (rt_neg ha)
  have H : c = -b := by
    apply ip_ext
    intro d
    obtain ⟨h,he⟩ := tor_onto hg ht d
    have nz : coord (g (rv K a)) b ≠ 0 := by
      rw [hu, coord_smul, coord_rv K _ hb, ite_eq_left rfl, mul_one]
      exact hz
    have ny : coord (g (rv K (-a))) c ≠ 0 := by
      rw [hv, coord_smul, coord_rv K _ hc, ite_eq_left rfl, mul_one]
      exact hy
    apply Int.cast_injective (α := K)
    rw [ip_neg_left, Int.cast_neg, image_pairing hg hc ny he, image_pairing hg hb nz he,
      charge_neg_left]
  subst c
  exact hg.cor_of_pair ha hb hz hu hv

def Roots (g : Op K) (w : Root → Root) : Prop :=
  ∀ a : Root, g (cor K a.val) = cor K (w a).val

theorem tor_roots (hg : Aut g) (ht : Tor g) : ∃ w, Roots g w := by
  have hw (a : Root) : ∃ b : Root, g (cor K a.val) = cor K b.val := by
    obtain ⟨b,hb,z,hz,hu⟩ := image_root hg ht a.property
    exact ⟨⟨b,hb⟩,image_cor hg ht a.property hb hz hu⟩
  choose w hw using hw
  exact ⟨w,hw⟩

theorem Roots.onto {w : Root → Root} (hw : Roots g w) (hg : Aut g) :
    Function.Surjective w := by
  apply Finite.surjective_of_injective
  intro a b he
  apply Subtype.ext
  apply cor_inj K
  apply hg.bij.1
  rw [hw, hw, he]

theorem Roots.ip_preserved {w : Root → Root} (hw : Roots g w) (hg : Aut g) (ht : Tor g)
    (a b : Root) : EIC.ip (w a).val (w b).val = EIC.ip a.val b.val := by
  obtain ⟨c,hc,z,hz,he⟩ := image_root hg ht a.property
  have hc' := cor_inj K ((hw a).symm.trans (image_cor hg ht a.property hc hz he))
  have hn : coord (g (rv K a.val)) c ≠ 0 := by
    rw [he, coord_smul, coord_rv K _ hc, ite_eq_left rfl, mul_one]
    exact hz
  rw [hc']
  apply Int.cast_injective (α := K)
  rw [image_pairing hg hc hn (h := (cor K b.val).1) (hw b), charge_cor]

def simple (i : I) : Root := ⟨e i, rt_e i⟩

def extend (w : Root → Root) (a : L) : L := ∑ i, a i • (w (simple i)).val

omit [CharZero K] in
theorem Roots.extend_cor {w : Root → Root} (hw : Roots g w) (a : L) :
    g (cor K a) = cor K (extend w a) := by
  conv_lhs => rw [← decomp a, cor_sum, map_sum]
  rw [extend, cor_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cor_smul, cor_smul, map_smul, show e i = (simple i).val from rfl, hw]

theorem Roots.extend_ip {w : Root → Root} (hw : Roots g w) (hg : Aut g) (ht : Tor g)
    (a : L) (b : Root) : ip (extend w a) (w b).val = ip a b.val := by
  rw [extend, ip_sum_left, ip_expand a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_smul_left, hw.ip_preserved hg ht]
  rfl

theorem Roots.extend_norm {w : Root → Root} (hw : Roots g w) (hg : Aut g) (ht : Tor g)
    (a : L) : ip (extend w a) (extend w a) = ip a a := by
  conv_lhs => lhs; unfold extend
  rw [ip_sum_left, ip_expand a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_smul_left, ip_comm, hw.extend_ip hg ht, ip_comm]
  rfl

end AQ.Weyl
