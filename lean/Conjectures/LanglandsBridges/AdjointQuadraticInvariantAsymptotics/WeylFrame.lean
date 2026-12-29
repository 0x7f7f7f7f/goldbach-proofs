import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylClear

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
An orthogonal frame suffices to arrange that an automorphism preserve the Cartan
subalgebra. We place the two root vectors of each pair successively.
-/

variable {K : Type} [Field K] [CharZero K] {a b : L} {g : Op K}

theorem cor_rv (K : Type) [Field K] (a b : L) :
    ad (cor K b) (rv K a) = (ip a b : K) • rv K a := by
  rw [show cor K b = cart (cor K b).1 by rfl, ad_cart, torOp_rv, charge_cor]

theorem cor_rv_self (K : Type) [Field K] (ha : Rt a) :
    ad (cor K a) (rv K a) = (2 : K) • rv K a := by
  rw [cor_rv, ip_self ha, Int.cast_ofNat]

theorem rv_cor (K : Type) [Field K] (ha : Rt a) :
    ad (rv K a) (rv K (-a)) = -cor K a := by
  rw [ad_rv K ha, rootOp_rv K ha (rt_neg ha), ite_eq_left rfl]

theorem Aut.nonzero (hg : Aut g) (ha : Rt a) : ∃ b : L, Rt b ∧ coord (g (rv K a)) b ≠ 0 := by
  by_contra! hn
  let v := g (rv K a)
  have hv : v = cart v.1 := by
    refine space_ext (fun _ => rfl) ?_
    intro b hb
    rw [coord_cart]
    exact hn b hb
  have hz := congrArg g (cor_rv_self K ha)
  rw [hg.br, map_smul, ad_skew] at hz
  change -(ad v (g (cor K a))) = (2 : K) • v at hz
  rw [hv, ad_cart] at hz
  have h₀ : v.1 = 0 := by
    funext i
    have h := congrArg (fun w => w.1 i) hz
    change -(0 : K) = (2 : K) * v.1 i at h
    rw [neg_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero
  apply (hg.cone (rv_mem_cone K ha)).1
  change v = 0
  rw [hv, h₀]
  rfl

theorem Aut.cor_of_pair (hg : Aut g) (ha : Rt a) (hb : Rt b)
    {z y : K} (hz : z ≠ 0) (hu : g (rv K a) = z • rv K b)
    (hv : g (rv K (-a)) = y • rv K (-b)) : g (cor K a) = cor K b := by
  have he := congrArg g (rv_cor K ha)
  rw [hg.br, hu, hv, map_neg, ad_smul, LinearMap.smul_apply, map_smul,
    rv_cor K hb, smul_neg, smul_neg, neg_inj, smul_smul] at he
  have h := congrArg g (cor_rv_self K ha)
  rw [hg.br, map_smul, hu, ← he, ad_smul, LinearMap.smul_apply, map_smul, cor_rv_self K hb] at h
  have hn : (2 : K) • z • rv K b ≠ 0 :=
    smul_ne_zero two_ne_zero (smul_ne_zero hz (rv_mem_cone K hb).1)
  rw [smul_comm z (2 : K)] at h
  have hzy : z * y = 1 := smul_left_injective K hn (h.trans (one_smul _ _).symm)
  rw [← he, hzy, one_smul]

def Matches (s : Finset L) (g : Op K) : Prop :=
  ∀ a ∈ s, ∃ b, Rt b ∧ g (cor K a) = cor K b

def Targets (s : Finset L) (g : Op K) : Set L :=
  {r | ∃ d ∈ s, g (cor K d) = cor K r}

def Agrees (s : Finset L) (g h : Op K) : Prop :=
  ∀ d ∈ s, h (cor K d) = g (cor K d)

omit [CharZero K] in
theorem Agrees.step {s : Finset L} {h : Op K} (he : Agrees s g h)
    (hm : Matches s g) {c : L} (hc : Rt c) (hp : ∀ r ∈ Targets s g, ip c r = 0) (t : K) :
    Agrees s g (x c t * h) := by
  intro d hd
  obtain ⟨r, _, hr⟩ := hm d hd
  rw [mul_apply_eq_comp, he _ hd, hr, x_cor hc (hp r ⟨d,hd,hr⟩)]

omit [CharZero K] in
theorem Agrees.ortho {s : Finset L} {h : Op K} (he : Agrees s g h)
    (hh : Aut h) (hp : ∀ d ∈ s, ip a d = 0) :
    ∀ r ∈ Targets s g, ad (cor K r) (h (rv K a)) = 0 := by
  rintro r ⟨d, hd, hr⟩
  rw [← hr, ← he _ hd, ← hh.br, cor_rv, hp _ hd, Int.cast_zero, zero_smul, map_zero]

theorem place_pair (P : Op K → Prop) (ha : Rt a) {s : Finset L}
    (hP : ∀ h, P h → Aut h) (hx : ∀ h, P h → ∀ c, Rt c → ∀ t, P (x c t * h))
    (hg : P g) (hm : Matches s g) (hp : ∀ d ∈ s, ip a d = 0) :
    ∃ h, P h ∧ Matches (insert a s) h := by
  let A := fun h => P h ∧ Agrees s g h
  obtain ⟨b,hb,hz⟩ := (hP g hg).nonzero ha
  obtain ⟨h, ⟨hh, he⟩, z, hz', hu⟩ :=
    clear_root hb (rv K a) (Targets s g) A
      (fun h hh => (hP h hh.1).cone (rv_mem_cone K ha))
      (fun h hh => hh.2.ortho (hP h hh.1) hp)
      (fun h hh c hc _ hi t => ⟨hx h hh.1 c hc t, hh.2.step hm hc hi t⟩)
      (g := g) ⟨hg, fun _ _ => rfl⟩ hz
  let B := fun k => A k ∧ k (rv K a) = z • rv K b
  have hy : coord (h (rv K (-a))) (-b) ≠ 0 := by
    have f := congrArg h (extremal_rv_neg
      (⟨rv K (-a),rv_mem_cone K (rt_neg ha)⟩ : ↥(Cone K)) ⟨-a,rt_neg ha⟩)
    change h (ad (rv K (-a)) (ad (rv K (-a)) (rv K (- -a)))) =
        h (((2 : K) * (rv K (-a)).2 ⟨-a,rt_neg ha⟩) • rv K (-a)) at f
    rw [← coord_rt _ (rt_neg ha), coord_rv K _ (rt_neg ha), ite_eq_left rfl, mul_one,
      neg_neg, (hP _ hh).br, (hP _ hh).br, hu, map_smul, map_smul, map_smul] at f
    have h' := extremal_rv_neg
      (⟨h (rv K (-a)),(hP _ hh).cone (rv_mem_cone K (rt_neg ha))⟩ : ↥(Cone K))
      ⟨-b,rt_neg hb⟩
    change ad (h (rv K (-a))) (ad (h (rv K (-a))) (rv K (- -b))) =
      ((2 : K) * (h (rv K (-a))).2 ⟨-b,rt_neg hb⟩) • h (rv K (-a)) at h'
    rw [neg_neg, ← coord_rt _ (rt_neg hb)] at h'
    intro e
    rw [h', e, mul_zero, zero_smul, smul_zero] at f
    exact (smul_ne_zero two_ne_zero ((hP _ hh).cone (rv_mem_cone K (rt_neg ha))).1) f.symm
  have hp' (d : L) (hd : d ∈ s) : ip (-a) d = 0 := by rw [ip_neg_left, hp _ hd, neg_zero]
  have hB (k : Op K) (hk : B k) (c : L) (hc : Rt c) (hn : ip (-b) c < 0)
      (hi : ∀ r ∈ Targets s g, ip c r = 0) (t : K) : B (x c t * k) := by
    refine ⟨⟨hx k hk.1.1 c hc t, hk.1.2.step hm hc hi t⟩, ?_⟩
    have hs := x_rv_opp (rt_neg hb) hc hn t
    rw [neg_neg] at hs
    rw [mul_apply_eq_comp, hk.2, map_smul, hs]
  obtain ⟨k, ⟨⟨hk,hk'⟩, hk''⟩, y, _, hv⟩ :=
    clear_root (rt_neg hb) (rv K (-a)) (Targets s g) B
      (fun k hk => (hP k hk.1.1).cone (rv_mem_cone K (rt_neg ha)))
      (fun k hk => hk.1.2.ortho (hP k hk.1.1) hp') hB (g := h) ⟨⟨hh,he⟩,hu⟩ hy
  refine ⟨k, hk, ?_⟩
  intro d hd
  rcases Finset.mem_insert.mp hd with rfl | hd
  · exact ⟨b,hb,(hP k hk).cor_of_pair ha hb hz' hk'' hv⟩
  · obtain ⟨r,hr,hr'⟩ := hm d hd
    exact ⟨r,hr,(hk' d hd).trans hr'⟩

def frame : I → L := ![
  ![0,0,0,0,0,0,0,1], ![0,0,0,0,0,1,0,0], ![0,0,0,1,0,0,0,0], ![0,1,0,0,0,0,0,0],
  ![2,1,2,1,2,1,0,0], ![2,1,2,1,2,2,2,1], ![4,2,2,1,4,3,2,1], ![6,3,4,2,4,3,2,1]]

theorem frame_root : ∀ i, Rt (frame i) := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem frame_ortho : ∀ i j, i ≠ j → ip (frame i) (frame j) = 0 := by decide +kernel

theorem place_frame (P : Op K → Prop)
    (hP : ∀ h, P h → Aut h) (hx : ∀ h, P h → ∀ c, Rt c → ∀ t, P (x c t * h))
    (hg : P g) (s : Finset I) :
    ∃ h, P h ∧ Matches (s.image frame) h := by
  induction s using Finset.induction_on with
  | empty => exact ⟨g,hg,by simp [Matches]⟩
  | @insert i s hi ih =>
    obtain ⟨h, hh, hm⟩ := ih
    rw [Finset.image_insert]
    apply place_pair P (frame_root i) hP hx hh hm
    intro d hd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
    exact frame_ortho i j (fun e => hi (e.symm ▸ hj))

end AQ.Weyl
