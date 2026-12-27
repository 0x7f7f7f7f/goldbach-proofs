import Conjectures.GaussianBeal.QuarticSevenHigh.Minimality

namespace GQ7H

namespace NormForms

private def i : G := ⟨0, 1⟩

private theorem i_sq : i ^ 2 = -1 := by
  rw [sq]
  apply Zsqrtd.ext <;> norm_num [i]

private theorem n_mul (a b : G) : N (a * b) = N a * N b := by
  simp only [N, Zsqrtd.norm_mul, Int.natAbs_mul]

private theorem n_neg (a : G) : N (-a) = N a := by
  simp only [N, Zsqrtd.norm_neg]

private theorem n_star (a : G) : N (star a) = N a := by
  simp only [N, Zsqrtd.norm_conj]

private theorem n_unit {j : G} (hj : j ^ 2 = -1) : N j = 1 := by
  apply Zsqrtd.norm_eq_one_iff.mpr
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-j, ?_⟩
  rw [mul_neg, ← sq, hj, neg_neg]

private theorem quadrant {P : G → Prop} {z : G} (hz : z ≠ 0) (hp : P z)
    (step : ∀ w j : G, P w → j ^ 2 = -1 → P (j*w)) :
    ∃ w, P w ∧ Reg w := by
  have hn : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! h
    exact hz (Zsqrtd.ext h.1 h.2)
  have cases' : Reg z ∨ Reg (-z) ∨ Reg (i*z) ∨ Reg ((-i)*z) := by
    simp [Reg, i] <;> omega
  rcases cases' with h | h | h | h
  · exact ⟨z, hp, h⟩
  · have hh := step _ i (step _ i hp i_sq) i_sq
    rw [← mul_assoc, ← sq, i_sq, neg_one_mul] at hh
    exact ⟨-z, hh, h⟩
  · exact ⟨_, step _ i hp i_sq, h⟩
  · exact ⟨_, step _ (-i) hp (by rw [neg_sq, i_sq]), h⟩

private theorem representative (z t : G) (ht : t ≠ 0) :
    ∃ n : G, Rep (z + t*n) t := by
  have hpos : 0 < t.norm := GaussianInt.norm_pos.mpr ht
  let w : G := z * star t
  let n : G := ⟨w.re / t.norm, w.im / t.norm⟩
  have hprod : (z + t * (-n)) * star t = w - (t.norm : G) * n := by
    rw [Zsqrtd.norm_eq_mul_conj]
    dsimp only [w]
    ring
  have hr : w.re - t.norm * n.re = w.re % t.norm :=
    (Int.emod_def _ _).symm
  have hi : w.im - t.norm * n.im = w.im % t.norm :=
    (Int.emod_def _ _).symm
  refine ⟨-n, ?_⟩
  unfold Rep
  rw [hprod, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_smul, Zsqrtd.im_smul, hr, hi]
  exact ⟨⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩,
    ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩⟩

private def turn (j : G) (f : Form) : Form :=
  ⟨-j * f.a, j * f.b, -j * f.d, j * f.e⟩

private theorem turn_hit (c : G) (f : Form) (p q j : G)
    (hj : j ^ 2 = -1) (h : Hit c f p q) :
    Hit c (turn j f) (-j*p) (j*q) := by
  have h4 : j ^ 4 = 1 := by
    rw [show j ^ 4 = (j ^ 2) ^ 2 by ring, hj]
    ring
  have hd : Disc (turn j f) = Disc f := by
    calc
      _ = j ^ 4 * Disc f := by simp only [Disc, turn]; ring
      _ = _ := by rw [h4, one_mul]
  have hm : M (turn j f) = -M f := by
    calc
      _ = j ^ 2 * M f := by simp only [M, turn]; ring
      _ = _ := by rw [hj, neg_one_mul]
  have hu : U2 (turn j f) = j ^ 3 * U2 f := by
    simp only [U2, turn]
    ring
  have hv : V (turn j f) (-j*p) (j*q) = V f p q := by
    calc
      _ = j ^ 4 * V f p q := by simp only [V, turn]; ring
      _ = _ := by rw [h4, one_mul]
  have hh : H (turn j f) (-j*p) (j*q) = H f p q := by
    calc
      _ = j ^ 4 * H f p q := by simp only [H, turn]; ring
      _ = _ := by rw [h4, one_mul]
  refine ⟨hd.trans h.dc, ?_, ?_, ?_, hv.trans h.value, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.heightC, ?_⟩
  · rw [hm, n_neg]
    exact h.ma
  · change N (-j * f.a) ^ 4 ≤ _
    rw [n_mul, n_neg, n_unit hj, one_mul]
    exact h.aa
  · rw [hu]
    exact dvd_mul_of_dvd_right h.even _
  · rw [hh]
    exact h.minH
  · rw [hh]
    exact h.cop
  · obtain ⟨r, s, hrs⟩ := h.prim
    refine ⟨j*r, -j*s, ?_⟩
    calc
      _ = -(j^2) * (r*p + s*q) := by ring
      _ = _ := by rw [hj, hrs, neg_neg, one_mul]
  · rw [n_mul, n_unit hj, one_mul]
    exact h.small
  · rw [n_mul, n_unit hj, one_mul]
    exact h.sharp
  · rw [hh]
    exact h.congruent
  · rw [hh]; exact h.height
  · refine Least.transfer h.minimal hd ?_ ?_ ?_ ?_
    · rw [hu, n_mul, pow_three', n_mul, n_mul, n_unit hj, one_mul, one_mul, one_mul]
    · change N (-j * f.a) = _
      rw [n_mul, n_neg, n_unit hj, one_mul]
    · rw [hm, n_neg]
    · intro r s hrs
      refine ⟨j*r, -j*s, ?_, ?_, ?_⟩
      · obtain ⟨u,v,huv⟩ := hrs
        refine ⟨-j*u, j*v, ?_⟩
        calc
          _ = -(j^2)*(u*r+v*s) := by ring
          _ = 1 := by rw [hj, huv, neg_neg, one_mul]
      · calc
          _ = -(j^2)*V (turn j f) r s := by rw [hj, neg_neg, one_mul]
          _ = _ := by simp only [V, turn]; ring
      · simp only [H, turn]; ring

private def shift (f : Form) (n : G) : Form :=
  ⟨f.a, f.b + f.a*n, f.d + 2*f.b*n + f.a*n^2,
    f.e + 3*f.d*n + 3*f.b*n^2 + f.a*n^3⟩

private theorem shift_disc (f : Form) (n : G) : Disc (shift f n) = Disc f := by
  simp only [Disc, shift]
  ring

private theorem shift_hit (c : G) (f : Form) (p q n : G)
    (h : Hit c f p q) : Hit c (shift f n) (p-n*q) q := by
  have hm : M (shift f n) = M f := by simp only [M, shift]; ring
  have hu : U2 (shift f n) = U2 f := by simp only [U2, shift]; ring
  have hv : V (shift f n) (p-n*q) q = V f p q := by simp only [V, shift]; ring
  have hh : H (shift f n) (p-n*q) q = H f p q := by simp only [H, shift]; ring
  refine ⟨(shift_disc f n).trans h.dc, ?_, h.aa, ?_, hv.trans h.value, ?_, ?_, ?_, h.small, h.sharp,
    by rw [hh]; exact h.congruent, by rw [hh]; exact h.height, h.heightC, ?_⟩
  · rw [hm]
    exact h.ma
  · rw [hu]
    exact h.even
  · rw [hh]
    exact h.minH
  · rw [hh]
    exact h.cop
  · obtain ⟨r, s, hrs⟩ := h.prim
    refine ⟨r, s+r*n, ?_⟩
    calc
      _ = r*p + s*q := by ring
      _ = _ := hrs
  · refine Least.transfer h.minimal (shift_disc f n) (congrArg N hu) rfl (congrArg N hm) ?_
    intro r s hrs
    refine ⟨r+n*s, s, ?_, ?_, ?_⟩
    · obtain ⟨u,v,huv⟩ := hrs
      refine ⟨u,v-u*n,?_⟩
      calc
        _ = u*r + v*s := by ring
        _ = _ := huv
    · simp only [V, shift]; ring
    · simp only [H, shift]; ring

private theorem regular_ne {z : G} (h : Reg z) : z ≠ 0 := by
  intro hz
  have := h.1
  rw [hz, Zsqrtd.re_zero] at this
  exact lt_irrefl _ this

private theorem at_zero (c : G) (f : Form) (p q : G) (hc : 2 ≤ N c)
    (h : Hit c f p q) (ha : f.a = 0) :
    ∃ (g : Form) (u v : G), Canon g ∧ Hit c g u v := by
  have hb : f.b ≠ 0 := by
    intro hzero
    have hdc := h.dc
    have hc0 : c ≠ 0 := by
      intro he
      simp [N, he] at hc
    have h4 : (4 : G) ≠ 0 := by norm_num
    have he : 4 * c = 0 := hdc.symm.trans (by simp [Disc, ha, hzero])
    exact mul_ne_zero h4 hc0 he
  let P : G → Prop := fun z => ∃ (g : Form) (u v : G),
    Hit c g u v ∧ g.a = 0 ∧ g.b = z
  have step : ∀ w j : G, P w → j ^ 2 = -1 → P (j*w) := by
    rintro w j ⟨g, u, v, hg, hga, hgb⟩ hj
    exact ⟨_, _, _, turn_hit c g u v j hj hg,
      by simp [turn, hga], by simp only [turn, hgb]⟩
  obtain ⟨z, ⟨g, u, v, hg, hga, hgb⟩, hz⟩ :=
    quadrant (P := P) hb ⟨f,p,q,h,ha,rfl⟩ step
  have hreg : Reg g.b := hgb.symm ▸ hz
  have h2 : 2 * g.b ≠ 0 := mul_ne_zero (by norm_num) (regular_ne hreg)
  obtain ⟨n, hn⟩ := representative g.d (2 * g.b) h2
  refine ⟨shift g n, u-n*v, v, Or.inr ⟨?_, ?_, ?_⟩, shift_hit c g u v n hg⟩
  · exact hga
  · simpa [shift, hga] using hreg
  · simpa [shift, hga] using hn

private def flip (f : Form) : Form := ⟨f.a,-f.b,f.d,-f.e⟩

private theorem signFix (c : G) (f : Form) (p q : G) (h : Hit c f p q) (ha : Reg f.a) :
    ∃ (g : Form) (u v : G), Hit c g u v ∧ Reg g.a ∧ front ((U2 g)*orient g.a) = true := by
  by_cases hf : front ((U2 f)*orient f.a) = true
  · exact ⟨f,p,q,h,ha,hf⟩
  have hd : Disc (flip f) = Disc f := by simp only [Disc,flip]; ring
  have hm : M (flip f) = M f := by simp only [M,flip]; ring
  have he : U2 (flip f) = -U2 f := by simp only [U2,flip]; ring
  have hv : V (flip f) p (-q) = V f p q := by simp only [V,flip]; ring
  have hh : H (flip f) p (-q) = H f p q := by simp only [H,flip]; ring
  refine ⟨flip f,p,-q,?_,ha,?_⟩
  · refine ⟨hd.trans h.dc, ?_, h.aa, ?_, hv.trans h.value, ?_, ?_, h.prim.neg_right, ?_, ?_, ?_, ?_, h.heightC, ?_⟩
    · rw [hm]; exact h.ma
    · rw [he]; exact dvd_neg.mpr h.even
    · rw [hh]; exact h.minH
    · rw [hh]; exact h.cop
    · rw [n_neg]; exact h.small
    · rw [n_neg]; exact h.sharp
    · rw [hh]; exact h.congruent
    · rw [hh]; exact h.height
    · refine Least.transfer h.minimal hd (by rw [he,n_neg]) rfl (congrArg N hm) ?_
      intro r s hrs
      refine ⟨r,-s,hrs.neg_right,?_,?_⟩
      · simp only [V,flip]; ring
      · simp only [H,flip]; ring
  · rw [he, show (flip f).a = f.a from rfl, neg_mul]
    simp only [front, decide_eq_true_eq, Zsqrtd.re_neg, Zsqrtd.im_neg] at hf ⊢
    omega

private theorem away_zero (c : G) (f : Form) (p q : G)
    (h : Hit c f p q) (ha : f.a ≠ 0) :
    ∃ (g : Form) (u v : G), Canon g ∧ Hit c g u v := by
  let P : G → Prop := fun z => ∃ (g : Form) (u v : G), Hit c g u v ∧ g.a = z
  have step : ∀ w j : G, P w → j ^ 2 = -1 → P (j*w) := by
    rintro w j ⟨g, u, v, hg, hga⟩ hj
    exact ⟨_, _, _, turn_hit c g u v (-j) (by rw [neg_sq, hj]) hg,
      by simp only [turn, neg_neg, hga]⟩
  obtain ⟨z, ⟨g, u, v, hg, hga⟩, hz⟩ :=
    quadrant (P := P) ha ⟨f,p,q,h,rfl⟩ step
  have hreg : Reg g.a := hga.symm ▸ hz
  obtain ⟨g, u, v, hg, hreg, hf⟩ := signFix c g u v hg hreg
  obtain ⟨n, hn⟩ := representative g.b g.a (regular_ne hreg)
  have hshift : U2 (shift g n) = U2 g := by simp only [U2,shift]; ring
  exact ⟨shift g n, u-n*v, v, Or.inl ⟨hreg, hn, by rw [hshift]; exact hf⟩, shift_hit c g u v n hg⟩

end NormForms

theorem normalize (c : G) (f : Form) (p q : G) (hc : 2 ≤ N c)
    (h : Hit c f p q) : ∃ (g : Form) (u v : G), Canon g ∧ Hit c g u v := by
  by_cases ha : f.a = 0
  · exact NormForms.at_zero c f p q hc h ha
  · exact NormForms.away_zero c f p q h ha

namespace NormForms

private theorem input_star (x y c : G) (h : Input x y c) :
    Input (star x) (star y) (star c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [n_star]
    exact h.hx
  · rw [n_star]
    exact h.hy
  · rw [n_star]
    exact h.hc
  · rw [n_star]
    exact h.bound
  · obtain ⟨r, s, he⟩ := h.cop
    refine ⟨star r, star s, ?_⟩
    simpa only [star_add, star_mul, star_one, mul_comm] using congrArg star he
  · simpa only [star_sub, star_pow] using congrArg star h.eqn
  · obtain ⟨z,hz,he⟩ := h.congruent
    refine ⟨star z, by rw [n_star]; exact hz, ?_⟩
    rcases he with he|he
    · exact Or.inl (by simpa only [star_add, star_pow] using congrArg star he)
    · exact Or.inr (by simpa only [star_add, star_neg, star_pow] using congrArg star he)
  · rw [← star_pow, ← star_pow, ← star_add, n_star]
    exact h.height
  · rw [n_star]; exact h.heightC

private theorem input_neg (x y c : G) (h : Input x y c) :
    Input (-x) (i*y) (-c) := by
  refine ⟨?_, ?_, ?_, ?_, h.cop.neg_neg, ?_, ?_, ?_, ?_⟩
  · rw [n_neg]
    exact h.hx
  · rw [n_mul, n_unit i_sq, one_mul]
    exact h.hy
  · rw [n_neg]
    exact h.hc
  · rw [n_neg]
    exact h.bound
  · rw [mul_pow, i_sq]
    calc
      _ = -(y^2-c^7) := by ring
      _ = _ := by rw [h.eqn]; ring
  · obtain ⟨z,hz,he⟩ := h.congruent
    refine ⟨z,hz,?_⟩
    rw [show (-x)^3+(-c)^7 = -(x^3+c^7) by ring]
    rcases he with he|he
    · exact Or.inr (congrArg Neg.neg he)
    · exact Or.inl (by rw [he, neg_neg])
  · rw [show (-x)^3+(-c)^7 = -(x^3+c^7) by ring, n_neg]
    exact h.height
  · rw [n_neg]; exact h.heightC

private theorem input_upper (x y c : G) (h : Input x y c) (hr : 0 ≤ c.re) :
    ∃ x y z : G, Input x y z ∧ 0 ≤ z.re ∧ 0 ≤ z.im := by
  by_cases hi : 0 ≤ c.im
  · exact ⟨x,y,c,h,hr,hi⟩
  · exact ⟨star x, star y, star c, input_star x y c h,
      by rw [Zsqrtd.re_star]; exact hr,
      by rw [Zsqrtd.im_star]; omega⟩

private theorem y_bound (b : G) (hB : N b ^ 4 < 2^129) :
    N (b ^ 2) < 2^65 := by
  by_contra! hy
  have hl : (2:ℕ)^129 ≤ N b ^ 4 := by
    calc
      (2:ℕ)^129 ≤ ((2:ℕ)^65)^2 := by decide
      _ ≤ N (b^2) ^ 2 := Nat.pow_le_pow_left hy 2
      _ = N b ^ 4 := by rw [sq b, n_mul]; ring
  exact hB.not_ge hl

end NormForms

theorem initial (a b c : G) (ha : 2 ≤ N a) (hb : 2 ≤ N b) (hc : 2 ≤ N c)
    (ac : IsCoprime a c) (hB : N b ^ 4 < 2^129) (hC : N c ^ 7 < 2^120)
    (cbound : N c ≤ 93000 ∧ 31238 < N c ∧ (2 ∣ N c → N c ≤ 47000 ∧ ¬ 4 ∣ N c)) (eqn : a^3+b^4 = c^7) :
    ∃ x y z : G, Input x y z ∧ 0 ≤ z.re ∧ 0 ≤ z.im := by
  have hnb : N (b^4) = (N b)^4 := by
    rw [show b^4 = (b*b)*(b*b) by ring, NormForms.n_mul, NormForms.n_mul]
    ring
  have h : Input (-a) (b^2) c := by
    refine ⟨?_, NormForms.y_bound b hB, hc, cbound, ac.neg_left, ?_, ?_, ?_, hC⟩
    · rw [NormForms.n_neg]
      exact ha
    · rw [← eqn]
      ring
    · refine ⟨b,hb,Or.inl ?_⟩
      rw [← eqn]
      ring
    · rw [show (-a)^3+c^7 = b^4 by rw [← eqn]; ring, hnb]
      exact hB
  by_cases hr : 0 ≤ c.re
  · exact NormForms.input_upper _ _ _ h hr
  · exact NormForms.input_upper _ _ _ (NormForms.input_neg _ _ _ h)
      (by rw [Zsqrtd.re_neg]; omega)

end GQ7H
