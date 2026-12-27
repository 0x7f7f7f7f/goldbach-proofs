import Conjectures.GaussianBeal.QuarticThirteen.CQExtra
import Conjectures.GaussianBeal.QuarticThirteen.CQFields

namespace QuarticOdd
variable {k0 : ℕ}

namespace TightForms

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def i : G := ⟨0, 1⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem i_sq : i ^ 2 = -1 := by
  rw [sq]
  apply Zsqrtd.ext <;> norm_num [i]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem n_mul (a b : G) : N (a * b) = N a * N b := by
  simp only [N, Zsqrtd.norm_mul, Int.natAbs_mul]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem n_neg (a : G) : N (-a) = N a := by
  simp only [N, Zsqrtd.norm_neg]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem n_star (a : G) : N (star a) = N a := by
  simp only [N, Zsqrtd.norm_conj]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem n_unit {j : G} (hj : j ^ 2 = -1) : N j = 1 := by
  apply Zsqrtd.norm_eq_one_iff.mpr
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-j, ?_⟩
  rw [mul_neg, ← sq, hj, neg_neg]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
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

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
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

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def turn (j : G) (f : Form) : Form :=
  ⟨-j * f.a, j * f.b, -j * f.d, j * f.e⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem turn_hit (c : G) (f : Form) (p q j : G)
    (hj : j ^ 2 = -1) (h : Tight k0 c f p q) :
    Tight k0 c (turn j f) (-j*p) (j*q) := by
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
  refine ⟨⟨hd.trans h.dc, ?_, ?_, ?_, hv.trans h.value, ?_, ?_, ?_, ?_⟩,?_,?_,?_,?_⟩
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
  · rw [hh]
    exact h.energy
  · rw [hh]
    exact h.fourth
  · rw [n_mul,n_unit hj,one_mul]
    exact h.slim
  · have v : N (j^3)=1 := by rw [show j^3=j*j*j by ring,n_mul,n_mul,n_unit hj]
    rw [hu,hm,n_mul,v,one_mul,n_neg]
    change Cost (N (-j*f.a)) _ _ _
    rw [n_mul,n_neg,n_unit hj,one_mul]
    exact h.cost

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def shift (f : Form) (n : G) : Form :=
  ⟨f.a, f.b + f.a*n, f.d + 2*f.b*n + f.a*n^2,
    f.e + 3*f.d*n + 3*f.b*n^2 + f.a*n^3⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem shift_disc (f : Form) (n : G) : Disc (shift f n) = Disc f := by
  simp only [Disc, shift]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem shift_hit (c : G) (f : Form) (p q n : G)
    (h : Tight k0 c f p q) : Tight k0 c (shift f n) (p-n*q) q := by
  have hm : M (shift f n) = M f := by simp only [M, shift]; ring
  have hu : U2 (shift f n) = U2 f := by simp only [U2, shift]; ring
  have hv : V (shift f n) (p-n*q) q = V f p q := by simp only [V, shift]; ring
  have hh : H (shift f n) (p-n*q) q = H f p q := by simp only [H, shift]; ring
  refine ⟨⟨(shift_disc f n).trans h.dc, ?_, h.aa, ?_, hv.trans h.value, ?_, ?_, ?_, h.small⟩,?_,?_,h.slim,?_⟩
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

  · rw [hh]
    exact h.energy
  · rw [hh]
    exact h.fourth
  · rw [hu,hm]
    exact h.cost

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem regular_ne {z : G} (h : Reg z) : z ≠ 0 := by
  intro hz
  have := h.1
  rw [hz, Zsqrtd.re_zero] at this
  exact lt_irrefl _ this

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem at_zero (c : G) (f : Form) (p q : G) (hc : 2 ≤ N c)
    (h : Tight k0 c f p q) (ha : f.a = 0) :
    ∃ (g : Form) (u v : G), Canon g ∧ Tight k0 c g u v := by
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
    Tight k0 c g u v ∧ g.a = 0 ∧ g.b = z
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

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem away_zero (c : G) (f : Form) (p q : G)
    (h : Tight k0 c f p q) (ha : f.a ≠ 0) :
    ∃ (g : Form) (u v : G), Canon g ∧ Tight k0 c g u v := by
  let P : G → Prop := fun z => ∃ (g : Form) (u v : G), Tight k0 c g u v ∧ g.a = z
  have step : ∀ w j : G, P w → j ^ 2 = -1 → P (j*w) := by
    rintro w j ⟨g, u, v, hg, hga⟩ hj
    exact ⟨_, _, _, turn_hit c g u v (-j) (by rw [neg_sq, hj]) hg,
      by simp only [turn, neg_neg, hga]⟩
  obtain ⟨z, ⟨g, u, v, hg, hga⟩, hz⟩ :=
    quadrant (P := P) ha ⟨f,p,q,h,rfl⟩ step
  have hreg : Reg g.a := hga.symm ▸ hz
  obtain ⟨n, hn⟩ := representative g.b g.a (regular_ne hreg)
  exact ⟨shift g n, u-n*v, v, Or.inl ⟨hreg, hn⟩, shift_hit c g u v n hg⟩

end TightForms

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem tight_normalize (c : G) (f : Form) (p q : G) (hc : 2 ≤ N c)
    (h : Tight k0 c f p q) : ∃ (g : Form) (u v : G), Canon g ∧ Tight k0 c g u v := by
  by_cases ha : f.a = 0
  · exact TightForms.at_zero c f p q hc h ha
  · exact TightForms.away_zero c f p q h ha

namespace TightForms

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def reflect (f : Form) : Form := ⟨f.a,-f.b,f.d,-f.e⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem reflection (c : G) (f : Form) (p q : G)
    (h : Tight k0 c f p q) : Tight k0 c (reflect f) p (-q) := by
  have hm : M (reflect f) = M f := by simp only [M,reflect];ring
  have hu : U2 (reflect f) = -U2 f := by simp only [U2,reflect];ring
  have hv : V (reflect f) p (-q) = V f p q := by simp only [V,reflect];ring
  have hh : H (reflect f) p (-q) = H f p q := by simp only [H,reflect];ring
  have hd : Disc (reflect f) = Disc f := by simp only [Disc,reflect];ring
  refine ⟨⟨hd.trans h.dc,?_,h.aa,?_,hv.trans h.value,?_,?_,h.prim.neg_right,?_⟩,?_,?_,?_,?_⟩
  · rw [hm];exact h.ma
  · rw [hu];exact dvd_neg.mpr h.even
  · rw [hh];exact h.minH
  · rw [hh];exact h.cop
  · rw [n_neg];exact h.small
  · rw [hh];exact h.energy
  · rw [hh];exact h.fourth
  · rw [n_neg];exact h.slim
  · rw [hu,hm,n_neg];exact h.cost

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem rightSide {c p q : G} {f : Form} (ha : Reg f.a) (h : Tight k0 c f p q) :
    ∃ g : Form, ∃ u v : G, Reg g.a ∧ Rep g.b g.a ∧ side (U2 g*orient g.a)=true ∧ Tight k0 c g u v := by
  have use (f : Form) (p q : G) (ha : Reg f.a) (h : Tight k0 c f p q)
      (hi : side (U2 f*orient f.a)=true) :
      ∃ g : Form, ∃ u v : G, Reg g.a ∧ Rep g.b g.a ∧ side (U2 g*orient g.a)=true ∧ Tight k0 c g u v := by
    obtain ⟨n,hn⟩ := representative f.b f.a (regular_ne ha)
    refine ⟨shift f n,_,_,ha,hn,?_,shift_hit c _ _ _ n h⟩
    have he : U2 (shift f n) = U2 f := by simp only [U2,shift];ring
    rw [he];exact hi
  by_cases hx : side (U2 f*orient f.a)=true
  · exact use f p q ha h hx
  refine use (reflect f) p (-q) ha (reflection _ _ _ _ h) ?_
  have he : U2 (reflect f) = -U2 f := by simp only [U2,reflect];ring
  rw [he,show (reflect f).a=f.a by rfl,neg_mul]
  simp only [side,decide_eq_true_eq,Zsqrtd.re_neg,Zsqrtd.im_neg] at hx ⊢
  omega
end TightForms
end QuarticOdd
