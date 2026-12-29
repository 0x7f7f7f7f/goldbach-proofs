import Conjectures.TriangleLogSaving.Hd03.WalkSetup

-- WalkFlat
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

namespace Frame
variable {Y X : ℕ} {z u : Frame Y X}

/-- In the zero case the first two edges and a divisor determine f,
provided the two coefficients at the repeated vertex are different. -/
def key (w : Frame Y X) := w.a*w.f + w.b*w.c - w.c*w.f

private theorem eqs (h : z.k = 0) : z.L*z.a = z.E ∧ z.L*z.b = z.G := by
  have ha := z.ka
  have hb := z.kb
  rw [h,zero_mul] at ha hb
  unfold Apart at ha hb
  omega

theorem ac_le (h : z.k = 0) : z.a ≤ z.c := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos z.he.pos z.hh.pos)
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans_eq (eqs h).1

private theorem flat_identity (h : z.k = 0) :
    z.h * (z.a*z.f + z.b*z.c) = z.h * (z.c*z.f) + z.d*z.a*z.f := by
  obtain ⟨ha,hb⟩ := eqs h
  apply Nat.eq_of_mul_eq_mul_left z.Lpos
  calc
    _ = z.h * ((z.L*z.a)*z.f + (z.L*z.b)*z.c) := by ring
    _ = (z.d*z.g + z.e*z.h)*z.h*z.c*z.f := by rw [ha,hb,E,G]; ring
    _ = (z.L + z.d*z.e)*z.h*z.c*z.f := by rw [z.Lsum]
    _ = z.L*(z.h*(z.c*z.f)) + z.d*(z.L*z.a)*z.f := by rw [ha,E]; ring
    _ = _ := by ring

theorem key_add (h : z.k = 0) : z.key + z.c*z.f = z.a*z.f + z.b*z.c := by
  have hle : z.c*z.f ≤ z.a*z.f + z.b*z.c := by
    apply Nat.le_of_mul_le_mul_left _ z.hh.pos
    rw [flat_identity h]
    exact Nat.le_add_right _ _
  exact Nat.sub_add_cancel hle

theorem key_product (h : z.k = 0) : z.key*z.h = z.d*z.a*z.f := by
  have h0 := flat_identity h
  rw [← key_add h, mul_add, add_comm, Nat.add_left_cancel_iff, mul_comm] at h0
  exact h0

theorem key_dvd (h : z.k = 0) : z.key ∣ z.d*z.a*(z.b*z.c) := by
  have ht (t : ℕ) : z.key ∣ z.d*z.a*(t*z.f) := by
    rw [mul_comm t, ← mul_assoc, ← key_product h]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  apply (Nat.dvd_add_iff_right (ht z.a)).mpr
  rw [← mul_add, ← key_add h, mul_add]
  exact dvd_add (dvd_mul_left _ _) (ht z.c)

theorem key_inj (hz : z.k = 0) (hu : u.k = 0) (hne : z.a ≠ z.c)
    (ha : z.a = u.a) (hb : z.b = u.b) (hc : z.c = u.c) (hk : z.key = u.key) :
    z.f = u.f := by
  have h1 := key_add hz
  have h2 := key_add hu
  rw [← ha, ← hb, ← hc, ← hk] at h2
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (lt_of_le_of_ne (ac_le hz) hne))
  rw [Nat.sub_mul, Nat.sub_mul]
  omega

end Frame

end HD03.Walk
end
end

-- WalkPaths
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

variable {α : Type} {P : α → Prop} {X Y : ℕ}

theorem factor_pairs (hd : DivSmall Y X) (a b : α → ℕ) (ha : ∀ z, P z → 0 < a z)
    (M : ℕ) (hpos : 0 < M) (hle : M ≤ (4*X)^4) (he : ∀ z, P z → a z*b z = M) :
    Few P (fun z => (a z,b z)) Y := by
  have h : Few P a Y := by
    refine ⟨M.divisors, hd M hle, fun z hz => Nat.mem_divisors.mpr ⟨?_, hpos.ne'⟩⟩
    rw [← he z hz]
    exact dvd_mul_right _ _
  refine h.determines fun z hz t ht heq => ?_
  have ht' := (he z hz).trans (he t ht).symm
  rw [heq] at ht' ⊢
  rw [Nat.eq_of_mul_eq_mul_left (ha t ht) ht']

def baseCost (Y X : ℕ) := (16*X^3 * (X^2*Y^6)) * (4*X * (4*X))

namespace Frame

variable {P : Frame Y X → Prop}

theorem nlimit (hx : 0 < X) (z : Frame Y X) : z.n ≤ (4*X)^4 :=
  z.hn.2.trans (div_range hx).2.1

theorem paths (t a b : Frame Y X → ℕ)
    (ht : ∀ z, Large Y X (t z)) (ha : ∀ z, Small Y X (a z)) (hb : ∀ z, Small Y X (b z)) :
    Few P (fun z => ((z.n,t z),(a z,b z))) (baseCost Y X) :=
  ((Few.rangePos (fun z _ => z.hn)).pair
    (Few.rangePos (fun z _ => ⟨(ht z).prime.pos, (ht z).hi⟩))).pair
    ((Few.rangePos (fun z _ => ⟨(ha z).pos,(ha z).hi⟩)).pair
      (Few.rangePos (fun z _ => ⟨(hb z).pos,(hb z).hi⟩)))

theorem count_repeat (hx : 0 < X) (hd : DivSmall Y X) :
    Few (fun z : Frame Y X => z.a = z.c) out (baseCost Y X * ((Y*Y)*Y)) := by
  refine (paths Frame.q Frame.b Frame.f (fun z => z.hq) (fun z => z.hb) (fun z => z.hf)).bind ?_
  intro x _
  let P (z : Frame Y X) := z.a = z.c ∧ ((z.n,z.q),(z.b,z.f)) = ((x.n,x.q),(x.b,x.f))
  have ap (z : Frame Y X) (hz : P z) : z.a*z.p = x.a*x.p := by
    obtain ⟨_, hh⟩ := hz
    simp only [Prod.mk.injEq] at hh
    have ht := z.ab
    rw [hh.1.1, hh.1.2, hh.2.1, ← x.ab] at ht
    exact Nat.add_right_cancel ht
  have er (z : Frame Y X) (hz : P z) : z.e*z.r = x.e*x.r := by
    obtain ⟨_, hh⟩ := hz
    simp only [Prod.mk.injEq] at hh
    have ht := z.ef
    rw [hh.1.1, hh.1.2, hh.2.2, ← x.ef] at ht
    exact Nat.add_right_cancel ht
  have ds (z : Frame Y X) (hz : P z) : z.d*z.s = x.b*x.q := by
    have hap := ap z hz
    obtain ⟨ha, hh⟩ := hz
    simp only [Prod.mk.injEq] at hh
    have ht := z.cd
    rw [← ha, hap, hh.1.1, ← x.ab] at ht
    exact Nat.add_left_cancel ht
  have h1 := factor_pairs hd Frame.a Frame.p (fun z _ => z.ha.pos)
    _ (Nat.mul_pos x.ha.pos x.hp.prime.pos)
    ((Nat.le_add_right _ _).trans (x.ab.le.trans (x.nlimit hx))) ap
  have h2 := factor_pairs hd Frame.e Frame.r (fun z _ => z.he.pos)
    _ (Nat.mul_pos x.he.pos x.hr.prime.pos)
    ((Nat.le_add_right _ _).trans (x.ef.le.trans (x.nlimit hx))) er
  have h3 := factor_pairs hd Frame.d Frame.s (fun z _ => z.hd.pos)
    _ (Nat.mul_pos x.hb.pos x.hq.prime.pos)
    ((Nat.le_add_left _ _).trans (x.ab.le.trans (x.nlimit hx))) ds
  refine ((h1.pair h2).pair h3).determines ?_
  intro z hz u hu he
  have h := hz.2.trans hu.2.symm
  simp only [Prod.mk.injEq] at h he
  rw [out, out, h.1.1, h.1.2, he.1.1.2, he.1.2.2, he.2.2]

def anchor (z : Frame Y X) := ((z.n,z.p),(z.a,z.c))

def wings (z : Frame Y X) := ((z.b,z.q),(z.d,z.s))

theorem count_wings (hx : 0 < X) (hd : DivSmall Y X) (x : Frame Y X)
    (h : ∀ z, P z → z.anchor = x.anchor) : Few P wings (Y*Y) := by
  have bq (z : Frame Y X) (hz : P z) : z.b*z.q = x.b*x.q := by
    have hh := h z hz
    simp only [anchor, Prod.mk.injEq] at hh
    have ht := z.ab
    rw [hh.1.1, hh.1.2, hh.2.1, ← x.ab] at ht
    exact Nat.add_left_cancel ht
  have ds (z : Frame Y X) (hz : P z) : z.d*z.s = x.d*x.s := by
    have hh := h z hz
    simp only [anchor, Prod.mk.injEq] at hh
    have ht := z.cd
    rw [hh.1.1, hh.1.2, hh.2.2, ← x.cd] at ht
    exact Nat.add_left_cancel ht
  have h1 := factor_pairs hd Frame.b Frame.q (fun z _ => z.hb.pos)
    _ (Nat.mul_pos x.hb.pos x.hq.prime.pos)
    ((Nat.le_add_left _ _).trans (x.ab.le.trans (x.nlimit hx))) bq
  have h2 := factor_pairs hd Frame.d Frame.s (fun z _ => z.hd.pos)
    _ (Nat.mul_pos x.hd.pos x.hs.prime.pos)
    ((Nat.le_add_left _ _).trans (x.cd.le.trans (x.nlimit hx))) ds
  exact h1.pair h2

end Frame

end HD03.Walk
end
end

-- WalkCongr
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

variable {α : Type} {P : α → Prop} {L k v T : ℕ}

private theorem one_class (p : α → ℕ) (hL : 0 < L)
    (hsize : ∀ x, P x → p x ≤ L*T)
    (h : ∀ x, P x → ∀ y, P y → k*p x ≡ k*p y [MOD L]) :
    Few P p (Nat.gcd L k * T + 1) := by
  let r := Nat.gcd L k
  let m := L / r
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ hL
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hL (Nat.gcd_dvd_left _ _)) hr
  have hs : Few P (fun x => p x / m) (r*T+1) := by
    apply Few.rangeZero
    intro x hx
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      _ ≤ p x := Nat.div_mul_le_self _ _
      _ ≤ L*T := hsize x hx
      _ = m*r*T := by rw [show m*r = L from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      _ = _ := by ring
  exact hs.determines fun x hx y hy he =>
    Nat.ext_div_modEq he ((h x hx y hy).cancel_left_div_gcd hL)

/-- Each sign of the absolute difference gives a single residue class. -/
theorem apart_count (p : α → ℕ) (hL : 0 < L) (hT : 0 < T)
    (hsize : ∀ x, P x → p x ≤ L*T)
    (h : ∀ x, P x → ∃ a, Apart (L*a) v (k*p x)) :
    Few P p (4 * (Nat.gcd L k * T)) := by
  let A (x : α) := P x ∧ ∃ a, L*a + k*p x = v
  let B (x : α) := P x ∧ ∃ a, v + k*p x = L*a
  have ha (x : α) (hx : A x) : k*p x ≡ v [MOD L] := by
    obtain ⟨_,a,he⟩ := hx
    rw [← he]
    exact Nat.ModEq.modulus_mul_add.symm
  have hb (x : α) (hx : B x) : v + k*p x ≡ 0 [MOD L] := by
    obtain ⟨_,a,he⟩ := hx
    rw [he]
    exact (dvd_mul_right _ _).modEq_zero_nat
  have aa : Few A p (Nat.gcd L k * T + 1) := one_class p hL
    (fun x hx => hsize x hx.1) (fun x hx y hy => (ha x hx).trans (ha y hy).symm)
  have bb : Few B p (Nat.gcd L k * T + 1) := one_class p hL
    (fun x hx => hsize x hx.1) (fun x hx y hy =>
      Nat.ModEq.add_left_cancel' v ((hb x hx).trans (hb y hy).symm))
  refine ((aa.union bb).restrict ?_).mono ?_
  · intro x hx
    obtain ⟨a, hav | hav⟩ := h x hx
    · exact Or.inl ⟨hx,a,hav⟩
    · exact Or.inr ⟨hx,a,hav⟩
  · have := Nat.mul_pos (Nat.gcd_pos_of_pos_left k hL) hT
    omega

/-- Three positive factors with a given product are specified by two divisors. -/
theorem triple_count {X Y r : ℕ} (hx : 0 < X) (hd : DivSmall Y X)
    (a b c : α → ℕ) (ha : ∀ x, P x → 0 < a x) (hb : ∀ x, P x → 0 < b x)
    (hc : ∀ x, P x → 0 < c x) (hs : ∀ x, P x → a x*b x*c x ≤ 64*X^3)
    (hr : ∀ x, P x → r ∣ a x*b x*c x) :
    Few P (fun x => (a x,b x,c x)) ((64*X^3/r)*(Y*Y)) := by
  let F (x : α) := a x*b x*c x
  have hp (x : α) (hx' : P x) : 0 < F x := Nat.mul_pos (Nat.mul_pos (ha x hx')
    (hb x hx')) (hc x hx')
  have hf : Few P F (64*X^3/r) := by
    have hu : Few P (fun x => F x/r) (64*X^3/r) := by
      apply Few.rangePos
      intro x hx'
      exact ⟨Nat.div_pos (Nat.le_of_dvd (hp x hx') (hr x hx'))
        (Nat.pos_of_dvd_of_pos (hr x hx') (hp x hx')), Nat.div_le_div_right (hs x hx')⟩
    refine hu.determines fun x hx' y hy' he => ?_
    exact (Nat.div_mul_cancel (hr x hx')).symm.trans
      ((congrArg (· * r) he).trans (Nat.div_mul_cancel (hr y hy')))
  refine hf.bind ?_
  intro x hx'
  let Q (y : α) := P y ∧ F y = F x
  have hsz := hd _ ((hs x hx').trans (div_range hx).2.2)
  have h1 : Few Q a Y := by
    refine ⟨(F x).divisors, hsz, fun y hy => Nat.mem_divisors.mpr ⟨?_, (hp x hx').ne'⟩⟩
    rw [← hy.2]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h2 : Few Q b Y := by
    refine ⟨(F x).divisors, hsz, fun y hy => Nat.mem_divisors.mpr ⟨?_, (hp x hx').ne'⟩⟩
    rw [← hy.2]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine (h1.pair h2).determines fun y hy z hz he => ?_
  obtain ⟨hya,hyb⟩ := Prod.mk.inj he
  have hv : a y*b y*c y = a z*b z*c z := hy.2.trans hz.2.symm
  rw [hya,hyb] at hv ⊢
  rw [Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (ha z hz.1) (hb z hz.1)) hv]

end HD03.Walk
end
end

-- WalkPositive
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

namespace Frame
variable {Y X : ℕ} {u z : Frame Y X}

def shape (x : Frame Y X) := ((x.e,x.h,x.c),(x.d,x.g,x.f))

private theorem shape_info (he : z.shape = u.shape) :
    z.L = u.L ∧ z.E = u.E ∧ z.G = u.G ∧ z.c = u.c ∧ z.d = u.d ∧ z.e = u.e ∧ z.f = u.f := by
  simp only [shape, Prod.mk.injEq] at he
  obtain ⟨⟨h1,h2,h3⟩,h4,h5,h6⟩ := he
  simp only [L, E, G, h1, h2, h3, h4, h5, h6, and_self]

private theorem determine (he : z.shape = u.shape) (hp : z.p = u.p) (hq : z.q = u.q) :
    z.out = u.out := by
  obtain ⟨hl,hE,hG,hc,hd,h1,h2⟩ := shape_info he
  have hn := z.identity
  rw [hl, hE, hG, hp, hq, ← u.identity] at hn
  have hn' := Nat.eq_of_mul_eq_mul_left u.Lpos hn
  have hr := z.ef
  have hs := z.cd
  rw [h1, h2, hq, hn', ← u.ef] at hr
  rw [hc, hd, hp, hn', ← u.cd] at hs
  have hr' := Nat.eq_of_mul_eq_mul_left u.he.pos (Nat.add_right_cancel hr)
  have hs' := Nat.eq_of_mul_eq_mul_left u.hd.pos (Nat.add_left_cancel hs)
  rw [out, out, hp, hq, hr', hs', hn']

private theorem count_vertices {P : Frame Y X → Prop} (hy : 0 < Y)
    (x : Frame Y X) (h : ∀ z, P z → z.shape = x.shape ∧ z.k = x.k) :
    Few P out ((4 * (x.common * Y^20))^2) := by
  have hp : Few P Frame.p (4 * (x.common * Y^20)) := by
    refine apart_count (L := x.L) (k := x.k) (v := x.G) _ x.Lpos (by positivity)
      (fun z _ => z.hp.hi.trans x.vertex_bound) ?_
    intro z hz
    obtain ⟨he,hk⟩ := h z hz
    obtain ⟨hl,_,hg,_⟩ := shape_info he
    exact ⟨z.b, by rw [← hl, ← hg, ← hk]; exact z.kb⟩
  have hq : Few P Frame.q (4 * (x.common * Y^20)) := by
    refine apart_count (L := x.L) (k := x.k) (v := x.E) _ x.Lpos (by positivity)
      (fun z _ => z.hq.hi.trans x.vertex_bound) ?_
    intro z hz
    obtain ⟨he,hk⟩ := h z hz
    obtain ⟨hl,hE,_⟩ := shape_info he
    exact ⟨z.a, by rw [← hl, ← hE, ← hk]; exact z.ka⟩
  rw [pow_two]
  refine (hp.pair hq).determines fun y hy' z hz' he => ?_
  exact determine ((h y hy').1.trans (h z hz').1.symm) (Prod.mk.inj he).1 (Prod.mk.inj he).2

private theorem count_shape {P : Frame Y X → Prop} (hx : 0 < X) (hd : DivSmall Y X)
    (x : Frame Y X) (h : ∀ z, P z → z.common = x.common) :
    Few P shape (((64*X^3/x.common)*(Y*Y))^2) := by
  rw [pow_two]
  exact (triple_count hx hd Frame.e Frame.h Frame.c (fun z _ => z.he.pos)
    (fun z _ => z.hh.pos) (fun z _ => z.hc.pos) (fun z _ => z.hiE)
    (fun z hz => by rw [← h z hz]; exact z.dvdE)).pair
    (triple_count hx hd Frame.d Frame.g Frame.f (fun z _ => z.hd.pos)
      (fun z _ => z.hg.pos) (fun z _ => z.hf.pos) (fun z _ => z.hiG)
      (fun z hz => by rw [← h z hz]; exact z.dvdG))

private theorem cancel_common (r : ℕ) :
    ((64*X^3/r)*(Y*Y))^2 * (4*(r*Y^20))^2 ≤ (64*X^3*(Y*Y)*(4*Y^20))^2 := by
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  calc
    _ = ((64*X^3/r)*r)*(Y*Y)*(4*Y^20) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))

/-- Fixing k and its common divisor with L costs one divisor bound.
The spacings of the two vertex classes offset the two product restrictions. -/
theorem count_positive (hx : 0 < X) (hy : 0 < Y) (hd : DivSmall Y X) :
    Few (fun z : Frame Y X => 0 < z.k) out
      (192*X * (Y * (64*X^3*(Y*Y)*(4*Y^20))^2)) := by
  have hk : Few (fun z : Frame Y X => 0 < z.k) k (192*X) :=
    Few.rangePos fun z hz => ⟨hz, z.hiK hx⟩
  refine hk.bind ?_
  intro u hu
  have hg : Few (fun z : Frame Y X => 0 < z.k ∧ z.k = u.k) common Y := by
    refine ⟨u.k.divisors, hd _ ((u.hiK hx).trans (div_range hx).1), ?_⟩
    exact fun z hz => Nat.mem_divisors.mpr ⟨hz.2 ▸ z.common_dvd, hu.ne'⟩
  refine hg.bind ?_
  intro x _
  refine (Few.mono ?_ (cancel_common x.common))
  refine (count_shape hx hd x (fun _ h => h.2)).bind ?_
  intro y hy'
  rw [← hy'.2]
  exact count_vertices hy y (fun z hz => ⟨hz.2,hz.1.1.2.trans hy'.1.2.symm⟩)

end Frame

end HD03.Walk
end
end
