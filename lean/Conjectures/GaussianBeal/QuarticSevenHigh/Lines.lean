import Conjectures.GaussianBeal.QuarticSevenHigh.FiniteDefs

namespace GQ7H.Lines

/-- A common divisor obstruction, a single line, or the lines above 3. -/
inductive Cert where
  | dead (d : G)
  | single (w : Ray) (i : G)
  | triple (ws : List (Ray × G))

private def tripleRay (w : Ray) : Ray := ⟨3*w.r, 3*w.s⟩

def rays : Cert → List Ray
  | .dead _ => []
  | .single w _ => [w]
  | .triple ws => ws.map fun a => tripleRay a.1

private def divides (d x : G) : Bool :=
  let y := x * star d
  let u : G := ⟨y.re / d.norm, y.im / d.norm⟩
  decide (x = d * u)

private theorem divides_ok {d x : G} (h : divides d x = true) : d ∣ x := by
  refine ⟨⟨(x * star d).re / d.norm, (x * star d).im / d.norm⟩, ?_⟩
  exact of_decide_eq_true h

private def sm (n : ℕ) (x : G) : Bool :=
  decide ((n : ℤ) ∣ x.re ∧ (n : ℤ) ∣ x.im)

private theorem sm_ok (n : ℕ) (x : G) : sm n x = true ↔ (n : G) ∣ x := by
  rw [sm, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨⟨u,v⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [hu,hv]
  · rintro ⟨z,rfl⟩
    constructor
    · exact ⟨z.re, by simp⟩
    · exact ⟨z.im, by simp⟩

private def residues : List G :=
  [⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨2,0⟩,⟨2,1⟩,⟨2,2⟩]

private def covers (f : Form) (ws : List (Ray × G)) (x y : G) : Bool :=
  !sm 9 (V f x y) || sm 3 (H f x y) ||
    ws.any fun a => sm 3 (x*a.1.s - y*a.1.r)

theorem norm_cop {c x : G} (h : Nat.gcd (N x) (N c) = 1) : IsCoprime x c := by
  have ht := Nat.gcd_eq_gcd_ab (N x) (N c)
  rw [h, Nat.cast_one] at ht
  have hx : (N x : ℤ) = x.norm := GaussianInt.abs_natCast_norm x
  have hc : (N c : ℤ) = c.norm := GaussianInt.abs_natCast_norm c
  rw [hx,hc] at ht
  have hh := congrArg (fun u : ℤ => (u : G)) ht
  rw [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_mul,
    Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_eq_mul_conj] at hh
  refine ⟨(Nat.gcdA (N x) (N c) : G)*star x,(Nat.gcdB (N x) (N c) : G)*star c,?_⟩
  linear_combination -hh

private def invertible (c x i : G) : Bool :=
  if i = 0 then decide (Nat.gcd (N x) (N c) = 1) else divides c (1-i*x)

def check (c : G) (f : Form) : Cert → Bool
  | .dead d =>
      decide (N d ≠ 1) && divides d c && divides d (M f) &&
        divides d (f.b*f.d-f.a*f.e) && divides d (f.d^2-f.b*f.e)
  | .single w i =>
      divides (c^3) (V f w.r w.s) &&
        invertible c (3*H f w.r w.s) i
  | .triple ws =>
      sm 3 c && (ws.all fun a =>
        divides (c^3) (V f a.1.r a.1.s) &&
        invertible c (H f a.1.r a.1.s) a.2) &&
        residues.all fun x => residues.all fun y => covers f ws x y

private theorem cop {c x i : G} (h : invertible c x i = true) :
    IsCoprime x c := by
  unfold invertible at h
  split at h
  · exact norm_cop (of_decide_eq_true h)
  obtain ⟨k,hk⟩ := divides_ok h
  exact ⟨i, k, by rw [mul_comm k, ← hk]; ring⟩

theorem cross (f : Form) (p q r s : G) :
    (p*s-q*r)*(Disc f*(p*s-q*r)^2 + 3*H f p q*H f r s) =
      J f p q * V f r s - J f r s * V f p q := by
  unfold J Disc V H
  ring

private theorem liftDiv {c p q r s : G} {f : Form} (h : Hit c f p q)
    (hV : c^3 ∣ V f r s) :
    c^3 ∣ (p*s-q*r)*(4*c*(p*s-q*r)^2 + 3*H f p q*H f r s) := by
  rw [← h.dc, cross, h.value]
  exact dvd_sub (dvd_mul_of_dvd_right hV _) (dvd_mul_of_dvd_right (dvd_neg.mpr dvd_rfl) _)

private theorem single_ok {c p q : G} {f : Form} {w : Ray} {i : G}
    (h : Hit c f p q) (hv : divides (c^3) (V f w.r w.s) = true)
    (hi : invertible c (3*H f w.r w.s) i = true) : OnRay c p q w := by
  have k := ((cop hi).mul_left h.cop).mul_add_left_left (4*(p*w.s-q*w.r)^2)
  have hk : IsCoprime (c^3)
      (4*c*(p*w.s-q*w.r)^2 + 3*H f p q*H f w.r w.s) := by
    rw [show 4*c*(p*w.s-q*w.r)^2 + 3*H f p q*H f w.r w.s =
        c*(4*(p*w.s-q*w.r)^2) + 3*H f w.r w.s*H f p q by ring]
    exact k.symm.pow_left
  exact hk.dvd_of_dvd_mul_right (liftDiv h (divides_ok hv))

private theorem triple_ok {c p q : G} {f : Form} {w : Ray} {i : G}
    (h : Hit c f p q) (hv : divides (c^3) (V f w.r w.s) = true)
    (hi : invertible c (H f w.r w.s) i = true)
    (hd : (3:G) ∣ p*w.s - q*w.r) : OnRay c p q (tripleRay w) := by
  obtain ⟨d,he⟩ := hd
  have k := (h.cop.mul_left (cop hi)).mul_add_left_left (12*d^2)
  have hdiv := liftDiv h (divides_ok hv)
  rw [he, show 3*d*(4*c*(3*d)^2 + 3*H f p q*H f w.r w.s) =
        (3*(3*d))*(c*(12*d^2) + H f p q*H f w.r w.s) by ring] at hdiv
  change c^3 ∣ p*(3*w.s)-q*(3*w.r)
  rw [show p*(3*w.s)-q*(3*w.r) = 3*(p*w.s-q*w.r) by ring, he]
  exact (show IsCoprime (c^3) _ from k.symm.pow_left).dvd_of_dvd_mul_right hdiv

private theorem reduce (p : G) : ∃ x ∈ residues, ∃ u : G, p = x + 3*u := by
  refine ⟨⟨p.re % 3, p.im % 3⟩, ?_, ⟨p.re / 3, p.im / 3⟩, ?_⟩
  · have hr : p.re % 3 = 0 ∨ p.re % 3 = 1 ∨ p.re % 3 = 2 := by omega
    have hi : p.im % 3 = 0 ∨ p.im % 3 = 1 ∨ p.im % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> rcases hi with hi | hi | hi <;>
      rw [hr, hi] <;> decide
  · apply Zsqrtd.ext <;> simp <;> omega

private theorem cubic_step (f : Form) (x y u v : G) :
    (9:G) ∣ V f (x+3*u) (y+3*v) - V f x y := by
  refine ⟨f.a*(u*x^2 + 3*u^2*x + 3*u^3) +
    f.b*(x^2*v + 2*x*u*y + 6*x*u*v + 3*u^2*y + 9*u^2*v) +
    f.d*(y^2*u + 2*y*v*x + 6*y*v*u + 3*v^2*x + 9*v^2*u) +
    f.e*(v*y^2 + 3*v^2*y + 3*v^3), ?_⟩
  unfold V
  ring

private theorem hessian_step (f : Form) (x y u v : G) :
    (3:G) ∣ H f (x+3*u) (y+3*v) - H f x y := by
  refine ⟨(f.b^2-f.a*f.d)*(2*x*u+3*u^2) +
    (f.b*f.d-f.a*f.e)*(x*v+y*u+3*u*v) +
    (f.d^2-f.b*f.e)*(2*y*v+3*v^2), ?_⟩
  unfold H
  ring

private theorem exists_line {c p q : G} {f : Form} (h : Hit c f p q)
    (hc : (3:G) ∣ c) (ws : List (Ray × G))
    (hall : (residues.all fun x => residues.all fun y => covers f ws x y) = true) :
    ∃ a ∈ ws, (3:G) ∣ p*a.1.s-q*a.1.r := by
  obtain ⟨x,hx,u,rfl⟩ := reduce p
  obtain ⟨y,hy,v,rfl⟩ := reduce q
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hall x hx) y hy
  have h9 : (9:G) ∣ V f (x+3*u) (y+3*v) := by
    rw [h.value]
    apply dvd_neg.mpr
    obtain ⟨t,ht'⟩ := hc
    exact ⟨t^3 * 3, by rw [ht']; ring⟩
  have hv : sm 9 (V f x y) = true := by
    apply (sm_ok _ _).mpr
    have hsub := dvd_sub h9 (cubic_step f x y u v)
    rw [show V f (x+3*u) (y+3*v) - (V f (x+3*u) (y+3*v) - V f x y) = V f x y by ring] at hsub
    exact hsub
  have hn : sm 3 (H f x y) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have hh := dvd_add (hessian_step f x y u v) ((sm_ok _ _).mp he)
    rw [sub_add_cancel] at hh
    have hu : IsUnit (3:G) := h.cop.isUnit_of_dvd' hh hc
    have hu' := Zsqrtd.norm_eq_one_iff.mpr hu
    exact (by decide : (3:G).norm.natAbs ≠ 1) hu'
  unfold covers at ht
  rw [hv, hn] at ht
  change (ws.any fun a => sm 3 (x*a.1.s-y*a.1.r)) = true at ht
  obtain ⟨a,ha,hδ⟩ := List.any_eq_true.mp ht
  refine ⟨a,ha,?_⟩
  rw [show (x+3*u)*a.1.s-(y+3*v)*a.1.r =
    x*a.1.s-y*a.1.r + 3*(u*a.1.s-v*a.1.r) by ring]
  exact dvd_add ((sm_ok _ _).mp hδ) (dvd_mul_right _ _)

theorem sound (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (z : Cert) (hz : check c f z = true) :
    ∃ w ∈ rays z, OnRay c p q w := by
  cases z with
  | dead d =>
    simp only [check, Bool.and_eq_true] at hz
    obtain ⟨⟨⟨⟨hu,hc⟩,hm⟩,hb⟩,he⟩ := hz
    have hd : d ∣ H f p q := by
      unfold H
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_left (divides_ok hm) _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (divides_ok hb) _) _))
        (dvd_mul_of_dvd_left (divides_ok he) _)
    exact False.elim ((of_decide_eq_true hu)
      (Zsqrtd.norm_eq_one_iff.mpr (h.cop.isUnit_of_dvd' hd (divides_ok hc))))
  | single w i =>
    simp only [check, Bool.and_eq_true] at hz
    obtain ⟨hv,hi⟩ := hz
    exact ⟨w, List.mem_singleton_self _, single_ok h hv hi⟩
  | triple ws =>
    simp only [check, Bool.and_eq_true] at hz
    obtain ⟨⟨hc,hvalid⟩,hall⟩ := hz
    obtain ⟨a,ha,hδ⟩ := exists_line h ((sm_ok _ _).mp hc) ws hall
    have hcheck := List.all_eq_true.mp hvalid a ha
    rw [Bool.and_eq_true] at hcheck
    exact ⟨tripleRay a.1, List.mem_map.mpr ⟨a, ha, rfl⟩,
      triple_ok h hcheck.1 hcheck.2 hδ⟩

end GQ7H.Lines
