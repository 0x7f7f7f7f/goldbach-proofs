import Conjectures.GaussianBeal.KleinFull.Packed
import Conjectures.GaussianBeal.KleinFull.Normalize
import Conjectures.GaussianBeal.KleinFull.Support
import Conjectures.GaussianBeal.KleinFull.Grid
import Mathlib.Tactic.LinearCombination

/- Polynomial evaluation in the bounded Gaussian representation from
   the cubic sieve. The second projection is an exact Gaussian integer,
   including on the overflow path. -/
open OAI.NumberTheory.Beal.Edwards
namespace GKlein.Ed.Decimal

open GKlein.Cub.Rapid (E e emit size mul sub fastN dvs)

private def nt (k : ℕ) : E := ⟨k,k,k,by
  constructor
  · simp
  · exact ⟨0,by simp⟩⟩

private lemma powers (a : E) (n : ℕ) :
    Cub.Rapid.Valid (a.k^n) (a.m^n) (a.z^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,pow_zero]
    constructor
    · simp
    · exact ⟨0,by simp⟩
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact (mul ⟨_,_,_,ih⟩ a).valid

scoped instance : Zero E := ⟨e 0⟩
scoped instance : Add E := ⟨GKlein.Cub.Rapid.add⟩
scoped instance : Sub E := ⟨sub⟩
scoped instance : Neg E := ⟨fun a => sub (e 0) a⟩
scoped instance : Mul E := ⟨mul⟩
scoped instance : Pow E ℕ := ⟨fun a n => ⟨a.k^n,a.m^n,a.z^n,powers a n⟩⟩
scoped instance : SMul ℕ E := ⟨fun n a => mul (nt n) a⟩

lemma exact_ops : Preserves E.z := by
  refine ⟨rfl,fun _ _ => rfl,?_,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  · intro a
    exact zero_sub _
  · intro n a
    exact (nsmul_eq_mul n a.z).symm

def shifted (x y z d : G) : Form E :=
  (chartZ (e y) (e (-x)) (e (-z))).shear (e d)

lemma shifted_eq (x y z d : G) :
    (shifted x y z d).map E.z = (chartZ y (-x) (-z)).shear d := by
  rw [shifted,exact_ops.shear,exact_ops.map_chartZ]
  rfl

private def inner (m n : E)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : E) : E :=
  m^10 * c0 + n * (m^9 * c1 + n * (m^8 * c2 + n * (m^7 * c3 + n * (m^6 * c4 + n * (m^5 * c5 + n *
    (m^4 * c6 + n * (m^3 * c7 + n * (m^2 * c8 + n * (m^1 * c9 + n * c10)))))))))

def pair
    (v : Form E) (m : E) (n : E) : E × E :=
  let a := inner m n v.a0 ((10 : ℕ) • v.a1) ((45 : ℕ) • v.a2) ((120 : ℕ) • v.a3) ((210 : ℕ) • v.a4) ((252 : ℕ) • v.a5) ((30 : ℕ) •
    v.a6) ((120 : ℕ) • v.a7) ((45 : ℕ) • v.a8) ((10 : ℕ) • v.a9) v.a10
  let b := inner m n v.a1 ((10 : ℕ) • v.a2) ((45 : ℕ) • v.a3) ((120 : ℕ) • v.a4) ((210 : ℕ) • v.a5) ((36 : ℕ) • v.a6) ((210 : ℕ) •
    v.a7) ((120 : ℕ) • v.a8) ((45 : ℕ) • v.a9) ((10 : ℕ) • v.a10) v.a11
  let c := inner m n v.a2 ((10 : ℕ) • v.a3) ((45 : ℕ) • v.a4) ((120 : ℕ) • v.a5) ((30 : ℕ) • v.a6) ((252 : ℕ) • v.a7) ((210 : ℕ) •
    v.a8) ((120 : ℕ) • v.a9) ((45 : ℕ) • v.a10) ((10 : ℕ) • v.a11) v.a12
  (m^2 * a + n * ((2 : ℕ) • (m * b)) + n * (n * c), a * c - b^2)

set_option maxHeartbeats 1200000 in
lemma pair_eq (v : Form G) (m n : G) :
    ((pair (v.map e) (e m) (e n)).1.z,(pair (v.map e) (e m) (e n)).2.z) =
      Ed.eval v m n := by
  simp only [pair,inner,Form.map,exact_ops.add,exact_ops.mul,exact_ops.sub,exact_ops.pow,
    exact_ops.smul,Ed.eval,Ed.hor10,show ∀ x, (e x).z=x from fun _ => rfl]

def value (v : Form G) (m n : G) : G × G :=
  let u := pair (v.map e) (e m) (e n)
  (emit u.1,emit u.2)

lemma value_eq (v : Form G) (m n : G) : value v m n = Ed.eval v m n := by
  simp only [value,Cub.Rapid.emit_eq,pair_eq]

end GKlein.Ed.Decimal

/- Recover an integral dodecic from its short column. Modulo each successive
   divisor of z the second, third and fourth slots have to be integral. The
   last two slots provide further necessary tests for the surviving lifts.
   All retained representatives undergo the full lattice test.
   A shear of the other column takes its first coefficient to the selected
   representative and changes the first lattice coordinate accordingly. -/
open OAI.NumberTheory.Beal.Edwards
namespace GKlein.Ed.RecoverZ
open GKlein.Cub (N dy rt lf quot divides divides_iff cop cop_ok)
open scoped GKlein.Ed.Decimal
open GKlein.Cub.Rapid (E e emit size dvs dvs_eq fastN)

private def near (x z : G) : G :=
  let w := x * star z
  ⟨(2*w.re+z.norm)/(2*z.norm), (2*w.im+z.norm)/(2*z.norm)⟩

def center (x z : G) : G := x - z * near x z

private lemma center_ok (x z : G) : z ∣ x - center x z := by
  rw [center, sub_sub_cancel]
  exact dvd_mul_right _ _

private def residues (z : G) : List G :=
  ((Cub.Grid.circle (N z)).map fun u => center u z).eraseDups

private lemma covered (x : G) {z : G} (hz : z ≠ 0) :
    ∃ u ∈ residues z, z ∣ x-u := by
  let b := x % z
  have h : b ∈ Cub.Grid.circle (N z) :=
    Cub.Grid.inCircle _ _ (GaussianInt.natAbs_norm_mod_lt x hz).le
  refine ⟨center b z,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨b,h,rfl⟩),?_⟩
  rw [show x-center b z = (x-b)+(b-center b z) by ring]
  refine dvd_add ?_ (center_ok _ _)
  rw [show b=x-z*(x / z) from GaussianInt.mod_def _ _,sub_sub_cancel]
  exact dvd_mul_right _ _

private def H (x d : G) := d^2-x
private def J (x y d : G) := d^3-3*x*d+2*y
private def K (x y d : G) := d^4-6*x*d^2+8*y*d-3*x^2

private def Pass (x y z d : G) : Prop :=
  z ∣ H x d ∧ z^2 ∣ J x y d ∧ z^3 ∣ K x y d

private def passes (x y z d : G) : Bool :=
  let a := e d
  let b := e x
  let t := e y
  dvs z (a^2-b) &&
    dvs (z^2) (a^3-e 3*b*a+e 2*t) &&
    dvs (z^3) (a^4-e 6*b*a^2+e 8*t*a-e 3*b^2)

private lemma passes_ok {x y z d : G} (h : Pass x y z d) :
    passes x y z d = true := by
  simp only [passes,Bool.and_eq_true,dvs_eq,divides_iff]
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

private lemma linear {x y z d : G} (h : Pass x y z d) : z ∣ 2*y-2*x*d := by
  rw [show 2*y-2*x*d = J x y d-d*H x d by unfold H J;ring]
  exact dvd_sub ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h.2.1)
    (dvd_mul_of_dvd_right h.1 _)

private lemma liftPass {x y z d t e : G} (h : Pass x y z d) (ht : t ∣ z)
    (he : t ∣ d-e) : Pass x y t e := by
  have hh := ht.trans h.1
  have hj := (pow_dvd_pow_of_dvd ht 2).trans h.2.1
  have hk := (pow_dvd_pow_of_dvd ht 3).trans h.2.2
  obtain ⟨u,hu⟩ := hh
  obtain ⟨v,hv⟩ := hj
  obtain ⟨w,hw⟩ := hk
  obtain ⟨b,hb⟩ := he
  rw [show e=d-t*b by linear_combination -hb]
  unfold H at hu
  unfold J at hv
  unfold K at hw
  refine ⟨⟨u-2*b*d+t*b^2,?_⟩,⟨v-3*b*u+3*b^2*d-t*b^3,?_⟩,
    ⟨w-4*b*v+6*b^2*u-4*b^3*d+t*b^4,?_⟩⟩
  · unfold H
    linear_combination hu
  · unfold J
    linear_combination hv - 3*t*b*hu
  · unfold K
    linear_combination hw - 4*t*b*hv + 6*t^2*b^2*hu

private def Supported (x z : G) : Prop :=
  ∀ p : G, Prime p → p ∣ z → p ∣ x → p ∣ 30

/- Fast search for a divisor obstruction or an inverse. Both certificates
   are checked before use, with exhaustive search as a fallback. -/
private def search : ℕ → G → G → G → G → G × G
  | 0, x, _, a, _ => (x,a*star x)
  | n+1, x, y, a, b =>
    if y = 0 then (x,a*star x) else
    let q := near x y
    search n y (x-q*y) b (a-q*b)

private def obstruction (x z g : G) : Bool :=
  decide (N g ≠ 1) && divides g z && divides g x && cop g 30

private lemma unobstructed {x z g : G} (h : Supported x z) (hz : z ≠ 0)
    (hg : obstruction x z g = true) : False := by
  simp only [obstruction,Bool.and_eq_true,decide_eq_true_eq,divides_iff] at hg
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hg
  have hcop : IsCoprime g g := by
    refine isCoprime_of_prime_dvd (fun e => hz (zero_dvd_iff.mp (e.1 ▸ h2))) ?_
    intro p hp hpg _
    exact hp.not_isUnit ((cop_ok h4).isUnit_of_dvd' hpg
      (h p hp (hpg.trans h2) (hpg.trans h3)))
  exact h1 (Zsqrtd.norm_eq_one_iff.mpr (hcop.isUnit_of_dvd' dvd_rfl dvd_rfl))

private def base (x y z : G) : List G :=
  let t := search 24 (2*x) z 1 0
  if obstruction x z t.1 then [] else
  if divides z (2*x*t.2-1) then [center (2*y*t.2) z] else residues z

private lemma base_ok {x y z d : G} (hs : Supported x z) (hz : z ≠ 0)
    (h : Pass x y z d) : ∃ e ∈ base x y z, z ∣ d-e := by
  let t := search 24 (2*x) z 1 0
  unfold base
  change ∃ e ∈ (if obstruction x z t.1 then [] else
    if divides z (2*x*t.2-1) then [center (2*y*t.2) z] else residues z), z ∣ d-e
  split
  · exact (unobstructed hs hz (by assumption)).elim
  split
  · rename_i he
    have hu := divides_iff.mp he
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [show d - center (2*y*t.2) z = (2*y*t.2 - center (2*y*t.2) z) -
      ((2*y-2*x*d)*t.2+(2*x*t.2-1)*d) by ring]
    exact dvd_sub (center_ok _ _) (dvd_add (dvd_mul_of_dvd_left (linear h) _)
      (dvd_mul_of_dvd_left hu _))
  · exact covered d hz

private def factor (z : G) : G :=
  if divides dy z then dy else if divides 3 z then 3 else
  if divides rt z then rt else if divides lf z then lf else 0

/- Representatives for the four fixed lifting primes. Each table is
   verified once against the general disk construction. -/
private def digit (p : G) : List G :=
  if p=dy then [0,⟨0,-1⟩] else
  if p=3 then [0,⟨1,1⟩,⟨1,-1⟩,1,⟨-1,1⟩,⟨-1,-1⟩,-1,⟨0,1⟩,⟨0,-1⟩] else
  if p=rt then [0,⟨0,1⟩,1,-1,⟨0,-1⟩] else
  if p=lf then [1,⟨0,-1⟩,0,⟨0,1⟩,-1] else residues p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma digit_eq (p : G) : digit p = residues p := by
  by_cases h : p=dy
  · subst p
    decide +kernel
  by_cases j : p=3
  · subst p
    decide +kernel
  by_cases k : p=rt
  · subst p
    decide +kernel
  by_cases l : p=lf
  · subst p
    decide +kernel
  · simp [digit,h,j,k,l]

private def expand (x y z r p : G) (prev : List G) : List G :=
  let digits := digit p
  (((prev.flatMap fun a => digits.map fun b => a+r*b).filter
    (passes x y z))).map fun u => center u z

private def roots (x y : G) : ℕ → G → List G
  | 0, z => base x y z
  | k+1, z =>
    let p := factor z
    if divides p z then
      let r := quot z p
      expand x y z r p (roots x y k r)
    else base x y z

private lemma expand_ok {x y z r p d : G} (h : Pass x y z d)
    (hp : p ≠ 0) (he : z = p*r)
    (prev : List G) (hh : ∃ e ∈ prev, r ∣ d-e) :
    ∃ e ∈ expand x y z r p prev, z ∣ d-e := by
  obtain ⟨a,ha,b,hb⟩ := hh
  obtain ⟨c,hc,t,ht⟩ := covered b hp
  rw [← digit_eq] at hc
  have hd : z ∣ d - (a+r*c) := by
    refine ⟨t,?_⟩
    rw [he]
    linear_combination hb + r*ht
  have hh' : z ∣ d-center (a+r*c) z := by
    rw [show d-center (a+r*c) z = d-(a+r*c) + ((a+r*c)-center (a+r*c) z) by ring]
    exact dvd_add hd (center_ok _ _)
  refine ⟨_,List.mem_map.mpr ⟨a+r*c,List.mem_filter.mpr
    ⟨?_, passes_ok (liftPass h dvd_rfl hd)⟩,rfl⟩,hh'⟩
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨c,hc,rfl⟩⟩

private lemma roots_ok {x y z d : G} (hs : Supported x z) (hz : z ≠ 0)
    (h : Pass x y z d) (k : ℕ) : ∃ e ∈ roots x y k z, z ∣ d-e := by
  induction k generalizing z with
  | zero => exact base_ok hs hz h
  | succ k ih =>
    rw [roots]
    dsimp only
    split
    · rename_i hd
      let p := factor z
      let r := quot z p
      have he : z = p*r := of_decide_eq_true hd
      have hp := left_ne_zero_of_mul (show p*r ≠ 0 by rw [← he]; exact hz)
      have hr := right_ne_zero_of_mul (show p*r ≠ 0 by rw [← he]; exact hz)
      have hv : r ∣ z := he.symm ▸ dvd_mul_left _ _
      exact expand_ok h hp he _ (ih (fun q hq hqr => hs q hq (hqr.trans hv)) hr
        (liftPass h hv (by rw [sub_self];exact dvd_zero _)))
    · exact base_ok hs hz h

private def chart (x y z d : G) := (chartZ y (-x) (-z)).shear d

private lemma chart_eq {P Q : Point} (hd : det P Q = 1) (f : Form G)
    (hf : f.map GaussianInt.toComplex = polar P Q) {x y z d : G}
    (hz : Z P = -(z:ℂ)) (hx : Y P = -(x:ℂ)) (hy : X P = (y:ℂ))
    (hd' : polarCoeff1 P Q = (d:ℂ)) : f.scale (-z) = chart x y z d := by
  apply form_inj
  unfold chart
  rw [preserves.scale, hf, preserves.shear, preserves.map_chartZ, map_neg, map_neg,
    ← hz, ← hx, ← hy, ← hd', Ed.recoverZ P Q (by rw [hd, one_pow]), hd, one_mul]

theorem chart_ok {P Q : Point} (hd : det P Q = 1) (hi : Integral P Q)
    {x y z d : G} (hz : Z P = -(z:ℂ)) (hx : Y P = -(x:ℂ)) (hy : X P = (y:ℂ))
    (_hz0 : z ≠ 0) (hd' : polarCoeff1 P Q = (d:ℂ)) :
    ∀ i : Slot, (-z)^i.deg ∣ ((chartZ y (-x) (-z)).shear d).get i := by
  obtain ⟨f,hf⟩ := hi
  intro i
  change (-z)^i.deg ∣ (chart x y z d).get i
  rw [← chart_eq hd f hf hz hx hy hd', Form.get_scale]
  exact dvd_mul_right _ _

def restore (x y z d : G) : Form G :=
  let u := Decimal.shifted x y z d
  Form.ofFn fun i => quot (emit (u.get i)) ((-z)^i.deg)

private lemma emitted (x y z d : G) (i : Slot) :
    emit ((Decimal.shifted x y z d).get i) = (chart x y z d).get i := by
  rw [Cub.Rapid.emit_eq,← Form.get_map E.z,Decimal.shifted_eq]
  rfl

theorem restore_ok {P Q : Point} (hd : det P Q = 1) (hi : Integral P Q)
    {x y z d : G} (hz : Z P = -(z:ℂ)) (hx : Y P = -(x:ℂ)) (hy : X P = (y:ℂ))
    (hz0 : z ≠ 0) (hd' : polarCoeff1 P Q = (d:ℂ)) :
    (restore x y z d).map GaussianInt.toComplex = polar P Q := by
  have hu := chart_ok hd hi hz hx hy hz0 hd'
  obtain ⟨f,hf⟩ := hi
  suffices h : restore x y z d = f by rw [h,hf]
  refine Form.ext fun i => ?_
  unfold restore
  rw [Form.get_ofFn,emitted]
  apply mul_left_cancel₀ (pow_ne_zero i.deg (neg_ne_zero.mpr hz0))
  have hh : (chart x y z d).get i =
      (-z)^i.deg * quot ((chart x y z d).get i) ((-z)^i.deg) :=
    of_decide_eq_true (divides_iff.mpr (hu i))
  rw [← hh, ← chart_eq hd f hf hz hx hy hd', Form.get_scale]

private lemma pass_of_chart {f : Form G} {x y z d : G}
    (he : f.scale (-z) = chart x y z d) (hn : z ≠ 0) : Pass x y z d := by
  have h2 := congrArg Form.a2 he
  have h3 := congrArg Form.a3 he
  have h4 := congrArg Form.a4 he
  simp only [chart, Form.scale, Form.shear, chartZ, nsmul_eq_mul, Nat.cast_ofNat] at h2 h3 h4
  refine ⟨⟨-f.a2,?_⟩,⟨f.a3,?_⟩,⟨-f.a4,?_⟩⟩
  · apply mul_left_cancel₀ hn
    unfold H
    linear_combination h2
  · apply mul_left_cancel₀ hn
    unfold J
    linear_combination h3
  · apply mul_left_cancel₀ hn
    unfold K
    linear_combination h4

private def slots : List Slot :=
  [.i12,.i11]

private def complete (x y z d : G) : Bool :=
  let f := Decimal.shifted x y z d
  slots.all fun i => divides ((-z)^i.deg) (emit (f.get i))

def candidates (x y z : G) : List G :=
  (roots x y 20 z).filter (complete x y z)

private lemma support {P Q : Point} (hd : det P Q = 1) (hi : Integral P Q)
    {x z : G} (hz : Z P = -(z:ℂ)) (hx : Y P = -(x:ℂ)) : Supported x z := by
  intro p hp hpz hpx
  rcases GKlein.Support.restrict hd hi hz hx p hp hpz hpx with h | ⟨h|h,_⟩
  · exact h.trans ⟨15, by norm_num⟩
  · exact h.trans ⟨10, by norm_num⟩
  · exact h.trans ⟨6, by norm_num⟩

theorem recover (s : State) (x y z : G)
    (hz : Z s.P = -(z:ℂ)) (hx : Y s.P = -(x:ℂ)) (hy : X s.P = (y:ℂ))
    (hz0 : z ≠ 0) (_hr : 0 ≤ z.re) (_hi : 0 ≤ z.im) :
    ∃ D ∈ candidates x y z, ∃ Q : Point, ∃ m : G,
      det s.P Q = 1 ∧ Integral s.P Q ∧ polarCoeff1 s.P Q = (D:ℂ) ∧
      dil s.η s.R = add (dil (m:ℂ) s.P) (dil (s.n:ℂ) Q) := by
  obtain ⟨f,hf⟩ := s.hi
  have hb : polarCoeff1 s.P s.Q = (f.a1:ℂ) := congrArg Form.a1 hf.symm
  have hv := pass_of_chart (chart_eq s.hd f hf hz hx hy hb) hz0
  obtain ⟨D,hD,k,hk⟩ := roots_ok (support s.hd s.hi hz hx) hz0 hv 20
  let Q := add s.Q (dil (k:ℂ) s.P)
  have hdet : det s.P Q = 1 := by
    rw [← s.hd]
    unfold Q det add dil
    ring
  have hint : Integral s.P Q := s.hi.shear k
  have hD' : polarCoeff1 s.P Q = (D:ℂ) := by
    have hq : polarCoeff1 s.P Q = polarCoeff1 s.P s.Q + (k:ℂ) * Z s.P :=
      congrArg Form.a1 (shear_polar s.P s.Q k)
    rw [hq,hb,hz]
    have hh := congrArg GaussianInt.toComplex hk
    rw [map_sub,map_mul] at hh
    linear_combination hh
  refine ⟨D, List.mem_filter.mpr ⟨hD,?_⟩, Q, s.m-s.n*k, hdet,hint,hD',?_⟩
  · unfold complete
    refine List.all_eq_true.mpr fun i _ => ?_
    rw [emitted]
    exact divides_iff.mpr (chart_ok hdet hint hz hx hy hz0 hD' i)
  · rw [s.hm,map_sub,map_mul]
    apply Point.ext <;> dsimp only [Q,add,dil] <;> ring

end GKlein.Ed.RecoverZ
