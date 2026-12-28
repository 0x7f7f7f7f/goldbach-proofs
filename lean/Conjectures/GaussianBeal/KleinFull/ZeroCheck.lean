import Conjectures.GaussianBeal.KleinFull.ZeroPairs

namespace GKlein.Cub.AtZero
open GKlein.Cub.Metric

def units : List G := [1,-1,⟨0,1⟩,⟨0,-1⟩]

private lemma unit_data {d : G} (hd : d ∈ units) : d^4=1 ∧ N d=1 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide

def roots : List G := (List.range 182).map fun j =>
  (⟨(j/14:ℕ)+1,j % 14⟩ : G)

private lemma root_in {z : G} (h : N z ≤ 190) (hr : 0 < z.re) (hi : 0 ≤ z.im) :
    z ∈ roots := by
  rw [N,GaussianInt.natAbs_norm_eq] at h
  have hx : z.re.natAbs ≤ 13 := by nlinarith [Nat.zero_le (z.im.natAbs*z.im.natAbs)]
  have hy : z.im.natAbs ≤ 13 := by nlinarith [Nat.zero_le (z.re.natAbs*z.re.natAbs)]
  apply List.mem_map.mpr
  refine ⟨((z.re-1).toNat*14 + z.im.toNat),List.mem_range.mpr (by omega),?_⟩
  apply Zsqrtd.ext
  · change (((((z.re-1).toNat*14 + z.im.toNat)/14:ℕ):ℤ)+1)=z.re
    omega
  · change ((((z.re-1).toNat*14 + z.im.toNat) % 14:ℕ):ℤ)=z.im
    omega

private lemma turn {z : G} (hz : z ≠ 0) (h : N z ≤ 190) :
    ∃ d ∈ units, ∃ r ∈ roots, z=d*r := by
  have aux : ∀ d ∈ units, ∀ r : G, z=d*r → 0<r.re → 0≤r.im → r ∈ roots := by
    intro d hd r h1 hr hi
    apply root_in _ hr hi
    rwa [h1,nm,(unit_data hd).2,one_mul] at h
  obtain ⟨a,b⟩ := z
  change (⟨a,b⟩:G)≠0 at hz
  by_cases ha : 0<a
  · by_cases hb : 0≤b
    · exact ⟨1,by decide,⟨a,b⟩,aux _ (by decide : (1:G)∈units) _ (one_mul _).symm ha hb,
        (one_mul _).symm⟩
    · have e : (⟨a,b⟩:G)=⟨0,-1⟩*(⟨-b,a⟩:G) := by ext <;>simp
      exact ⟨⟨0,-1⟩,by decide,⟨-b,a⟩,aux _ (by decide : (⟨0,-1⟩:G)∈units) _ e
        (show 0< -b by omega) ha.le,e⟩
  · by_cases hb : 0<b
    · have e : (⟨a,b⟩:G)=⟨0,1⟩*(⟨b,-a⟩:G) := by ext <;>simp
      exact ⟨⟨0,1⟩,by decide,⟨b,-a⟩,aux _ (by decide : (⟨0,1⟩:G)∈units) _ e
        hb (show 0≤ -a by omega),e⟩
    · by_cases h0 : a<0
      · have e : (⟨a,b⟩:G)= -1*(⟨-a,-b⟩:G) := by ext <;>simp
        exact ⟨-1,by decide,⟨-a,-b⟩,aux _ (by decide : (-1:G)∈units) _ e
          (show 0< -a by omega) (show 0≤ -b by omega),e⟩
      · have nb : b ≠ 0 := by
          intro he
          apply hz
          rw [he,show a=0 by omega];rfl
        have e : (⟨a,b⟩:G)=⟨0,-1⟩*(⟨-b,a⟩:G) := by ext <;>simp
        exact ⟨⟨0,-1⟩,by decide,⟨-b,a⟩,aux _ (by decide : (⟨0,-1⟩:G)∈units) _ e
          (show 0< -b by omega) (show 0≤a by omega),e⟩

private def twice (u : G) : Bool := u.re % 2 == 0 && u.im % 2 == 0

private def sixth (u : G) : Bool := u.re % 6 == 0 && u.im % 6 == 0

private def divI (u : G) (n : ℤ) : G := ⟨u.re/n,u.im/n⟩

private lemma two (u : G) : twice (2*u) = true ∧ divI (2*u) 2=u := by
  constructor
  · unfold twice
    change ((2*u.re+ -1*0*u.im) % 2 == 0 && (2*u.im+0*u.re) % 2 == 0)=true
    simp
  · apply Zsqrtd.ext <;> simp [divI]

private lemma six (u : G) : sixth (6*u) = true ∧ divI (6*u) 6=u := by
  constructor
  · unfold sixth
    change ((6*u.re+ -1*0*u.im) % 6 == 0 && (6*u.im+0*u.re) % 6 == 0)=true
    simp
  · apply Zsqrtd.ext <;> simp [divI]

private def mask (p b n : ℕ) : Bool :=
  ((b >>> (n % p)) &&& 1) == 1

private def cheap (n : ℕ) : Bool :=
  mask 64 144680414395695635 n && mask 63 288872697407275667 n &&
  mask 65 20863489977805260307 n && mask 11 571 n &&
  mask 17 107287 n && mask 19 199411 n

private theorem mask_ok (p b : ℕ) (hp : 0<p)
    (hh : ∀ i : Fin p, mask p b (i.val^2)=true) (n : ℕ) :
    mask p b (n^2)=true := by
  have ht := hh ⟨n % p,Nat.mod_lt _ hp⟩
  change mask p b ((n % p)^2)=true at ht
  unfold mask at ht ⊢
  rw [Nat.pow_mod]
  exact ht

set_option maxHeartbeats 2000000 in
private theorem cheap_ok (n : ℕ) : cheap (n^2)=true := by
  unfold cheap
  rw [mask_ok 64 144680414395695635 (by decide) (by decide +kernel),
      mask_ok 63 288872697407275667 (by decide) (by decide +kernel),
      mask_ok 65 20863489977805260307 (by decide) (by decide +kernel),
      mask_ok 11 571 (by decide) (by decide +kernel),
      mask_ok 17 107287 (by decide) (by decide +kernel),
      mask_ok 19 199411 (by decide) (by decide +kernel)]
  rfl

private def square (n : ℕ) : Bool := Nat.sqrt n ^ 2 == n

private def good (z : G) : Bool :=
  let m := N z
  let n := Nat.sqrt m
  n^2 == m && ((n:ℤ)+z.re) % 2 == 0 && square (((n:ℤ)+z.re).toNat / 2) &&
              square (((n:ℤ)-z.re).toNat / 2)

private theorem square_ok (a : ℤ) : square ((a^2).toNat)=true := by
  have eq : (a^2).toNat=a.natAbs^2 := by
    rw [←Int.natAbs_pow]; have := sq_nonneg a; omega
  simp [square,eq]

private theorem good_ok (z : G) : good (z^2)=true := by
  have a : (N z:ℤ)+(z^2).re=2*z.re^2 := by
    rw [N,GaussianInt.abs_natCast_norm,Zsqrtd.norm_def]
    simp [sq];ring
  have b : (N z:ℤ)-(z^2).re=2*z.im^2 := by
    rw [N,GaussianInt.abs_natCast_norm,Zsqrtd.norm_def]
    simp [sq];ring
  have div2 (u : ℤ) : (2*u^2).toNat / 2=(u^2).toNat := by
    have h := sq_nonneg u;omega
  simp [good,np,a,b,div2,square_ok]

private def ending (w h z d : G) : Bool :=
  let c2 := d^3*w
  let x6 := d*h
  let c := divI c2 2
  let x := divI x6 6
  if 0 ≤ c.re ∧ 0 ≤ c.im ∧ N x ≤ 63000^2 then
    if twice c2 && good (divI (d*z) 6) then covered c x else true
  else true

private def key (u : G) : ℕ := (u.re % 6).toNat * 6 + (u.im % 6).toNat

private def same (u v : G) : Bool := key u == key v

private theorem same_of {u v : G} (h : sixth (u-v) = true) : same u v = true := by
  have h' : (u.re-v.re) % 6 = 0 ∧ (u.im-v.im) % 6 = 0 := by
    simpa [sixth] using h
  simp only [same,key,beq_iff_eq]
  omega

/- The same two lists of coordinates are used many times.  Use only
   naturals in the comparison of the two lists. -/
private def dist (x y : ℤ) : ℕ :=
  let a := x.toNat + (-y).toNat
  let b := (-x).toNat + y.toNat
  (a-b)+(b-a)

private def normSub (x y : G) : ℕ :=
  let a := dist x.re y.re
  let b := dist x.im y.im
  a*a+b*b

private theorem normSub_eq (x y : G) : normSub x y = N (x-y) := by
  have e (a b : ℤ) : dist a b=(a-b).natAbs := by dsimp only [dist]; omega
  simp [normSub,N,GaussianInt.natAbs_norm_eq,e]

private def branch (u v w e : G) : Bool :=
  let f := e*v
  let h := u-f
  if same u f then
    let z := 4*u-f
    let k := normSub (4*u) f / 36
    if cheap k && square k then units.all (ending (e*w) h z) else true
  else true

private def choices (a : G) : List G :=
  roots.filter fun r =>
    let k := N a*N r^5
    decide (k ≤ 504000^2) && k % 4 == 0

private def oneRow (t : Base) (r : G) : Bool :=
    (choices t.b).all fun s =>
      if N t.c*N r^2*N s ≤ 1140^2 then
        units.all (branch (t.a*r^5) (t.b*s^5) (t.c*r^2*s))
      else true

def pass (t : Base) : Bool := (choices t.a).all (oneRow t)

private theorem unit_split {a b : G} (ha : a ∈ units) (hb : b ∈ units) :
    ∃ e ∈ units, b=a*e := by
  have h : ∀ u ∈ units, ∀ v ∈ units, ∃ e ∈ units, v=u*e := by decide +kernel
  exact h a ha b hb

private theorem mult5 {d : G} (hd : d ∈ units) (a r : G) :
    a*(d*r)^5 = d*(a*r^5) := by
  rw [mul_pow,show d^5=d by rw [show 5=4+1 by decide,pow_succ,(unit_data hd).1,one_mul]]
  ring

private theorem choose {a z : G} (ha : a ≠ 0) (hz : z ≠ 0)
    (h : N (a*z^5) ≤ 504000^2) (he : ∃ w, a*z^5 = 2*w) :
    ∃ d ∈ units, ∃ r ∈ choices a, z=d*r := by
  have hw : N z ≤ 190 := by
    by_contra! hn
    rw [nm,np] at h
    have h1 : 1*191^5 ≤ N a * N z^5 :=
      Nat.mul_le_mul ((nz _).mpr ha) (Nat.pow_le_pow_left hn 5)
    omega
  obtain ⟨d,hd,r,hr,rfl⟩ := turn hz hw
  refine ⟨d,hd,r,List.mem_filter.mpr ⟨hr,?_⟩,rfl⟩
  rw [mult5 hd,nm,(unit_data hd).2,one_mul,nm,np] at h
  obtain ⟨w,hh⟩ := he
  rw [mult5 hd] at hh
  have heq : a*r^5 = 2*(d^3*w) := by
    calc
      _ = d^4*(a*r^5) := by rw [(unit_data hd).1,one_mul]
      _ = d^3*(2*w) := by rw [←hh];ring
      _ = _ := by ring
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨h,?_⟩
  rw [←np,←nm,heq,nm,show N 2=4 by decide]
  simp

private theorem end_ok {c x w h z d : G} (b : Bound c x) (hr : 0≤c.re) (hi : 0≤c.im)
    (hw : d^3*w=2*c) (hx : d*h=6*x) (hz : ∃ y, d*z=6*y^2)
    (hp : ending w h z d = true) : covered c x = true := by
  obtain ⟨y,hy⟩ := hz
  unfold ending at hp
  simp only [hw,hx,hy,(two c).2,(two c).1,(six x).2,(six (y^2)).2,hr,hi,b.xx,
    good_ok, Bool.and_self, ite_true, and_self] at hp
  exact hp

private theorem branch_ok {c x u v w d e : G} (b : Bound c x)
    (hr : 0≤c.re) (hi : 0≤c.im) (hd : d∈units)
    (hw : d^3*(e*w)=2*c) (hx : d*u-d*(e*v)=6*x)
    (hz : ∃ y, 4*(d*u)-d*(e*v)=6*y^2)
    (hp : branch u v w e = true) : covered c x = true := by
  rw [←mul_sub] at hx
  have hh : sixth (u-e*v)=true := by
    have h' : u-e*v = 6*(d^3*x) := by
      calc
        _ = d^4*(u-e*v) := by rw [(unit_data hd).1,one_mul]
        _ = d^3*(6*x) := by rw [←hx];ring
        _ = _ := by ring
    rw [h'];exact (six _).1
  obtain ⟨y,hy⟩ := hz
  have he : d*(4*u-e*v)=6*y^2 := by linear_combination hy
  have hn : N (4*u-e*v) = (6*N y)^2 := by
    have h := congrArg N he
    rw [nm,(unit_data hd).2,one_mul,nm,np,show N 6=36 by decide] at h
    rw [h];ring
  have hv : normSub (4*u) (e*v) / 36 = (N y)^2 := by
    rw [normSub_eq,hn,mul_pow]
    exact Nat.mul_div_cancel_left _ (by decide)
  unfold branch at hp
  simp only [same_of hh,hv,cheap_ok,show ∀ n : ℕ, square (n^2)=true by intro n;simp [square],
    Bool.and_self,ite_true] at hp
  exact end_ok b hr hi hw hx ⟨y,he⟩ (List.all_eq_true.mp hp d hd)

set_option maxHeartbeats 900000 in
theorem sound {c x : G} (b : Bound c x) (hr : 0≤c.re) (hi : 0≤c.im)
    {t : Base} {r s : G} (row : Row t r s c x) (test : pass t = true) :
    covered c x = true := by
  have evenV : ∃ w : G, t.b*s^5=2*w := by
    obtain ⟨y,hy⟩ := row.even
    exact ⟨y-3*x,by linear_combination hy - row.xdiff⟩
  obtain ⟨d,hd,i,hi',rfl⟩ := choose row.an row.rn row.ur row.even
  obtain ⟨g,hg,j,hj,rfl⟩ := choose row.bn row.sn row.vs evenV
  obtain ⟨e,he,eg⟩ := unit_split hd hg
  have hc := row.reconst
  have hx := row.xdiff
  have hz := row.sq
  rw [mult5 hd,mult5 hg,eg,mul_assoc d e] at hx hz
  have nn := congrArg N hc
  rw [nm,nm,np,nm,nm,nm,(unit_data hd).2,(unit_data hg).2,one_mul,one_mul,
    show N 2=4 by decide] at nn
  have nt : N t.c*N i^2*N j ≤ 1140^2 := by rw [nn];have := b.cc;omega
  have pass' := List.all_eq_true.mp (List.all_eq_true.mp test i hi') j hj
  simp only [nt,ite_true] at pass'
  refine branch_ok b hr hi hd ?_ hx hz (List.all_eq_true.mp pass' e he)
  rw [←hc,eg];ring

def scan (i n : ℕ) : Bool := (((bases exceptional).drop i).take n).all pass

def slice (i l n : ℕ) : Bool :=
  (((bases exceptional).drop i).take 1).all fun t =>
    (((choices t.a).drop l).take n).all (oneRow t)

theorem join {i m n : ℕ} (a : scan i m = true) (b : scan (i+m) n = true) :
    scan i (m+n) = true := by
  unfold scan at *
  rw [List.take_add,List.drop_drop,List.all_append,a,b];rfl

theorem merge {i l m n : ℕ} (a : slice i l m = true) (b : slice i (l+m) n = true) :
    slice i l (m+n) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  rw [List.take_add,List.drop_drop,List.all_append,List.all_eq_true.mp a t ht,
    List.all_eq_true.mp b t ht];rfl

theorem single {i : ℕ} (h : slice i 0 182 = true) : scan i 1 = true := by
  apply List.all_eq_true.mpr
  intro t ht
  have hh := List.all_eq_true.mp h t ht
  have hn : (choices t.a).length ≤ 182 := by
    refine (List.length_filter_le _ _).trans ?_
    simp [roots]
  rwa [List.drop_zero,List.take_of_length_le hn] at hh

set_option maxRecDepth 4096 in
theorem checked (h : scan 0 625 = true) {t : Base} (ht : t ∈ bases exceptional) :
    pass t = true := by
  unfold scan at h
  rw [List.drop_zero,List.take_of_length_le (by decide +kernel)] at h
  exact List.all_eq_true.mp h t ht

end GKlein.Cub.AtZero
