import Conjectures.GaussianBeal.KleinFull.Field
import Mathlib.Analysis.Complex.Polynomial.Basic

open OAI.NumberTheory.Beal.Edwards
open scoped ComplexConjugate
namespace GKlein.Ed

structure State where
  P : Point
  Q : Point
  R : Point
  η : ℂ
  m : G
  n : G
  a : G
  b : G
  c : G
  hd : det P Q = 1
  hi : Integral P Q
  hp : len P ≤ 11/10
  hr : len R ≤ 5
  hm : dil η R = add (dil m P) (dil n Q)
  hn : n.norm.natAbs ≤ 7
  ha : 2 ≤ a.norm.natAbs
  hb : 2 ≤ b.norm.natAbs
  hc : 2 ≤ c.norm.natAbs
  hab : IsCoprime a b
  hac : IsCoprime a c
  hbc : IsCoprime b c
  ea : Y R = (a:ℂ)
  eb : X R = (b:ℂ)^2
  ec : Z R = -(c:ℂ)
  hπ : ∀ z y : G, Z P = (z:ℂ) → Y P = (y:ℂ) → (⟨1,1⟩:G) ∣ z →
    (⟨1,1⟩:G) ∣ y → (⟨1,1⟩:G)^6 ∣ z ∧ (⟨1,1⟩:G)^10 ∣ y


namespace State
noncomputable section

private def Small (η : ℂ) : Prop :=
  ∃ e : G, η^2=(e:ℂ) ∧ 1≤e.norm.natAbs ∧ e.norm.natAbs≤2

private lemma Small.by_unit {η t : ℂ} {u : G} (h : Small η) (ht : t^2 = (u:ℂ))
    (hu : u.norm.natAbs = 1) : Small (t*η) := by
  obtain ⟨e,he,lo,hi⟩ := h
  refine ⟨u*e, by rw [mul_pow,ht,he,map_mul],?_⟩
  rw [Zsqrtd.norm_mul,Int.natAbs_mul,hu,one_mul]
  exact ⟨lo,hi⟩

private lemma Small.mirror {η : ℂ} (h : Small η) : Small (conj η) := by
  obtain ⟨e,he,lo,hi⟩ := h
  refine ⟨star e, by rw [GaussianInt.toComplex_star,← map_pow,he],?_⟩
  rw [Zsqrtd.norm_conj]
  exact ⟨lo,hi⟩

private def bar (P : Point) : Point := ⟨conj P.u,conj P.v⟩

private lemma bar_det (P Q : Point) : det (bar P) (bar Q) = conj (det P Q) := by
  simp only [det,bar,map_sub,map_mul]

private lemma bar_len (P : Point) : len (bar P) = len P := by
  simp only [len,bar,Complex.norm_conj]

private lemma bar_z (P : Point) : Z (bar P) = conj (Z P) := by
  simp only [Z,bar,map_pow,map_ofNat,map_add,map_mul,map_sub,map_neg]

private lemma bar_y (P : Point) : Y (bar P) = conj (Y P) := by
  simp only [Y,bar,map_pow,map_ofNat,map_add,map_mul,map_sub,map_neg]

private lemma bar_x (P : Point) : X (bar P) = conj (X P) := by
  simp only [X,bar,map_pow,map_ofNat,map_add,map_mul,map_sub,map_neg]

private lemma bar_polar (P Q : Point) : polar (bar P) (bar Q) = (polar P Q).map conj := by
  simp only [Form.map,polar,bar,Z,polarCoeff1,polarCoeff2,polarCoeff3,polarCoeff4,
    polarCoeff5,polarCoeff6,map_pow,map_ofNat,map_add,map_mul,map_sub,map_neg]

private lemma bar_int {P Q : Point} (h : Integral P Q) : Integral (bar P) (bar Q) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f.map star,?_⟩
  rw [bar_polar,← hf]
  refine Form.ext fun i => ?_
  simp only [Form.get_map,GaussianInt.toComplex_star]

private lemma bar_cop {a b : G} (h : IsCoprime a b) : IsCoprime (star a) (star b) := by
  obtain ⟨u,v,he⟩ := h
  refine ⟨star u,star v,?_⟩
  have e := congrArg star he
  rw [star_add,star_mul,star_mul,star_one] at e
  rw [mul_comm (star u),mul_comm (star v),e]

private lemma bar_dvd {z : G} (k : ℕ) (h : (⟨1,1⟩:G)^k ∣ z) :
    (⟨1,1⟩:G)^k ∣ star z := by
  obtain ⟨w,hw⟩ := h
  rw [hw,star_mul,star_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
    (show (⟨1,1⟩:G) ∣ star (⟨1,1⟩:G) from ⟨⟨0,-1⟩,by decide⟩) k) _

private lemma bar_dvd_one {z : G} (h : (⟨1,1⟩:G) ∣ z) :
    (⟨1,1⟩:G) ∣ star z := by
  simpa only [pow_one] using bar_dvd 1 (by simpa only [pow_one] using h : (⟨1,1⟩:G)^1 ∣ z)

private lemma mirror (s : State) (he : Small s.η) :
    ∃ t : State, Small t.η ∧ Z t.P = conj (Z s.P) := by
  have hm : dil (conj s.η) (bar s.R) =
      add (dil (↑(star s.m) : ℂ) (bar s.P)) (dil (↑(star s.n) : ℂ) (bar s.Q)) := by
    have h := congrArg bar s.hm
    simpa only [bar,dil,add,map_add,map_mul,GaussianInt.toComplex_star] using h
  have hπ : ∀ z y : G, Z (bar s.P) = (z:ℂ) → Y (bar s.P) = (y:ℂ) →
      (⟨1,1⟩:G) ∣ z → (⟨1,1⟩:G) ∣ y → (⟨1,1⟩:G)^6 ∣ z ∧ (⟨1,1⟩:G)^10 ∣ y := by
    intro z y hz hy dz dy
    rw [bar_z] at hz
    rw [bar_y] at hy
    have e := s.hπ (star z) (star y)
      (by rw [GaussianInt.toComplex_star,←hz]; simp)
      (by rw [GaussianInt.toComplex_star,←hy]; simp)
      (bar_dvd_one dz) (bar_dvd_one dy)
    simpa only [star_star] using And.intro (bar_dvd 6 e.1) (bar_dvd 10 e.2)
  exact ⟨⟨bar s.P,bar s.Q,bar s.R,conj s.η,star s.m,star s.n,star s.a,star s.b,star s.c,
    by rw [bar_det,s.hd,map_one],bar_int s.hi,
    by rw [bar_len]; exact s.hp,by rw [bar_len]; exact s.hr,hm,
    by rw [Zsqrtd.norm_conj]; exact s.hn,by rw [Zsqrtd.norm_conj]; exact s.ha,
    by rw [Zsqrtd.norm_conj]; exact s.hb,by rw [Zsqrtd.norm_conj]; exact s.hc,
    bar_cop s.hab,bar_cop s.hac,bar_cop s.hbc,
    by rw [bar_y,s.ea,GaussianInt.toComplex_star],
    by rw [bar_x,s.eb,GaussianInt.toComplex_star,map_pow],
    by rw [bar_z,s.ec,GaussianInt.toComplex_star,map_neg],hπ⟩,he.mirror,bar_z _⟩

private lemma polar_first (P Q : Point) (a : ℂ) (i : Slot) :
    (polar (dil a P) Q).get i = a^(12-i.deg)*(polar P Q).get i := by
  rw [swap_polar Q (dil a P),scale_polar,swap_polar P Q]
  cases i <;> rfl

private lemma spin_int {P Q : Point} {t : ℂ} {u : G} (h : Integral P Q)
    (he : t^2 = (u:ℂ)) (ht : t ≠ 0) (hu : u^4=1) : Integral (dil t P) (dil t⁻¹ Q) := by
  obtain ⟨f,hf⟩ := h
  have inv : (u:ℂ)^3 = (u:ℂ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,← map_pow,hu,map_one]
  refine ⟨Form.ofFn fun i => u^6 * (u^3)^i.deg * f.get i,Form.ext fun i => ?_⟩
  rw [Form.get_map,Form.get_ofFn,map_mul,map_mul,map_pow,map_pow,map_pow,inv,
    scale_polar,Form.get_scale,polar_first,← hf,Form.get_map,← he]
  rw [pow_sub₀ t ht (show i.deg ≤ 12 by cases i <;> decide),inv_pow,inv_pow,←pow_mul t 2 6,
    ←pow_mul t 2 i.deg,two_mul i.deg,pow_add t i.deg i.deg]
  simp only [mul_inv_rev]
  ring

private lemma spin (s : State) (h : Small s.η) (u : G) (hu : u^4=1)
    (hn : u.norm.natAbs=1) :
    ∃ r : State, Small r.η ∧ Z r.P = (u:ℂ)^2 * Z s.P ∧ X r.P = (u:ℂ)^15 * X s.P := by
  obtain ⟨t,he⟩ := IsAlgClosed.exists_pow_nat_eq (u:ℂ) (show 0<2 by decide)
  have ht : t^8 = 1 := by
    rw [show 8=2*4 by decide,pow_mul,he,←map_pow,hu,map_one]
  have h0 : t ≠ 0 := fun e => by rw [e] at ht; norm_num at ht
  have hnorm : ‖t‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 8 ≠ 0)).mp
    rw [← norm_pow,ht,norm_one]
  have hz : Z (dil t s.P) = (u:ℂ)^2 * Z s.P := by
    rw [Z_dil,show 12=8+2*2 by decide,pow_add,ht,one_mul,pow_mul,he]
  have hy : Y (dil t s.P) = (u:ℂ)^2 * Y s.P := by
    rw [Y_dil,show 20=8+8+2*2 by decide,pow_add,pow_add,ht,one_mul,one_mul,pow_mul,he]
  have hx : X (dil t s.P) = (u:ℂ)^15 * X s.P := by
    rw [X_dil,show 30=2*15 by decide,pow_mul,he]
  have hd : det (dil t s.P) (dil t⁻¹ s.Q) = 1 := by
    calc
      _ = (t * t⁻¹) * det s.P s.Q := by simp only [det,dil]; ring
      _ = 1 := by rw [mul_inv_cancel₀ h0,s.hd,one_mul]
  have hp : len (dil t s.P) ≤ 11/10 := by
    simpa only [len,dil,norm_mul,hnorm,one_mul] using s.hp
  have hm : dil (t*s.η) s.R = add (dil s.m (dil t s.P)) (dil (↑(u*s.n) : ℂ) (dil t⁻¹ s.Q)) := by
    calc
      _ = dil t (dil s.η s.R) := by apply Point.ext <;> simp only [dil] <;> ring
      _ = _ := by
        rw [s.hm,map_mul,← he]
        apply Point.ext <;> simp only [dil,add] <;> field_simp <;> ring
  have hπ : ∀ z y : G, Z (dil t s.P) = (z:ℂ) → Y (dil t s.P) = (y:ℂ) →
      (⟨1,1⟩:G) ∣ z → (⟨1,1⟩:G) ∣ y → (⟨1,1⟩:G)^6 ∣ z ∧ (⟨1,1⟩:G)^10 ∣ y := by
    intro z y ez ey dz dy
    have h₁ : (u:ℂ)^2 * (u:ℂ)^2 = 1 := by rw [← pow_add,← map_pow,hu,map_one]
    have hdv := s.hπ (u^2*z) (u^2*y)
      (by rw [map_mul,map_pow,←ez,hz,←mul_assoc,h₁,one_mul])
      (by rw [map_mul,map_pow,←ey,hy,←mul_assoc,h₁,one_mul])
      (dvd_mul_of_dvd_right dz _) (dvd_mul_of_dvd_right dy _)
    have hh := dvd_mul_of_dvd_right hdv.1 (u^2)
    have hk := dvd_mul_of_dvd_right hdv.2 (u^2)
    rw [←mul_assoc,←pow_add,hu,one_mul] at hh hk
    exact ⟨hh,hk⟩
  exact ⟨⟨dil t s.P,dil t⁻¹ s.Q,s.R,t*s.η,s.m,u*s.n,s.a,s.b,s.c,hd,
      spin_int s.hi he h0 hu,hp,s.hr,hm,
      by rw [Zsqrtd.norm_mul,Int.natAbs_mul,hn,one_mul]; exact s.hn,
      s.ha,s.hb,s.hc,s.hab,s.hac,s.hbc,s.ea,s.eb,s.ec,hπ⟩,h.by_unit he hn,hz,hx⟩

private lemma first (s : State) (h : Small s.η) (hn : Z s.P ≠ 0) :
    ∃ r : State, Small r.η ∧ ∃ z : G, Z r.P = -(z:ℂ) ∧ z≠0 ∧ 0≤z.re ∧ 0≤z.im := by
  obtain ⟨f,hf⟩ := s.hi
  obtain ⟨_,_,w,hw,_⟩ := integral_values s.P s.Q s.hd f hf
  have wn : w ≠ 0 := fun e => hn (by rw [hw,e,map_zero])
  obtain ⟨r,h',z,hz,zn,zr⟩ :
      ∃ r : State, Small r.η ∧ ∃ z : G, Z r.P = -(z:ℂ) ∧ z≠0 ∧ 0≤z.re := by
    by_cases pos : 0 ≤ w.re
    · obtain ⟨r,h',e,_⟩ := spin s h ⟨0,1⟩ (by decide) (by decide)
      refine ⟨r,h',w,?_,wn,pos⟩
      rw [e,←map_pow,show (⟨0,1⟩ : G)^2 = -1 by decide,map_neg,map_one,neg_one_mul,hw]
    · exact ⟨s,h,-w,by rw [map_neg,neg_neg,hw],neg_ne_zero.mpr wn,
        by rw [Zsqrtd.re_neg]; omega⟩
  by_cases pos : 0 ≤ z.im
  · exact ⟨r,h',z,hz,zn,zr,pos⟩
  obtain ⟨t,he,et⟩ := mirror r h'
  exact ⟨t,he,star z,by rw [et,hz,map_neg,GaussianInt.toComplex_star],
    star_ne_zero.mpr zn,by rw [Zsqrtd.re_star]; exact zr,by rw [Zsqrtd.im_star]; omega⟩

private lemma orient (s : State) (h : Small s.η) :
    ∃ r : State, Small r.η ∧ Z r.P = Z s.P ∧
      ∃ y : G, X r.P = (y:ℂ) ∧ (0 < y.re ∨ (y.re=0 ∧ 0≤y.im)) := by
  obtain ⟨f,hf⟩ := s.hi
  obtain ⟨y,_,_,_,_,hy⟩ := integral_values s.P s.Q s.hd f hf
  by_cases pos : 0 < y.re ∨ (y.re=0 ∧ 0≤y.im)
  · exact ⟨s,h,rfl,y,hy,pos⟩
  obtain ⟨r,he,hz,hx⟩ := spin s h (-1) (by decide) (by decide)
  refine ⟨r,he,?_, -y,?_,?_⟩
  · rw [hz,←map_pow,show (-1:G)^2=1 by decide,map_one,one_mul]
  · rw [hx,←map_pow,show (-1:G)^15 = -1 by decide,map_neg,map_one,neg_one_mul,hy,map_neg]
  · rw [Zsqrtd.re_neg,Zsqrtd.im_neg]; omega

private lemma phase_unit (n : G) :
    ∃ u : G, u.norm.natAbs=1 ∧ (u*n=0 ∨ (0<(u*n).re ∧ 0≤(u*n).im)) := by
  by_cases e : n=0
  · exact ⟨1,by decide,.inl (by rw [e,mul_zero])⟩
  have h : n.re ≠ 0 ∨ n.im ≠ 0 := by
    by_contra! hh
    exact e (Zsqrtd.ext hh.1 hh.2)
  by_cases a : 0 < n.re ∧ 0 ≤ n.im
  · exact ⟨1,by decide,.inr (by rw [one_mul]; exact a)⟩
  by_cases b : n.re < 0 ∧ n.im ≤ 0
  · exact ⟨-1,by decide,.inr (by rw [neg_one_mul,Zsqrtd.re_neg,Zsqrtd.im_neg]; omega)⟩
  by_cases c : n.im < 0
  · exact ⟨⟨0,1⟩,by decide,.inr (by simp [Zsqrtd.re_mul,Zsqrtd.im_mul]; omega)⟩
  · exact ⟨⟨0,-1⟩,by decide,.inr (by simp [Zsqrtd.re_mul,Zsqrtd.im_mul]; omega)⟩

private lemma phase (s : State) (he : Small s.η) :
    ∃ t : State, Small t.η ∧ t.P = s.P ∧ (t.n=0 ∨ (0<t.n.re ∧ 0≤t.n.im)) := by
  obtain ⟨u,hu,h⟩ := phase_unit s.n
  have hm : dil ((u:ℂ)*s.η) s.R = add (dil (↑(u*s.m) : ℂ) s.P) (dil (↑(u*s.n) : ℂ) s.Q) := by
    calc
      _ = dil u (dil s.η s.R) := by apply Point.ext <;> simp only [dil] <;> ring
      _ = _ := by
        rw [s.hm,map_mul,map_mul]
        apply Point.ext <;> simp only [dil,add] <;> ring
  have hn : (u*s.n).norm.natAbs ≤ 7 := by
    rw [Zsqrtd.norm_mul,Int.natAbs_mul,hu,one_mul]
    exact s.hn
  have hu' : (u^2).norm.natAbs = 1 := by
    rw [pow_two,Zsqrtd.norm_mul,Int.natAbs_mul,hu,one_mul]
  exact ⟨{s with η:=(u:ℂ)*s.η,m:=u*s.m,n:=u*s.n,hm:=hm,hn:=hn},
    he.by_unit (map_pow GaussianInt.toComplex u 2).symm hu',rfl,h⟩

end
end State

theorem normalize (s : State) (he : s.η^2 = 1 ∨ s.η^2 = ((⟨1,1⟩ : G) : ℂ))
    (hn : Z s.P ≠ 0) :
    ∃ stNew : State, ∃ x y z : G, Z stNew.P = -(z : ℂ) ∧ Y stNew.P = -(x : ℂ) ∧ X stNew.P = (y : ℂ) ∧
      z ≠ 0 ∧ 0 ≤ z.re ∧ 0 ≤ z.im ∧ (0 < y.re ∨ (y.re = 0 ∧ 0 ≤ y.im)) ∧
      (stNew.n = 0 ∨ (0 < stNew.n.re ∧ 0 ≤ stNew.n.im)) ∧
      ∃ e : G, stNew.η^2 = (e : ℂ) ∧ 1 ≤ e.norm.natAbs ∧ e.norm.natAbs ≤ 2 := by
  have h : State.Small s.η := by
    rcases he with e | e
    · exact ⟨1,by rw [e,map_one],by decide,by decide⟩
    · exact ⟨⟨1,1⟩,e,by decide,by decide⟩
  obtain ⟨r,hr,z,hz,zn,zr,zi⟩ := State.first s h hn
  obtain ⟨t,ht,tr,y,hy,ye⟩ := State.orient r hr
  obtain ⟨w,hw,wt,wn⟩ := State.phase t ht
  obtain ⟨f,hf⟩ := w.hi
  obtain ⟨_,x,_,_,hx,_⟩ := integral_values w.P w.Q w.hd f hf
  exact ⟨w,-x,y,z,by rw [wt,tr,hz],by rw [hx,map_neg,neg_neg],by rw [wt,hy],
    zn,zr,zi,ye,wn,hw⟩

end GKlein.Ed
