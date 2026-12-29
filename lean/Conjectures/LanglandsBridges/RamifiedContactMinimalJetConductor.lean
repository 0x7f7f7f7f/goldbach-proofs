import Mathlib
import Conjectures.LanglandsBridges.RibbonShearConductor.Square

/- Liu 39.7 (1). The square-coordinate bijection used below is Rib.square,
   from the verified community proof RibbonShearConductor.Square. -/
namespace Jet39
open PowerSeries
variable {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]

local instance : CharP (PowerSeries k) 2 :=
  charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective k (PowerSeries k)) 2

noncomputable def W (a b : PowerSeries k) := a^2 + X*b^2
def H (i : ℕ) (x : PowerSeries k) := ∃ a b, x = W a (X^i * b)
def Band (b t i : ℕ) (u x : PowerSeries k) :=
  ∃ a y, H i y ∧ x = W (X^b * a) (X^t * (u*y))

variable {i j b t r d e n q : ℕ} {u x y z : PowerSeries k}

lemma invOk (hx : IsUnit x) : x * x⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp hx))

lemma Wadd (a b c f : PowerSeries k) : W a b + W c f = W (a+c) (b+f) := by
  unfold W
  rw [add_pow_char _ _ 2, add_pow_char b f 2]
  ring

lemma Wmul (a b c f : PowerSeries k) :
    W a b * W c f = W (a*c+X*b*f) (a*f+b*c) := by
  unfold W
  rw [add_pow_char _ _ 2, add_pow_char _ _ 2]
  ring

lemma Hall (x : PowerSeries k) : H 0 x := by
  obtain ⟨v,hv⟩ := ((Rib.square (K := k) 0 0).2 x).mpr (by simp)
  exact ⟨v.1,v.2,by simpa [W] using hv.symm⟩

lemma Hsq (x : PowerSeries k) : H i (x^2) :=
  ⟨x,0,by simp [W]⟩
lemma Hzero : H i (0 : PowerSeries k) := ⟨0,0,by simp [W]⟩
lemma Hone : H i (1 : PowerSeries k) := ⟨1,0,by simp [W]⟩

lemma H.add (hx : H i x) (hy : H i y) : H i (x+y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,f,rfl⟩ := hy
  exact ⟨a+c,b+f,by rw [Wadd,mul_add]⟩

lemma H.mul (hx : H i x) (hy : H i y) : H i (x*y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,f,rfl⟩ := hy
  refine ⟨a*c+X*(X^i*b)*(X^i*f),a*f+b*c,?_⟩
  rw [Wmul]
  congr 1
  ring

lemma H.down (hx : H i x) (h : j ≤ i) : H j x := by
  obtain ⟨a,b,rfl⟩ := hx
  exact ⟨a,X^(i-j)*b,by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]⟩

lemma H.shift (hx : H i x) (r : ℕ) : H (i+r) (X^(2*r)*x) := by
  obtain ⟨a,b,rfl⟩ := hx
  refine ⟨X^r*a,b,?_⟩
  rw [pow_add, Nat.mul_comm 2 r, pow_mul]
  unfold W
  ring

lemma H.inv (hx : H i x) (ha : IsUnit x) : H i (x⁻¹) := by
  have h := hx.mul (Hsq x⁻¹)
  rwa [sq, ← mul_assoc, invOk ha, one_mul] at h

lemma Band.add (hx : Band b t i u x) (hy : Band b t i u y) : Band b t i u (x+y) := by
  obtain ⟨a,v,hv,rfl⟩ := hx
  obtain ⟨c,w,hw,rfl⟩ := hy
  exact ⟨a+c,v+w,hv.add hw,by rw [Wadd,mul_add,mul_add,mul_add]⟩

lemma Bzero : Band b t i u 0 := ⟨0,0,Hzero,by simp [W]⟩

lemma Band.smulSq (hx : Band b t i u x) (hz : H i z) : Band b t i u (z^2*x) := by
  obtain ⟨a,v,hv,rfl⟩ := hx
  exact ⟨z*a,z*v,hz.mul hv,by unfold W; ring⟩

lemma Band.toH (hx : Band b t i u x) : H t x := by
  obtain ⟨a,v,_,rfl⟩ := hx
  exact ⟨_,_,rfl⟩

lemma Band.factor (hx : Band b (t+b) i u x) : ∃ y, H t y ∧ x = X^(2*b)*y := by
  obtain ⟨a,v,hv,rfl⟩ := hx
  refine ⟨W a (X^t*(u*v)),⟨a,_,rfl⟩,?_⟩
  rw [pow_add,Nat.mul_comm 2 b,pow_mul]
  unfold W
  ring

lemma H.high (h : X^(2*i) ∣ x) : H i x := by
  obtain ⟨y,rfl⟩ := h
  simpa using (Hall y).shift i

lemma Bbasic (hu : IsUnit u) (h : b ≤ t) :
    Band b t 0 u x ↔ H t x ∧ X^(2*b) ∣ x := by
  constructor
  · intro hx
    have hf := hx
    rw [show t = (t-b)+b by omega] at hf
    obtain ⟨y,_,hy⟩ := hf.factor
    exact ⟨hx.toH,y,hy⟩
  rintro ⟨⟨a,c,rfl⟩,hd⟩
  have hd' : X^(2*b) ∣ (a^2 : PowerSeries k) := by
    have h1 : X^(2*b) ∣ X*(X^t*c)^2 := by
      rw [mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _) _
    simpa [W] using dvd_sub hd h1
  have ha : X^b ∣ a := by
    apply X_pow_dvd_iff.mpr
    intro l hl
    have he := X_pow_dvd_iff.mp hd' (2*l) (by omega)
    rw [← map_frobenius_expand 2 (by decide), coeff_map, coeff_expand_mul, frobenius_def] at he
    exact sq_eq_zero_iff.mp he
  obtain ⟨a',rfl⟩ := ha
  obtain ⟨c',rfl⟩ := (hu.dvd : u ∣ c)
  exact ⟨a',c',Hall _,rfl⟩

lemma oddW (a c : PowerSeries k) (l : ℕ) :
    coeff (2*l+1) (W a c) = (coeff l c)^2 := by
  have h : coeff (2*l+1) (a^2) = 0 := by
    rw [← map_frobenius_expand 2 (by decide),coeff_map,
      coeff_expand_of_not_dvd _ _ _ (by omega),map_zero]
  unfold W
  rw [map_add,h,zero_add,← pow_one (X : PowerSeries k),coeff_X_pow_mul,
     ← map_frobenius_expand 2 (by decide),coeff_map,coeff_expand_mul,frobenius_def]

lemma hcoeff : H i x ↔ ∀ l, l < i → coeff (2*l+1) x = 0 := by
  have h := (Rib.square (K := k) 0 i).2 x
  simpa [Set.mem_range, Prod.exists,H,W,eq_comm] using h

lemma normBand (hu : IsUnit u) :
    Band b t i u x ↔ Band b t i 1 ((u⁻¹)^2*x) := by
  have hh := invOk hu
  constructor
  · rintro ⟨a,v,hv,rfl⟩
    refine ⟨u⁻¹*a,v,hv,?_⟩
    rw [one_mul]
    conv_rhs => arg 2; rw [show X^t*v = u⁻¹ * (X^t*(u*v)) by
      calc
        _ = (u*u⁻¹)*(X^t*v) := by rw [hh,one_mul]
        _ = _ := by ring]
    unfold W
    ring
  · rintro ⟨a,v,hv,hx⟩
    refine ⟨u*a,v,hv,?_⟩
    have he : x = u^2 * W (X^b*a) (X^t*(1*v)) := by
      rw [← hx,← mul_assoc,← mul_pow,hh,one_pow,one_mul]
    rw [he,one_mul]
    unfold W
    ring

/- After dividing by the square of u, the forbidden coefficients have
   degrees 2l, 2l+1, and 2t+4l+3 in the three indicated ranges. -/
abbrev Bad (b t i : ℕ) := Fin b ⊕ Fin t ⊕ Fin i

def ix : Bad b t i → ℕ
  | .inl j => 2*j.val
  | .inr (.inl j) => 2*j.val+1
  | .inr (.inr j) => 2*((2*j.val+1)+t)+1

lemma ix_inj : Function.Injective (ix (b:=b) (t:=t) (i:=i)) := by
  rintro (j|j|j) (l|l|l) h <;> simp [ix] at h ⊢ <;> omega

lemma ix_lt (hb : b ≤ t) (hn : 2*t+4*i ≤ n) (a : Bad b t i) : ix a < n := by
  rcases a with j|j|j <;> simp only [ix] <;> omega

lemma band_test (hu : IsUnit u) :
    Band b t i u x ↔ ∀ l : Bad b t i, coeff (ix l) ((u⁻¹)^2*x) = 0 := by
  rw [normBand hu]
  generalize u⁻¹^2 * x = f
  have h := (Rib.square (K := k) b t).2 f
  have key (a v : PowerSeries k) (l : ℕ) :
      coeff (2*((2*l+1)+t)+1) (W (X^b*a) (X^t*v)) = (coeff (2*l+1) v)^2 := by
    rw [oddW,coeff_X_pow_mul]
  constructor
  · rintro ⟨a,v,hv,hf⟩
    rw [one_mul] at hf
    obtain ⟨h1,h2⟩ := h.mp ⟨(a,v),hf.symm⟩
    rintro (j|j|j)
    · exact h1 j j.isLt
    · exact h2 j j.isLt
    · rw [hf,ix,key,hcoeff.mp hv j j.isLt]
      simp
  · intro hs
    obtain ⟨⟨a,v⟩,hv⟩ := h.mpr ⟨fun j hj => hs (.inl ⟨j,hj⟩),
      fun l hl => hs (.inr (.inl ⟨l,hl⟩))⟩
    change W (X^b*a) (X^t*v) = f at hv
    refine ⟨a,v,hcoeff.mpr ?_,by rw [one_mul,hv]⟩
    intro l hl
    have h3 := hs (.inr (.inr ⟨l,hl⟩))
    rw [← hv,ix,key] at h3
    exact sq_eq_zero_iff.mp h3

noncomputable def jet (n : ℕ) (x : PowerSeries k) (l : Fin n) : k := coeff l.val x

noncomputable def liftJ (a : Fin n → k) : PowerSeries k :=
  PowerSeries.mk fun l => if h : l < n then a ⟨l,h⟩ else 0

lemma jet_eq : jet n x = jet n y ↔ X^n ∣ x-y := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h l hl
    rw [map_sub,sub_eq_zero]
    exact congrFun h ⟨l,hl⟩
  intro h
  funext l
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h l l.isLt))

lemma jet_lift (a : Fin n → k) : jet n (liftJ a) = a := by
  funext l
  simp [jet,liftJ,l.isLt]

lemma jet_mul {w : PowerSeries k} (h : jet n x = jet n y) :
    jet n (w*x) = jet n (w*y) := by
  rw [jet_eq,← mul_sub]
  exact dvd_mul_of_dvd_right (jet_eq.mp h) _

noncomputable def tests (n b t i : ℕ) (u : PowerSeries k) :
    (Fin n → k) →ₗ[k] (Bad b t i → k) where
  toFun a l := coeff (ix l) ((u⁻¹)^2*liftJ a)
  map_add' a c := by
    have h : liftJ (a+c) = liftJ a + liftJ c := by
      ext l
      simp only [liftJ,coeff_mk,map_add,Pi.add_apply]
      split <;> simp
    funext l
    simp only [h,mul_add,map_add,Pi.add_apply]
  map_smul' c a := by
    have h : liftJ (c • a) = c • liftJ a := by
      ext l
      simp only [liftJ,coeff_mk,coeff_smul,Pi.smul_apply]
      split <;> simp
    funext l
    simp only [h,mul_smul_comm,coeff_smul,Pi.smul_apply,RingHom.id_apply]

lemma tests_jet (hb : b ≤ t) (hn : 2*t+4*i ≤ n) (u x : PowerSeries k) (l : Bad b t i) :
    tests n b t i u (jet n x) l = coeff (ix l) ((u⁻¹)^2*x) :=
  congrFun (jet_mul (w := (u⁻¹)^2) (jet_lift (jet n x))) ⟨ix l,ix_lt hb hn l⟩

lemma jets (hu : IsUnit u) (hb : b ≤ t) (hn : 2*t+4*i ≤ n) :
    ∃ P : Submodule k (Fin n → k), (∀ x, Band b t i u x ↔ jet n x ∈ P) ∧
      Module.finrank k P + (b+t+i) = n := by
  let F := tests n b t i u
  have sur : Function.Surjective F := by
    intro v
    let w : ℕ → k := Function.extend ix v 0
    refine ⟨jet n (u^2 * PowerSeries.mk w),?_⟩
    funext l
    dsimp only [F]
    rw [tests_jet hb hn,← mul_assoc,← mul_pow,mul_comm (u⁻¹),invOk hu,one_pow,
      one_mul,coeff_mk]
    exact ix_inj.extend_apply v 0 l
  refine ⟨LinearMap.ker F,?_,?_⟩
  · intro x
    rw [band_test hu,LinearMap.mem_ker,funext_iff]
    simp only [F,tests_jet hb hn,Pi.zero_apply]
  have hr := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at hr
  simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_fin,Bad] at hr
  omega

def G (d r m : ℕ) (x : PowerSeries k) :=
  H (d+r) x ∧ X^(2*r) ∣ x^m - 1

def level (r t q : ℕ) := if q = 0 then 0 else (r + 2^t - 1) / 2^t
variable {m : ℕ}

lemma ordDiv : X^n ∣ x ↔ (n : ENat) ≤ x.order := by
  simp only [X_pow_dvd_iff, le_order_iff, ENat.natCast_lt_natCast]

lemma ordScale (hi : 0 < i) (h : ∀ l : ℕ, n ≤ l*i ↔ j ≤ l) :
    X^n ∣ x^i ↔ X^j ∣ x := by
  rw [ordDiv,ordDiv,order_pow,nsmul_eq_mul,mul_comm]
  cases x.order using ENat.recTopCoe with
  | top => simp [ENat.top_mul,hi.ne']
  | coe l => rw [← ENat.natCast_mul,ENat.natCast_le_natCast,ENat.natCast_le_natCast,h]

lemma divSqr : X^(2*r) ∣ x^2 ↔ X^r ∣ x :=
  ordScale (by decide) (by intro l; omega)

lemma level_le : level r t q ≤ r := by
  unfold level
  split
  · omega
  have ht : 0 < 2^t := by positivity
  rw [Nat.div_le_iff_le_mul ht]
  have := Nat.le_mul_of_pos_right r ht
  omega

lemma lvlPow (x : PowerSeries k) :
    X^r ∣ x^(2^t*q)-1 ↔ X^(level r t q) ∣ x^q - 1 := by
  by_cases hq : q = 0
  · simp [hq,level]
  rw [Nat.mul_comm, pow_mul,← one_pow (2^t) (M := PowerSeries k),← sub_pow_char_pow _ _ t (p:=2)]
  rw [one_pow]
  have ht : 0 < 2^t := by positivity
  apply ordScale ht
  intro l
  rw [level,ite_eq_right hq,Nat.div_le_iff_le_mul ht]
  omega

lemma oneG : G d r m (1 : PowerSeries k) := ⟨Hone,by simp⟩

lemma G.mul (hx : G d r m x) (hy : G d r m y) : G d r m (x*y) := by
  refine ⟨hx.1.mul hy.1,?_⟩
  rw [mul_pow,show x^m*y^m - 1 = (x^m-1)*y^m+(y^m-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hx.2 _) hy.2

lemma G.inv (hx : G d r m x) (ha : IsUnit x) : G d r m x⁻¹ := by
  refine ⟨hx.1.inv ha,?_⟩
  rw [← (ha.pow m).dvd_mul_left,mul_sub,← mul_pow,invOk ha,one_pow,mul_one,
    ← neg_sub,dvd_neg]
  exact hx.2

lemma G.plus (hx : G d r m x) (hy : H (d+r) y) (hd : X^(2*r) ∣ y) : G d r m (x+y) := by
  refine ⟨hx.1.add hy,?_⟩
  apply (dvd_iff_dvd_of_dvd_sub _).mpr hx.2
  rw [sub_sub_sub_cancel_right]
  apply Dvd.dvd.trans _ (sub_dvd_pow_sub_pow _ _ _)
  simpa using hd

lemma Wunit (a c : PowerSeries k) : IsUnit (W a c) ↔ IsUnit a := by
  simp only [W,isUnit_iff_constantCoeff,map_add,map_mul,map_pow,
    constantCoeff_X,zero_mul,add_zero,isUnit_pow_iff (by decide : 2 ≠ 0)]

lemma Wcong (a c : PowerSeries k) (h : j ≤ i) :
    X^(2*j) ∣ W a (X^i*c) - a^2 := by
  rw [W,add_sub_cancel_left,mul_pow,← pow_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _) _

lemma WG (a c : PowerSeries k) :
    G d r m (W a (X^(d+r)*c)) ↔ X^r ∣ a^m-1 := by
  have he : H (d+r) (W a (X^(d+r)*c)) := ⟨a,c,rfl⟩
  rw [G,and_iff_right he]
  have hp := (Wcong (j:=r) (i:=d+r) a c (by omega)).trans
    (sub_dvd_pow_sub_pow _ _ m)
  have heq : X^(2*r) ∣ W a (X^(d+r)*c)^m - 1 - ((a^2)^m - 1) := by
    rw [sub_sub_sub_cancel_right]
    exact hp
  rw [dvd_iff_dvd_of_dvd_sub heq,← pow_mul,Nat.mul_comm 2 m,pow_mul a,
    show (a^m)^2 - 1 = (a^m-1)^2 by rw [sub_pow_char _ _ (p:=2),one_pow],divSqr]

lemma diagonal (hu : IsUnit u) :
    (∃ a c : PowerSeries k, IsUnit a ∧ X^r ∣ a^m-1 ∧
      x = a^2 + X^(2*d+1)*u^2 * X^(2*r)*c^2) ↔ IsUnit x ∧ G d r m x := by
  have rep (a c : PowerSeries k) :
      a^2 + X^(2*d+1)*u^2 * X^(2*r)*c^2 = W a (X^(d+r)*(u*c)) := by
    rw [W,pow_add,pow_add,Nat.mul_comm 2 d,Nat.mul_comm 2 r,pow_mul,pow_mul]
    ring
  constructor
  · rintro ⟨a,c,ha,hc,rfl⟩
    rw [rep,Wunit,WG]
    exact ⟨ha,hc⟩
  · rintro ⟨hx,hg⟩
    obtain ⟨a,y,rfl⟩ := hg.1
    obtain ⟨c,rfl⟩ := (hu.dvd : u ∣ y)
    exact ⟨a,c,(Wunit _ _).mp hx,WG _ _ |>.mp hg,(rep _ _).symm⟩

lemma nearRoot (hq : Odd q) (hj : 0 < j) (ha : IsUnit x)
    (hd : X^j ∣ x^q - 1) :
    (constantCoeff x)^q = 1 ∧ X^j ∣ x - C (constantCoeff x) := by
  let z := constantCoeff x
  have hz : z ≠ 0 := isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp ha)
  have hc : z^q = 1 := by
    have h := X_dvd_iff.mp ((dvd_pow (dvd_refl X) hj.ne').trans hd)
    simpa [z,sub_eq_zero] using h
  refine ⟨hc,?_⟩
  have hi : IsUnit (∑ l ∈ Finset.range q, x^l * (C z)^(q-1-l)) := by
    rw [isUnit_iff_constantCoeff,map_sum]
    have he : ∀ l ∈ Finset.range q, constantCoeff (x^l*(C z)^(q-1-l)) = z^(q-1) := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [map_mul,map_pow,map_pow,constantCoeff_C]
      change z^l*z^(q-1-l) = _
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      isUnit_iff_ne_zero]
    refine mul_ne_zero ?_ (pow_ne_zero _ hz)
    rw [Ne,CharP.cast_eq_zero_iff k 2]
    obtain ⟨l,hl⟩ := hq
    omega
  rw [← hi.dvd_mul_left,geom_sum₂_mul,← map_pow,hc,map_one]
  exact hd

lemma diagJet (hu : IsUnit u) (hq : q = 0 ∨ Odd q) (hj : j = level r t q)
    (ha : IsUnit x) :
    G d r (2^t*q) x ↔
      (if j = 0 then Band j (d+r) 0 u x
       else ∃ z : k, z^q = 1 ∧ Band j (d+r) 0 u (x-C z)) := by
  have hjr : j ≤ r := hj ▸ level_le
  have hjd : j ≤ d+r := by omega
  have hconst (z : k) : H (d+r) (C z) := by
    obtain ⟨a,h⟩ := (show Function.Surjective (fun y : k => y^2) from
      PerfectRing.bijective_frobenius.surjective) z
    change a^2 = z at h
    rw [← h,map_pow]
    exact Hsq _
  split
  · next hz =>
    rw [Bbasic hu hjd,hz,mul_zero,pow_zero,and_iff_left (one_dvd _)]
    refine ⟨fun h => h.1,?_⟩
    rintro ⟨a,c,rfl⟩
    rw [WG,lvlPow,← hj,hz,pow_zero]
    exact one_dvd _
  · next hz =>
    have ho : Odd q := hq.resolve_left (by intro h; simp [h,level] at hj; contradiction)
    constructor
    · intro hg
      obtain ⟨a,c,rfl⟩ := hg.1
      rw [Wunit] at ha
      rw [WG,lvlPow,← hj] at hg
      obtain ⟨hc,hdiv⟩ := nearRoot ho (by omega) ha hg
      let z := constantCoeff a
      refine ⟨z^2,by rw [← pow_mul,Nat.mul_comm,pow_mul,show z^q=1 from hc,one_pow],?_⟩
      rw [Bbasic hu hjd]
      constructor
      · rw [CharTwo.sub_eq_add]
        exact H.add ⟨a,c,rfl⟩ (hconst _)
      · rw [map_pow,← dvd_iff_dvd_of_dvd_sub (show X^(2*j) ∣
            (a^2 - (C z)^2) - (W a (X^(d+r)*c) - (C z)^2) by
              rw [sub_sub_sub_cancel_right,← neg_sub,dvd_neg]; exact Wcong _ _ hjd),
            ← sub_pow_char _ _ (p:=2),divSqr]
        exact hdiv
    · rintro ⟨z,hz',h⟩
      rw [Bbasic hu hjd] at h
      have hx : H (d+r) x := by simpa using h.1.add (hconst z)
      obtain ⟨a,c,rfl⟩ := hx
      have hd := h.2.trans (sub_dvd_pow_sub_pow _ _ q)
      rw [← map_pow,hz',map_one] at hd
      have h1 := (Wcong a c hjd).trans (sub_dvd_pow_sub_pow _ _ q)
      rw [WG,lvlPow,← hj,← divSqr,sub_pow_char _ _ (p:=2),one_pow,
        ← pow_mul,Nat.mul_comm q 2,pow_mul a]
      apply (dvd_iff_dvd_of_dvd_sub _).mp hd
      rw [sub_sub_sub_cancel_right]
      exact h1

abbrev Mat (k : Type) [Field k] := Matrix (Fin 2) (Fin 2) (PowerSeries k)

abbrev Up (e d r : ℕ) (u : PowerSeries k) := Band 0 d (e+r) u
abbrev Dn (e d r : ℕ) (u : PowerSeries k) := Band r (d+2*r) e u
def Low (d r : ℕ) (x : PowerSeries k) := ∃ y, H d y ∧ x = X^(2*r)*y

lemma Low.add (hx : Low d r x) (hy : Low d r y) : Low d r (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a+b,ha.add hb,by rw [mul_add]⟩

lemma Low.mul (hx : Low d r x) (hy : H d y) : Low d r (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a*y,ha.mul hy,mul_assoc ..⟩

lemma Low.cross (hx : Low d r x) (hy : H d y) (hz : G d r m z) : G d r m (z+y*x) := by
  obtain ⟨a,ha,he⟩ := hx.mul hy
  rw [mul_comm y,he]
  exact hz.plus (ha.shift _) (dvd_mul_right _ _)

lemma dnLow (hx : Dn e d r u x) : Low d r x := by
  change Band r (d+2*r) e u x at hx
  rw [show d+2*r=d+r+r by omega] at hx
  obtain ⟨y,hy,he⟩ := hx.factor
  exact ⟨y,hy.down (by omega),he⟩

lemma upDn (he : e ≤ d) (hx : H d x) (hy : Dn e d r u y) : Up e d r u (x^2*y) := by
  obtain ⟨a,v,hv,rfl⟩ := hy
  refine ⟨x*(X^r*a),X^(2*r)*(x*v),((H.mul (hx.down he) hv).shift r),?_⟩
  rw [pow_add, pow_zero]
  unfold W
  ring

lemma dnUp (he : e ≤ d) (hx : Low d r x) (hy : Up e d r u y) : Dn e d r u (x^2*y) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨a,v,hv,rfl⟩ := hy
  refine ⟨X^r*z*a,z*v,(hz.down he).mul (hv.down (by omega)),?_⟩
  rw [pow_add, pow_zero,Nat.mul_comm 2 r,pow_mul]
  unfold W
  ring

def Chart (e d r m : ℕ) (u : PowerSeries k) (A : Mat k) :=
  (IsUnit (A 0 0) ∧ G d r m (A 0 0)) ∧
    ∃ v w, Dn e d r u v ∧ Up e d r u w ∧ A 1 0 = v*A 0 0 ∧ A 0 1 = A 0 0*w

noncomputable def flip (A : Mat k) : Mat k :=
  Matrix.of fun i j => if i = 0 then A 1 j else A 0 j

def Image (e d r m : ℕ) (u : PowerSeries k) (A : Mat k) :=
  A.det = 1 ∧ (Chart e d r m u A ∨ (r = 0 ∧ Chart e d r m u (flip A)))

/- An equivalent test retaining both rows and both columns. This avoids
   choosing a pivot during multiplication. -/
def SymmTest (e d r m : ℕ) (u : PowerSeries k) (A : Mat k) :=
  G d r m (A 0 0) ∧ G d r m (A 1 1) ∧ H d (A 0 1) ∧ Low d r (A 1 0) ∧
  Up e d r u (A 0 0*A 0 1) ∧ Up e d r u (A 0 1*A 1 1) ∧
  Dn e d r u (A 0 0*A 1 0) ∧ Dn e d r u (A 1 0*A 1 1)

variable {A B : Mat k}

lemma detEq (A : Mat k) : A.det = 1 ↔ A 0 0*A 1 1+A 0 1*A 1 0 = 1 := by
  rw [Matrix.det_fin_two,CharTwo.sub_eq_add]

lemma chartTest (he : e ≤ d) (hA : A.det = 1)
    (h : Chart e d r m u A) : SymmTest e d r m u A := by
  obtain ⟨⟨ha,hg⟩,v,w,hv,hw,hc,hb⟩ := h
  have had := (detEq A).mp hA
  have hbc : A 0 0*A 1 1 = 1+A 0 1*A 1 0 := by
    rw [← CharTwo.sub_eq_add 1]
    exact eq_sub_of_add_eq had
  have hh : H d (A 0 0) := hg.1.down (by omega)
  have h01 : H d (A 0 1) := hb.symm ▸ hh.mul hw.toH
  have h10 : Low d r (A 1 0) := hc.symm ▸ (dnLow hv).mul hh
  refine ⟨hg,?_,h01,h10,?_,?_,?_,?_⟩
  · have hu := (hg.inv ha).mul (h10.cross h01 (oneG (m:=m)))
    rw [← hbc,← mul_assoc,mul_comm (A 0 0)⁻¹,invOk ha,one_mul] at hu
    exact hu
  · rw [hb,← mul_assoc,← sq]
    exact hw.smulSq (hg.1.down (by omega))
  · have h1 : A 0 1*A 1 1 = w + (A 0 1)^2*v := by
      calc
        _ = w * (A 0 0*A 1 1) := by rw [hb]; ring
        _ = _ := by rw [hbc,hc,hb]; ring
    rw [h1]
    exact hw.add (upDn he h01 hv)
  · rw [hc,mul_comm v,← mul_assoc,← sq]
    exact hv.smulSq (hg.1.down (by omega))
  · have h1 : A 1 0*A 1 1 = v + (A 1 0)^2*w := by
      calc
        _ = v * (A 0 0*A 1 1) := by rw [hc]; ring
        _ = _ := by rw [hbc,hc,hb]; ring
    rw [h1]
    exact hv.add (dnUp he h10 hw)

lemma testChart (he : e ≤ d) (ha : IsUnit (A 0 0))
    (h : SymmTest e d r m u A) : Chart e d r m u A := by
  obtain ⟨hg,_,_,_,h1,_,h2,_⟩ := h
  have hinv := hg.1.inv ha
  refine ⟨⟨ha,hg⟩,(A 0 0)⁻¹^2*(A 0 0*A 1 0),(A 0 0)⁻¹^2*(A 0 0*A 0 1),
    h2.smulSq (hinv.down (by omega)),h1.smulSq (hinv.down (by omega)),?_,?_⟩
  · calc
      _ = (A 0 0 * (A 0 0)⁻¹)^2 * A 1 0 := by rw [invOk ha,one_pow,one_mul]
      _ = _ := by ring
  · calc
      _ = (A 0 0 * (A 0 0)⁻¹)^2 * A 0 1 := by rw [invOk ha,one_pow,one_mul]
      _ = _ := by ring

lemma flipFlip (A : Mat k) : flip (flip A) = A := by
  ext i j
  fin_cases i <;> rfl

lemma detFlip (A : Mat k) : (flip A).det = A.det := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two,CharTwo.sub_eq_add,CharTwo.sub_eq_add]
  simp [flip]
  ring

lemma flipTest (h : SymmTest e d 0 m u A) : SymmTest e d 0 m u (flip A) := by
  simp only [SymmTest,Low,G,Up,Dn,Nat.mul_zero,Nat.add_zero,pow_zero,one_dvd,
    and_true,one_mul,exists_eq_right',flip,Matrix.of_apply,ite_true,one_ne_zero,ite_false] at h ⊢
  obtain ⟨ha,hd,hb,hc,hab,hbd,hac,hcd⟩ := h
  exact ⟨hc,hb,hd,ha,hcd,by rw [mul_comm]; exact hbd,by rw [mul_comm]; exact hac,hab⟩

lemma imageTest (he : e ≤ d) :
    Image e d r m u A ↔ A.det = 1 ∧ SymmTest e d r m u A := by
  constructor
  · rintro ⟨hd,h|⟨rfl,h⟩⟩
    · exact ⟨hd,chartTest he hd h⟩
    · have h1 := flipTest (chartTest he ((detFlip A).trans hd) h)
      rw [flipFlip] at h1
      exact ⟨hd,h1⟩
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    by_cases ha : IsUnit (A 0 0)
    · exact Or.inl (testChart he ha h)
    have hc : IsUnit (A 1 0) := by
      have hu : IsUnit (A 0 0*A 1 1+A 0 1*A 1 0) := by rw [(detEq A).mp hd]; exact isUnit_one
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hl|hr
      · exact (ha (IsUnit.mul_iff.mp hl).1).elim
      · exact (IsUnit.mul_iff.mp hr).2
    have hr : r = 0 := by
      by_contra hr
      obtain ⟨y,_,h10⟩ := h.2.2.2.1
      rw [isUnit_iff_constantCoeff,h10,map_mul,map_pow,constantCoeff_X,
        zero_pow (by omega : 2*r ≠ 0),zero_mul] at hc
      exact not_isUnit_zero hc
    subst r
    exact Or.inr ⟨rfl,testChart he hc (flipTest h)⟩

lemma mix (a b c f g h : PowerSeries k) (hd : c*h+f*g=1) :
    (a*c+b*g)*(a*f+b*h) = a^2*(c*f)+b^2*(g*h)+a*b := by
  calc
    _ = a^2*(c*f)+b^2*(g*h)+a*b*(c*h+f*g) := by ring
    _ = _ := by rw [hd,mul_one]

lemma mix' (a b c f g h : PowerSeries k) (hd : c*h+g*f=1) :
    (c*a+g*b)*(f*a+h*b) = a^2*(c*f)+b^2*(g*h)+a*b := by
  rw [mul_comm c a,mul_comm g b,mul_comm f a,mul_comm h b]
  exact mix _ _ _ _ _ _ (by rw [mul_comm f g]; exact hd)

lemma mulImage (he : e ≤ d) (hA : Image e d r m u A) (hB : Image e d r m u B) :
    Image e d r m u (A*B) := by
  rw [imageTest he] at hA hB ⊢
  obtain ⟨hA,ha,hf,hb,hc,hab,hbf,hac,hcf⟩ := hA
  obtain ⟨hB,hg,hj,hh,hi,hgh,hhj,hgi,hij⟩ := hB
  refine ⟨by rw [Matrix.det_mul,hA,hB,one_mul],?_⟩
  rw [detEq] at hA hB
  simp only [SymmTest,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨hi.cross hb (ha.mul hg),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [add_comm,mul_comm (A 1 0)]
    exact hc.cross hh (hf.mul hj)
  · exact (H.mul (ha.1.down (by omega)) hh).add (hb.mul (hj.1.down (by omega)))
  · rw [mul_comm (A 1 1)]
    exact (hc.mul (hg.1.down (by omega))).add (hi.mul (hf.1.down (by omega)))
  · rw [mix _ _ _ _ _ _ hB]
    exact ((hgh.smulSq (ha.1.down (by omega))).add (upDn he hb hij)).add hab
  · rw [mix' _ _ _ _ _ _ hA]
    exact ((upDn he hh hac).add (hbf.smulSq (hj.1.down (by omega)))).add hhj
  · rw [mix' _ _ _ _ _ _ hA]
    exact ((hac.smulSq (hg.1.down (by omega))).add (dnUp he hi hbf)).add hgi
  · rw [mix _ _ _ _ _ _ hB]
    exact ((dnUp he hc hgh).add (hij.smulSq (hf.1.down (by omega)))).add hcf

lemma invImage (he : e ≤ d) (hA : Image e d r m u A) :
    Image e d r m u (!![A 1 1,-A 0 1;-A 1 0,A 0 0] : Mat k) := by
  rw [imageTest he,detEq] at hA ⊢
  obtain ⟨hd,ha,hf,hb,hc,hab,hbf,hac,hcf⟩ := hA
  simp [SymmTest,CharTwo.neg_eq]
  rw [mul_comm (A 1 1) (A 0 0),mul_comm (A 1 1) (A 0 1),mul_comm (A 0 1) (A 0 0),
    mul_comm (A 1 1) (A 1 0),mul_comm (A 1 0) (A 0 0)]
  exact ⟨hd,hf,ha,hb,hc,hbf,hab,hcf,hac⟩

lemma oneImage : Image e d r m u 1 := by
  refine ⟨Matrix.det_one,Or.inl ⟨?_,0,0,Bzero,Bzero,by simp,by simp⟩⟩
  rw [Matrix.one_apply_eq]
  exact ⟨isUnit_one,oneG⟩

lemma imageFlip (hr : r=0) : Image e d r m u (flip A) ↔ Image e d r m u A := by
  subst r
  simp only [Image,detFlip,flipFlip,true_and,or_comm]

lemma imageDiv (he : e ≤ d) (h : Image e d r m u A) (hr : 0 < r) : X ∣ A 1 0 := by
  obtain ⟨y,_,hy⟩ := ((imageTest he).mp h).2.2.2.2.1
  rw [hy]
  exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl X) (by omega : 2*r ≠ 0)) _

lemma imageChart (he : e ≤ d) (hd : A.det = 1) (ha : IsUnit (A 0 0)) :
    Image e d r m u A ↔ Chart e d r m u A :=
  ⟨fun h => testChart he ha ((imageTest he).mp h).2,fun h => ⟨hd,Or.inl h⟩⟩

variable {l : ℕ}

lemma Band.modulo (hu : IsUnit u) (hb : b ≤ t) (hn : 2*t+4*i ≤ l)
    (hx : Band b t i u x) (hy : X^l ∣ x-y) : Band b t i u y := by
  obtain ⟨P,hP,_⟩ := jets hu hb hn
  rwa [hP,← jet_eq.mpr hy,← hP]

lemma H.modulo (hn : 2*i ≤ l) (hx : H i x) (hy : X^l ∣ x-y) : H i y := by
  have h := H.high (i:=i) ((pow_dvd_pow X hn).trans hy)
  rw [← sub_sub_cancel x y,CharTwo.sub_eq_add x (x-y)]
  exact hx.add h

lemma Low.modulo (hn : 2*(d+r) ≤ l) (hx : Low d r x) (hy : X^l ∣ x-y) : Low d r y := by
  have h : X^(2*r+2*d) ∣ x-y := (pow_dvd_pow X (by omega)).trans hy
  rw [pow_add] at h
  obtain ⟨z,hz⟩ := h
  have hc : Low d r (x-y) := ⟨X^(2*d)*z,H.high (dvd_mul_right _ _),by rw [hz,mul_assoc]⟩
  rw [← sub_sub_cancel x y,CharTwo.sub_eq_add x (x-y)]
  exact hx.add hc

lemma G.modulo (hn : 2*(d+r) ≤ l) (hx : G d r m x) (hy : X^l ∣ x-y) : G d r m y := by
  rw [← sub_sub_cancel x y,CharTwo.sub_eq_add x (x-y)]
  exact hx.plus (H.high ((pow_dvd_pow X hn).trans hy)) ((pow_dvd_pow X (by omega)).trans hy)

lemma modProd {w : PowerSeries k} (h : X^l ∣ x-y) (h' : X^l ∣ z-w) :
    X^l ∣ x*z-y*w := by
  rw [show x*z-y*w = (x-y)*z+y*(z-w) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h' _)

lemma SymmTest.modulo (hu : IsUnit u) (hn : 2*d+4*(e+r) ≤ l)
    (h : SymmTest e d r m u A) (hB : ∀ i j, X^l ∣ A i j - B i j) :
    SymmTest e d r m u B := by
  obtain ⟨ha,hf,hb,hc,hab,hbf,hac,hcf⟩ := h
  exact ⟨ha.modulo (by omega) (hB 0 0),hf.modulo (by omega) (hB 1 1),
    hb.modulo (by omega) (hB 0 1),hc.modulo (by omega) (hB 1 0),
    Band.modulo hu (Nat.zero_le _) hn hab (modProd (hB 0 0) (hB 0 1)),
    Band.modulo hu (Nat.zero_le _) hn hbf (modProd (hB 0 1) (hB 1 1)),
    Band.modulo hu (by omega) (by omega) hac (modProd (hB 0 0) (hB 1 0)),
    Band.modulo hu (by omega) (by omega) hcf (modProd (hB 1 0) (hB 1 1))⟩

lemma last_ix (h : l < 2*t+4*i) : ∃ a : Bad b t i, l ≤ ix a := by
  by_cases hi : i = 0
  · refine ⟨.inr (.inl ⟨t-1,by omega⟩),?_⟩
    simp only [ix]
    omega
  refine ⟨.inr (.inr ⟨i-1,by omega⟩),?_⟩
  simp only [ix]
  omega

/- A missing coefficient can be detected by a single lower shear. -/
lemma last_bad (hu : IsUnit u) (h : l < 2*t+4*i) :
    ∃ x : PowerSeries k, X^l ∣ x ∧ ¬ Band b t i u x := by
  obtain ⟨a,ha⟩ := last_ix (b:=b) h
  refine ⟨u^2 * X^(ix a),dvd_mul_of_dvd_right (pow_dvd_pow X ha) _,?_⟩
  intro hx
  have hzero := (band_test hu).mp hx a
  rw [← mul_assoc,← mul_pow,mul_comm (u⁻¹),invOk hu,one_pow,one_mul,
    coeff_X_pow_self] at hzero
  exact one_ne_zero hzero

def Visible (e d r m : ℕ) (u : PowerSeries k) (l : ℕ) :=
  ∀ A B : Mat k, A.det = 1 → B.det = 1 → (∀ i j, X^l ∣ A i j - B i j) →
    (Image e d r m u A ↔ Image e d r m u B)

lemma visible (hu : IsUnit u) (he : e ≤ d) :
    Visible e d r m u l ↔ 2*d+4*(e+r) ≤ l := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨x,hx,hbad⟩ := last_bad (b:=r) (t:=d+2*r) (i:=e) hu (by omega : l < _)
    let A : Mat k := !![1,0;x,1]
    have hd : A.det = 1 := by simp [A,Matrix.det_fin_two]
    have h1 : ∀ i j, X^l ∣ A i j - (1 : Mat k) i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [A,hx]
    have ha := ((imageTest he).mp ((h A 1 hd Matrix.det_one h1).mpr oneImage)).2
    have hc := ha.2.2.2.2.2.2.1
    exact hbad (by simpa [A] using hc)
  · intro hn A B hA hB h
    rw [imageTest he,imageTest he,and_iff_right hA,and_iff_right hB]
    exact ⟨fun ht => ht.modulo hu hn h,
      fun ht => ht.modulo hu hn (fun i j => by rw [← neg_sub,dvd_neg]; exact h i j)⟩

lemma allImage (hu : IsUnit u) (he : e ≤ d) (hz : 2*d+4*(e+r) = 0) (hd : A.det = 1) :
    Image e d r m u A := by
  have h : Visible e d r m u 0 := (visible hu he).mpr hz.le
  exact (h A 1 hd Matrix.det_one (by simp)).mpr oneImage

lemma inner (hu : IsUnit u) :
    (∃ a c : PowerSeries k, x = a^2 + X^(2*r)*(X^(2*e+1)*u^2)*c^2) ↔ H (e+r) x := by
  have rep (a c : PowerSeries k) :
      a^2 + X^(2*r)*(X^(2*e+1)*u^2)*c^2 = W a (X^(e+r)*(u*c)) := by
    rw [W,pow_add,pow_add,Nat.mul_comm 2 e,Nat.mul_comm 2 r,pow_mul,pow_mul]
    ring
  constructor
  · rintro ⟨a,c,rfl⟩
    exact ⟨a,u*c,rep _ _⟩
  · rintro ⟨a,y,rfl⟩
    obtain ⟨c,rfl⟩ := (hu.dvd : u ∣ y)
    exact ⟨a,c,(rep _ _).symm⟩

lemma upperEq (hu : IsUnit u) :
    (∃ a b c : PowerSeries k, x = a^2 + X^(2*d+1)*u^2 *
      (b^2 + X^(2*r)*(X^(2*e+1)*u^2)*c^2)^2) ↔ Up e d r u x := by
  have rep (a y : PowerSeries k) :
      a^2+X^(2*d+1)*u^2*y^2 = W (X^0*a) (X^d*(u*y)) := by
    rw [W,pow_add,Nat.mul_comm 2 d,pow_mul]
    ring
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨a,_,(inner hu).mp ⟨b,c,rfl⟩,h.trans (rep _ _)⟩
  · rintro ⟨a,y,hy,h⟩
    obtain ⟨b,c,rfl⟩ := (inner hu).mpr hy
    exact ⟨a,b,c,h.trans (rep _ _).symm⟩

lemma lowerEq (hu : IsUnit u) :
    (∃ a b c : PowerSeries k, x = X^(2*r)*a^2 + X^(2*d+1)*u^2*X^(4*r) *
      (b^2 + (X^(2*e+1)*u^2)*c^2)^2) ↔ Dn e d r u x := by
  have iffH (v : PowerSeries k) :
      (∃ b c : PowerSeries k, v = b^2+(X^(2*e+1)*u^2)*c^2) ↔ H e v := by
    simpa using (inner (e:=e) (x:=v) (r:=0) hu)
  have rep (a y : PowerSeries k) :
      X^(2*r)*a^2 + X^(2*d+1)*u^2*X^(4*r)*y^2 = W (X^r*a) (X^(d+2*r)*(u*y)) := by
    rw [W,pow_add,pow_add,Nat.mul_comm 2 d,Nat.mul_comm 2 r,Nat.mul_comm 4 r,
      pow_mul,pow_mul,pow_mul]
    ring
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨a,_,(iffH _).mp ⟨b,c,rfl⟩,h.trans (rep _ _)⟩
  · rintro ⟨a,y,hy,h⟩
    obtain ⟨b,c,rfl⟩ := (iffH _).mpr hy
    exact ⟨a,b,c,h.trans (rep _ _).symm⟩

lemma rootsep (hu : IsUnit u) (hj : j = level r t q) (hj' : 0 < j) (hd : j ≤ i) :
    {z : k | z^q = 1}.Finite ∧
     ∀ z w : k, Band j i 0 u (C z - C w) → z = w := by
  have hq : 0 < q := by
    by_contra! h
    have : q = 0 := by omega
    simp [this,level] at hj
    omega
  constructor
  · exact (Polynomial.nthRootsFinset q (1 : k)).finite_toSet.subset
      fun z hz => (Polynomial.mem_nthRootsFinset hq 1).mpr hz
  · intro z w h
    have hc := X_dvd_iff.mp ((dvd_pow (dvd_refl X) (by omega : 2*j ≠ 0)).trans
      ((Bbasic hu hd).mp h).2)
    simpa [sub_eq_zero] using hc

end Jet39

set_option maxHeartbeats 3000000 in
theorem Conjectures.LanglandsBridges.RamifiedContactMinimalJetConductor : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (e p r t q : ℕ) (u : PowerSeries k), IsUnit u →
      (q = 0 ∨ Odd q) →
      let O := PowerSeries k
      let s : O := PowerSeries.X
      let d := e + 3*p
      let n := 6*(e+p) + 4*r
      let j := if q = 0 then 0 else (r + 2^t - 1) / 2^t
      let δ := s ^ (2*d+1) * u ^ 2
      let χ := s ^ (2*e+1) * u ^ 2
      let upper := fun x : O =>
        ∃ a b c : O, x = a^2 + δ * (b^2 + s^(2*r) * χ * c^2)^2
      let lower := fun x : O =>
        ∃ a b c : O, x = s^(2*r) * a^2 + δ * s^(4*r) * (b^2 + χ * c^2)^2
      let diag := fun x : O =>
        ∃ a b : O, IsUnit a ∧ s^r ∣ a^(2^t * q) - 1 ∧
          x = a^2 + δ * s^(2*r) * b^2
      let M := Matrix (Fin 2) (Fin 2) O
      let cell := fun A : M =>
        diag (A 0 0) ∧ ∃ v w : O, lower v ∧ upper w ∧
          A 1 0 = v * A 0 0 ∧ A 0 1 = A 0 0 * w
      let flip := fun A : M => Matrix.of fun i j : Fin 2 =>
        if i = 0 then A 1 j else A 0 j
      let image := fun A : M => A.det = 1 ∧ (cell A ∨ (r = 0 ∧ cell (flip A)))
      let visible := fun l : ℕ => ∀ A B : M,
        (A.det = 1 → B.det = 1 → (∀ i j, s^l ∣ A i j - B i j) →
          (image A ↔ image B))
      let J := Fin n → k
      let trunc := fun (x : O) (i : Fin n) => PowerSeries.coeff i.val x
      let roots := {z : k | z ^ q = 1}
      n = 3 * (2*(e+p)) + 4*r ∧
      (∀ l : ℕ, (visible l ↔ n ≤ l)) ∧
      (n = 0 → ∀ A : M, (A.det = 1 → image A)) ∧
      (∀ A : M, (image A → 0 < r → s ∣ A 1 0)) ∧
      (∀ A : M, (A.det = 1 → IsUnit (A 0 0) → (image A ↔ cell A))) ∧
      (∀ A : M, (r = 0 → (image (flip A) ↔ image A))) ∧
      (∀ A B : M, (image A → image B → image (A * B) ∧
        image (!![A 1 1,-A 0 1;-A 1 0,A 0 0] : M))) ∧
      image 1 ∧
      ∃ P N D : Submodule k J,
        (∀ x : O, (upper x ↔ trunc x ∈ P)) ∧
        (∀ x : O, (lower x ↔ trunc x ∈ N)) ∧
        (∀ x : O, (diag x ↔ IsUnit x ∧
          (if j = 0 then trunc x ∈ D
           else ∃ z ∈ roots, trunc (x - PowerSeries.C z) ∈ D))) ∧
        (0 < j → roots.Finite ∧
          (∀ z w : k, (z ∈ roots → w ∈ roots →
            trunc (PowerSeries.C z - PowerSeries.C w) ∈ D → z = w))) ∧
        Module.finrank k ↥P + (d+e+r) = n ∧
        Module.finrank k ↥N + (d+e+3*r) = n ∧
        Module.finrank k ↥D + (d+r+j) = n ∧
        (Module.finrank k ↥P + Module.finrank k ↥N + Module.finrank k ↥D) +
          (5*e+9*p+5*r+j) = 3*n) := by
  classical
  intro k _ _ _ e p r t q u hu hq O s d n j δ χ upper lower diag M cell flip image
    visible J trunc roots
  have hd : e ≤ d := by unfold d; omega
  have hn : n = 2*d + 4*(e+r) := by unfold n d; omega
  have hj : j = Jet39.level r t q := rfl
  have hjr : j ≤ r := hj ▸ Jet39.level_le
  have up : upper = Jet39.Up e d r u := funext fun x => propext (Jet39.upperEq hu)
  have dn : lower = Jet39.Dn e d r u := funext fun x => propext (Jet39.lowerEq hu)
  have dg : diag = fun x => IsUnit x ∧ Jet39.G d r (2^t*q) x :=
    funext fun x => propext (Jet39.diagonal hu)
  have ce : cell = Jet39.Chart e d r (2^t*q) u := by
    unfold cell
    rw [dg,up,dn]
    rfl
  have im : image = Jet39.Image e d r (2^t*q) u := by
    unfold image
    rw [ce]
    rfl
  have vi : visible = Jet39.Visible e d r (2^t*q) u := by
    unfold visible
    rw [im]
    rfl
  rw [vi,im,ce,up,dn,dg]
  refine ⟨by unfold n; omega,?_,?_,?_,?_,?_,?_,Jet39.oneImage,?_⟩
  · intro l
    rw [Jet39.visible hu hd,hn]
  · intro h A hA
    exact Jet39.allImage hu hd (hn.symm.trans h) hA
  · intro A hA hr
    exact Jet39.imageDiv hd hA hr
  · intro A hA ha
    exact Jet39.imageChart hd hA ha
  · intro A hr
    exact Jet39.imageFlip hr
  · intro A B hA hB
    exact ⟨Jet39.mulImage hd hA hB,Jet39.invImage hd hA⟩
  obtain ⟨P,hP,hp⟩ := Jet39.jets (b:=0) hu (Nat.zero_le _) hn.ge
  obtain ⟨N,hN,hNdim⟩ := Jet39.jets (n:=n) (b:=r) (t:=d+2*r) (i:=e) hu (by omega) (by omega)
  obtain ⟨D,hD,hDdim⟩ := Jet39.jets (n:=n) (b:=j) (t:=d+r) (i:=0) hu (by omega) (by omega)
  have dims (a b c : ℕ) (ha : a + (0+d+(e+r)) = n)
      (hb : b + (r+(d+2*r)+e) = n) (hc : c + (j+(d+r)+0) = n) :
      a + (d+e+r) = n ∧ b + (d+e+3*r) = n ∧ c + (d+r+j) = n ∧
        a+b+c+(5*e+9*p+5*r+j) = 3*n := by
    unfold d at *
    omega
  refine ⟨P,N,D,hP,hN,?_,?_,dims _ _ _ hp hNdim hDdim⟩
  · intro x
    apply and_congr_right
    intro hx
    rw [Jet39.diagJet hu hq hj hx]
    change _ ↔ (if j = 0 then Jet39.jet n x ∈ D else
      ∃ z : k, z^q = 1 ∧ Jet39.jet n (x-PowerSeries.C z) ∈ D)
    simp only [hD]
  · intro hj'
    obtain ⟨hf,he⟩ := Jet39.rootsep (i:=d+r) hu hj hj' (by omega)
    exact ⟨hf,fun z w _ _ h => he z w ((hD _).mpr h)⟩
