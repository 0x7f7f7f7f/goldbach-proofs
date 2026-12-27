import Conjectures.GaussianBeal.QuarticSevenLow.FiniteDefs

namespace GQ7L.Windows

structure Major where
  a : ℕ
  b : ℕ
  d : ℕ
  e : ℕ
  r : ℕ
  rad : ℕ

structure Pack where
  lo : ℕ
  k : ℕ
  t : ℕ
  x : G
  y : G
  z : G
  xy : ℕ
  xz : ℕ
  yz : ℕ
  e₁ : ℕ
  e₂ : ℕ
  e₃ : ℕ
  xs : List ℕ
  ys : List ℕ
  zs : List ℕ

structure Cert where
  m : Major
  pack : Option Pack

private def majorOK (f : Form) (m : Major) : Bool := decide
  (0 < m.r ∧ m.a^2 ≤ N f.a ∧ N f.b ≤ m.b^2 ∧ N f.d ≤ m.d^2 ∧ N f.e ≤ m.e^2 ∧
    1 + 3*m.b*m.r^2 + 3*m.d*m.r + m.e ≤ m.a*m.r^3)

private def broad (m : Major) (y : ℕ) : Box := ⟨0,1,y,m.r*y,1⟩

private def err₁ (f : Form) (z : Pack) : G :=
  3*f.b*(z.t:G)+f.a*(z.x+z.y+z.z)

private def err₂ (f : Form) (z : Pack) : G :=
  3*f.d*(z.t:G)^2-f.a*(z.x*z.y+z.x*z.z+z.y*z.z)

private def err₃ (f : Form) (z : Pack) : G :=
  f.e*(z.t:G)^3+f.a*z.x*z.y*z.z

private def width (z : Pack) : ℕ := 4*(z.k+1)*z.t^2

private def strips (z : Pack) (r : G) (b : ℕ) : ℕ → List ℕ → List Box
  | _, [] => []
  | l, y :: ys => ⟨r,z.t,y,width z,b*l^2⟩ :: strips z r b y ys

private def reaches (rad : ℕ) : ℕ → List ℕ → Bool
  | l, [] => decide (rad ≤ l)
  | _, y :: ys => reaches rad y ys

private def cuts (m : Major) (z : Pack) : List Box :=
  strips z z.x (m.a*z.xy*z.xz) z.lo z.xs ++
  (strips z z.y (m.a*z.xy*z.yz) z.lo z.ys ++
   strips z z.z (m.a*z.xz*z.yz) z.lo z.zs)

def boxes (z : Cert) : List Box :=
  match z.pack with
  | none => [broad z.m z.m.rad]
  | some w => broad z.m w.lo :: cuts z.m w

private def errorOK (f : Form) (m : Major) (z : Pack) : Bool := decide
  (N (err₁ f z) ≤ z.e₁^2 ∧ N (err₂ f z) ≤ z.e₂^2 ∧ N (err₃ f z) ≤ z.e₃^2 ∧
   (z.e₁*m.r^2*z.t^2 + z.e₂*m.r*z.t + z.e₃)*160000^3 ≤ z.t^3)

private def checkPack (c : G) (f : Form) (m : Major) (z : Pack) : Bool :=
  decide (N (c^3) ≤ (z.lo^3)^2 ∧ N (c^3) ≤ z.k^2 ∧
     z.xy^2 ≤ N (z.x-z.y) ∧ z.xz^2 ≤ N (z.x-z.z) ∧ z.yz^2 ≤ N (z.y-z.z)) &&
  (errorOK f m z && (reaches m.rad z.lo z.xs && (reaches m.rad z.lo z.ys && reaches m.rad z.lo z.zs)))

private def sizes (w : Box) : Bool := decide (0 < w.t ∧ 0 < w.d)

def check (c : G) (f : Form) (z : Cert) : Bool :=
  majorOK f z.m &&
    ((decide (N (c^3) ≤ (z.m.rad^3)^2 ∧ z.m.rad = if 625 ≤ N c then 72000 else 160000) && (boxes z).all sizes) &&
    (match z.pack with
     | none => true
     | some w => checkPack c f z.m w))

theorem positive (c : G) (f : Form) (z : Cert) (hz : check c f z = true)
    (w : Box) (hw : w ∈ boxes z) : 0 < w.t ∧ 0 < w.d := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hz
  exact of_decide_eq_true (hz.2.1.2 w hw)

private noncomputable def mag (x : G) : ℝ := ‖GaussianInt.toComplex x‖

private theorem nn (x : G) : 0 ≤ mag x := norm_nonneg _

private theorem sqMag (x : G) : mag x ^ 2 = (N x : ℝ) := by
  unfold mag N
  rw [GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm,
    Complex.normSq_eq_norm_sq] <;> rfl

private theorem upper {x : G} {n : ℕ} (h : N x ≤ n^2) : mag x ≤ (n : ℝ) := by
  apply (sq_le_sq₀ (nn _) (Nat.cast_nonneg _)).mp
  rw [sqMag]
  exact_mod_cast h

private theorem lower {x : G} {n : ℕ} (h : n^2 ≤ N x) : (n : ℝ) ≤ mag x := by
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (nn _)).mp
  rw [sqMag]
  exact_mod_cast h

private theorem magUpper {x : G} {n : ℕ} (h : mag x ≤ (n:ℝ)) : N x ≤ n^2 := by
  have hs := pow_le_pow_left₀ (nn x) h 2
  rw [sqMag] at hs
  exact_mod_cast hs

private theorem mMul (x y : G) : mag (x*y) = mag x * mag y := by
  simp only [mag, map_mul, norm_mul]

private theorem mPow (x : G) (n : ℕ) : mag (x^n) = mag x ^ n := by
  simp only [mag, map_pow, norm_pow]

private theorem mNat (n : ℕ) : mag (n : G) = (n:ℝ) := by
  simp only [mag, map_natCast, Complex.norm_natCast]

private theorem mThree : mag 3 = 3 := by
  simpa only [Nat.cast_ofNat] using mNat 3

private theorem mNeg (x : G) : mag (-x) = mag x := by
  simp only [mag, map_neg, norm_neg]

private theorem mSub (x y : G) : mag (x-y) ≤ mag x + mag y := by
  unfold mag
  rw [map_sub]
  exact norm_sub_le _ _

private theorem inside {p q : G} {w : Box} (hq : mag q ≤ (w.y:ℝ))
    (hp : mag ((w.t:G)*p-w.r*q) * (w.d:ℝ) ≤ ↑(w.s*w.t)) : InBox p q w := by
  refine ⟨magUpper hq, ?_⟩
  have hs := pow_le_pow_left₀ (mul_nonneg (nn _) (Nat.cast_nonneg _)) hp 2
  rw [mul_pow, sqMag] at hs
  exact_mod_cast hs

private theorem scalarBound (a b d e r y u v : ℝ) (hr : 0 < r)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvy : v ≤ y) (hm : 1+3*b*r^2+3*d*r+e ≤ a*r^3)
    (h : a*u^3 ≤ y^3+3*b*u^2*v+3*d*u*v^2+e*v^3) : u ≤ r*y := by
  by_contra! hlt
  have hry : 0 ≤ r*y := mul_nonneg hr.le (hv.trans hvy)
  have hw : r*v ≤ u := (mul_le_mul_of_nonneg_left hvy hr.le).trans hlt.le
  have hrv : 0 ≤ r*v := mul_nonneg hr.le hv
  have h₁ : (r*y)^3 < u^3 := pow_lt_pow_left₀ hlt hry (by decide)
  have h₂ : 3*b*r^2*u^2*(r*v) ≤ 3*b*r^2*u^2*u := by gcongr
  have h₃ : 3*d*r*u*(r*v)^2 ≤ 3*d*r*u*u^2 := by gcongr
  have h₄ : e*(r*v)^3 ≤ e*u^3 := by gcongr
  have h₅ := mul_le_mul_of_nonneg_right hm (pow_nonneg hu 3)
  have h₆ := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le 3)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

private theorem leadEstimate (c : G) (f : Form) (p q : G) (h : Hit c f p q) :
    mag f.a * mag p^3 ≤
      mag (c^3) + 3*mag f.b*mag p^2*mag q +
        3*mag f.d*mag p*mag q^2 + mag f.e*mag q^3 := by
  have hv : f.a*p^3 = -(c^3) - 3*f.b*p^2*q - 3*f.d*p*q^2 - f.e*q^3 := by
    rw [← h.value, V]
    ring
  rw [← mPow, ← mMul, hv]
  refine (mSub _ _).trans (add_le_add ?_ ?_)
  · refine (mSub _ _).trans (add_le_add ?_ ?_)
    · refine (mSub _ _).trans (add_le_add ?_ ?_)
      · exact (mNeg _).le
      · simp only [mMul,mPow,mThree,le_refl]
    · simp only [mMul,mPow,mThree,le_refl]
  · simp only [mMul,mPow,le_refl]

private theorem globalBound (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (m : Major) (hm : majorOK f m = true) (y : ℕ)
    (hy : N (c^3) ≤ (y^3)^2) (hq : mag q ≤ (y:ℝ)) :
    mag p ≤ (m.r:ℝ) * y := by
  simp only [majorOK, decide_eq_true_eq] at hm
  obtain ⟨hr,ha,hb,hd,he,hsize⟩ := hm
  have hP := nn p
  have hQ := nn q
  have hr' : 0 < (m.r:ℝ) := by exact_mod_cast hr
  have hk : mag (c^3) ≤ (y:ℝ)^3 := by simpa only [Nat.cast_pow] using upper hy
  apply scalarBound (m.a:ℝ) (m.b:ℝ) (m.d:ℝ) (m.e:ℝ) _ _ _ _ hr'
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hP hQ hq
  · exact_mod_cast hsize
  · have hbb := upper hb
    have hdd := upper hd
    have hee := upper he
    have hnb := nn f.b
    have hnd := nn f.d
    have hne := nn f.e
    exact (mul_le_mul_of_nonneg_right (lower ha) (pow_nonneg hP 3)).trans
      ((leadEstimate c f p q h).trans (by gcongr))

private theorem inBroad (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (m : Major) (hm : majorOK f m = true) (y : ℕ)
    (hy : N (c^3) ≤ (y^3)^2) (hq : mag q ≤ (y:ℝ)) : InBox p q (broad m y) := by
  refine inside (w := broad m y) hq ?_
  simpa [broad] using globalBound c f p q h m hm y hy hq

private def residue (z : Pack) (p q x : G) : G := (z.t:G)*p-x*q

private theorem productId (f : Form) (z : Pack) (p q : G) :
    f.a * residue z p q z.x * residue z p q z.y * residue z p q z.z =
    (z.t:G)^3 * V f p q - err₁ f z*(z.t:G)^2*p^2*q -
      err₂ f z*(z.t:G)*p*q^2 - err₃ f z*q^3 := by
  unfold V residue err₁ err₂ err₃
  ring

private theorem productEstimate (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (z : Pack) :
    mag f.a * mag (residue z p q z.x) * mag (residue z p q z.y) *
      mag (residue z p q z.z) ≤
    (z.t:ℝ)^3 * mag (c^3) + mag (err₁ f z)*(z.t:ℝ)^2*mag p^2*mag q +
      mag (err₂ f z)*(z.t:ℝ)*mag p*mag q^2 + mag (err₃ f z)*mag q^3 := by
  rw [← mMul, ← mMul, ← mMul, productId, h.value]
  refine (mSub _ _).trans (add_le_add ?_ ?_)
  · refine (mSub _ _).trans (add_le_add ?_ ?_)
    · refine (mSub _ _).trans (add_le_add ?_ ?_)
      · rw [mMul, mPow, mNat, mNeg]
      · simp only [mMul,mPow,mNat,le_refl]
    · simp only [mMul,mPow,mNat,le_refl]
  · simp only [mMul,mPow,le_refl]

private theorem smallProduct (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (m : Major) (hm : majorOK f m = true) (z : Pack) (hok : errorOK f m z = true)
    (hp : mag p ≤ (m.r:ℝ)*160000) (hk : N (c^3) ≤ z.k^2) :
    (m.a:ℝ) * mag (residue z p q z.x) * mag (residue z p q z.y) *
      mag (residue z p q z.z) ≤ ((z.k:ℝ)+1)*(z.t:ℝ)^3 := by
  simp only [majorOK, decide_eq_true_eq] at hm
  simp only [errorOK, decide_eq_true_eq] at hok
  obtain ⟨h₁,h₂,h₃,he⟩ := hok
  have ha := lower hm.2.1
  have hr : ((z.e₁:ℝ)*(m.r:ℝ)^2*(z.t:ℝ)^2 +
      (z.e₂:ℝ)*m.r*z.t + z.e₃)*160000^3 ≤ (z.t:ℝ)^3 := by exact_mod_cast he
  have hq : mag q ≤ 160000 := by simpa only [Nat.cast_ofNat] using upper h.small
  have hx := nn (residue z p q z.x)
  have hy := nn (residue z p q z.y)
  have hz := nn (residue z p q z.z)
  have hK := upper hk
  have he₁ := upper h₁
  have he₂ := upper h₂
  have he₃ := upper h₃
  have hnP := nn p
  have hnQ := nn q
  have hn₁ := nn (err₁ f z)
  have hn₂ := nn (err₂ f z)
  have hn₃ := nn (err₃ f z)
  calc
    _ ≤ mag f.a * mag (residue z p q z.x) * mag (residue z p q z.y) *
        mag (residue z p q z.z) := by gcongr
    _ ≤ _ := productEstimate c f p q h z
    _ ≤ (z.t:ℝ)^3 * z.k +
        (z.e₁:ℝ)*(z.t:ℝ)^2*((m.r:ℝ)*160000)^2*160000 +
        (z.e₂:ℝ)*z.t*((m.r:ℝ)*160000)*160000^2 + (z.e₃:ℝ)*160000^3 := by gcongr
    _ ≤ _ := by linarith only [hr]

private theorem sep (z : Pack) (p q x y : G) (n : ℕ)
    (h : n^2 ≤ N (x-y)) (hne : mag (residue z p q x) ≤ mag (residue z p q y)) :
    (n:ℝ)*mag q ≤ 2 * mag (residue z p q y) := by
  have hid : (x-y)*q = residue z p q y - residue z p q x := by
    unfold residue
    ring
  calc
    _ ≤ mag (x-y)*mag q := mul_le_mul_of_nonneg_right (lower h) (nn _)
    _ = mag (residue z p q y - residue z p q x) := by rw [← mMul,hid]
    _ ≤ _ := (mSub _ _).trans (by linarith only [hne])

private theorem nearBound (z : Pack) (p q x y v : G) (a b d : ℕ)
    (hb : b^2 ≤ N (x-y)) (hd : d^2 ≤ N (x-v))
    (hy : mag (residue z p q x) ≤ mag (residue z p q y))
    (hv : mag (residue z p q x) ≤ mag (residue z p q v))
    (hprod : (a:ℝ)*mag (residue z p q x)*mag (residue z p q y)*
       mag (residue z p q v) ≤ ((z.k:ℝ)+1)*(z.t:ℝ)^3) :
    mag (residue z p q x) * (↑(a*b*d):ℝ) * mag q^2 ≤ (↑(width z * z.t):ℝ) := by
  have h₁ := sep z p q x y b hb hy
  have h₂ := sep z p q x v d hd hv
  have hx := nn (residue z p q x)
  have hy' := nn (residue z p q y)
  have hq := nn q
  calc
    _ = (a:ℝ)*mag (residue z p q x)*((b:ℝ)*mag q)*((d:ℝ)*mag q) := by
      push_cast
      ring
    _ ≤ (a:ℝ)*mag (residue z p q x)*(2*mag (residue z p q y))*
        (2*mag (residue z p q v)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
        (by positivity) (by positivity)
    _ ≤ _ := by
      unfold width
      push_cast
      linarith only [hprod]

private theorem cover (z : Pack) (p q x : G) (b : ℕ)
    {rad : ℕ} (hq : mag q ≤ (rad:ℝ))
    (hnear : mag (residue z p q x)*(b:ℝ)*mag q^2 ≤ (↑(width z * z.t):ℝ))
    (ys : List ℕ) (l : ℕ) (hl : (l:ℝ) < mag q) (hy : reaches rad l ys = true) :
    ∃ w ∈ strips z x b l ys, InBox p q w := by
  induction ys generalizing l with
  | nil =>
    simp only [reaches, decide_eq_true_eq] at hy
    have ht : (rad:ℝ) ≤ l := by exact_mod_cast hy
    exact (not_le.mpr hl (hq.trans ht)).elim
  | cons y ys ih =>
    rw [strips]
    rcases le_or_gt (mag q) (y:ℝ) with hqy | hqy
    · refine ⟨_, List.mem_cons_self, inside (w := ⟨x,z.t,y,width z,b*l^2⟩) hqy ?_⟩
      change mag (residue z p q x) * (↑(b*l^2):ℝ) ≤ (↑(width z * z.t):ℝ)
      rw [Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg l) hl.le 2)
        (mul_nonneg (nn _) (Nat.cast_nonneg _))).trans hnear
    · rw [reaches] at hy
      obtain ⟨w,hw,hh⟩ := ih y hqy hy
      exact ⟨w,List.mem_cons_of_mem _ hw,hh⟩

private theorem swapSep {x y : G} {n : ℕ} (h : n^2 ≤ N (x-y)) :
    n^2 ≤ N (y-x) := by
  have hm : mag (y-x) = mag (x-y) := by
    rw [← neg_sub x y, mNeg]
  have ht : (N (y-x):ℝ) = N (x-y) := by rw [← sqMag, ← sqMag, hm]
  rw [show N (y-x) = N (x-y) by exact_mod_cast ht]
  exact h

private theorem closest (x y z : ℝ) :
    (x ≤ y ∧ x ≤ z) ∨ (y ≤ x ∧ y ≤ z) ∨ (z ≤ x ∧ z ≤ y) := by
  rcases le_total x y with h | h
  · rcases le_total x z with k | k
    · exact .inl ⟨h,k⟩
    · exact .inr (.inr ⟨k,k.trans h⟩)
  · rcases le_total y z with k | k
    · exact .inr (.inl ⟨h,k⟩)
    · exact .inr (.inr ⟨k.trans h,k⟩)

private theorem tight (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (m : Major) (hm : majorOK f m = true) (z : Pack)
    (hh : checkPack c f m z = true)
    (hp : mag p ≤ (m.r:ℝ)*160000) (hq : mag q ≤ (m.rad:ℝ)) :
    ∃ w ∈ broad m z.lo :: cuts m z, InBox p q w := by
  simp only [checkPack, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨hlo,hk,hxy,hxz,hyz⟩,hok,hxs,hys,hzs⟩ := hh
  rcases le_or_gt (mag q) (z.lo:ℝ) with hlow | hlow
  · exact ⟨_,List.mem_cons_self,inBroad c f p q h m hm z.lo hlo hlow⟩
  have hprod := smallProduct c f p q h m hm z hok hp hk
  unfold cuts
  rcases closest (mag (residue z p q z.x)) (mag (residue z p q z.y))
      (mag (residue z p q z.z)) with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hc := nearBound z p q z.x z.y z.z m.a z.xy z.xz hxy hxz ha hb hprod
    obtain ⟨w,hw,hi⟩ := cover z p q z.x _ hq hc z.xs z.lo hlow hxs
    exact ⟨w,List.mem_cons_of_mem _ (List.mem_append_left _ hw),hi⟩
  · have hc := nearBound z p q z.y z.x z.z m.a z.xy z.yz (swapSep hxy) hyz ha hb
      (by convert hprod using 1 <;> ring)
    obtain ⟨w,hw,hi⟩ := cover z p q z.y _ hq hc z.ys z.lo hlow hys
    exact ⟨w,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hw)),hi⟩
  · have hc := nearBound z p q z.z z.x z.y m.a z.xz z.yz (swapSep hxz) (swapSep hyz)
      ha hb (by convert hprod using 1 <;> ring)
    obtain ⟨w,hw,hi⟩ := cover z p q z.z _ hq hc z.zs z.lo hlow hzs
    exact ⟨w,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hw)),hi⟩

theorem sound (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (_ha : f.a ≠ 0) (z : Cert) (hz : check c f z = true) :
    ∃ w ∈ boxes z, InBox p q w := by
  rcases z with ⟨m,pack⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨hm,⟨⟨hg,hRad⟩,_⟩,hs⟩ := hz
  have hq : mag q ≤ (m.rad:ℝ) := by
    apply upper
    rw [hRad]
    split
    · exact h.sharp (by assumption)
    · exact h.small
  cases pack with
  | none =>
    change ∃ w ∈ [broad m m.rad], InBox p q w
    exact ⟨_,List.mem_cons_self,inBroad c f p q h m hm m.rad hg hq⟩
  | some z =>
    have hp := globalBound c f p q h m hm m.rad hg hq
    have hle : (m.rad:ℝ) ≤ 160000 := by
      rw [hRad]
      split <;> norm_num
    exact tight c f p q h m hm z hs
      (hp.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))) hq

end GQ7L.Windows
