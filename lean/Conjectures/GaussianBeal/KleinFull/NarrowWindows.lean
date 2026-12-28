import Conjectures.GaussianBeal.KleinFull.Grid
import Conjectures.GaussianBeal.KleinFull.Split

namespace GKlein.Cub.Narrow

structure Box where
  r : G
  t : ℕ
  y : ℕ
  s : ℕ
  d : ℕ

def InBox (p q : G) (w : Box) : Prop :=
  N q ≤ w.y^2 ∧ N ((w.t : G)*p-w.r*q)*w.d^2 ≤ (w.s*w.t)^2

private theorem boxMul (x y : G) : N (x*y) = N x * N y := by
  unfold N
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

private theorem boxCast (t : ℕ) : N (t : G) = t^2 := by
  unfold N
  rw [Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two] <;> simp

private theorem boxSub (x y : G) : N (x-y) ≤ 2 * (N x + N y) := by
  have hp : N (x-y) + N (x+y) = 2 * (N x + N y) := by
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, N, GaussianInt.abs_natCast_norm]
    simp only [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]
    ring
  exact (Nat.le_add_right _ _).trans hp.le

theorem boxBound (p q : G) (u : Box) (h : InBox p q u) (a b : G) :
    u.t^2 * N (a*q-b*p) * u.d^2 ≤
      2 * (N ((u.t : G)*a-u.r*b) * u.y^2 * u.d^2 + N b * (u.s*u.t)^2) := by
  have he : (u.t : G) * (a*q-b*p) =
      ((u.t : G)*a-u.r*b)*q - b*((u.t : G)*p-u.r*q) := by ring
  calc
    _ = N (((u.t : G)*a-u.r*b)*q - b*((u.t : G)*p-u.r*q)) * u.d^2 := by
      rw [← he, boxMul, boxCast]
    _ ≤ 2 * (N (((u.t : G)*a-u.r*b)*q) +
        N (b*((u.t : G)*p-u.r*q))) * u.d^2 :=
      Nat.mul_le_mul_right _ (boxSub _ _)
    _ = 2 * (N ((u.t : G)*a-u.r*b) * N q * u.d^2 +
        N b * (N ((u.t : G)*p-u.r*q) * u.d^2)) := by
      rw [boxMul ((u.t : G)*a-u.r*b) q, boxMul b ((u.t : G)*p-u.r*q)]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.1))
      (Nat.mul_le_mul_left _ h.2))

/-- A certificate for three approximations to the roots of an integral
    binary cubic defining a Thue equation with right hand side 1. -/
structure Pack where
  a : ℕ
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

private def err₁ (f : Split.Raw) (z : Pack) : G :=
  f.b*(z.t:G)+f.a*(z.x+z.y+z.z)

private def err₂ (f : Split.Raw) (z : Pack) : G :=
  f.d*(z.t:G)^2-f.a*(z.x*z.y+z.x*z.z+z.y*z.z)

private def err₃ (f : Split.Raw) (z : Pack) : G :=
  f.e*(z.t:G)^3+f.a*z.x*z.y*z.z

private def width (z : Pack) : ℕ := 9*z.t^2

private def scale (z : Pack) (b l : ℕ) : ℕ := max (8*z.t^2) (2*b*(l^2+1))

private def strips (z : Pack) (r : G) (b : ℕ) : ℕ → List ℕ → List Box
  | _, [] => []
  | l, y :: ys => ⟨r,z.t,y,width z,scale z b l⟩ :: strips z r b y ys

private def reaches (rad : ℕ) : ℕ → List ℕ → Bool
  | l, [] => decide (rad ≤ l)
  | _, y :: ys => reaches rad y ys

def boxes (z : Pack) : List Box :=
  strips z z.x (z.a*z.xy*z.xz) 0 z.xs ++
  (strips z z.y (z.a*z.xy*z.yz) 0 z.ys ++
   strips z z.z (z.a*z.xz*z.yz) 0 z.zs)

def checkPack (f : Split.Raw) (I J : ℕ) (z : Pack) : Bool :=
  decide (1 ≤ z.a ∧ z.a^2 ≤ N f.a ∧
    z.xy^2 ≤ N (z.x-z.y) ∧ z.xz^2 ≤ N (z.x-z.z) ∧ z.yz^2 ≤ N (z.y-z.z)) &&
  (decide (N (err₁ f z) ≤ z.e₁^2 ∧ N (err₂ f z) ≤ z.e₂^2 ∧ N (err₃ f z) ≤ z.e₃^2 ∧
   8*(z.e₁*z.t^2*I^2*J + z.e₂*z.t*I*J^2 + z.e₃*J^3) ≤ z.t^3) &&
   (reaches J 0 z.xs && (reaches J 0 z.ys && reaches J 0 z.zs)))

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

private def residue (z : Pack) (p q x : G) : G := (z.t:G)*p-x*q

private theorem productId (f : Split.Raw) (z : Pack) (p q : G) :
    f.a * residue z p q z.x * residue z p q z.y * residue z p q z.z =
    (z.t:G)^3 * f.val p q - err₁ f z*(z.t:G)^2*p^2*q -
      err₂ f z*(z.t:G)*p*q^2 - err₃ f z*q^3 := by
  unfold Split.Raw.val residue err₁ err₂ err₃
  ring

private theorem productEstimate (f : Split.Raw) (p q : G) (h : f.val p q = 1)
    (z : Pack) :
    mag f.a * mag (residue z p q z.x) * mag (residue z p q z.y) *
      mag (residue z p q z.z) ≤
    (z.t:ℝ)^3 + mag (err₁ f z)*(z.t:ℝ)^2*mag p^2*mag q +
      mag (err₂ f z)*(z.t:ℝ)*mag p*mag q^2 + mag (err₃ f z)*mag q^3 := by
  rw [← mMul, ← mMul, ← mMul, productId, h, mul_one]
  refine (mSub _ _).trans (add_le_add ?_ ?_)
  · refine (mSub _ _).trans (add_le_add ?_ ?_)
    · refine (mSub _ _).trans (add_le_add ?_ ?_)
      · rw [mPow, mNat]
      · simp only [mMul,mPow,mNat,le_refl]
    · simp only [mMul,mPow,mNat,le_refl]
  · simp only [mMul,mPow,le_refl]

private theorem smallProduct (f : Split.Raw) (p q : G) (h : f.val p q = 1)
    (z : Pack) (I J : ℕ) (hp : mag p ≤ (I:ℝ)) (hq : mag q ≤ (J:ℝ))
    (ha : z.a^2 ≤ N f.a)
    (h₁ : N (err₁ f z) ≤ z.e₁^2) (h₂ : N (err₂ f z) ≤ z.e₂^2)
    (h₃ : N (err₃ f z) ≤ z.e₃^2)
    (he : 8*(z.e₁*z.t^2*I^2*J + z.e₂*z.t*I*J^2 + z.e₃*J^3) ≤ z.t^3) :
    8*((z.a:ℝ) * mag (residue z p q z.x) * mag (residue z p q z.y) *
      mag (residue z p q z.z)) ≤ 9*(z.t:ℝ)^3 := by
  have ha' := lower ha
  have hr : 8*((z.e₁:ℝ)*z.t^2*I^2*J+(z.e₂:ℝ)*z.t*I*J^2+(z.e₃:ℝ)*J^3)
      ≤ (z.t:ℝ)^3 := by exact_mod_cast he
  have hx := nn (residue z p q z.x)
  have hy := nn (residue z p q z.y)
  have hz := nn (residue z p q z.z)
  have he₁ := upper h₁
  have he₂ := upper h₂
  have he₃ := upper h₃
  have hnP := nn p
  have hnQ := nn q
  have hn₁ := nn (err₁ f z)
  have hn₂ := nn (err₂ f z)
  have hn₃ := nn (err₃ f z)
  calc
    _ ≤ 8*(mag f.a * mag (residue z p q z.x) * mag (residue z p q z.y) *
        mag (residue z p q z.z)) := by gcongr
    _ ≤ 8*((z.t:ℝ)^3 + mag (err₁ f z)*(z.t:ℝ)^2*mag p^2*mag q +
        mag (err₂ f z)*(z.t:ℝ)*mag p*mag q^2 + mag (err₃ f z)*mag q^3) :=
      mul_le_mul_of_nonneg_left (productEstimate f p q h z) (by norm_num)
    _ ≤ 8*((z.t:ℝ)^3 + (z.e₁:ℝ)*(z.t:ℝ)^2*I^2*J +
        (z.e₂:ℝ)*z.t*I*J^2+(z.e₃:ℝ)*J^3) := by gcongr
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

private theorem nearBound (z : Pack) (p q x y v : G) (a b d : ℕ) (ha : 1 ≤ a)
    (hb : b^2 ≤ N (x-y)) (hd : d^2 ≤ N (x-v))
    (hy : mag (residue z p q x) ≤ mag (residue z p q y))
    (hv : mag (residue z p q x) ≤ mag (residue z p q v))
    (hprod : 8*((a:ℝ)*mag (residue z p q x)*mag (residue z p q y)*
       mag (residue z p q v)) ≤ 9*(z.t:ℝ)^3) :
    ∀ l : ℕ, l^2 < N q →
       mag (residue z p q x) * (scale z (a*b*d) l:ℝ) ≤ (↑(width z * z.t):ℝ) := by
  have h₁ := sep z p q x y b hb hy
  have h₂ := sep z p q x v d hd hv
  have hx := nn (residue z p q x)
  have hy' := nn (residue z p q y)
  have hv' := nn (residue z p q v)
  have hq := nn q
  intro l hl
  unfold scale
  rcases le_total (8*z.t^2) (2*(a*b*d)*(l^2+1)) with he|he
  · rw [max_eq_right he]
    have hn : (l:ℝ)^2+1 ≤ mag q^2 := by rw [sqMag];exact_mod_cast hl
    calc
      _ = 2*((a:ℝ)*mag (residue z p q x)*b*d)*((l:ℝ)^2+1) := by push_cast;ring
      _ ≤ 2*((a:ℝ)*mag (residue z p q x)*b*d)*mag q^2 := by gcongr
      _ = 2*((a:ℝ)*mag (residue z p q x)*((b:ℝ)*mag q)*((d:ℝ)*mag q)) := by ring
      _ ≤ 2*((a:ℝ)*mag (residue z p q x)*(2*mag (residue z p q y))*
        (2*mag (residue z p q v))) := by gcongr
      _ ≤ _ := by unfold width; push_cast;linarith only [hprod]
  · rw [max_eq_left he]
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    have ht : 8*mag (residue z p q x)^3 ≤ 9*(z.t:ℝ)^3 := by
      refine le_trans ?_ hprod
      rw [show 8*mag (residue z p q x)^3 =
        8*(1*mag (residue z p q x)*mag (residue z p q x)*mag (residue z p q x)) by ring]
      gcongr
    have he' : 8*mag (residue z p q x) ≤ 9*(z.t:ℝ) := by
      by_contra! ht'
      have hh := pow_lt_pow_left₀ ht' (by positivity) (show (3:ℕ) ≠ 0 by decide)
      linarith only [hh,ht,pow_nonneg (Nat.cast_nonneg (α:=ℝ) z.t) 3]
    have hab := mul_le_mul_of_nonneg_right he' (sq_nonneg (z.t:ℝ))
    unfold width
    push_cast
    linarith only [hab]

private theorem cover (z : Pack) (p q x : G) (b : ℕ)
    {rad : ℕ} (hq : mag q ≤ (rad:ℝ))
    (hnear : ∀ l : ℕ, l^2 < N q →
       mag (residue z p q x)*(scale z b l:ℝ) ≤ (↑(width z * z.t):ℝ))
    (ys : List ℕ) (l : ℕ) (hl : l^2 < N q) (hy : reaches rad l ys = true) :
    ∃ w ∈ strips z x b l ys, InBox p q w := by
  induction ys generalizing l with
  | nil =>
    simp only [reaches, decide_eq_true_eq] at hy
    have ht : (rad:ℝ) ≤ l := by exact_mod_cast hy
    exact (not_le.mpr hl (magUpper (hq.trans ht))).elim
  | cons y ys ih =>
    rw [strips]
    rcases le_or_gt (mag q) (y:ℝ) with hqy | hqy
    · exact ⟨_, List.mem_cons_self, inside (w := ⟨x,z.t,y,width z,scale z b l⟩)
        hqy (hnear l hl)⟩
    · rw [reaches] at hy
      have hny : y^2 < N q := lt_of_not_ge (fun h => hqy.not_ge (upper h))
      obtain ⟨w,hw,hh⟩ := ih y hny hy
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

theorem cover_all {f : Split.Raw} {p q : G} (h : f.val p q = 1)
    {I J : ℕ} (hp : N p ≤ I^2) (hq : N q ≤ J^2) (hne : q ≠ 0) {z : Pack}
    (hh : checkPack f I J z = true) : ∃ w ∈ boxes z, InBox p q w := by
  simp only [checkPack, Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨ha0,hu,hxy,hxz,hyz⟩,⟨h₁,h₂,h₃,he⟩,hxs,hys,hzs⟩ := hh
  have hl : (0:ℕ)^2 < N q := by simpa using (Metric.nz q).mpr hne
  have hprod := smallProduct f p q h z I J (upper hp) (upper hq) hu h₁ h₂ h₃ he
  unfold boxes
  rcases closest (mag (residue z p q z.x)) (mag (residue z p q z.y))
      (mag (residue z p q z.z)) with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hc := nearBound z p q z.x z.y z.z z.a z.xy z.xz ha0 hxy hxz ha hb hprod
    obtain ⟨w,hw,hi⟩ := cover z p q z.x _ (upper hq) hc z.xs 0 hl hxs
    exact ⟨w,List.mem_append_left _ hw,hi⟩
  · have hc := nearBound z p q z.y z.x z.z z.a z.xy z.yz ha0 (swapSep hxy) hyz ha hb
      (by convert hprod using 1 <;> ring)
    obtain ⟨w,hw,hi⟩ := cover z p q z.y _ (upper hq) hc z.ys 0 hl hys
    exact ⟨w,List.mem_append_right _ (List.mem_append_left _ hw),hi⟩
  · have hc := nearBound z p q z.z z.x z.y z.a z.xz z.yz ha0 (swapSep hxz) (swapSep hyz)
      ha hb (by convert hprod using 1 <;> ring)
    obtain ⟨w,hw,hi⟩ := cover z p q z.z _ (upper hq) hc z.zs 0 hl hzs
    exact ⟨w,List.mem_append_right _ (List.mem_append_right _ hw),hi⟩

end GKlein.Cub.Narrow
