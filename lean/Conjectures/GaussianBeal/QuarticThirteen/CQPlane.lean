import Conjectures.GaussianBeal.QuarticThirteen.CQMetric

namespace QuarticOdd.Plane

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def top (a : ℤ) : ℤ := (Nat.sqrt a.toNat : ℤ)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def bot (a : ℤ) : ℤ := if a ≤ 0 then 0 else top (a-1)+1

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def along (w P lo hi : ℤ) : List ℤ :=
  let a := -((w-lo) / P)
  let b := (hi-w) / P
  (List.range (b-a+1).toNat).map fun n : ℕ => a + (n:ℤ)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def strip (D : G) (T P : ℤ) (R0 : G) (k : ℤ) : List G :=
  let x := R0.re + P*k
  let U := x*x-D.re+T
  if U < 0 then [] else
    let Y := top U
    let lo := if x = 0 then 0 else max (-Y) (-((T-D.im)/(2*x)))
    let hi := if x = 0 then Y else min Y ((D.im+T)/(2*x))
    (along R0.im P lo hi).filterMap fun j =>
      let y := R0.im + P*j
      if x*x-D.re-T ≤ y*y then some (⟨k,j⟩ : G) else none

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def search (D : G) (T P : ℕ) (R0 : G) : List G :=
  let L := (Nat.sqrt (N D) : ℤ)
  let lo := bot ((L + D.re - 2*(T:ℤ)+1) / 2)
  let hi := top ((L + 1 + D.re + 2*(T:ℤ)) / 2)
  (along R0.re P lo hi).flatMap (strip D T P R0)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem along_mem (w P lo hi k : ℤ) (hp : 0 < P)
    (hl : lo ≤ w + P*k) (hh : w + P*k ≤ hi) :
    k ∈ along w P lo hi := by
  have ha : -k ≤ (w-lo) / P := by
    apply (Int.le_ediv_iff_mul_le hp).mpr
    linarith
  have hb : k ≤ (hi-w) / P := by
    apply (Int.le_ediv_iff_mul_le hp).mpr
    linarith
  unfold along
  apply List.mem_map.mpr
  refine ⟨(k + (w-lo) / P).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem top_bound (x a : ℤ) (h : x*x ≤ a) : x ≤ top a := by
  have hs : a < (top a+1)^2 := by
    have ht : (a.toNat : ℤ) < (top a+1)^2 := by
      unfold top
      exact_mod_cast Nat.lt_succ_sqrt' a.toNat
    omega
  by_contra! hu
  have hp : 0 ≤ top a := by unfold top; positivity
  have hx : top a + 1 ≤ x := by omega
  nlinarith only [hs, h, pow_le_pow_left₀ (by omega : 0 ≤ top a+1) hx 2]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem bot_bound (x a : ℤ) (hx : 0 ≤ x) (h : a ≤ x*x) : bot a ≤ x := by
  unfold bot
  split
  · exact hx
  · have hs : top (a-1)^2 ≤ a-1 := by
      have ht : top (a-1)^2 ≤ ((a-1).toNat : ℤ) := by
        unfold top
        exact_mod_cast Nat.sqrt_le' (a-1).toNat
      omega
    by_contra! hu
    have hz : x ≤ top (a-1) := by omega
    nlinarith only [hs, h, pow_le_pow_left₀ hx hz 2]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem intN (z : G) : (N z : ℤ) = z.re*z.re+z.im*z.im := by
  rw [Geo.NZ]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem bounds (D z : G) (T : ℕ) (hd : N (z^2-D) ≤ T^2) :
    (Nat.sqrt (N D) : ℤ)-(T:ℤ) ≤ z.re*z.re+z.im*z.im ∧
    z.re*z.re+z.im*z.im ≤ (Nat.sqrt (N D) : ℤ)+1+(T:ℤ) ∧
    D.re-(T:ℤ) ≤ z.re*z.re-z.im*z.im ∧ z.re*z.re-z.im*z.im ≤ D.re+(T:ℤ) ∧
    D.im-(T:ℤ) ≤ 2*z.re*z.im ∧ 2*z.re*z.im ≤ D.im+(T:ℤ) := by
  obtain ⟨hr,hi,hrr,hii⟩ := Geo.scale _ T hd
  have hx := And.intro hrr hr
  have hy := And.intro hii hi
  rw [sq,Zsqrtd.re_sub,Zsqrtd.re_mul] at hx
  rw [sq,Zsqrtd.im_sub,Zsqrtd.im_mul] at hy
  have hl : N D ≤ (N z+T)^2 := by
    have q := Geo.triangle (z^2) (-(z^2-D)) (normPow _ 2).le (b:=T) (by rw [normNeg];exact hd)
    simpa using q
  have hu : (N z)^2 ≤ (Nat.sqrt (N D)+1+T)^2 := by
    have q := Geo.triangle D (z^2-D) (a:=Nat.sqrt (N D)+1) (Nat.lt_succ_sqrt' (N D)).le hd
    rw [add_sub_cancel, normPow] at q
    exact q
  have l : Nat.sqrt (N D) ≤ N z + T := by
    nlinarith only [(Nat.sqrt_le' (N D)).trans hl]
  have u : N z ≤ Nat.sqrt (N D)+1+T := by nlinarith only [hu]
  have h₁ : (Nat.sqrt (N D) : ℤ) - (T:ℤ) ≤ (N z:ℤ) := by omega
  have h₂ : (N z:ℤ) ≤ (Nat.sqrt (N D) : ℤ)+1+(T:ℤ) := by omega
  rw [intN] at h₁ h₂
  refine ⟨h₁,h₂,?_,?_,?_,?_⟩ <;> linarith only [hx.1,hx.2,hy.1,hy.2]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem strip_mem (D : G) (T P : ℤ) (R0 : G) (k j x y : ℤ)
    (hp : 0 < P) (ex : x = R0.re+P*k) (ey : y = R0.im+P*j)
    (hr : 0 ≤ x) (hi : x = 0 → 0 ≤ y)
    (h₁ : D.re-T ≤ x*x-y*y) (h₂ : x*x-y*y ≤ D.re+T)
    (h₃ : D.im-T ≤ 2*x*y) (h₄ : 2*x*y ≤ D.im+T) :
    (⟨k,j⟩ : G) ∈ strip D T P R0 k := by
  have hy : y*y ≤ x*x-D.re+T := by omega
  have hu : 0 ≤ x*x-D.re+T := (mul_self_nonneg y).trans hy
  have yp := top_bound _ _ hy
  have yn := top_bound (-y) (x*x-D.re+T) (by rw [neg_mul_neg]; exact hy)
  unfold strip
  dsimp only
  rw [← ex, ite_eq_right hu.not_gt]
  apply List.mem_filterMap.mpr
  refine ⟨j, along_mem _ _ _ _ _ hp ?_ ?_, ?_⟩
  · rw [← ey]
    split
    · exact hi ‹x = 0›
    · have hx : 0 < 2*x := by omega
      have h : -y ≤ (T-D.im)/(2*x) := by
        apply (Int.le_ediv_iff_mul_le hx).mpr
        linarith only [h₃]
      exact max_le (by omega) (by omega)
  · rw [← ey]
    split
    · exact yp
    · have hx : 0 < 2*x := by omega
      exact le_min yp ((Int.le_ediv_iff_mul_le hx).mpr (by linarith only [h₄]))
  · rw [← ey, ite_eq_left (by omega : x*x-D.re-T ≤ y*y)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem complete (D : G) (T P : ℕ) (R0 t : G) (hp : 0 < P)
    (hr : 0 ≤ (R0+(P:G)*t).re)
    (hi : (R0+(P:G)*t).re = 0 → 0 ≤ (R0+(P:G)*t).im)
    (hd : N ((R0+(P:G)*t)^2-D) ≤ T^2) : t ∈ search D T P R0 := by
  let z := R0+(P:G)*t
  have hp' : (0:ℤ) < P := by exact_mod_cast hp
  have hx : z.re = R0.re + (P:ℤ)*t.re := by simp [z]
  have hy : z.im = R0.im + (P:ℤ)*t.im := by simp [z]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := bounds D z T hd
  change 0 ≤ z.re at hr
  unfold search
  apply List.mem_flatMap.mpr
  refine ⟨t.re, along_mem _ _ _ _ _ hp' ?_ ?_,
    strip_mem D T P R0 t.re t.im z.re z.im hp' hx hy hr hi h₃ h₄ h₅ h₆⟩
  · rw [← hx]
    apply bot_bound _ _ hr
    omega
  · rw [← hx]
    apply top_bound
    omega

end QuarticOdd.Plane
