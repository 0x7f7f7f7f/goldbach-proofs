import Conjectures.GaussianBeal.KleinFull.Coords
import Conjectures.GaussianBeal.KleinFull.Packed

namespace GKlein.Cub.Plane

private def top (a : ℤ) : ℤ := (Nat.sqrt a.toNat : ℤ)

private def bot (a : ℤ) : ℤ := if a ≤ 0 then 0 else top (a-1)+1

private def along (w P lo hi : ℤ) : List ℤ :=
  let a := -((w-lo) / P)
  let b := (hi-w) / P
  (List.range (b-a+1).toNat).map fun n : ℕ => a + (n:ℤ)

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

def search (D : G) (T P : ℕ) (R0 : G) : List G :=
  let L := (Nat.sqrt (N D) : ℤ)
  let lo := bot ((L + D.re - 2*(T:ℤ)+1) / 2)
  let hi := top ((L + 1 + D.re + 2*(T:ℤ)) / 2)
  (along R0.re P lo hi).flatMap (strip D T P R0)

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

private theorem castN (z : G) : (N z : ℝ) = ‖(z:ℂ)‖^2 := by
  rw [N, GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm,
      Complex.normSq_eq_norm_sq]

private theorem intN (z : G) : (N z : ℤ) = z.re*z.re+z.im*z.im := by
  rw [N, GaussianInt.natCast_natAbs_norm, Int.cast_id, Zsqrtd.norm_def]
  ring

theorem bounds (D z : G) (T : ℕ) (hd : N (z^2-D) ≤ T^2) :
    (Nat.sqrt (N D) : ℤ)-(T:ℤ) ≤ z.re*z.re+z.im*z.im ∧
    z.re*z.re+z.im*z.im ≤ (Nat.sqrt (N D) : ℤ)+1+(T:ℤ) ∧
    D.re-(T:ℤ) ≤ z.re*z.re-z.im*z.im ∧ z.re*z.re-z.im*z.im ≤ D.re+(T:ℤ) ∧
    D.im-(T:ℤ) ≤ 2*z.re*z.im ∧ 2*z.re*z.im ≤ D.im+(T:ℤ) := by
  have h : ‖((z^2-D : G) : ℂ)‖ ≤ (T:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← castN]
    exact_mod_cast hd
  have hreal : |((z^2-D : G).re : ℝ)| ≤ (T:ℝ) := by
    rw [GaussianInt.intCast_re]
    exact (Complex.abs_re_le_norm _).trans h
  have himag : |((z^2-D : G).im : ℝ)| ≤ (T:ℝ) := by
    rw [GaussianInt.intCast_im]
    exact (Complex.abs_im_le_norm _).trans h
  have hx : |(z^2-D : G).re| ≤ (T:ℤ) := by exact_mod_cast hreal
  have hy : |(z^2-D : G).im| ≤ (T:ℤ) := by exact_mod_cast himag
  rw [sq,Zsqrtd.re_sub,Zsqrtd.re_mul,abs_le] at hx
  rw [sq,Zsqrtd.im_sub,Zsqrtd.im_mul,abs_le] at hy
  have hl : (Nat.sqrt (N D) : ℝ) ≤ ‖(D:ℂ)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← castN]
    exact_mod_cast Nat.sqrt_le' (N D)
  have hu : ‖(D:ℂ)‖ ≤ (Nat.sqrt (N D) : ℝ)+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← castN]
    exact_mod_cast (Nat.lt_succ_sqrt' (N D)).le
  rw [map_sub, map_pow] at h
  have hn := abs_le.mp ((abs_norm_sub_norm_le ((z:ℂ)^2) (D:ℂ)).trans h)
  rw [norm_pow, ← castN] at hn
  have h₁ : (Nat.sqrt (N D) : ℤ) - (T:ℤ) ≤ (N z:ℤ) := by
    have ht : (Nat.sqrt (N D) : ℝ) - (T:ℝ) ≤ (N z:ℝ) := by linarith only [hn.1,hl]
    exact_mod_cast ht
  have h₂ : (N z:ℤ) ≤ (Nat.sqrt (N D) : ℤ)+1+(T:ℤ) := by
    have ht : (N z:ℝ) ≤ (Nat.sqrt (N D) : ℝ)+1+(T:ℝ) := by linarith only [hn.2,hu]
    exact_mod_cast ht
  rw [intN] at h₁ h₂
  refine ⟨h₁,h₂,?_,?_,?_,?_⟩ <;> linarith only [hx.1,hx.2,hy.1,hy.2]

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

end GKlein.Cub.Plane


namespace GKlein.Cub.Rapid

def seed (n : ℕ) : ℕ := (if Nat.blt n 68719476736 then (if Nat.blt n 262144 then (if Nat.blt n 1024 then (if Nat.blt n 64 then (if Nat.blt n 16 then (if Nat.blt n 4 then 2 else 4) else 8) else (if Nat.blt n 256 then 16 else 32)) else (if Nat.blt n 16384 then (if Nat.blt n 4096 then 64 else 128) else (if Nat.blt n 65536 then 256 else 512))) else (if Nat.blt n 268435456 then (if Nat.blt n 16777216 then (if Nat.blt n 4194304 then (if Nat.blt n 1048576 then 1024 else 2048) else 4096) else (if Nat.blt n 67108864 then 8192 else 16384)) else (if Nat.blt n 4294967296 then (if Nat.blt n 1073741824 then 32768 else 65536) else (if Nat.blt n 17179869184 then 131072 else 262144)))) else (if Nat.blt n 18014398509481984 then (if Nat.blt n 70368744177664 then (if Nat.blt n 4398046511104 then (if Nat.blt n 1099511627776 then (if Nat.blt n 274877906944 then 524288 else 1048576) else 2097152) else (if Nat.blt n 17592186044416 then 4194304 else 8388608)) else (if Nat.blt n 1125899906842624 then (if Nat.blt n 281474976710656 then 16777216 else 33554432) else (if Nat.blt n 4503599627370496 then 67108864 else 134217728))) else (if Nat.blt n 18446744073709551616 then (if Nat.blt n 1152921504606846976 then (if Nat.blt n 288230376151711744 then (if Nat.blt n 72057594037927936 then 268435456 else 536870912) else 1073741824) else (if Nat.blt n 4611686018427387904 then 2147483648 else 4294967296)) else (if Nat.blt n 295147905179352825856 then (if Nat.blt n 73786976294838206464 then 8589934592 else 17179869184) else (if Nat.blt n 1180591620717411303424 then 34359738368 else 68719476736)))))
def step (n x : ℕ) : ℕ := Nat.div (Nat.add x (Nat.div n x)) 2
def unroll (n x : ℕ) : ℕ :=
  let y := step n (step n (step n (step n (step n x))))
  let z := if Nat.blt n (Nat.mul y y) then Nat.sub y 1 else y
  if z*z ≤ n ∧ n < (z+1)*(z+1) then z else n.sqrt
def root (n : ℕ) := unroll n (seed n)
lemma root_eq (n : ℕ) : root n = n.sqrt := by
  unfold root unroll
  dsimp only
  split <;> split <;> first | rfl | exact Nat.eq_sqrt.mpr (by assumption)

private def shortWeight (n : ℕ) : ℕ :=
  if n ≤ 135 then (0x820820820820830c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c31041041041041041041041041041041041041041451451451451451451451861861861861c71c71c720820924928a2cb30d3d04d7840 >>> (6*n)) % 64 else root (1140/n)

set_option maxHeartbeats 5000000 in
private lemma shortWeight_eq (n : ℕ) : shortWeight n = Nat.sqrt (1140/n) := by
  unfold shortWeight
  split
  · interval_cases n <;> decide +kernel
  · exact root_eq _
def wt (a : G) : ℕ := shortWeight (fastN a)
def width (a : G) : ℕ := 2*wt a+2
def dAt (a b : G) (x y : ℕ) : G :=
  let w := emit (mul (sq (e b)) (e (star a)))
  let n := (fastN a:ℤ)
  ⟨w.re/n - (wt a:ℤ) + (x:ℤ),w.im/n - (wt a:ℤ) + (y:ℤ)⟩

def triple (i : ℕ) : G × G × G :=
  let ai := i / 8100
  let a := Coords.aAt ai
  let j := i % 8100
  let b := Coords.bAt ai (j / width a / width a)
  (a,b,dAt a b (j / width a % width a) (j % width a))

def active (i : ℕ) : Bool :=
  let a := Coords.aAt (i/8100)
  decide (fastN a ≤ 135 ∧ i % 8100 / width a / width a < fastN a)

lemma width_eq (a : G) : width a=Coords.w a := by
  rw [width,wt,shortWeight_eq,fastN_eq]
  rfl

lemma dAt_eq (a b : G) (x y : ℕ) : dAt a b x y=Coords.dAt a b x y := by
  have hn : (N a:ℤ)=a.norm := GaussianInt.abs_natCast_norm a
  simp only [dAt,hn,emit_eq,wt,shortWeight_eq,fastN_eq]
  rfl

lemma triple_eq (i : ℕ) : triple i = Coords.triple i := by
  simp only [triple,width_eq,dAt_eq]
  rfl

lemma active_eq (i : ℕ) : active i = Coords.active i := by
  simp only [active,width_eq,fastN_eq]
  rfl

def offset (i j k : ℕ) : E :=
  ⟨Nat.add (Nat.add i (Nat.mul B j)) (Nat.mul (B*B) (Nat.add k (Nat.mul B k))),
    Nat.add (dist i k) (dist j k),⟨(i:ℤ)-k,(j:ℤ)-k⟩,by
      refine ⟨?_,(k:ℤ)+(B:ℤ)*k,?_⟩
      · change ((i:ℤ)-k).natAbs+((j:ℤ)-k).natAbs ≤ i-k+(k-i)+(j-k+(k-j))
        omega
      · change ((i+B*j+B*B*(k+B*k):ℕ):ℤ) = (i:ℤ)-k+(B:ℤ)*((j:ℤ)-k)+(P:ℤ)*_
        unfold P
        push_cast
        ring⟩

def axis (w p c lo hi : ℕ) : List ℕ :=
  let l := Nat.div (Nat.sub (Nat.add (Nat.add c lo) p) (Nat.add w 1)) p
  let r := Nat.div (Nat.sub (Nat.add c hi) w) p
  List.range' l (Nat.sub (Nat.add r 1) l)

def ystrip (u v r t p s k i x : ℕ) : List E :=
  let x2 := Nat.mul x x
  let xt := Nat.mul 2 x
  let C := Nat.add (Nat.mul p k) D
  if Nat.blt (Nat.add (Nat.add x2 D) t) u then [] else
  let Y := root (Nat.sub (Nat.add (Nat.add x2 D) t) u)
  let w := Nat.add v (Nat.mul xt s)
  let lo := if x == 0 then s else max (Nat.sub s Y)
    (Nat.div (Nat.sub (Nat.add w xt) (Nat.add (Nat.add D t) 1)) xt)
  let hi := if x == 0 then Nat.add s Y else min (Nat.add s Y)
    (Nat.div (Nat.sub (Nat.add w t) D) xt)
  (axis r p (Nat.sub C s) lo hi).filterMap fun j =>
    let y := dist (Nat.add r (Nat.mul p j)) C
    if Nat.ble (Nat.add x2 D) (Nat.add (Nat.add u t) (Nat.mul y y)) then
      some (offset i j k)
    else none

def subset (u v r w n t p : ℕ) : List E :=
  let L := root n
  let S := Nat.add (Nat.add L t) 2
  let K := Nat.add S D
  let C := Nat.add (Nat.mul p K) D
  let M := Nat.add (Nat.add L u) 1
  let lo := Nat.div (Nat.sub M (Nat.add D (Nat.mul 2 t))) 2
  let a := if lo == 0 then 0 else Nat.add (root (Nat.sub lo 1)) 1
  let b := root (Nat.div (Nat.sub (Nat.add M (Nat.mul 2 t)) D) 2)
  (axis r p C a b).flatMap fun i =>
    let x := Nat.sub (Nat.add r (Nat.mul p i)) C
    ystrip u v w t p S K i x

def search (d : E) (t p : ℕ) (r : E) : List E :=
  if d.m < D ∧ r.m < D then
    let h := unpack d
    let q := unpack r
    subset (Nat.mod h B) (Nat.div h B) (Nat.mod q B) (Nat.div q B)
      (size d) t p
  else (Plane.search d.z t p r.z).map e

private lemma axis_mem (w p c lo hi k : ℕ) (hp : 0 < p)
    (hl : c+lo ≤ w+p*k) (hu : w+p*k ≤ c+hi) :
    k ∈ axis w p c lo hi := by
  let l := (c+lo+p-(w+1))/p
  let r := (c+hi-w)/p
  have hl' : l ≤ k := by
    have hh : l < k+1 := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [Nat.succ_mul,Nat.mul_comm k p]
      omega
    omega
  have hu' : k ≤ r := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm k p]
    omega
  change k ∈ List.range' l (r+1-l)
  exact List.mem_range'_1.mpr (by omega)

private lemma bound_lo (x y v t s Y : ℕ) (hy : dist y s ≤ Y)
    (h0 : x=0 → s ≤ y) (h₃ : v+2*x*s ≤ D+t+2*x*y) :
    (if x == 0 then s else max (s-Y) ((v+2*x*s+2*x-(D+t+1))/(2*x))) ≤ y := by
  change y-s+(s-y) ≤ Y at hy
  split
  · exact h0 (by simpa using ‹(x == 0) = true›)
  · rename_i hn
    have hp : 0 < 2*x := by simp at hn; omega
    apply max_le (by omega)
    have h : (v+2*x*s+2*x-(D+t+1))/(2*x) < y+1 := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [Nat.succ_mul y (2*x),mul_comm y (2*x)]
      omega
    exact Nat.le_of_lt_succ h

private lemma bound_hi (x y v t s Y : ℕ) (hy : dist y s ≤ Y)
    (h₄ : D+2*x*y ≤ v+2*x*s+t) :
    y ≤ (if x == 0 then s+Y else min (s+Y) ((v+2*x*s+t-D)/(2*x))) := by
  change y-s+(s-y) ≤ Y at hy
  split
  · omega
  · rename_i hn
    have hp : 0 < 2*x := by simp at hn; omega
    apply le_min (by omega)
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm y (2*x)]
    omega

private lemma ystrip_mem (u v r t p s k i j x y : ℕ)
    (hp : 0 < p) (hs : s ≤ p*k+D) (hy : r+p*j+s=p*k+D+y) (h0 : x=0 → s ≤ y)
    (h₁ : u+dist y s*dist y s ≤ x*x+D+t)
    (h₂ : x*x+D ≤ u+t+dist y s*dist y s)
    (h₃ : v+2*x*s ≤ D+t+2*x*y)
    (h₄ : D+2*x*y ≤ v+2*x*s+t) :
    offset i j k ∈ ystrip u v r t p s k i x := by
  let C := p*k+D
  let Y := root (x*x+D+t-u)
  have hY : dist y s ≤ Y := by
    rw [show Y = Nat.sqrt (x*x+D+t-u) from root_eq _]
    exact Nat.le_sqrt.mpr (by omega)
  have hlo := bound_lo x y v t s Y hY h0 h₃
  have hhi := bound_hi x y v t s Y hY h₄
  have hne : ¬ (Nat.blt (x*x+D+t) u=true) := by
    simp only [Nat.blt_eq]
    omega
  unfold ystrip
  dsimp only
  have hne' : ¬ (Nat.blt (Nat.add (Nat.add (Nat.mul x x) D) t) u=true) := hne
  rw [ite_eq_right hne']
  refine List.mem_filterMap.mpr ⟨j,?_,?_⟩
  · apply axis_mem _ p (C-s) _ _ j hp
    · exact (Nat.add_le_add_left hlo (C-s)).trans (by unfold C; omega)
    · exact le_trans (show r+p*j ≤ C-s+y by unfold C;omega) (Nat.add_le_add_left hhi _)
  · have he : dist (r+p*j) C=dist y s := by
      change r+p*j-C+(C-(r+p*j))=y-s+(s-y)
      unfold C
      omega
    have hb : Nat.ble (x*x+D) (u+t+dist (r+p*j) C * dist (r+p*j) C) = true := by
      rw [Nat.ble_eq,he]
      exact h₂
    exact ite_eq_left hb

private lemma xaxis_mem (r p C u L t i x : ℕ) (hp : 0 < p)
    (hx : r+p*i=C+x)
    (h₁ : L+u ≤ 2*(x*x)+D+2*t) (h₂ : 2*(x*x)+D ≤ L+u+1+2*t) :
    i ∈ axis r p C
      (if ((L+u+1-(D+2*t))/2 == 0) then 0 else root ((L+u+1-(D+2*t))/2-1)+1)
      (root ((L+u+1+2*t-D)/2)) := by
  apply axis_mem _ _ _ _ _ _ hp
  · rw [hx]
    apply Nat.add_le_add_left
    split
    · omega
    · rename_i h
      simp only [beq_iff_eq] at h
      rw [root_eq]
      apply Nat.succ_le_of_lt
      exact Nat.sqrt_lt.mpr (by omega)
  · rw [hx,root_eq]
    exact Nat.add_le_add_left (Nat.le_sqrt.mpr (by omega)) _

private lemma castDigit (a : E) (h : a.m < D) :
    ((Nat.mod (unpack a) B:ℕ):ℤ) = a.z.re + (D:ℤ) ∧
    ((Nat.div (unpack a) B:ℕ):ℤ) = a.z.im + (D:ℤ) := by
  have hh := emit_eq a
  rw [emit,ite_eq_left h] at hh
  have hr := congrArg (fun q : G => q.re) hh
  have hi := congrArg (fun q : G => q.im) hh
  exact ⟨eq_add_of_sub_eq hr,eq_add_of_sub_eq hi⟩

private lemma shift_mem (p s : ℕ) (a z w : ℤ) (hp : 0 < p)
    (ha : a ≤ (D:ℤ)) (hz : -(s:ℤ) ≤ z) (he : z = a + (p:ℤ)*w) :
    ∃ i : ℕ, (i:ℤ) = w + ↑(s+D) := by
  have hpos : 1 ≤ (p:ℤ) := by omega
  have h : 0 ≤ w + ↑(s+D) := by
    by_contra! hn
    have hw : w < 0 := by omega
    have hm := mul_le_mul_of_nonpos_right hpos hw.le
    rw [one_mul] at hm
    omega
  exact ⟨_,Int.toNat_of_nonneg h⟩

private lemma submem (d r : E) (t p : ℕ) (w : G) (hp : 0 < p)
    (hd : d.m < D) (hr : r.m < D)
    (h₀ : 0 ≤ (r.z+(p:G)*w).re)
    (hi : (r.z+(p:G)*w).re = 0 → 0 ≤ (r.z+(p:G)*w).im)
    (h : N ((r.z+(p:G)*w)^2-d.z) ≤ t^2) :
    ∃ a ∈ subset (Nat.mod (unpack d) B) (Nat.div (unpack d) B)
        (Nat.mod (unpack r) B) (Nat.div (unpack r) B) (size d) t p, a.z=w := by
  let z := r.z+(p:G)*w
  let L := root (size d)
  let S := L+t+2
  let K := S+D
  let u := Nat.mod (unpack d) B
  let v := Nat.div (unpack d) B
  let R := Nat.mod (unpack r) B
  let W := Nat.div (unpack r) B
  obtain ⟨hu,hv⟩ := castDigit d hd
  obtain ⟨hR,hW⟩ := castDigit r hr
  change (u:ℤ) = _ at hu
  change (v:ℤ) = _ at hv
  change (R:ℤ) = _ at hR
  change (W:ℤ) = _ at hW
  have hL : L = Nat.sqrt (N d.z) := by rw [show L = _ from root_eq (size d),size_eq]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := Plane.bounds d.z z t h
  rw [←hL] at h₁ h₂
  change 0 ≤ z.re at h₀
  change z.re = 0 → 0 ≤ z.im at hi
  have he : z.re = r.z.re+(p:ℤ)*w.re := by simp [z]
  have hf : z.im = r.z.im+(p:ℤ)*w.im := by simp [z]
  have hy0 : -(S:ℤ) ≤ z.im := by
    have hh : 0 ≤ z.re*z.re := mul_self_nonneg _
    have h' : -z.im ≤ z.im*z.im := by
      rcases le_or_gt 0 z.im with h'|h'
      · exact (neg_nonpos.mpr h').trans (mul_self_nonneg _)
      · nlinarith only [show z.im ≤ -1 by omega]
    unfold S
    omega
  let x := z.re.toNat
  let y := (z.im+S).toNat
  have hxr : (x:ℤ) = z.re := Int.toNat_of_nonneg h₀
  have hyi : (y:ℤ) = z.im+S := Int.toNat_of_nonneg (by omega)
  have hm := r.valid.1
  obtain ⟨i,hi'⟩ := shift_mem p S _ _ _ hp (by omega : r.z.re ≤ (D:ℤ))
      (by omega : -(S:ℤ) ≤ z.re) he
  obtain ⟨j,hj'⟩ := shift_mem p S _ _ _ hp (by omega : r.z.im ≤ (D:ℤ)) hy0 hf
  change (i:ℤ) = w.re+(K:ℤ) at hi'
  change (j:ℤ) = w.im+(K:ℤ) at hj'
  have hi₀ : R+p*i=p*K+D+x := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [hR,hxr,hi',he]
    ring
  have hj₀ : W+p*j+S=p*K+D+y := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [hW,hyi,hj',hf]
    ring
  have hxx : ((x*x:ℕ):ℤ)=z.re*z.re := by rw [Nat.cast_mul,hxr]
  have hyy : ((dist y S*dist y S:ℕ):ℤ)=z.im*z.im := by
    have hd' : dist y S=z.im.natAbs := by
      change y-S+(S-y) = z.im.natAbs
      omega
    rw [hd',Int.natAbs_mul_self]
  have hx₁ : L+u ≤ 2*(x*x)+D+2*t := by omega
  have hx₂ : 2*(x*x)+D ≤ L+u+1+2*t := by omega
  have hx₀ : x=0 → S ≤ y := by
    intro e
    have hh := hi (by omega)
    omega
  have hy₁ : u+dist y S*dist y S ≤ x*x+D+t := by omega
  have hy₂ : x*x+D ≤ u+t+dist y S*dist y S := by omega
  have hy₃ : v+2*x*S ≤ D+t+2*x*y := by
    apply Int.ofNat_le.mp
    push_cast
    rw [hv,hxr,hyi]
    linarith only [h₅]
  have hy₄ : D+2*x*y ≤ v+2*x*S+t := by
    apply Int.ofNat_le.mp
    push_cast
    rw [hv,hxr,hyi]
    linarith only [h₆]
  have hs : S ≤ p*K+D := by
    have hh := Nat.mul_le_mul_right K hp
    unfold K at *
    omega
  refine ⟨offset i j K,?_,?_⟩
  · unfold subset
    dsimp only
    refine List.mem_flatMap.mpr ⟨i,xaxis_mem R p (p*K+D) u L t i x hp hi₀ hx₁ hx₂,?_⟩
    have he' : Nat.sub (Nat.add R (Nat.mul p i)) (Nat.add (Nat.mul p K) D) = x :=
      Nat.sub_eq_of_eq_add' hi₀
    change offset i j K ∈ ystrip u v W t p S K i
      (Nat.sub (Nat.add R (Nat.mul p i)) (Nat.add (Nat.mul p K) D))
    rw [he']
    exact ystrip_mem u v W t p S K i j x y hp hs hj₀ hx₀ hy₁ hy₂ hy₃ hy₄
  · exact Zsqrtd.ext (sub_eq_of_eq_add hi') (sub_eq_of_eq_add hj')

theorem search_ok (d : E) (t p : ℕ) (r : E) (w : G) (hp : 0 < p)
    (h₀ : 0 ≤ (r.z+(p:G)*w).re)
    (hi : (r.z+(p:G)*w).re = 0 → 0 ≤ (r.z+(p:G)*w).im)
    (h : N ((r.z+(p:G)*w)^2-d.z) ≤ t^2) :
    ∃ a ∈ search d t p r, a.z=w := by
  unfold search
  split
  · rename_i hh
    exact submem d r t p w hp hh.1 hh.2 h₀ hi h
  · exact ⟨e w,List.mem_map_of_mem (Plane.complete d.z t p r.z w hp h₀ hi h),rfl⟩

end GKlein.Cub.Rapid

namespace GKlein.Cub.Candidates

open GKlein.Cub.Rapid

private def even (z : G) : Bool := decide (z.re % 2 = 0 ∧ z.im % 2 = 0)

private def half (z : G) : G := ⟨z.re/2,z.im/2⟩

private def phases (a : G) : List G :=
  if stride a = 1 then [0] else
  if stride a = 2 then [0,⟨0,1⟩,⟨1,0⟩,⟨1,1⟩] else [0,⟨0,1⟩]

private def center : G := ⟨285,285⟩

def code4 (a b d mm g : ℕ) : ℕ :=
  let r := Nat.add (Nat.mul a g) (Nat.mul (B*B) (Nat.mul b d))
  let s := Nat.add (Nat.mul d d) (Nat.mul (B*B) (Nat.mul b g))
  Nat.mod (Nat.add (Nat.add (Nat.mul r r) (Nat.mul (B*B) (Nat.mul 4 (Nat.mul mm s)))) C) P

private def finish (a b d mm g : E) : Option (G × Form) :=
  let q := code4 a.k b.k d.k mm.k g.k
  let x := Nat.mod q B
  let y := Nat.div q B
  if D ≤ x ∧ D ≤ y then
    let r := Nat.div (Nat.sub x D) 4
    let t := Nat.div (Nat.sub y D) 4
    let n := Nat.add (Nat.mul r r) (Nat.mul t t)
    if 1 ≤ n ∧ n ≤ 324900 ∧ size mm ^ 2 ≤ 4*n ∧ size a ^ 4 ≤ 1024*n
    then some (⟨r,t⟩,⟨a.z,b.z,d.z,emit g⟩) else none
  else none

private def sweep (a b d : G) (mm : E) (e₀ : G) : List (G × Form) :=
  if even (emit (sub (mul (e a) (e e₀)) (mul (e b) (e d)))) then
    let P := size (mul (sq (e a)) (e (stride a)))
    let D := mul (quad (add (cb mm) (mul (e center) (sq (e a))))) (sq (e (orient a)))
    let T := 1616*fastN a*P
    let R₀ := mul (u2 ⟨a,b,d,e₀⟩) (e (orient a))
    (search D T P R₀).filterMap fun t =>
      finish (e a) (e b) (e d) mm (add (e e₀) (mul (e (stride a)) t))
  else []

def chunk (i : ℕ) : List (G × Form) :=
  if active i then
    let (a,b,d) := triple i
    let mm := sub (sq (e b)) (mul (e a) (e d))
    if size mm ≤ 1140 then (phases a).flatMap (sweep a b d mm) else []
  else []

private lemma finish_mem (a b d mm g : E) (c : G)
    (hc : (a.z*g.z-b.z*d.z)^2 - 4*(mm.z*(d.z^2-b.z*g.z)) = 4*c)
    (h0 : 1 ≤ N c) (h1 : N c ≤ 324900) (hr : 0 ≤ c.re) (hi : 0 ≤ c.im)
    (hma : N mm.z^2 ≤ 4*N c) (haa : N a.z^4 ≤ 1024*N c) :
    finish a b d mm g = some (c,⟨a.z,b.z,d.z,g.z⟩) := by
  let q := sub (sq (sub (mul a g) (mul b d))) (quad (mul mm (sub (sq d) (mul b g))))
  have hq : q.z = 4*c := hc
  let r : E := ⟨q.k,q.z.re.natAbs+q.z.im.natAbs,q.z,le_rfl,q.valid.2⟩
  have hrq : q.z.re=4*c.re := by rw [hq]; simp [Zsqrtd.re_mul]
  have hiq : q.z.im=4*c.im := by rw [hq]; simp [Zsqrtd.im_mul]
  have hn : c.re.natAbs*c.re.natAbs+c.im.natAbs*c.im.natAbs=N c := fastN_eq c
  have hcap : r.m < D := by
    change q.z.re.natAbs+q.z.im.natAbs < D
    have h₀ := Nat.le_mul_self c.re.natAbs
    have h₁ := Nat.le_mul_self c.im.natAbs
    have h₂ : 3000000 < D := by decide
    omega
  let v := code4 a.k b.k d.k mm.k g.k
  have hx : ((Nat.mod v B:ℕ):ℤ)=4*c.re+(D:ℤ) := (castDigit r hcap).1.trans
    (congrArg (fun z : ℤ => z+D) hrq)
  have hy : ((Nat.div v B:ℕ):ℤ)=4*c.im+(D:ℤ) := (castDigit r hcap).2.trans
    (congrArg (fun z : ℤ => z+D) hiq)
  have hp : D ≤ Nat.mod v B ∧ D ≤ Nat.div v B := by omega
  have hr' : Nat.div (Nat.sub (Nat.mod v B) D) 4 = c.re.natAbs := by
    change (Nat.mod v B - D)/4 = _
    omega
  have hi' : Nat.div (Nat.sub (Nat.div v B) D) 4 = c.im.natAbs := by
    change (Nat.div v B - D)/4 = _
    omega
  have ht : (⟨c.re.natAbs,c.im.natAbs⟩ : G) = c :=
    Zsqrtd.ext (by change (c.re.natAbs:ℤ)=c.re;omega) (by change (c.im.natAbs:ℤ)=c.im;omega)
  have hm' : Nat.add (Nat.mul c.re.natAbs c.re.natAbs)
      (Nat.mul c.im.natAbs c.im.natAbs) = N c := hn
  unfold v at hp hr' hi'
  simp only [finish,ite_eq_left hp,hr',hi',hm',size_eq,emit_eq,ht,
    ite_eq_left (And.intro h0 (And.intro h1 (And.intro hma haa)))]

private theorem even_sq (z v : G) (h : z^2 = 4*v) : ∃ t : G, z = 2*t := by
  have hr : z.re*z.re-z.im*z.im = 4*v.re := by
    have he := congrArg Zsqrtd.re h
    simp [pow_two] at he
    linarith
  have hi : 2*z.re*z.im = 4*v.im := by
    have he := congrArg Zsqrtd.im h
    simp [pow_two] at he
    nlinarith
  have ha : z.re = 2*(z.re/2) ∨ z.re = 2*(z.re/2)+1 := by omega
  have hb : z.im = 2*(z.im/2) ∨ z.im = 2*(z.im/2)+1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨half z,by apply Zsqrtd.ext <;> simp [half] <;> omega⟩
  · rw [ha,hb] at hr
    ring_nf at hr
    omega
  · rw [ha,hb] at hr
    ring_nf at hr
    omega
  · rw [ha,hb] at hi
    ring_nf at hi
    omega

private theorem half_even {z t : G} (he : z = 2*t) : half z = t ∧ even z = true := by
  rw [he]
  constructor
  · apply Zsqrtd.ext <;> simp [half] <;> omega
  · simp [even] <;> omega

private theorem stride_even (a : G) : ∃ u : G, a*stride a = 2*u := by
  unfold stride
  split
  · exact ⟨half a,by apply Zsqrtd.ext <;> simp [half] <;> omega⟩
  · split
    · exact ⟨⟨(a.re-a.im)/2,(a.im+a.re)/2⟩,by apply Zsqrtd.ext <;> simp <;> omega⟩
    · exact ⟨a,mul_comm _ _⟩

private theorem phase (a e : G) :
    ∃ e₀ ∈ phases a, ∃ t : G, e = e₀+stride a*t := by
  have h : stride a = 1 ∨ stride a = 2 ∨ stride a = (⟨1,1⟩ : G) := by
    unfold stride
    split
    · exact Or.inl rfl
    split
    · exact Or.inr (Or.inr rfl)
    exact Or.inr (Or.inl rfl)
  rcases h with h | h | h
  · exact ⟨0, by simp [phases,h], e, by simp [h]⟩
  · refine ⟨⟨e.re % 2,e.im % 2⟩, ?_, half e, ?_⟩
    · have hr : e.re % 2 = 0 ∨ e.re % 2 = 1 := by omega
      have hi : e.im % 2 = 0 ∨ e.im % 2 = 1 := by omega
      rw [phases,h]
      rcases hr with hr|hr <;> rcases hi with hi|hi <;> rw [hr,hi] <;> decide
    · apply Zsqrtd.ext <;> simp [h,half] <;> omega
  · let j := (e.re+e.im) % 2
    refine ⟨⟨0,j⟩,?_,⟨(e.re+e.im-j)/2,(e.im-j-e.re)/2⟩,?_⟩
    · have hj : j = 0 ∨ j = 1 := by unfold j; omega
      rw [phases,h]
      rcases hj with hj|hj <;> rw [hj] <;> decide
    · apply Zsqrtd.ext <;> simp [h,j] <;> omega

private theorem nm (x y : G) : N (x*y) = N x * N y := by
  simp only [N,Zsqrtd.norm_mul,Int.natAbs_mul]

private theorem ns (x : G) : N (x^2) = N x^2 := by rw [pow_two,nm,pow_two]

private theorem near_center (c : G) (hr : 0 ≤ c.re) (hi : 0 ≤ c.im)
    (h1 : N c ≤ 324900) : N (c-center) ≤ 404^2 := by
  rw [N,GaussianInt.natAbs_norm_eq] at h1
  have hr' : c.re.natAbs < 571 := by nlinarith
  have hi' : c.im.natAbs < 571 := by nlinarith
  have hb₁ : (c.re-285).natAbs ≤ 285 := by omega
  have hb₂ : (c.im-285).natAbs ≤ 285 := by omega
  rw [N,GaussianInt.natAbs_norm_eq,Zsqrtd.re_sub,Zsqrtd.im_sub]
  dsimp only [center]
  exact (Nat.add_le_add (Nat.mul_le_mul hb₁ hb₁) (Nat.mul_le_mul hb₂ hb₂)).trans (by decide)

private theorem sqrel (c : G) (f : Form) (hd : Disc f = 4*c) :
    (U2 f)^2 = 4*((M f)^3+c*f.a^2) := by
  calc
    _ = 4*(M f)^3+f.a^2*Disc f := by unfold U2 M Disc; ring
    _ = _ := by rw [hd]; ring

private theorem reach (c : G) (f : Form) (ha : Reg f.a)
    (hcen : N (c-center) ≤ 404^2) (hd : Disc f = 4*c)
    (hf : front (U2 f*orient f.a) = true)
    (e₀ t : G) (he : f.e = e₀+stride f.a*t) (d r : E)
    (hd' : d.z = 4*((M f)^3+center*f.a^2)*orient f.a^2)
    (hr' : r.z = U2 ⟨f.a,f.b,f.d,e₀⟩*orient f.a) :
    ∃ z ∈ search d (1616*N f.a*N (f.a^2*stride f.a))
      (N (f.a^2*stride f.a)) r, z.z=t := by
  let F := f.a^2*stride f.a
  have fa : f.a ≠ 0 := by
    intro ha0
    have h := ha.1
    rw [ha0,Zsqrtd.re_zero] at h
    exact (lt_irrefl (0:ℤ)) h
  have hs : stride f.a ≠ 0 := by
    unfold stride
    split
    · decide
    split <;> decide
  have hF : 0 < N F := by
    have hp := GaussianInt.norm_pos.mpr (mul_ne_zero (pow_ne_zero 2 fa) hs)
    unfold N F
    omega
  have hp : (N F : G) = F*star F := by
    have hcast : (N F : ℤ) = F.norm := GaussianInt.abs_natCast_norm F
    rw [← Int.cast_natCast, hcast,Zsqrtd.norm_eq_mul_conj]
  have heq : U2 ⟨f.a,f.b,f.d,e₀⟩*orient f.a+(N F:G)*t = U2 f*orient f.a := by
    rw [hp]
    simp only [U2,orient,F,he]
    ring
  have hne : N (orient f.a) = N F := by
    simp only [orient,F,N,Zsqrtd.norm_conj]
  have hh := of_decide_eq_true hf
  apply search_ok _ _ _ _ _ hF
  · rw [hr',heq]; omega
  · rw [hr',heq]; omega
  · rw [hr',hd',heq,mul_pow,sqrel c f hd]
    rw [show (4*((M f)^3+c*f.a^2))*orient f.a^2-
       4*((M f)^3+center*f.a^2)*orient f.a^2 =
       4*(c-center)*f.a^2*orient f.a^2 by ring,
       nm,nm,nm,ns,ns,hne,show N (4:G)=16 by decide]
    calc
      _ ≤ 16*404^2*N f.a^2*N F^2 := by gcongr
      _ = _ := by unfold F; ring

private theorem sweep_mem (c : G) (f : Form) (h0 : 1 ≤ N c) (h1 : N c ≤ 324900)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (ha : Reg f.a)
    (hf : front (U2 f*orient f.a) = true) (dc : Disc f = 4*c)
    (hma : N (M f)^2 ≤ 4*N c) (haa : N f.a^4 ≤ 1024*N c) :
    (c,f) ∈ (phases f.a).flatMap (sweep f.a f.b f.d (m f)) := by
  have hw : (f.a*f.e-f.b*f.d)^2 = 4*(c+(M f)*(f.d^2-f.b*f.e)) := by
    unfold Disc at dc
    unfold M
    linear_combination dc
  obtain ⟨w,hw'⟩ := even_sq _ _ hw
  have hm : half (f.a*f.e-f.b*f.d) = w := (half_even hw').1
  have heq : w^2 - M f*(f.d^2-f.b*f.e) = c := by
    rw [hw'] at hw
    apply mul_left_cancel₀ (show (4:G) ≠ 0 by norm_num)
    linear_combination hw
  obtain ⟨e₀,hm0,t,he⟩ := phase f.a f.e
  obtain ⟨v,hv⟩ := stride_even f.a
  have hpa : f.a*e₀-f.b*f.d = 2*(w-v*t) := by
    rw [he] at hw'
    linear_combination hw' - t*hv
  refine List.mem_flatMap.mpr ⟨e₀,hm0,?_⟩
  unfold sweep
  have hpa' :
      even (emit (sub (mul (e f.a) (e e₀)) (mul (e f.b) (e f.d)))) = true := by
    rw [emit_eq]
    exact (half_even hpa).2
  rw [if_pos hpa']
  simp only [fastN_eq,size_eq]
  let d₀ := mul (quad (add (cb (m f)) (mul (e center) (sq (e f.a))))) (sq (e (orient f.a)))
  let r₀ := mul (u2 ⟨f.a,f.b,f.d,e₀⟩) (e (orient f.a))
  obtain ⟨w',hw',ew⟩ := reach c f ha (near_center c hr hi h1) dc hf e₀ t he d₀ r₀ rfl rfl
  refine List.mem_filterMap.mpr ⟨w',hw',?_⟩
  let z := add (e e₀) (mul (e (stride f.a)) w')
  have hz : z.z = f.e := by
    change e₀+stride f.a*w'.z = f.e
    rw [ew,←he]
  have hq : ((e f.a).z*z.z-(e f.b).z*(e f.d).z)^2-
      4*((m f).z*((e f.d).z^2-(e f.b).z*z.z))=4*c := by
    rw [hz]
    change (f.a*f.e-f.b*f.d)^2-4*(M f*(f.d^2-f.b*f.e))=4*c
    linear_combination hw
  have out := finish_mem (e f.a) (e f.b) (e f.d) (m f) z c hq h0 h1 hr hi hma haa
  rw [hz] at out
  exact out

theorem complete {x : G} (c : G) (f : Form) (p q : G) (h0 : 1 ≤ N c) (h1 : N c ≤ 324900)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (ha : Reg f.a) (hb : Rep f.b f.a)
    (hf : front (U2 f*orient f.a) = true) (h : Hit c x f p q) :
    ∃ i, i < 1069200 ∧ (c,f) ∈ chunk i := by
  have han : N f.a ≤ 135 := by
    by_contra! hn
    have ht := Nat.pow_le_pow_left (show 136 ≤ N f.a from hn) 4
    have haa := h.aa
    omega
  have hm : N (M f) ≤ 1140 := by
    by_contra! hn
    have ht := Nat.pow_le_pow_left (show 1141 ≤ N (M f) from hn) 2
    have hma := h.ma
    omega
  obtain ⟨i,hi',active,he⟩ := Coords.complete f.a f.b f.d ha han hb hm
  refine ⟨i,hi',?_⟩
  simp only [chunk,active_eq,triple_eq,if_pos active,he,size_eq,if_pos (show N (sub (sq (e f.b)) (mul (e f.a) (e f.d))).z ≤ 1140 from hm)]
  exact sweep_mem c f h0 h1 hr hi ha hf h.dc h.ma h.aa

end GKlein.Cub.Candidates
