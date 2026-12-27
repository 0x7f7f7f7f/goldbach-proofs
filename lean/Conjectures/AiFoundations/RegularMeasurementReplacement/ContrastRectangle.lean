import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastExchange

/-!
最优整数势在三点上的投影。用同一对端点最优解的平移和逐点极值填满一个矩形。
-/
noncomputable section
namespace ContrastRectangle

open ContrastExchange
open scoped Classical

variable {V : Type} {F : (V → ℤ) → ℤ} {M : ℤ} {x y : V → ℤ}

/-- 在给定坐标钉住一个值，将两解分别平移到该值，再取上包络。 -/
def pin (x y : V → ℤ) (i : V) (z : ℤ) : V → ℤ :=
  fun j => max (x j + (z-x i)) (y j + (z-y i))

theorem pin_loss (h : Rules F) (base : ∀ g, M ≤ F g) (hx : F x = M) (hy : F y = M)
    (i : V) (z : ℤ) : F (pin x y i z) = M :=
  (lattice h base ((h.add x (z-x i)).trans hx) ((h.add y (z-y i)).trans hy)).2

/-- 同时满足三对点的差值限制，就可在同一最优解上实现。 -/
theorem three (h : Rules F) (base : ∀ g, M ≤ F g) (hx : F x = M) (hy : F y = M)
    (w u v : V) (a b : ℤ)
    (ha : min (x u-x w) (y u-y w) ≤ a ∧ a ≤ max (x u-x w) (y u-y w))
    (hb : min (x v-x w) (y v-y w) ≤ b ∧ b ≤ max (x v-x w) (y v-y w))
    (hz : x v-x u ≤ b-a ∧ b-a ≤ y v-y u) :
    ∃ g, F g = M ∧ g w = 0 ∧ g u = a ∧ g v = b := by
  have hu := pin_loss h base hx hy u a
  have hv := pin_loss h base hx hy v b
  have hw := pin_loss h base hx hy w 0
  refine ⟨_,(lattice h base hw (lattice h base hu hv).1).1,?_,?_,?_⟩ <;>
    simp only [pin] <;> omega

/-- 一维差值区间能放进两维矩形，两边长度之和不损失。 -/
theorem widths (a b c d : ℤ) (hh : b-a ≤ d-c) :
    ∃ i j k l : ℤ, i ≤ j ∧ k ≤ l ∧ j-i+(l-k) = d-c-(b-a) ∧
      min a c ≤ i ∧ j ≤ max a c ∧ min b d ≤ k ∧ l ≤ max b d ∧
      k-j = b-a ∧ l-i = d-c := by
  by_cases h : a < c
  · exact ⟨c,c,c+(b-a),d,by omega⟩
  by_cases t : d < b
  · exact ⟨c,d-(b-a),d,d,by omega⟩
  exact ⟨c,a,b,d,by omega⟩

structure Box (F : (V → ℤ) → ℤ) (M : ℤ) (w u v : V) (lo hi : ℤ) where
  left : ℤ
  right : ℤ
  low : ℤ
  high : ℤ
  xord : left ≤ right
  yord : low ≤ high
  size : right-left+(high-low) = hi-lo
  fill (a b : ℤ) : left ≤ a → a ≤ right → low ≤ b → b ≤ high →
    ∃ g, F g = M ∧ g w = 0 ∧ g u = a ∧ g v = b

theorem rectangle (h : Rules F) (base : ∀ g, M ≤ F g) (w u v : V) {lo hi : ℤ}
    (hx : F x = M) (hy : F y = M) (ex : x v-x u = lo) (ey : y v-y u = hi)
    (ord : lo ≤ hi) : Nonempty (Box F M w u v lo hi) := by
  obtain ⟨i,j,k,l,ij,kl,sz,mi,mj,mk,ml,bot,top⟩ :=
    widths (x u-x w) (x v-x w) (y u-y w) (y v-y w) (by omega)
  refine ⟨⟨i,j,k,l,ij,kl,by omega,?_⟩⟩
  intro a b ia aj kb bl
  exact three h base hx hy w u v a b (by omega) (by omega) (by omega)

def clip (l r t : ℤ) := max l (min t r)

theorem clipped {l r : ℤ} (ord : l ≤ r) (t : ℤ) :
    l ≤ clip l r t ∧ clip l r t ≤ r ∧ |clip l r t - t| = gap l r t := by
  unfold clip gap
  rw [abs_eq_max_neg]
  omega

/-- 在新加入的两条边上分别投到矩形，就有一个共同的旧最优势。 -/
theorem split_cost {w u v : V} {lo hi : ℤ} (B : Box F M w u v lo hi) (s t : ℤ) :
    ∃ g, F g + |g u-g w-s| + |g v-g w-t| ≤
      M + gap B.left B.right s + gap B.low B.high t := by
  obtain ⟨a,b,e⟩ := clipped B.xord s
  obtain ⟨c,d,f⟩ := clipped B.yord t
  obtain ⟨g,hg,hw,hu,hv⟩ := B.fill _ _ a b c d
  refine ⟨g,?_⟩
  rw [hg, hu, hv, hw, sub_zero, sub_zero, e, f]

end ContrastRectangle
