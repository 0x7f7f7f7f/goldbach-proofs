import Conjectures.TriangleLogSaving.Hd03.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.Bertrand

-- HeadPnt
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

namespace Head
open Real Filter

def win (I : ℕ) := (Ioc I (2*I)).filter Nat.Prime

theorem mem_win {I p : ℕ} : p ∈ win I ↔ I < p ∧ p ≤ 2*I ∧ p.Prime := by
  rw [win, mem_filter, mem_Ioc, and_assoc]

private theorem theta_diff (I : ℕ) :
    Chebyshev.theta (2*(I:ℝ)) - Chebyshev.theta I = ∑ p ∈ win I, log p := by
  have h : (Ioc 0 I).filter Nat.Prime ⊆ (Ioc 0 (2*I)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at *
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have he : ⌊2*(I:ℝ)⌋₊ = 2*I := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Nat.floor_natCast]
  rw [Chebyshev.theta, Chebyshev.theta, he, Nat.floor_natCast, ← sum_sdiff_eq_sub h]
  refine sum_congr ?_ (fun _ _ => rfl)
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff, win]
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hp,hq⟩,hpr⟩,hn⟩
    exact ⟨⟨lt_of_not_ge (fun le => hn ⟨⟨hp,le⟩,hpr⟩), hq⟩,hpr⟩
  · rintro ⟨⟨hp,hq⟩,hpr⟩
    exact ⟨⟨⟨hpr.pos,hq⟩, hpr⟩,fun hm => hp.not_ge hm.1.2⟩

private theorem head_log {p X Y s n : ℕ} (hy : Y = 2^s) (hx : X = Y^n)
    (hn : (n:ℝ) ≤ 1000000000) (hp : 0 < p) (hu : p ≤ X^2*Y^6) :
    log p ≤ 3000000000*(s:ℝ) := by
  have h : (p:ℝ) ≤ (Y:ℝ)^(n*2+6) := by
    rw [hx, ← pow_mul, ← pow_add] at hu
    exact_mod_cast hu
  apply (log_le_log (Nat.cast_pos.mpr hp) h).trans
  rw [log_pow, hy, Nat.cast_pow, log_pow]
  have h2 : log ((2:ℕ):ℝ) ≤ 1 :=
    (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hl : (s:ℝ) * log ((2:ℕ):ℝ) ≤ s := by
    simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg s)
  have he : ((n*2+6:ℕ):ℝ) ≤ 3000000000 := by
    rw [Nat.cast_add, Nat.cast_mul]
    norm_num
    linarith
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

def Enough (s : ℕ) : Prop := ∀ X Y I : ℕ, Y = 2^s → X = Y^1000000000 →
  Y ≤ I → 2*I ≤ X^2*Y^6 → (I:ℝ) ≤ 10000000000*(s:ℝ)*(win I).card

theorem enough : ∀ᶠ s : ℕ in atTop, Enough s := by
  have h := Chebyshev.tendsto_theta_div_atTop.eventually
    ((eventually_gt_nhds (show (4:ℝ)/5 < 1 by norm_num)).and
      (eventually_lt_nhds (show (1:ℝ) < 6/5 by norm_num)))
  obtain ⟨R,hR⟩ := h.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop ⌈R⌉₊] with s hs
  intro X Y I hy hx hlo hhi
  have hsi : s < I := lt_of_lt_of_le (by rw [hy]; exact Nat.lt_two_pow_self) hlo
  have hi : 0 < (I:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hsi)
  have hr : R ≤ I := (Nat.le_ceil R).trans (Nat.cast_le.mpr (hs.trans hsi.le))
  have hm := (lt_div_iff₀ (by positivity : 0 < 2*(I:ℝ))).mp
    (hR (2*I) (by linarith)).1
  have hn := (div_lt_iff₀ hi).mp (hR I hr).2
  have htotal : 2/5*(I:ℝ) ≤ ∑ p ∈ win I, log p := by
    rw [← theta_diff]
    linarith
  have hub : (∑ p ∈ win I, log p) ≤ (win I).card * (3000000000*(s:ℝ)) := by
    apply (sum_le_sum (g := fun _ => 3000000000*(s:ℝ)) ?_).trans
    · rw [sum_const, nsmul_eq_mul]
    intro p hp
    obtain ⟨_,hu,hpr⟩ := mem_win.mp hp
    exact head_log (n := 1000000000) hy hx (by norm_num) hpr.pos (hu.trans hhi)
  linarith [htotal.trans hub]

end Head
end HD03.Graph
end
end

-- HeadGeom
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

namespace Head

structure Grid where
  s : ℕ
  Y : ℕ
  X : ℕ
  e : ℕ
  hs : 0 < s
  hy : Y = 2^s
  hx : X = Y^1000000000
  he : 1 ≤ e
  he' : e ≤ 3
  enough : Enough s

namespace Grid
variable (g : Grid)

def I (i : Fin g.s) := g.X^2*g.Y^g.e*2^i.val

def D (i : Fin g.s) := (g.X:ℝ)^3 / g.I i

theorem y_one : 1 ≤ g.Y := by rw [g.hy]; exact one_le_pow₀ (by decide)

theorem yX : g.Y^6 ≤ g.X := by
  have h {n : ℕ} (hx : g.X = g.Y^n) (hn : 6 ≤ n) : g.Y^6 ≤ g.X := by
    rw [hx]
    exact Nat.pow_le_pow_right g.y_one hn
  exact h (n := 1000000000) g.hx (by decide)

theorem x_pos : 0 < g.X := lt_of_lt_of_le (pow_pos g.y_one 6) g.yX

theorem xR : 0 < (g.X : ℝ) := Nat.cast_pos.mpr g.x_pos

theorem lower (i : Fin g.s) : g.X^2*g.Y^g.e ≤ g.I i :=
  Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)

theorem upper (i : Fin g.s) : 2*g.I i ≤ g.X^2*g.Y^(g.e+1) := by
  rw [I, mul_left_comm, ← pow_succ', pow_succ g.Y, ← mul_assoc]
  apply Nat.mul_le_mul_left
  rw [g.hy]
  exact Nat.pow_le_pow_right (by decide) i.isLt

theorem base_le : g.X^2 ≤ g.X^2*g.Y^g.e := Nat.le_mul_of_pos_right _ (pow_pos g.y_one _)

theorem start (i : Fin g.s) : g.Y ≤ g.I i :=
  (Nat.le_self_pow (by decide : (6:ℕ) ≠ 0) _).trans (g.yX.trans
    ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans (g.base_le.trans (g.lower i))))

theorem iR (i : Fin g.s) : 0 < (g.I i : ℝ) := Nat.cast_pos.mpr (g.y_one.trans (g.start i))

theorem stop (i : Fin g.s) : 2*g.I i ≤ g.X^2*g.Y^6 :=
  (g.upper i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right g.y_one
    (by have := g.he'; omega)))

theorem ipow (i : Fin g.s) : (g.X:ℝ)^2 ≤ g.I i := by
  exact_mod_cast g.base_le.trans (g.lower i)

theorem imax (i : Fin g.s) : (g.I i:ℝ) ≤ (g.X:ℝ)^2 * g.Y^6 := by
  have hx : g.I i ≤ g.X^2*g.Y^6 :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))).trans (g.stop i)
  exact_mod_cast hx

theorem dR (i : Fin g.s) : 0 < g.D i := div_pos (pow_pos g.xR 3) (g.iR i)

theorem product (i : Fin g.s) : (g.I i:ℝ) * g.D i = (g.X:ℝ)^3 :=
  mul_div_cancel₀ _ (g.iR i).ne'

theorem dTop (i : Fin g.s) : g.D i ≤ g.X := by
  rw [D, div_le_iff₀ (g.iR i), show (3:ℕ) = 2+1 by rfl, pow_succ']
  exact mul_le_mul_of_nonneg_left (g.ipow i) g.xR.le

theorem dBot (i : Fin g.s) : 1 ≤ g.D i := by
  rw [D, le_div_iff₀ (g.iR i), one_mul]
  apply (g.imax i).trans
  rw [show (3:ℕ) = 2+1 by rfl, pow_succ (g.X:ℝ) 2]
  have h : (g.Y:ℝ)^6 ≤ (g.X:ℝ) := by exact_mod_cast g.yX
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem dToX (i : Fin g.s) : (g.X:ℝ) ≤ g.D i * g.Y^6 := by
  apply le_of_mul_le_mul_left _ (pow_pos g.xR 2)
  calc
    _ = (g.I i:ℝ) * g.D i := by rw [g.product, show (3:ℕ) = 2+1 by rfl, pow_succ (g.X:ℝ) 2]
    _ ≤ (g.X:ℝ)^2 * g.Y^6 * g.D i := mul_le_mul_of_nonneg_right (g.imax i) (g.dR i).le
    _ = _ := by ring

theorem size (i : Fin g.s) :
    (g.X:ℝ)^3 ≤ 10000000000*(g.s:ℝ)*(win (g.I i)).card*g.D i := by
  rw [← g.product i]
  exact mul_le_mul_of_nonneg_right
    (g.enough _ _ _ g.hy g.hx (g.start i) (g.stop i)) (g.dR i).le

theorem between {i j : Fin g.s} (h : i < j) : 2*g.I i ≤ g.I j := by
  rw [I, I, mul_left_comm, ← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem apart (i j : Fin g.s) (hne : i ≠ j) : Disjoint (win (g.I i)) (win (g.I j)) := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨hp1,hp2,_⟩ := mem_win.mp hp
  obtain ⟨hq1,hq2,_⟩ := mem_win.mp hq
  rcases lt_or_gt_of_ne hne with h|h
  · exact hq1.not_ge (hp2.trans (g.between h))
  · exact hp1.not_ge (hq2.trans (g.between h))

end Grid
end Head
end HD03.Graph
end
end

-- HeadMain
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

open Filter

def Head.Grid.blocks (g : Head.Grid) {c : ℝ} {Z B M : ℕ}
    (a : ∀ D : ℝ, (g.X:ℝ) ≤ D*g.Y^6 → D ≤ g.X →
      Nonempty (Band.Packet g.Y g.X Z B M g.s D c)) :
    Blocks g.Y g.X Z B M g.s g.e c where
  index := ⟨0,g.hs⟩
  D := g.D
  primes i := Head.win (g.I i)
  aux i := Classical.choice (a _ (g.dToX i) (g.dTop i))
  disj := g.apart
  top := g.dTop
  bot := g.dBot
  sizes := g.size
  bounds i p hp := by
    obtain ⟨hl,hu,hp'⟩ := Head.mem_win.mp hp
    have h1 := (g.lower i).trans hl.le
    refine ⟨hp', h1, hu.trans (g.upper i), g.base_le.trans h1, hu.trans (g.stop i), ?_, ?_⟩
    · rw [← g.product i]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl.le) (g.dR i).le
    · rw [← g.product i, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (g.dR i).le

private theorem blocks_at {s Y X Z B M : ℕ} {c : ℝ} (hs : 0 < s) (hy : Y = 2^s)
    (hx : X = Y^1000000000) (hen : Head.Enough s)
    (a : ∀ D : ℝ, (X:ℝ) ≤ D*Y^6 → D ≤ X → Nonempty (Band.Packet Y X Z B M s D c)) :
    ∀ e : ℕ, 1 ≤ e → e ≤ 3 → Nonempty (Blocks Y X Z B M s e c) := by
  intro e he he'
  let g : Head.Grid := ⟨s,Y,X,e,hs,hy,hx,he,he',hen⟩
  exact ⟨g.blocks (c := c) (Z := Z) (B := B) (M := M) a⟩

theorem heads (ha : Band.Available) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℕ in atTop,
      let Y : ℕ := 2^s
      let X := Y^1000000000
      ∀ e : ℕ, 1 ≤ e → e ≤ 3 →
        Nonempty (Blocks Y X (Y^187500001) (Y^10000) (Y^100000) s e c) := by
  obtain ⟨c,hc,h⟩ := ha
  refine ⟨c,hc,?_⟩
  filter_upwards [h, Head.enough, eventually_ge_atTop 1] with s hband hen hs
  exact blocks_at (s := s) (c := c) hs rfl rfl hen hband

end HD03.Graph
end
end

-- GraphScale
section
namespace HD03.Graph

private theorem base_le {X Y n : ℕ} (h : X = Y^n) (hn : n ≠ 0) : Y ≤ X :=
  h.symm ▸ Nat.le_self_pow hn Y

theorem choose_size {Y X s : ℕ} (hy : 10000000000 ≤ Y) (ys : Y = 2^s)
    (hs : 1 ≤ s) (hx : X = Y^1000000000)
    (ht : ∀ d ≤ Y^1000000001, d.divisors.card ≤ Y) :
    ∃ P : ℕ, P.Prime ∧ Size Y X (Y^187500001) (Y^10000) (Y^100000) s P := by
  have hy0 : 0 < Y := Nat.lt_of_lt_of_le (by decide) hy
  have hxy := base_le hx (by decide)
  have hx0 := hy0.trans_le hxy
  obtain ⟨P,hp,hl,hu⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (32*X^3) (by positivity)
  rw [← Nat.mul_assoc] at hu
  have mono {i j : ℕ} (h : i ≤ j) : Y^i ≤ Y^j := Nat.pow_le_pow_right hy0 h
  have below {i : ℕ} (h : i ≤ 1000000000) : Y^i ≤ X := by rw [hx]; exact mono h
  have hP : X < P := lt_of_le_of_lt
    ((Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) X).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 32))) hl
  have h4 : 4*X ≤ Y^1000000001 := by
    refine (Nat.mul_le_mul_right X ((by decide : 4 ≤ 10000000000).trans hy)).trans_eq ?_
    rw [hx,Nat.mul_comm,pow_succ Y 1000000000]
  refine ⟨P,hp,hy,(by decide : 5 ≤ 10000000000).trans (hy.trans hxy),hs,(Nat.lt_two_pow_self (n := s)).le.trans_eq ys.symm,
    rfl,mono (by decide),?_,rfl,pow_pos hy0 _,lt_of_le_of_lt (below (by decide)) hP,
    rfl,pow_pos hy0 _,below (by decide),?_,?_,hl.le,hu,fun d hd => ht d (hd.trans h4),
    harmonics_budget hy ys⟩
  · have lower {n : ℕ} (h : n ≠ 0) : 2 ≤ Y^n :=
      (by decide : 2 ≤ 10000000000).trans (hy.trans (Nat.le_self_pow h Y))
    exact lower (by decide : (187500001:ℕ) ≠ 0)
  · rw [← pow_add]
    exact below (by decide)
  · rw [← pow_mul]
    exact mono (by decide)

end HD03.Graph
end
