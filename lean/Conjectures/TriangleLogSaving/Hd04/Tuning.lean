import Conjectures.TriangleLogSaving.Hd04.Harvest
import Conjectures.TriangleLogSaving.Hd04.WT

open Filter Finset
noncomputable section
namespace HD04

def width (Z : ℕ) := 9*(2*Z+2)*(2*Z+2)

variable {Y Z z R K d L P W : ℕ} {D : Finset ℕ} {ε A : ℝ}

namespace Cell

theorem head_ne (x : Cell Y Z z D) : 0 < x.topL ∧ 0 < x.topR := by
  have hz : 0 < z := x.fr.zone
  have ha := x.A.pkt.hpos
  have hb := x.B.pkt.hpos
  unfold topL topR
  constructor <;> positivity

theorem head_safe (x : Cell Y Z z D) (hR : width Z < R)
    (hc : ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ x.u ∧ ¬p ∣ x.v) :
    ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ x.topL ∧ ¬p ∣ x.topR := by
  intro p hp h₁ h₂
  have hz := x.fr.zhi
  have hl : 0 < z := x.fr.zone
  have hlt : 9 * (z+2) * (z+2) < p :=
    lt_of_le_of_lt (by unfold width; gcongr) (hR.trans_le h₁)
  have hsmall : ∀ k : ℕ, 0 < k → k ≤ 9*(z+2)*(z+2) → ¬p ∣ k :=
    fun k hk hk' h => hlt.not_ge ((Nat.le_of_dvd hk h).trans hk')
  obtain ⟨hno,hno'⟩ := hc p hp h₁ h₂
  constructor
  · intro h
    have hq := (hp.dvd_mul.mp h).resolve_left
      (hsmall (9*(z+2)) (by positivity) (Nat.le_mul_of_pos_right _ (by omega)))
    exact hno (dvd_trans (dvd_mul_of_dvd_right hq _) x.small_factors.1)
  · intro h
    have hq := (hp.dvd_mul.mp h).resolve_left
      (hsmall (3*z*(z+2)) (by positivity) (Nat.mul_le_mul_right _ (by omega)))
    exact hno' (dvd_trans (dvd_mul_of_dvd_right hq _) x.small_factors.2.1)

theorem same_profile {x y : Cell Y Z z D} (h : x.profile = y.profile) :
    x.n = y.n ∧ x.topL = y.topL ∧ x.topR = y.topR := by
  simp only [profile, Prod.mk.injEq] at h
  simp only [n_eq,topL,topR,h.1,h.2.1,h.2.2.1,and_self]

def swing (ℓ : ℕ) (q : Rect (Cell Y Z z D)) :=
  (SW.f (ℓ*q.a.n) (ℓ*q.a.topL) q.a.row - SW.f (ℓ*q.a.n) (ℓ*q.a.topL) q.c.row) *
  (SW.f (ℓ*q.a.n) (ℓ*q.a.topR) q.a.col - SW.f (ℓ*q.a.n) (ℓ*q.a.topR) q.b.col)

theorem gain {ℓ : ℕ} (q : Rect (Cell Y Z z D)) (hy : 200 ≤ Y)
    (hd : 2*Y^125 ≤ d) (ht : Thin Y d D) (hl : 1 ≤ ℓ)
    (hb : ℓ*width Z ≤ Y) (hn : ℓ*q.a.n ≤ Y^2001)
    (hg : Ready ε d q) :
    q.diff (fun x => (sites ℓ x).diff (reward (ℓ*q.a.n))) = swing ℓ q := by
  have h₀ : Y^2000 ≤ ℓ*q.a.n :=
    q.a.fr.lower.trans (Nat.le_mul_of_pos_left _ hl)
  have h₁ : ℓ*(9*(z+2)*(z+2)) ≤ Y :=
    le_trans (by have := q.a.fr.zhi; unfold width; gcongr) hb
  have hs (x : Cell Y Z z D) := site_reward x hy hd ht hl h₁ h₀ hn
  obtain ⟨⟨ha,hc,hd',he,_⟩,hb',hc',he'⟩ := hg
  obtain ⟨_,bl,br⟩ := same_profile hb'
  obtain ⟨_,cl,cr⟩ := same_profile hc'
  obtain ⟨_,el,er⟩ := same_profile he'
  rw [Rect.diff]
  simp only [hs,swing,bl,br,cl,cr,el,er,← ha,← hc,← hd',← he]
  ring

end Cell

def Tunable (Z R K L : ℕ) (ε : ℝ) : Prop :=
  ∀ {Y : ℕ} {A : ℝ} (b : Batch Y Z (K*Y^125) R ε A),
    ∀ q ∈ b.G, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ L ∧ 1 ≤ |Cell.swing ℓ q|

set_option maxHeartbeats 800000 in
theorem tune (Z : ℕ) (hZ : 4 ≤ Z) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∃ K L : ℕ, Z ≤ K ∧ 1 ≤ L ∧ Tunable Z R K L ε := by
  filter_upwards [SW.scale ε he, eventually_gt_atTop (width Z)] with R hR hr
  obtain ⟨A,hA⟩ := hR
  let K := Z + A*(75*Z)
  obtain ⟨L,hu⟩ := hA (K^16)
  refine ⟨K,L+1,Nat.le_add_right _ _,by omega,?_⟩
  intro Y a b q hq
  obtain ⟨hin,⟨_,_,_,_,hl,hr'⟩,_⟩ := b.pattern q hq
  have hY : 0 < Y := Nat.pos_of_ne_zero fun h => by
    have t := q.a.fr.xpos
    rw [h,zero_pow (by decide : 2000 ≠ 0)] at t
    omega
  have hk : 0 < K := (show 0 < Z by omega).trans_le (Nat.le_add_right _ _)
  have hpos : 0 < ε*((K*Y^125:ℕ):ℝ) :=
    by positivity
  have hl' : q.a.row < q.c.row := Nat.cast_lt.mp (sub_pos.mp (hpos.trans_le hl))
  have hr'' : q.a.col < q.b.col := Nat.cast_lt.mp (sub_pos.mp (hpos.trans_le hr'))
  have ht := b.thin.shape _ q.a.rowcol.1
  have ht' := b.thin.shape _ q.c.rowcol.1
  have hs := b.thin.shape _ q.a.rowcol.2
  have hs' := b.thin.shape _ q.b.rowcol.2
  have heq : (K*Y^125)^16 = K^16 * Y^2000 := by
    rw [mul_pow, ← pow_mul]
  have hbig : A*q.a.n ≤ (K*Y^125)^16 := by
    rw [heq]
    refine (Nat.mul_le_mul_left A q.a.fr.normal.2).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans
      (Nat.le_self_pow (by decide : 16 ≠ 0) K))
  have hle : (K*Y^125)^16 ≤ K^16*q.a.n := by
    rw [heq]
    exact Nat.mul_le_mul_left _ q.a.fr.lower
  obtain ⟨ℓ,hℓ,hL,hscore⟩ := hu q.a.n _ q.a.topL q.a.topR q.a.row q.c.row q.a.col q.b.col
    (q.a.fr.xpos.trans_le q.a.fr.lower) hbig hle q.a.head_ne.1 q.a.head_ne.2
    ht.1 hl' ht'.2.1 hs.1 hr'' hs'.2.1 hl hr' (q.a.head_safe hr (b.clean q.a hin.1))
  exact ⟨ℓ,hℓ,hL.trans (Nat.le_succ _),hscore⟩

end HD04
