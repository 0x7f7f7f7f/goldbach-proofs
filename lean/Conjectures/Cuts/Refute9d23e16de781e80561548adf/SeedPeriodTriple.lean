import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedPeriodBell

namespace P61.Base.Seed
noncomputable section

def core (B : Base) : ℝ := (1 + d B + s B)/2
def inner (B : Base) : ℝ := core B + 0.02
def outer (B : Base) : ℝ := core B + 0.04

def seed (B : Base) (ψ : ℝ → ℝ) : ℝ → ℝ := box (s B) (box (d B) (box 1 ψ))

structure Bump (ψ : ℝ → ℝ) : Prop extends Bell ψ 0.04 where
  pos : 0 < ψ 0.03

def floorVal (ψ : ℝ → ℝ) : ℝ := ψ 0.03 / 1000000000

theorem d_range (B : Base) : 1.70 ≤ d B ∧ d B ≤ 1.72 := by
  unfold d
  constructor <;> linarith [B.hq₁, B.hq₂]

theorem s_range (B : Base) : 2.38 ≤ s B ∧ s B ≤ 2.43 := by
  unfold s d
  rw [le_div_iff₀ B.q_pos, div_le_iff₀ B.q_pos]
  constructor <;> linarith [B.hq₁, B.hq₂]

theorem inner_min (B : Base) : 2.51 ≤ inner B := by
  unfold inner core
  linarith [(d_range B).1, (s_range B).1]

theorem outer_max (B : Base) : outer B ≤ 2.606 := by
  have he := qs B
  unfold outer core d
  unfold d at he
  apply le_of_mul_le_mul_left _ B.q_pos
  nlinarith [B.hq₁, B.hq₂]

theorem inner_le_outer (B : Base) : inner B ≤ outer B := by unfold inner outer; linarith

namespace Bump
variable {ψ : ℝ → ℝ} (b : Bump ψ)
include b

theorem floor_pos : 0 < floorVal ψ := div_pos b.pos (by norm_num)

theorem one : Bell (box 1 ψ) 0.54 := by
  convert b.average (h := 1) (by norm_num) using 1
  norm_num

theorem two (B : Base) : Bell (box (d B) (box 1 ψ)) (0.54 + d B/2) :=
  b.one.average (d_pos B)

theorem three (B : Base) : Bell (seed B ψ) (outer B) := by
  unfold seed outer core
  convert (b.two B).average (s_pos B) using 1
  ring

theorem seed_period (B : Base) (x : ℝ) : period 1 (seed B ψ) x = 1 := by
  have hp : ∀ y, period 1 (box 1 ψ) y = 1 := by
    intro y
    simpa using b.box_period (h := 1) (by norm_num) y
  have hu := period_preserved b.one.cont b.one.radius (by norm_num : (0:ℝ) < 1) (d_pos B) hp
  exact period_preserved (b.two B).cont (b.two B).radius (by norm_num : (0:ℝ) < 1)
    (s_pos B) hu x

theorem balance (B : Base) : Balance B (seed B ψ) where
  even := (b.three B).even
  support := (b.three B).radius.mono (by linarith [outer_max B] : outer B ≤ 7)
  pd := period_preserved (b.two B).cont (b.two B).radius (d_pos B) (s_pos B)
    (b.one.box_period (d_pos B))
  ps := (b.two B).box_period (s_pos B)

theorem uniform (B : Base) {x : ℝ} (hx : |x| ≤ inner B) : floorVal ψ ≤ seed B ψ x := by
  have hd := d_range B
  have hs := s_range B
  have ha := b.edge_lower (h := 1) (by norm_num) (le_refl (ψ 0.03))
    (ε := 0.003) (by norm_num) (by norm_num) (by norm_num)
  have ha' : ψ 0.03 / 1000 ≤ box 1 ψ 0.527 := by
    norm_num at ha
    linarith [b.pos]
  have hb := b.one.edge_lower (d_pos B) ha'
    (ε := 0.003) (by norm_num) (by norm_num) (by linarith [hd.1])
  have hb' : ψ 0.03 / 1000000 ≤ box (d B) (box 1 ψ) (0.527 + d B/2 - 0.003) := by
    apply le_trans _ hb
    rw [le_div_iff₀ (d_pos B)]
    nlinarith [b.pos, hd.2]
  have hc := (b.two B).edge_lower (s_pos B) hb'
    (ε := 0.003) (by norm_num) (by linarith [hd.1]) (by linarith [hs.1])
  let z := 0.527 + d B/2 - 0.003 + s B/2 - 0.003
  have hz : |x| ≤ |z| := by
    apply le_trans _ (le_abs_self _)
    unfold z
    unfold inner core at hx
    linarith
  apply le_trans _ ((b.three B).radial hz)
  apply le_trans _ hc
  unfold floorVal
  rw [le_div_iff₀ (s_pos B)]
  nlinarith [b.pos, hs.2]

theorem central (B : Base) {x : ℝ} (hx : |x| ≤ 1.76) : 0.0167 ≤ seed B ψ x := by
  have hd := d_range B
  have hs := s_range B
  have hf := b.half (by norm_num)
  have hg : 0.12 ≤ box (d B) (box 1 ψ) 0.92 := by
    apply le_trans _ (b.one.box_lower (d_pos B) (a := 0.08) (z := 0.5)
      (A := 1/2) (by linarith [hd.1]) (by norm_num) (by linarith [hd.1]) ?_)
    · rw [le_div_iff₀ (d_pos B)]
      linarith [hd.2]
    · intro t ht
      rw [← hf]
      exact b.one.dec _ _ (by linarith [ht.1]) (by linarith [ht.2])
  have hle : |x| ≤ |(1.76 : ℝ)| := hx.trans (le_abs_self _)
  apply le_trans _ ((b.three B).radial hle)
  apply le_trans _ ((b.two B).box_lower (s_pos B) (a := 0.58) (z := 0.92) (A := 0.12)
    (by linarith [hs.1]) (by norm_num) (by linarith [hs.1]) ?_)
  · rw [le_div_iff₀ (s_pos B)]
    linarith [hs.2]
  · intro t ht
    exact hg.trans ((b.two B).dec _ _ (by linarith [ht.1]) ht.2)

theorem edge (B : Base) {x : ℝ} (hx : s B ≤ x) : seed B ψ x ≤ 0.0111 := by
  have hd := d_range B
  have hs := s_range B
  have hf : box 1 ψ (1.19 - d B/2) ≤ 1 := by
    simpa using b.box_le (h := 1) (by norm_num) (1.19 - d B/2)
  have hg : box (d B) (box 1 ψ) 1.19 ≤ 0.125 := by
    apply le_trans (b.one.edge_upper (d_pos B) (u := 0.541) (by norm_num)
      (by linarith [hd.2]) (by linarith [hd.1]) (by linarith [hd.1]) hf)
    rw [div_le_iff₀ (d_pos B)]
    linarith [hd.1, hd.2]
  apply le_trans ((b.three B).dec _ _ (s_pos B).le hx)
  have hgf : box (d B) (box 1 ψ) (s B - s B/2) ≤ 0.125 :=
    ((b.two B).dec 1.19 _ (by norm_num) (by linarith [hs.1])).trans hg
  apply le_trans ((b.two B).edge_upper (s_pos B) (u := 1.401) (by linarith [hd.2])
    (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [hs.1]) hgf)
  rw [div_le_iff₀ (s_pos B)]
  linarith [hs.1]

end Bump

end
end P61.Base.Seed
