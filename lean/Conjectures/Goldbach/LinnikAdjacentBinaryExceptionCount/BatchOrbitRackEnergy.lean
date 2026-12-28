import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitStageScale
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkDualPeriod
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRow
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitChorus

section FileOrbitRackEnergy

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

namespace Rack

variable {v : Rack} {X W : ℝ} {S D h b m : ℕ} {i : ℤ} {p : RackIndex}


variable {A L R W' T Y ε j : ℝ} {G : Rule} {n k : ℕ}

def splitFactor (v : Rack) := (1/v.J + (v.q:ℝ)/v.P) * (1+v.J*v.H/v.q)

def economy (v : Rack) := if (0:ℤ) ∈ v.tones then v.H else min v.H v.splitFactor

def discount (v : Rack) := v.economy / v.c

def weight (v : Rack) (A T Y : ℝ) :=
  (512*A^6*Y^5*T^5) * (v.U^2*v.H*v.discount)

lemma Good.economy_pos (g : v.Good X W) (hP : 0 < v.P) : 0 < v.economy := by
  have hh := g.hp
  have hj := g.jp
  unfold economy splitFactor
  split
  · exact hh
  exact lt_min hh (by positivity)

lemma Good.discount_pos (g : v.Good X W) (hP : 0 < v.P) : 0 < v.discount :=
  div_pos (g.economy_pos hP) (by exact_mod_cast g.cpos)

lemma Good.weight_nn (g : v.Good X W) (hP : 0 < v.P)
    (hT : 1 ≤ T) (hY : 1 ≤ Y) (A : ℝ) : 0 ≤ v.weight A T Y := by
  have hd := g.discount_pos hP
  have hh := g.hp
  unfold weight
  positivity

lemma Good.economy_le (g : v.Good X W) : v.discount ≤ v.H / v.c := by
  have he : v.economy ≤ v.H := by
    unfold economy
    split
    · exact le_rfl
    exact min_le_left _ _
  exact div_le_div_of_nonneg_right he (by positivity)

lemma Good.k_upper (g : v.Good X W) (hz : v.Cusp S D) (hD : (D:ℝ) ≤ 4*X^2) :
    v.K ≤ X^10 := by
  have hx : 100 ≤ X := g.big
  have h₀ : 0 < X := by linarith
  have h₁ := g.jp
  have h₂ := g.up
  have h₃ := hz.price
  have hp : v.P ≤ 128*X^4 := by
    apply hz.lower.trans
    have hu := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) g.qpos.2 2)
      hD (by positivity) (by positivity)
    apply (div_le_div₀ (by positivity) hu (by norm_num : (0:ℝ) < 1/8) g.width.1).trans
    exact le_of_eq (by ring)
  unfold K
  apply (div_le_self (by positivity) (one_le_pow₀ g.block.1)).trans
  apply (mul_le_mul g.length.2 hp h₃.le h₀.le).trans
  calc
    _ = X^5 * 128 := by ring
    _ ≤ X^5 * X^5 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_trans (by norm_num : (128:ℝ) ≤ 100^5) (pow_le_pow_left₀ (by norm_num) hx _)
    _ = _ := by rw [← pow_add]

lemma Good.l_small (g : v.Good X W) (hm : m ∈ v.parts h) : (m:ℝ) ≤ X^100 := by
  have hx : 100 ≤ X := g.big
  have h₀ : 0 < X := by linarith
  have hu := g.up
  apply ((g.parts_spec hm).2.1.trans (div_le_self (by positivity) g.block.1)).trans
  calc
    _ ≤ X*X := mul_le_mul (by linarith) g.length.2 hu.le h₀.le
    _ ≤ X^100 := by rw [← sq];exact pow_le_pow_right₀ (by linarith) (by norm_num)

lemma Good.bk_small (g : v.Good X W) {b : ℕ} (hb : b ∈ v.divis)
    {m : ℤ} (hm : m ∈ v.tones) : ((b*m.natAbs:ℕ):ℝ) ≤ X^100 := by
  have hx : 100 ≤ X := g.big
  have h₀ : 0 < X := by linarith
  have hw := g.wp
  have hH := g.hp
  have hb' : (b:ℝ) ≤ X^2 := by
    have ht := (g.divis_spec hb).2.1
    have hj := g.block.2
    nlinarith [g.length.2]
  have hm' : (m.natAbs:ℝ) ≤ X^2 := by
    have hh := (g.tones _ hm).2.1.trans
      (mul_le_mul g.height.2 g.wide.2 hw.le h₀.le)
    have he : (m.natAbs:ℝ) = |(m:ℝ)| := abs_cast_natAbs m
    rw [he,sq]
    exact hh
  rw [Nat.cast_mul]
  apply (mul_le_mul hb' hm' (by positivity) (sq_nonneg _)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by norm_num)

structure Access (v : Rack) (X W W' T Y : ℝ) : Prop where
  good : v.Good X W
  cost : 1 ≤ Y
  upper : W ≤ T
  upper' : W' ≤ T
  price : 0 < v.P
  scale : v.K ≤ X^10
  second : 1 ≤ W' ∧ W' ≤ X
  divisor : ∀ m : ℕ, (m:ℝ) ≤ X^100 → (m.divisors.card:ℝ) ≤ Y

lemma Access.box (e : v.Access X W W' T Y)
    (hl : (v.plane G n W W' j).Fine R A ε k L) (hh : 0 < h)
    {a : ThreadKey} (ha : a ∈ G.thread) :
    DualBox v.q v.d v.z (v.c*h) v.J v.H v.U v.P T Y v.divis (v.parts h)
      v.tones (v.plane G n W W' j).high (v.scaled (v.plane G n W W' j) A a) := by
  have g := e.good
  have hp := g.kp e.price
  have hx : 100 ≤ X := g.big
  have hw := e.second.1
  refine ⟨g.q,Nat.mul_pos g.cpos hh,g.dunit,g.zunit,g.block.1,g.height.1,g.length.1,
    e.price,g.wide.1.trans e.upper,e.cost,fun _ hb => g.divis_spec hb,
    fun _ hm => g.parts_spec hm,?_,?_,fun b _ m _ i _ => g.scaled_le hl ha b m i,?_,?_⟩
  · intro i hi
    have h₁ := g.tones i hi
    exact ⟨h₁.1,h₁.2.1.trans (mul_le_mul_of_nonneg_left e.upper g.hp.le)⟩
  · intro i hi
    have h₁ := g.high e.price hw hi
    exact ⟨h₁.1,h₁.2.trans (mul_le_mul_of_nonneg_left e.upper' hp.le)⟩
  · exact fun m hm => e.divisor m (g.l_small hm)
  intro i hi
  apply e.divisor
  have he : (i.natAbs:ℝ) = |(i:ℝ)| := abs_cast_natAbs i
  rw [he]
  apply (g.high e.price hw hi).2.trans
  apply (mul_le_mul e.scale e.second.2 (by linarith) (by positivity)).trans
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by norm_num)

theorem Access.energy (e : v.Access X W W' T Y)
    (hl : (v.plane G n W W' j).Fine R A ε k L) (hh : 0 < h) :
    (v.plane G n W W' j).Energy (v.common (v.plane G n W W' j) h)
      (v.weight A T Y * v.K / h) := by
  have g := e.good
  have ht := g.wide.1.trans e.upper
  have he : v.weight A T Y * v.K / h =
      A^6 * (512 * Y^5 * T^5 * (v.U^3 * v.P * v.H / (v.J^2 * ((v.c*h:ℕ):ℝ))) *
        v.economy) := by
    rw [weight,discount,K,Nat.cast_mul]
    ring
  rw [he]
  apply common_energy _ _ _ hl.accurate.large
  intro a ha
  have h₀ := e.box hl hh (a := a) ha
  unfold economy
  split
  next hzero =>
    exact dual_energy_trivial h₀ (g.load.trans
      (mul_le_mul_of_nonneg_left e.upper (mul_nonneg (by norm_num) g.hp.le)))
  next hzero =>
    apply dual_energy h₀
    · intro m hm he'
      exact hzero (he' ▸ hm)
    intro b hb m hm
    exact e.divisor _ (g.bk_small hb hm)

end Rack

end
end AdjacentPair.Projective

end FileOrbitRackEnergy

section FileOrbitRackAverage

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long


open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma moebius_cost (h : ℕ) : ‖(μ h:ℂ)‖ ≤ 1 := by
  rcases moebius_eq_or h with hh|hh|hh <;> rw [hh] <;> norm_num

lemma harmonic_cap {X Y : ℝ} (hX : 0 ≤ X) (hy : 1+Real.log (1+X) ≤ Y) :
    (∑ i ∈ Icc 1 ⌊X⌋₊, (i:ℝ)⁻¹) ≤ Y := by
  apply le_trans _ hy
  apply le_trans (b := 1+Real.log ⌊X⌋₊)
  · simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log ⌊X⌋₊
  by_cases hn : ⌊X⌋₊ = 0
  · rw [hn,Nat.cast_zero,Real.log_zero]
    exact add_le_add_right (Real.log_nonneg (by linarith)) _
  apply add_le_add_right
  exact Real.log_le_log (by positivity) ((Nat.floor_le hX).trans (by linarith))

theorem mask_squares {β : Type*} {I : Finset β} {d : β → ℕ} {w : β → ℕ → ℝ}
    {P : ℕ → β → Signal} {X Y M : ℝ}
    (hX : 0 ≤ X) (hy : 1+Real.log (1+X) ≤ Y) (hY : 1 ≤ Y) (hM : 0 ≤ M)
    (hw : ∀ t ∈ I, Positive (w t))
    (hd : ∀ t ∈ I, (d t:ℝ) ≤ X ∧ ((d t).divisors.card:ℝ) ≤ Y)
    (hp : ∀ h : ℕ, ∀ t ∈ I, Seed (P h t))
    (hm : ∀ h : ℕ, 0 < h → (h:ℝ) ≤ X →
      ∑ t ∈ I, form (w t) (P h t) (P h t) ≤ M / h) :
    (∑ t ∈ I, form (w t)
      (∑ h ∈ (d t).divisors, (μ h:ℂ) • P h t)
      (∑ h ∈ (d t).divisors, (μ h:ℂ) • P h t)) ≤ Y^2 * M := by
  let J := Icc 1 ⌊X⌋₊
  have hv := zero_lt_one.trans_le hY
  have h₁ (t) (ht : t ∈ I) :
      form (w t) (∑ h ∈ (d t).divisors, (μ h:ℂ) • P h t)
        (∑ h ∈ (d t).divisors, (μ h:ℂ) • P h t) ≤
        Y * ∑ h ∈ J, form (w t) (P h t) (P h t) := by
    have hs (h) (_ : h ∈ (d t).divisors) : Seed ((μ h:ℂ) • P h t) := (hp _ _ ht).smul _
    apply ((hw _ ht).sum_bound hs).trans
    refine mul_le_mul (hd _ ht).2 ?_ (sum_nonneg fun h hh => hw _ ht _ (hs h hh)) hv.le
    apply le_trans (b := ∑ h ∈ (d t).divisors, form (w t) (P h t) (P h t))
    · apply sum_le_sum
      intro h _
      rw [form_complex]
      exact mul_le_of_le_one_left (hw _ ht _ (hp h t ht))
        (pow_le_one₀ (norm_nonneg _) (moebius_cost h))
    apply sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => hw _ ht _ (hp h t ht))
    intro h hh
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hh, Nat.le_floor
      ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hh).2)
        (Nat.dvd_of_mem_divisors hh))).trans (hd _ ht).1)⟩
  apply (sum_le_sum h₁).trans
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv.le
  rw [mul_comm Y M]
  apply (sum_le_sum (fun h hh => hm h (mem_Icc.mp hh).1
    ((Nat.le_floor_iff hX).mp (mem_Icc.mp hh).2))).trans
  simp only [div_eq_mul_inv,← mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_cap hX hy) hM

lemma Loom.oscillating_sum {β : Type*} (l : Loom) (p : Sheet)
    (I : Finset β) (u : β → ThreadKey → ℤ → ℂ) :
    l.oscillating p (∑ i ∈ I, u i) = ∑ i ∈ I, l.oscillating p (u i) := by
  simp only [oscillating,Finset.sum_apply,choir_sum,Finset.smul_sum]
  rw [sum_comm]

lemma Loom.oscillating_smul (l : Loom) (p : Sheet) (z : ℂ) (u : ThreadKey → ℤ → ℂ) :
    l.oscillating p (z • u) = z • l.oscillating p u := by
  simp only [oscillating,Pi.smul_apply,choir_smul,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  simp only [smul_smul]
  congr 1
  ring

namespace Rack

variable {v : Rack} {X W : ℝ} {S D h b m : ℕ} {i : ℤ} {p : RackIndex}


variable {A L R W' T Y ε j : ℝ} {G : Rule} {n k : ℕ}

def activeWave (v : Rack) (l : Loom) (p : Sheet) (d : ℕ) :=
  l.oscillating p (v.actual l d)

theorem Access.aggregate {β : Type*} {I : Finset β} {d : β → ℕ} {w : β → ℕ → ℝ}
    {P : β → Sheet} {C : ℝ}
    (e : v.Access X W W' T Y) (hY : 1+Real.log (1+X^100) ≤ Y)
    (hl : (v.plane G n W W' j).Fine R A ε k L) (hC : 0 ≤ C)
    (hd : ∀ t ∈ I, 0 < d t ∧ (d t:ℝ) ≤ X^100)
    (hf : ∀ t ∈ I, FabricJet k (P t).surface (R+1) L)
    (hw : ∀ t ∈ I, Positive (w t))
    (hB : ∀ f, Seed f → Broad f v.r R → ∑ t ∈ I, form (w t) f f ≤ C * Projective.raw f) :
    (∑ t ∈ I, form (w t) (v.activeWave (v.plane G n W W' j) (P t) (d t))
      (v.activeWave (v.plane G n W W' j) (P t) (d t))) ≤
      Y^2 * ((v.plane G n W W' j).cost R A L * C * v.weight A T Y) := by
  let l := v.plane G n W W' j
  let f (h : ℕ) (t : β) := l.oscillating (P t) (v.common l h)
  have g := e.good
  have hk := g.kp e.price
  have hs : l.size = v.K := g.rr e.price
  have ha := hl.accurate.large
  have hr := hl.high
  have hc : 0 ≤ l.cost R A L := by unfold Loom.cost;positivity
  have hm := g.weight_nn e.price (g.wide.1.trans e.upper) e.cost A
  have he (t) (ht : t ∈ I) : v.activeWave l (P t) (d t) =
      ∑ h ∈ (d t).divisors, (μ h:ℂ) • f h t := by
    rw [activeWave,actual_common g.cpos (hd _ ht).1,l.oscillating_sum]
    exact sum_congr rfl fun h _ => l.oscillating_smul _ _ _
  apply le_trans (b := ∑ t ∈ I, form (w t)
    (∑ h ∈ (d t).divisors, (μ h:ℂ) • f h t)
    (∑ h ∈ (d t).divisors, (μ h:ℂ) • f h t))
  · exact le_of_eq (sum_congr rfl fun t ht => by rw [← he t ht])
  apply mask_squares (by positivity) hY e.cost (mul_nonneg (mul_nonneg hc hC) hm)
    hw (fun t ht => ⟨(hd _ ht).2,e.divisor _ (hd _ ht).2⟩) (fun _ _ _ => hl.oscillating _ _)
  intro h hh _
  apply (hl.aggregate hf hw (e.energy hl hh) (by positivity) hC hB).trans
  change l.cost R A L * C * (v.weight A T Y * v.K / h) / l.size ≤ _
  rw [hs]
  exact le_of_eq (by field_simp)

end Rack

end
end AdjacentPair.Projective

end FileOrbitRackAverage

section FileOrbitRear

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}

def wide (t : Stage) := (t.E₁:ℝ) ≤ 2*t.J ∧ (t.E₂:ℝ) ≤ 2*t.J

def admiss (t : Stage) (q : Duo) (i j : ℤ) :=
  (t.wide ∨ det q.1 q.2 i j ≠ 0) ∧ (t.d₀:ℤ) ∣ det q.1 q.2 i j

def rowsAt (t : Stage) (q : Duo) :=
  (band (2*t.T₁) ×ˢ band (2*t.T₂)).filter fun p => t.admiss q p.1 p.2

def atWeight (t : Stage) (q : Duo) (i j : ℤ) :=
  t.w₁ q (i/t.T₁) * t.w₂ q (j/t.T₂)

def rearSignal (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (n : ℤ) : Signal :=
  fun x => star (lastWave g t.s (t.ψ q) (-n) b x)

def rearAt (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (m : ℕ) (i j : ℤ) : Signal :=
  (t.a m * t.atWeight q i j) •
    note (-(m * t.index q i j)) (t.rearSignal g b q (-(m * t.index q i j)))

def rear (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) : Signal :=
  ∑ m ∈ t.I, ∑ p ∈ t.rowsAt q, t.rearAt g b q m p.1 p.2

lemma rowsAt_spec {p : ℤ × ℤ} :
    p ∈ t.rowsAt q ↔ p.1 ∈ band (2*t.T₁) ∧ p.2 ∈ band (2*t.T₂) ∧
      (t.wide ∨ det q.1 q.2 p.1 p.2 ≠ 0) ∧ (t.d₀:ℤ) ∣ det q.1 q.2 p.1 p.2 := by
  rw [rowsAt, Finset.mem_filter, Finset.mem_product]
  exact and_assoc

lemma rear_vertical (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (n : ℤ) :
    Vertical (t.rearSignal g b q n) := by
  intro u x
  rw [rearSignal,rearSignal,lastWave_vertical _ _ _ _ _ u]

lemma rear_support {g : Rule} {b : TripleKey} {B ε : ℝ}
    (ht : t.Valid X A ρ Z k) (hs : 0 < t.s)
    (h : KernelRule g A B ε k) (hi : b ∈ g.triples) (hq : q ∈ t.pairs) (n : ℤ) :
    SupportAt (t.rearSignal g b q n) t.s 200 (B/t.s) := by
  have hh := h.back b hi (t.ψ q) (ht.smooth _ hq).2.2.1 _ hs (-n)
  refine ⟨hs,hh.width,hh.amp,continuous_star.measurable.comp hh.meas,?_⟩
  intro x hx
  have hn : lastWave g t.s (t.ψ q) (-n) b x ≠ 0 := fun he => hx (by rw [rearSignal,he,star_zero])
  rw [rearSignal,norm_star]
  exact hh.bound _ hn

lemma rear_seed {g : Rule} {b : TripleKey} {B ε : ℝ}
    (ht : t.Valid X A ρ Z k) (hs : 0 < t.s)
    (h : KernelRule g A B ε k) (hi : b ∈ g.triples) (hq : q ∈ t.pairs) :
    Seed (t.rear g b q) :=
  seed_sum _ fun _ _ => seed_sum _ fun _ _ =>
    ((rear_support ht hs h hi hq _).note _).smul _

end Stage

end
end AdjacentPair.Projective

end FileOrbitRear

section FileOrbitTier

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}

variable {a b c h : ℕ} {W J : ℝ}

def tier (q : Duo) (a b : ℕ) := q.1/a * (q.2/b)
def pillar (x a c : ℕ) := x/a * c
def foot (y b c : ℕ) := y/b/c
def level (q : Duo) (a b c h : ℕ) := pillar q.1 a c * (foot q.2 b c/h)
def interval (t : Stage) (b c h : ℕ) := t.V/((t.E₂:ℝ)*b*c*h)
def price (t : Stage) (x b c : ℕ) := (x:ℝ)^2 * t.interval b c 1 / t.B

def run (t : Stage) (x b c : ℕ) (J W : ℝ) : Rack :=
  ⟨x,t.d₀,c,b*c,t.B,t.U,t.price x b c,J,t.H,t.I,t.a,
    (retain x t.T₁ (W/2)).erase 0,fun i => i*t.T₁/x⟩

def rest (t : Stage) (c d : ℕ) (J : ℝ) : Rack :=
  ⟨1,t.d₀,c,1,t.B,t.U,(d:ℝ)/t.B,J,1,t.I,t.a,{0},fun _ => 0⟩

structure Aligned (t : Stage) (q : Duo) (a b : ℕ) : Prop where
  mem : q ∈ t.pairs
  left : a ∣ q.1
  right : b ∣ q.2
  order : b ≤ a

structure Slice (t : Stage) (q : Duo) (a b c : ℕ) : Prop extends t.Aligned q a b where
  common : c ∣ q.2/b

structure Part (t : Stage) (q : Duo) (a b c h : ℕ) : Prop extends t.Slice q a b c where
  step : h ∣ foot q.2 b c

lemma Aligned.product (u : t.Aligned q a b) :
    tier q a b * (a*b) = q.1*q.2 := by
  rw [tier,mul_mul_mul_comm,Nat.div_mul_cancel u.left,Nat.div_mul_cancel u.right]

lemma Aligned.square (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k) :
    Squarefree (tier q a b) :=
  (ht.pair _ u.mem).square.squarefree_of_dvd ⟨a*b,u.product.symm⟩

lemma Aligned.ap (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k) : 0 < a :=
  Nat.pos_of_dvd_of_pos u.left ((ht.pair _ u.mem).left_pos ht.vp)

lemma Aligned.bp (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k) : 0 < b :=
  Nat.pos_of_dvd_of_pos u.right ((ht.pair _ u.mem).right_pos ht.vp)

lemma Aligned.lp (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k) : 0 < q.1/a :=
  Nat.div_pos (Nat.le_of_dvd ((ht.pair _ u.mem).left_pos ht.vp) u.left) (u.ap ht)

lemma Aligned.rp (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k) : 0 < q.2/b :=
  Nat.div_pos (Nat.le_of_dvd ((ht.pair _ u.mem).right_pos ht.vp) u.right) (u.bp ht)

lemma Aligned.pos (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k) :
    0 < tier q a b := Nat.mul_pos (u.lp ht) (u.rp ht)

lemma Aligned.ceiling (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k) :
    (tier q a b:ℝ) ≤ 4*X^2 := by
  have hx := ht.V.1.trans ht.V.2
  obtain ⟨h₁,h₂⟩ := (ht.pair _ u.mem).qmax ht
  apply (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.mul_pos ((ht.pair _ u.mem).left_pos ht.vp) ((ht.pair _ u.mem).right_pos ht.vp))
    (show tier q a b ∣ q.1*q.2 from ⟨a*b,u.product.symm⟩)) : (tier q a b:ℝ) ≤ _).trans
  rw [Nat.cast_mul]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

lemma Slice.cp (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k) : 0 < c :=
  Nat.pos_of_dvd_of_pos u.common (u.rp ht)

lemma Slice.dp (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k) : 0 < foot q.2 b c :=
  Nat.div_pos (Nat.le_of_dvd (u.rp ht) u.common) (u.cp ht)

lemma Slice.support (u : t.Slice q a b c) : foot q.2 b c * (b*c) = q.2 := by
  rw [foot,mul_comm b,← mul_assoc,Nat.div_mul_cancel u.common,Nat.div_mul_cancel u.right]

lemma Slice.factor (u : t.Slice q a b c) :
    pillar q.1 a c * foot q.2 b c = tier q a b := by
  rw [pillar,tier,mul_assoc,foot,Nat.mul_div_cancel' u.common]

lemma Slice.unit (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k) :
    (pillar q.1 a c).Coprime (foot q.2 b c) :=
  (Nat.squarefree_mul_iff.mp (u.factor.symm ▸ u.square ht :
    Squarefree (pillar q.1 a c * foot q.2 b c))).1

lemma Slice.zunit (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k) :
    (b*c).Coprime q.1 :=
  ((ht.pair _ u.mem).coprime.symm).of_dvd_left ⟨foot q.2 b c,by rw [mul_comm,u.support]⟩

lemma Part.hp (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k) : 0 < h :=
  Nat.pos_of_dvd_of_pos u.step (u.dp ht)

lemma Part.factor_step (u : t.Part q a b c h) :
    level q a b c h * h = tier q a b := by
  rw [level,mul_assoc,Nat.div_mul_cancel u.step,u.factor]

lemma Part.total (u : t.Part q a b c h) :
    level q a b c h * (a*b*h) = q.1*q.2 := by
  rw [mul_comm (a*b),← mul_assoc,u.factor_step,u.product]

lemma Part.recover (u : t.Part q a b c h) :
    foot q.2 b c/h * (b*c*h) = q.2 := by
  rw [mul_comm (b*c),← mul_assoc,Nat.div_mul_cancel u.step,u.support]

lemma Part.positive (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k) :
    0 < foot q.2 b c/h := Nat.div_pos (Nat.le_of_dvd (u.dp ht) u.step) (u.hp ht)

lemma Part.divides (u : t.Part q a b c h) :
    level q a b c h ∣ tier q a b := ⟨h,u.factor_step.symm⟩

lemma Part.rough (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k)
    (hn : ¬(a = 1 ∧ b = 1 ∧ h = 1)) : ρ ≤ (a:ℝ)*h := by
  rw [← Nat.cast_mul]
  apply (ht.pair _ u.mem).large ht
  · refine ⟨level q a b c h * b,?_⟩
    rw [← u.total]
    ring
  intro hh
  have ha : a = 1 := Nat.eq_one_of_dvd_one ⟨h,hh.symm⟩
  have hb := u.bp ht
  exact hn ⟨ha,le_antisymm (u.order.trans ha.le) hb,by simpa [ha] using hh⟩

end Stage

end
end AdjacentPair.Projective

end FileOrbitTier

section FileOrbitCourse

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}

lemma Part.interval_pos (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k) :
    0 < t.interval b c h := by
  have hp := ht.vp
  have he := ht.right_pos
  have hb := u.bp ht
  have hc := u.cp ht
  have hh := u.hp ht
  unfold interval
  positivity

lemma Part.range (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k) :
    t.interval b c h ≤ (↑(foot q.2 b c/h):ℝ) ∧
      (↑(foot q.2 b c/h):ℝ) ≤ 2*t.interval b c h := by
  have he := ht.right_pos
  have hb := u.bp ht
  have hc := u.cp ht
  have hh := u.hp ht
  have hr : (↑(foot q.2 b c/h):ℝ) * (t.E₂*b*c*h) = (q.2:ℝ)*t.E₂ := by
    have := congrArg (Nat.cast : ℕ → ℝ) u.recover
    simp only [Nat.cast_mul] at this
    rw [← this]
    ring
  unfold interval
  rw [div_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity),hr]
  exact (ht.pair _ u.mem).right

lemma Part.short (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k) :
    1/2 ≤ t.interval b c h ∧ t.interval b c h ≤ X := by
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast u.bp ht
  have hc : 1 ≤ (c:ℝ) := by exact_mod_cast u.cp ht
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast u.hp ht
  constructor
  · have ha : 1 ≤ (↑(foot q.2 b c/h):ℝ) := by exact_mod_cast u.positive ht
    linarith [(u.range ht).2]
  exact (div_le_self ht.vp.le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ht.ve.2 hb) hc) hh)).trans ht.V.2

lemma Slice.basic (u : t.Slice q a b c) : t.Part q a b c 1 := ⟨u,one_dvd _⟩

lemma Slice.price_pos (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k) :
    0 < t.price q.1 b c :=
  div_pos (mul_pos (pow_pos (by exact_mod_cast (ht.pair _ u.mem).left_pos ht.vp) _)
    (u.basic.interval_pos ht)) ht.bp

lemma Slice.cusp (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k) (J W : ℝ) :
    (t.run q.1 b c J W).Cusp (tier q a b) (foot q.2 b c) := by
  have hr := u.basic.range ht
  rw [Nat.div_one] at hr
  have hc : (foot q.2 b c).Coprime c := (u.unit ht).symm.of_dvd_right (dvd_mul_left _ _)
  have hp : (foot q.2 b c).Coprime q.1 := (ht.pair _ u.mem).coprime.symm.of_dvd_left
    ⟨b*c,u.support.symm⟩
  refine ⟨⟨pillar q.1 a c,by rw [mul_comm,u.factor]⟩,?_,hp.mul_right hc,u.dp ht,?_,?_,
    u.price_pos ht⟩
  · change tier q a b ∣ foot q.2 b c * (q.1*c)
    rw [← u.factor,mul_comm]
    exact Nat.mul_dvd_mul_left _ (mul_dvd_mul (Nat.div_dvd_of_dvd u.left) (dvd_refl c))
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr.1 (sq_nonneg _)) ht.bp.le
  change (q.1:ℝ)^2 * foot q.2 b c / t.B ≤ 2 * t.price q.1 b c
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)) ht.bp.le).trans_eq
    (by unfold price; ring)

lemma Slice.good (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k)
    (hx : 100 ≤ X) (hw : 2 ≤ W) (hw' : W ≤ X) (hz : W ≤ Z)
    (hj : 1 ≤ J ∧ J ≤ 2*t.U) : (t.run q.1 b c J W).Good X W := by
  have hq := ht.pair _ u.mem
  have h₁ := hq.left_pos ht.vp
  have h₂ : 0 < t.T₁ := div_pos ht.jp ht.left_pos
  have h₃ := ht.height
  have h₄ := (hq.freq ht).2
  have h₅ : q.1/t.T₁*(W/2) ≤ t.H*W := by
    nlinarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ W by linarith)]
  refine ⟨⟨by linarith,hw'⟩,hx,⟨h₁,(hq.qmax ht).1⟩,hq.unit₁,u.zunit ht,u.cp ht,
    ⟨ht.B,ht.be⟩,⟨ht.length,ht.ue⟩,hj,⟨by change 1 ≤ t.H;linarith,ht.he⟩,?_,ht.row,?_⟩
  · apply (Nat.cast_le.mpr (card_le_card (erase_subset 0 (retain q.1 t.T₁ (W/2))))).trans
    apply (retain_size h₁ h₂ (show 0 ≤ W/2 by linarith)).trans
    change _ ≤ 3*t.H*W
    nlinarith
  intro i hi
  obtain ⟨hi',hr⟩ := mem_erase.mp hi
  have hh : |(i:ℝ)| ≤ q.1/t.T₁*(W/2) := (mem_filter.mp hr).2
  refine ⟨hq.primitive ht (by linarith : 0 ≤ W/2) (by linarith) hr hi',hh.trans h₅,?_⟩
  change |(i:ℝ)*t.T₁/q.1| ≤ W
  rw [abs_div,abs_mul,abs_of_pos h₂,abs_of_pos (by positivity : (0:ℝ) < q.1)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh h₂.le)
    (Nat.cast_nonneg _)).trans (by
      rw [show q.1/t.T₁*(W/2)*t.T₁/q.1 = W/2 by field_simp]
      linarith)


lemma Aligned.idle_cusp (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k)
    (hc : c ∣ tier q a b) (J : ℝ) :
    (t.rest c (tier q a b/c) J).Cusp (tier q a b) (tier q a b/c) := by
  have hd := Nat.pos_of_dvd_of_pos hc (u.pos ht)
  have he := Nat.div_pos (Nat.le_of_dvd (u.pos ht) hc) hd
  have hf : Squarefree (tier q a b/c*c) := by rw [Nat.div_mul_cancel hc];exact u.square ht
  have hp : 0 < (↑(tier q a b/c):ℝ) / t.B := div_pos (by positivity) ht.bp
  refine ⟨Nat.div_dvd_of_dvd hc,?_,?_,he,?_,?_,hp⟩
  · simp only [rest,one_mul,Nat.div_mul_cancel hc,dvd_refl]
  · simpa only [rest,one_mul] using (Nat.squarefree_mul_iff.mp hf).1
  · simp only [rest,Nat.cast_one,one_pow,one_mul,le_refl]
  simp only [rest,Nat.cast_one,one_pow,one_mul]
  linarith

lemma Valid.idle_good (ht : t.Valid X A ρ Z k) {d : ℕ}
    (hx : 100 ≤ X) (hw : 2 ≤ W) (hw' : W ≤ X) (hc : 0 < c)
    (hj : 1 ≤ J ∧ J ≤ 2*t.U) : (t.rest c d J).Good X W := by
  refine ⟨⟨by linarith,hw'⟩,hx,⟨Nat.one_pos,?_⟩,Nat.coprime_one_right _,
    Nat.coprime_one_right _,hc,⟨ht.B,ht.be⟩,⟨ht.length,ht.ue⟩,hj,
    ⟨le_rfl,by change 1 ≤ X;linarith⟩,?_,ht.row,?_⟩
  · change ((1:ℕ):ℝ) ≤ _
    norm_num
    linarith
  · simp only [rest,card_singleton,Nat.cast_one]
    linarith
  intro i hi
  obtain rfl := mem_singleton.mp hi
  refine ⟨Nat.coprime_one_right _,?_,?_⟩ <;> norm_num [rest] <;> linarith

end Stage

end
end AdjacentPair.Projective

end FileOrbitCourse

section FileOrbitDiscount

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}

lemma GoodPair.U_le (u : t.GoodPair ρ Z q) (ht : t.Valid X A ρ Z k)
    (ha : 1 ≤ A) : t.U ≤ A*q.1 := by
  have he : (t.E₁:ℝ) ≤ t.e := by
    exact_mod_cast Nat.le_of_dvd ht.e.1 (dvd_trans (dvd_mul_right t.E₁ t.E₂) ht.E)
  rw [U,div_le_iff₀ ht.ep,mul_assoc]
  exact ht.M.2.2.trans (mul_le_mul_of_nonneg_left
    (u.left.1.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))) (by linarith))

lemma GoodPair.H_le (u : t.GoodPair ρ Z q) (ht : t.Valid X A ρ Z k)
    (hw : t.wide) : t.H/(q.1:ℝ) ≤ 2 := by
  have hp := u.left_pos ht.vp
  rw [div_le_iff₀ (by positivity),H,div_le_iff₀ ht.jp]
  linarith [u.left.1,mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg (α := ℝ) q.1)]

lemma Slice.price_cap (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k) :
    (q.1:ℝ)/t.price q.1 b c/c ≤ b/t.H := by
  have hq := ht.pair _ u.mem
  have hx := hq.left_pos ht.vp
  have hb := u.bp ht
  have hc := u.cp ht
  have he := ht.right_pos
  have hB := ht.bp
  have hj := ht.jp
  have hv := ht.vp
  have h₀ : (1:ℝ) ≤ t.d₀ := by exact_mod_cast ht.d₀pos
  have h₁ := mul_le_mul_of_nonneg_left
    (hq.left.1.trans (le_mul_of_one_le_left (by positivity) h₀))
    (show 0 ≤ t.B*t.E₂ by positivity)
  have h₂ : t.B*t.E₂ ≤ q.1*t.J := by
    apply le_of_mul_le_mul_right _ hv
    calc
      _ ≤ _ := h₁
      _ = (q.1*t.J)*t.V := by linear_combination (q.1:ℝ) * ht.ratio
  calc
    _ = (t.B*t.E₂)*(b:ℝ)/((q.1:ℝ)*t.V) := by
      unfold price interval
      push_cast
      field_simp
    _ ≤ (q.1*t.J)*(b:ℝ)/((q.1:ℝ)*t.V) := by gcongr
    _ = b/t.H := by rw [H];field_simp

lemma Slice.split (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k)
    (hw : t.wide) (hj : 1 ≤ J) (W : ℝ) :
    (t.run q.1 b c J W).discount ≤ 3 + b/t.H*(1 + J*(t.H/q.1)) := by
  have hq := ht.pair _ u.mem
  have hx := hq.left_pos ht.vp
  have hp := u.price_pos ht
  have hc : (1:ℝ) ≤ c := by exact_mod_cast u.cp ht
  have hH := ht.hp
  have h₁ : (1/J + t.H/q.1)/c ≤ 3 :=
    (div_le_self (by positivity) hc).trans
      (by linarith [div_le_self (show (0:ℝ) ≤ 1 by norm_num) hj,hq.H_le ht hw])
  rw [Rack.discount,Rack.economy,if_neg (by simp [run])]
  apply (div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans
  change (1/J + (q.1:ℝ)/t.price q.1 b c)*(1+J*t.H/q.1)/c ≤ _
  calc
    _ = (1/J + t.H/q.1)/c + (q.1:ℝ)/t.price q.1 b c/c*(1+J*(t.H/q.1)) := by
      field_simp
    _ ≤ _ := add_le_add h₁ (mul_le_mul_of_nonneg_right (u.price_cap ht) (by positivity))

theorem Slice.discount (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k)
    (ha : 1 ≤ A) (hw : t.wide) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (W : ℝ) :
    (t.run q.1 b c J W).discount ≤ 6*A*b := by
  have hq := ht.pair _ u.mem
  have hx := hq.left_pos ht.vp
  have hb : (1:ℝ) ≤ b := by exact_mod_cast u.bp ht
  have hH := ht.hp
  have h₁ : 1/t.H ≤ 1 := div_le_self (by norm_num) (by linarith [ht.height])
  have h₂ : J/q.1 ≤ 2*A :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [hq.U_le ht ha,hj.2])
  apply (u.split ht hw hj.1 W).trans
  rw [show (b:ℝ)/t.H*(1 + J*(t.H/q.1)) = b*(1/t.H+J/q.1) by field_simp]
  have h₃ : 1/t.H+J/q.1 ≤ 3*A := by linarith
  linarith [one_le_mul_of_one_le_of_one_le ha hb,
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) b)]


theorem Slice.discount_sq (u : t.Slice q a b c) (ht : t.Valid X A ρ Z k)
    (hw : t.wide) (hj : 1 ≤ J) (W : ℝ) :
    (t.run q.1 b c J W).discount/J^2 ≤ 6*Real.sqrt b := by
  have hq := ht.pair _ u.mem
  have hb : (1:ℝ) ≤ b := by exact_mod_cast u.bp ht
  have hc : (1:ℝ) ≤ c := by exact_mod_cast u.cp ht
  have hH := ht.hp
  have h₁ : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr hb
  have h₂ : 1 ≤ J^2 := one_le_pow₀ hj
  by_cases hh : t.H ≤ Real.sqrt b
  · have h₃ : (t.run q.1 b c J W).discount ≤ t.H := by
      rw [Rack.discount,Rack.economy,if_neg (by simp [run])]
      exact (div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans
        (div_le_self hH.le hc)
    exact (div_le_div_of_nonneg_right h₃ (sq_nonneg _)).trans
      ((div_le_self hH.le h₂).trans (by linarith))
  have h₃ : (b:ℝ)/t.H ≤ Real.sqrt b :=
    (div_le_iff₀ hH).mpr ((Real.mul_self_sqrt (Nat.cast_nonneg b)).symm.trans_le
      (mul_le_mul_of_nonneg_left (lt_of_not_ge hh).le (Real.sqrt_nonneg _)))
  have h₄ : 1 + J*(t.H/q.1) ≤ 3*J^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (hq.H_le ht hw) (by linarith : 0 ≤ J)]
  rw [div_le_iff₀ (by positivity)]
  apply (u.split ht hw hj W).trans
  have h₅ := mul_le_mul h₃ h₄ (by positivity) (Real.sqrt_nonneg _)
  linarith [one_le_mul_of_one_le_of_one_le h₁ h₂]

lemma rest_discount (t : Stage) (c d : ℕ) (J : ℝ) :
    (t.rest c d J).discount = 1/(c:ℝ) := by
  simp [rest,Rack.discount,Rack.economy]

end Stage

end
end AdjacentPair.Projective

end FileOrbitDiscount

section FileOrbitStageRate

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}

def rate (K : ℝ) (d : ℕ) (L : ℝ) := 1 + K / (d*L*max 1 L)

def charge (t : Stage) (x a b c h : ℕ) (J W : ℝ) :=
  (t.run x b c J W).discount / ((a:ℝ)*b*h) *
    rate (t.run x b c J W).K (pillar x a c) (t.interval b c h)

def spreadCost (t : Stage) (ρ : ℝ) := 1/ρ + (t.E:ℝ)/t.J + t.overhang * Real.sqrt t.V

lemma Valid.overhang_pos (ht : t.Valid X A ρ Z k) : 0 < t.overhang :=
  div_pos (mul_pos (mul_pos ht.dp ht.mp) (by exact_mod_cast ht.Ep)) (mul_pos ht.jp ht.vp)

lemma Valid.spread_pos (ht : t.Valid X A ρ Z k) (hr : 1 ≤ ρ) :
    0 < t.spreadCost ρ := by
  have hg := ht.overhang_pos
  have hj := ht.jp
  unfold spreadCost
  positivity

lemma Part.pillar_pos (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k) :
    0 < pillar q.1 a c := Nat.mul_pos (u.lp ht) (u.cp ht)

lemma Part.identity (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k) (W J : ℝ) :
    (t.run q.1 b c J W).K / ((a:ℝ)*b*h) /
      ((pillar q.1 a c:ℝ)*t.interval b c h) =
      (t.U/t.B) * q.1 / ((b:ℝ)*c) / J^2 := by
  have ha := u.ap ht
  have hb := u.bp ht
  have hc := u.cp ht
  have hh := u.hp ht
  have he := ht.right_pos
  have hv := ht.vp
  have hq := (ht.pair _ u.mem).left_pos ht.vp
  have hu : (↑(q.1/a):ℝ) = (q.1:ℝ)/a := Nat.cast_div u.left (by positivity)
  simp only [Rack.K,run,price,pillar,interval,Nat.cast_mul,hu,Nat.cast_one,mul_one]
  by_cases hj : J = 0
  · simp [hj]
  have hB := ht.bp
  field_simp

lemma Valid.overhang_eq (ht : t.Valid X A ρ Z k) :
    t.overhang = (t.U/t.B)*t.E := by
  have he := ht.ep
  have hd := ht.dp
  have hv := ht.vp
  have hj := ht.jp
  rw [overhang,U,Stage.B]
  field_simp

lemma Part.medium (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k) :
    (t.U/t.B) * q.1 / ((b:ℝ)*c) / max 1 (t.interval b c h) ≤
      2*t.overhang*min (h:ℝ) (t.V/b) := by
  have hq := ht.pair _ u.mem
  have hb := u.bp ht
  have hc := u.cp ht
  have hh := u.hp ht
  have ht₁ := ht.left_pos
  have ht₂ := ht.right_pos
  have hu := ht.up
  have hB := ht.bp
  have hi := u.interval_pos ht
  have he : (t.E₂:ℝ) ≤ t.E := by
    rw [E,Nat.cast_mul]
    exact le_mul_of_one_le_left ht₂.le ht.ve.1
  have he' : (1:ℝ) ≤ t.E := ht.ve.2.trans he
  have hx : (q.1:ℝ) ≤ 2*t.V :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) ht.ve.1).trans hq.left.2
  have hC : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hv := ht.vp
  rw [mul_min_of_nonneg _ _ (by have := ht.overhang_pos;positivity),ht.overhang_eq]
  apply le_min
  · apply (div_le_div_of_nonneg_left (by positivity) hi (le_max_right 1 _)).trans
    calc
      _ = (t.U/t.B)*(q.1:ℝ)*t.E₂*h/t.V := by rw [interval];field_simp
      _ ≤ (t.U/t.B)*(2*t.V)*t.E*h/t.V := by gcongr
      _ = _ := by field_simp
  · apply (div_le_self (by positivity) (le_max_left _ _)).trans
    apply le_trans (b := t.U/t.B*(2*t.V)/((b:ℝ)*1))
    · gcongr
    calc
      _ = 2*(t.U/t.B*1)*(t.V/b) := by ring
      _ ≤ _ := by gcongr

theorem Part.charge (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k)
    (ha : 1 ≤ A) (hw : t.wide) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (W : ℝ) :
    t.charge q.1 a b c h J W ≤ 6*A/((a:ℝ)*h) +
      12*t.overhang*(Real.sqrt b * min (h:ℝ) (t.V/b)) := by
  let v := t.run q.1 b c J W
  let F := (t.U/t.B) * q.1 / ((b:ℝ)*c) / max 1 (t.interval b c h)
  have h₁ := u.ap ht
  have h₂ := u.bp ht
  have h₃ := u.hp ht
  have h₄ := u.cp ht
  have hu := ht.up
  have hB := ht.bp
  have hi := u.interval_pos ht
  have hg := ht.overhang_pos
  have hF : 0 ≤ F := by unfold F;positivity
  rw [Stage.charge,rate,mul_add,mul_one]
  apply add_le_add
  · exact (div_le_div_of_nonneg_right (u.discount ht ha hw hj W) (by positivity)).trans_eq
      (by field_simp)
  calc
    _ = v.discount/J^2*F := by
      have he := u.identity ht W J
      change v.K / _ / _ = _ at he
      unfold F
      simp only [div_eq_mul_inv,mul_inv_rev] at he ⊢
      linear_combination (v.discount * (max 1 (t.interval b c h))⁻¹) * he
    _ ≤ (6*Real.sqrt b)*(2*t.overhang*min (h:ℝ) (t.V/b)) :=
      mul_le_mul (u.discount_sq ht hw hj.1 W) (u.medium ht) hF (by positivity)
    _ = _ := by ring

end Stage

end
end AdjacentPair.Projective

end FileOrbitStageRate

section FileOrbitStageWeights

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}

def Cross (a b h : ℕ) := ¬(a = 1 ∧ b = 1 ∧ h = 1)

lemma root_min {V B D : ℝ} (hv : 0 < V) (hb : 0 < B) (hd : 0 < D) :
    Real.sqrt B * min D (V/B) ≤ Real.sqrt V * Real.sqrt D := by
  have hm : 0 ≤ min D (V/B) := le_min hd.le (by positivity)
  have he : min D (V/B) ^ 2 ≤ V/B*D := by
    rw [sq]
    exact mul_le_mul (min_le_right _ _) (min_le_left _ _) hm (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt hv.le,Real.sq_sqrt hd.le]
  exact (mul_le_mul_of_nonneg_left he hb.le).trans_eq (by field_simp)

lemma combine_main {p G T a' b' h' : ℝ} (ha : 1 ≤ A) (hg : 0 ≤ G)
    (hx : 1 ≤ a') (hb : 1 ≤ b') (hh : 1 ≤ h')
    (he : p ≤ 6*A/(a'*h') + 12*G*(Real.sqrt b'*min h' T)) :
    p/(b'*h') ≤ 12*A*(1+G) := by
  have h₁ := one_le_mul_of_one_le_of_one_le hx hh
  have h₂ := one_le_mul_of_one_le_of_one_le hb hh
  have h₃ : Real.sqrt b'*min h' T ≤ b'*h' := by
    apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)).trans
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hb)) (by linarith)
  apply (div_le_div_of_nonneg_right he (by linarith : 0 ≤ b'*h')).trans
  rw [add_div]
  have h₄ := (div_le_self (show 0 ≤ 6*A/(a'*h') by positivity) h₂).trans
    (div_le_self (by positivity) h₁)
  have h₅ := (div_le_iff₀ (by linarith : 0 < b'*h')).mpr
    (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 12*G by positivity))
  nlinarith

theorem Part.diagonal (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k)
    (ha : 1 ≤ A) (hw : t.wide) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (W : ℝ) :
    t.charge q.1 a b c h J W / ((b:ℝ)*h) ≤ 12*A*(1+t.overhang) :=
  combine_main ha ht.overhang_pos.le (by exact_mod_cast u.ap ht)
    (by exact_mod_cast u.bp ht) (by exact_mod_cast u.hp ht) (u.charge ht ha hw hj W)

theorem Part.cross (u : t.Part q a b c h) (ht : t.Valid X A ρ Z k)
    (ha : 1 ≤ A) (hr : 1 ≤ ρ) (hw : t.wide) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (W : ℝ)
    (hn : Cross a b h) :
    t.charge q.1 a b c h J W / Real.sqrt h ≤ 12*A*t.spreadCost ρ := by
  have hb : 0 < (b:ℝ) := by exact_mod_cast u.bp ht
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast u.hp ht
  have h₁ := Real.one_le_sqrt.mpr hh
  have h₂ := u.rough ht hn
  have hg := ht.overhang_pos
  have hp := ht.jp
  have h₃ : 6*A/((a:ℝ)*h)/Real.sqrt h ≤ 12*A*(1/ρ) := by
    apply (div_le_self (by positivity) h₁).trans
    rw [← mul_div_assoc,mul_one]
    exact div_le_div₀ (by positivity) (by linarith) (by linarith) h₂
  have h₄ : 12*t.overhang*(Real.sqrt b*min (h:ℝ) (t.V/b))/Real.sqrt h ≤
      12*A*(t.overhang * Real.sqrt t.V) := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply (mul_le_mul_of_nonneg_left (root_min ht.vp hb (by linarith))
      (show 0 ≤ 12*t.overhang by positivity)).trans
    rw [show 12*t.overhang*(Real.sqrt t.V * Real.sqrt h) =
      12*1*(t.overhang * Real.sqrt t.V)*Real.sqrt h by ring]
    gcongr
  apply (div_le_div_of_nonneg_right (u.charge ht ha hw hj W) (Real.sqrt_nonneg _)).trans
  rw [add_div,spreadCost,mul_add,mul_add]
  exact add_le_add (h₃.trans (le_add_of_nonneg_right (by positivity))) h₄


def restingCharge (t : Stage) (q : Duo) (a b c : ℕ) (J : ℝ) :=
  (1/t.H) * ((t.rest c (tier q a b/c) J).discount / ((a:ℝ)*b)) *
    (1 + (t.rest c (tier q a b/c) J).K / tier q a b)

lemma Aligned.resting (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k)
    (hc : c ∣ tier q a b) (hj : 1 ≤ J) :
    t.restingCharge q a b c J ≤ 1/(a:ℝ) + t.overhang := by
  have hp := u.pos ht
  have ha : 1 ≤ (a:ℝ) := by exact_mod_cast u.ap ht
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast u.bp ht
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hc hp
  have hE : 1 ≤ (t.E:ℝ) := by exact_mod_cast ht.Ep
  have hu := ht.up
  have hB := ht.bp
  have hH := ht.hp
  have h₁ : 1/t.H ≤ 1 := div_le_self (by norm_num) (by linarith [ht.height])
  have h₂ : (1/t.H)*(1/c/((a:ℝ)*b)) ≤ 1/(a:ℝ) := by
    apply (mul_le_of_le_one_left (by positivity) h₁).trans
    rw [mul_comm (a:ℝ) b,div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (div_le_self (by positivity) hb).trans (div_le_self (by norm_num) hc')
  have h₃ : (t.rest c (tier q a b/c) J).K / tier q a b ≤ t.overhang := by
    have he : (↑(tier q a b/c):ℝ) ≤ (tier q a b:ℝ) := Nat.cast_le.mpr (Nat.div_le_self _ _)
    change t.U * ((↑(tier q a b/c):ℝ)/t.B) / J^2 / tier q a b ≤ _
    apply (div_le_div_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ hj))
      (Nat.cast_nonneg _)).trans
    rw [ht.overhang_eq]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hE)
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hB.le) hu.le).trans_eq
      (by ring)
  rw [restingCharge,rest_discount]
  apply (mul_le_mul h₂ (add_le_add le_rfl h₃)
    (by unfold Rack.K rest;positivity) (by positivity)).trans
  rw [mul_add,mul_one]
  exact add_le_add le_rfl (mul_le_of_le_one_left ht.overhang_pos.le
    (div_le_self (by norm_num) ha))

theorem Aligned.rest_diagonal (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k)
    (ha : 1 ≤ A) (hc : c ∣ tier q a b) (hj : 1 ≤ J) :
    t.restingCharge q a b c J / b ≤ 12*A*(1+t.overhang) := by
  have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast u.ap ht
  have h₂ : 1 ≤ (b:ℝ) := by exact_mod_cast u.bp ht
  have hg := ht.overhang_pos
  apply (div_le_div_of_nonneg_right (u.resting ht hc hj) (Nat.cast_nonneg _)).trans
  apply (div_le_self (by positivity) h₂).trans
  exact (add_le_add (div_le_self (by norm_num) h₁) le_rfl).trans
    (le_mul_of_one_le_left (by positivity) (by linarith))

theorem Aligned.rest_cross (u : t.Aligned q a b) (ht : t.Valid X A ρ Z k)
    (ha : 1 ≤ A) (hr : 1 ≤ ρ) (hc : c ∣ tier q a b) (hj : 1 ≤ J) (hn : Cross a b 1) :
    t.restingCharge q a b c J ≤ 12*A*t.spreadCost ρ := by
  have hy : ρ ≤ (a:ℝ) := by
    have hu : t.Part q a b 1 1 := ⟨⟨u,one_dvd _⟩,one_dvd _⟩
    simpa only [Nat.cast_one,mul_one] using hu.rough ht hn
  have hp := ht.jp
  apply (u.resting ht hc hj).trans
  apply le_trans _ (le_mul_of_one_le_left (ht.spread_pos hr).le (by linarith : 1 ≤ 12*A))
  exact add_le_add ((one_div_le_one_div_of_le (by linarith) hy).trans
    (le_add_of_nonneg_right (by positivity))) (le_mul_of_one_le_right ht.overhang_pos.le
    (Real.one_le_sqrt.mpr ht.V.1))

end Stage

end
end AdjacentPair.Projective

end FileOrbitStageWeights

section FileOrbitRig

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long


structure Rig where
  G : Rule
  W : ℝ
  cut : ℝ
  R : ℝ
  A : ℝ
  L : ℝ
  ε : ℝ
  σ : ℝ
  n : ℕ
  k : ℕ

namespace Rig

variable {u : Rig} {X Y : ℝ} {S D : ℕ} {v : Rack} {j : ℝ} {F : Spread}


structure Ready (u : Rig) (X Y : ℝ) : Prop where
  large : 1000 ≤ X
  toll : 1 ≤ Y
  slow : Y ≤ X
  log : 1+Real.log (1+X^100) ≤ Y
  divs : ∀ m : ℕ, (m:ℝ) ≤ X^100 → (m.divisors.card:ℝ) ≤ Y
  estimate : Uniform ⌊X^100⌋₊ u.σ
  cost : ((⌊X^100⌋₊:ℕ):ℝ)^u.σ ≤ Y
  early : 2 ≤ u.W
  late : 1 ≤ u.cut ∧ u.cut ≤ Y
  span : Rack.span u.W + 1 ≤ u.R
  radius : u.R ≤ Y
  rule : Accurate u.G u.R u.A u.ε u.k u.L
  unit : 1 ≤ u.L
  bound : u.L ≤ Y
  volume : u.A ≤ Y
  order : 1 ≤ u.k
  grid : 2*(X^10*u.cut) < u.n
  sheet : ∀ p : Sheet, SheetSize p (u.R+1) → Woven u.k (u.R+1) p.field →
    1/8 ≤ p.length → 1 ≤ p.cutoff → FabricJet u.k p.surface (u.R+1) u.L
  tail : ∀ K : ℝ, 1/X^10 ≤ K → K ≤ X^10 →
    gratingLoss u.k u.n (Rack.span u.W) K u.cut u.L +
      (2*(K*u.cut)+1)*((2*Rack.span u.W+3)*sevenError u.A u.ε/K) ≤ 1/X^(1800:ℕ)

def loom (u : Rig) (v : Rack) (j : ℝ) := v.plane u.G u.n u.W u.cut j
def page (u : Rig) (v : Rack) (j : ℝ) (F : Spread) (D : ℕ) := v.paper D F u.W j
def waveAt (u : Rig) (v : Rack) (j : ℝ) (F : Spread) (D : ℕ) :=
  v.activeWave (u.loom v j) (u.page v j F D) D
def quietAt (u : Rig) (v : Rack) (j : ℝ) (F : Spread) (D : ℕ) :=
  (u.loom v j).constantMode (u.page v j F D) (v.actual (u.loom v j) D)

lemma Ready.large_one (r : u.Ready X Y) : 1 ≤ X := by linarith [r.large]
lemma Ready.W (r : u.Ready X Y) : u.W ≤ Y := by
  have := r.span
  rw [Rack.span_eq] at this
  linarith [r.early,r.radius]
lemma Ready.high (r : u.Ready X Y) : 16 ≤ u.R := by
  linarith [r.span,Rack.span_large (show 1 ≤ u.W by linarith [r.early])]

lemma Ready.floor (r : u.Ready X Y) : X^99 ≤ (⌊X^100⌋₊:ℕ) := by
  have hx := r.large
  have hh : (1:ℝ) ≤ X^99 := one_le_pow₀ r.large_one
  have h₂ : 2*X^99 ≤ X^100 := by
    rw [show X^100 = X*X^99 by ring]
    gcongr
    linarith
  linarith only [hh,h₂,Nat.lt_floor_add_one (X^100)]

lemma Ready.range (r : u.Ready X Y) (hs : v.K ≤ X^10) :
    2*u.R^4*v.K ≤ (⌊X^100⌋₊:ℕ) := by
  have hx := r.large_one
  have hr := r.high
  apply le_trans _ r.floor
  apply le_trans (b := 2*u.R^4*X^10)
  · exact mul_le_mul_of_nonneg_left hs (by positivity)
  apply le_trans (b := X*X^4*X^10)
  · have h := r.radius.trans r.slow
    have hx' : 2 ≤ X := by linarith [r.large]
    gcongr
  rw [show X*X^4*X^10 = X^15 by ring]
  exact pow_le_pow_right₀ hx (by decide)

lemma Ready.fine (r : u.Ready X Y) (g : v.Access X u.W u.cut Y Y) (j : ℝ) :
    (u.loom v j).Fine u.R u.A u.ε u.k u.L :=
  g.good.fine g.price r.rule r.span r.late.1
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right g.scale (by linarith [r.late.1])) (by norm_num)) r.grid)
    r.order r.unit j

lemma Ready.fabric (r : u.Ready X Y) (g : v.Good X u.W)
    (hz : v.Cusp S D) (hj : |j| = 1) (hf : Woven u.k (u.R+1) F) :
    FabricJet u.k (u.page v j F D).surface (u.R+1) u.L :=
  r.sheet _ (hz.sheet_size g hj (by linarith [r.span] : Rack.span u.W ≤ u.R+1) F)
    hf g.width.1 g.wide.1

lemma Ready.access (r : u.Ready X Y) (g : v.Good X u.W)
    (hz : v.Cusp S D) (hd : (D:ℝ) ≤ 4*X^2) :
    v.Access X u.W u.cut Y Y :=
  ⟨g,r.toll,r.W,r.late.2,hz.price,g.k_upper hz hd,⟨r.late.1,r.late.2.trans r.slow⟩,
    r.divs⟩

lemma Ready.seed (r : u.Ready X Y) (g : v.Access X u.W u.cut Y Y)
    (j : ℝ) (F : Spread) (D : ℕ) : Seed (u.waveAt v j F D) :=
  (r.fine g j).oscillating _ _

end Rig

end
end AdjacentPair.Projective

end FileOrbitRig

section FileOrbitRigCost

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

namespace Rig

variable {u : Rig} {X Y : ℝ} {S D : ℕ} {v : Rack} {j : ℝ} {F : Spread}


def voicePrice (Y : ℝ) := ((2*Y+3)*Y)*Y^3
def chartPrice (Y : ℝ) := Y^7 * (Y^2 * (Y^7 * (16*Y^5*(voicePrice Y)^2)))
def bandPrice (Y : ℝ) := broadCost Y * (Y*(2*Y^4))
def rackPrice (Y : ℝ) := Y^2 * (chartPrice Y * bandPrice Y * (512*Y^6*Y^5*Y^5))

lemma fee_voice : Fee voicePrice :=
  ((((fee_const (show (1:ℝ) ≤ 2 by norm_num)).mul fee_id).add
    (fee_const (show (1:ℝ) ≤ 3 by norm_num))).mul fee_id).mul (fee_id.pow 3)
lemma fee_chart : Fee chartPrice :=
  (fee_id.pow 7).mul ((fee_id.pow 2).mul ((fee_id.pow 7).mul
    (((fee_const (show (1:ℝ) ≤ 16 by norm_num)).mul (fee_id.pow 5)).mul (fee_voice.pow 2))))
lemma fee_band : Fee bandPrice :=
  ((((fee_const (show (1:ℝ) ≤ 4096 by norm_num)).mul (fee_id.pow 3)).add
    (fee_const le_rfl)).pow 2).mul
    (fee_id.mul ((fee_const (show (1:ℝ) ≤ 2 by norm_num)).mul (fee_id.pow 4)))
lemma fee_rack : Fee rackPrice :=
  (fee_id.pow 2).mul ((fee_chart.mul fee_band).mul
    ((((fee_const (show (1:ℝ) ≤ 512 by norm_num)).mul (fee_id.pow 6)).mul
      (fee_id.pow 5)).mul (fee_id.pow 5)))

lemma Ready.width (r : u.Ready X Y) : 1 ≤ Rack.span u.W ∧ Rack.span u.W ≤ Y := by
  have h := Rack.span_large (show 1 ≤ u.W by linarith [r.early])
  constructor <;> linarith [r.span,r.radius]

lemma Ready.voice (r : u.Ready X Y) (v : Rack) (j : ℝ) :
    (u.loom v j).price u.A ≤ voicePrice Y := by
  have h := r.rule.large
  have h₁ := r.volume
  obtain ⟨h₂,h₃⟩ := r.width
  have h₄ := r.toll
  change ((2*Rack.span u.W+3)*u.A)*u.A^3 ≤ _
  unfold voicePrice
  gcongr

lemma Ready.chart (r : u.Ready X Y) (v : Rack) (j : ℝ) :
    (u.loom v j).cost u.R u.A u.L ≤ chartPrice Y := by
  have h := r.rule.large
  have h₁ := r.volume
  have h₂ := r.unit
  have h₃ := r.bound
  have h₄ := r.high
  have h₅ := r.radius
  have h₆ := r.toll
  have hz : 0 ≤ (u.loom v j).price u.A := by
    change 0 ≤ ((2*Rack.span u.W+3)*u.A)*u.A^3
    have := r.width.1
    positivity
  have hp := r.voice v j
  have hq : 0 ≤ voicePrice Y := by unfold voicePrice;positivity
  unfold Loom.cost chartPrice
  gcongr

lemma Ready.band (r : u.Ready X Y) :
    broadCost u.R * (((⌊X^100⌋₊:ℕ):ℝ)^u.σ*(2*u.R^4)) ≤ bandPrice Y := by
  have h := r.high
  have h₁ := r.radius
  have h₂ := r.cost
  have h₃ := r.toll
  unfold bandPrice broadCost
  gcongr

lemma Ready.rack (r : u.Ready X Y) (g : v.Access X u.W u.cut Y Y) (j : ℝ)
    {C M : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M)
    (h : C ≤ broadCost u.R * (((⌊X^100⌋₊:ℕ):ℝ)^u.σ*(2*u.R^4))*M) :
    Y^2 * ((u.loom v j).cost u.R u.A u.L * C * v.weight u.A Y Y) ≤
      rackPrice Y * (v.U^2*v.H*v.discount) * M := by
  have hu := g.good.up
  have hh := g.good.hp
  have hd := g.good.discount_pos g.price
  have hy := r.toll
  have ha := r.rule.large
  have hl := r.unit
  have hr := r.high
  have ht := r.volume
  have h₁ : 0 ≤ (u.loom v j).cost u.R u.A u.L := by unfold Loom.cost;positivity
  have h₂ : 0 ≤ chartPrice Y := h₁.trans (r.chart v j)
  have h₃ : 0 ≤ bandPrice Y := by unfold bandPrice broadCost;positivity
  have h₄ := h.trans (mul_le_mul_of_nonneg_right r.band hm)
  apply le_trans (b := Y^2 * (chartPrice Y * (bandPrice Y*M) *
    ((512*Y^6*Y^5*Y^5) * (v.U^2*v.H*v.discount))))
  · unfold Rack.weight
    have := r.chart v j
    gcongr
  exact le_of_eq (by unfold rackPrice;ring)

end Rig

end
end AdjacentPair.Projective

end FileOrbitRigCost

section FileOrbitRigBand

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

namespace Rig

variable {u : Rig} {X Y : ℝ} {S D : ℕ} {v : Rack} {j : ℝ} {F : Spread}


open Stage

lemma Ready.band_size (r : u.Ready X Y) {I : ℝ} (hi : 1/2 ≤ I)
    (g : v.Access X u.W u.cut Y Y) (d : ℕ) (hd : d ≠ 0) :
    bandSize (2*u.R^4*v.r^2) d (max 1 I) ≤ 2*u.R^4*(I*rate v.K d I) := by
  have h₁ := r.rule.wide
  have h₂ : max 1 I ≤ 2*I := max_le (by linarith) (by linarith)
  have h₃ : 0 < I := by linarith
  have h₄ : 0 < max 1 I := lt_max_of_lt_left zero_lt_one
  have h₅ : 1 ≤ u.R^4 := one_le_pow₀ h₁
  rw [bandSize,g.good.rr g.price,rate,mul_add,mul_one,mul_add]
  apply add_le_add
  · linarith [le_mul_of_one_le_left h₃.le h₅]
  exact le_of_eq (by field_simp)

theorem Ready.average (r : u.Ready X Y) (g : v.Access X u.W u.cut Y Y)
    {T : Finset ℕ} {d : ℕ} {I : ℝ} {D : ℕ → ℕ} {F : ℕ → Spread}
    (hj : |j| = 1) (hd : d ≠ 0) (hi : 1/2 ≤ I) (hi' : I ≤ X)
    (hT : ∀ s ∈ T, I ≤ s ∧ (s:ℝ) ≤ 2*I ∧ d.Coprime s)
    (hD : ∀ s ∈ T, 0 < D s ∧ (D s:ℝ) ≤ X^100)
    (hf : ∀ s ∈ T, FabricJet u.k (u.page v j (F s) (D s)).surface (u.R+1) u.L) :
    ∑ s ∈ T, form (component 1 (d*s)) (u.waveAt v j (F s) (D s))
      (u.waveAt v j (F s) (D s)) ≤
      rackPrice Y * (v.U^2*v.H*v.discount) * (I * rate v.K d I) := by
  let P := fun s => u.page v j (F s) (D s)
  have hx := r.large_one
  have hr := r.high
  have hi₀ : 0 < I := by linarith
  have hk := g.good.kp g.price
  have ha : 2*u.R^4*v.r^2 ≤ (⌊X^100⌋₊:ℕ) := by rw [g.good.rr g.price];exact r.range g.scale
  have hb : max 1 I ≤ (⌊X^100⌋₊:ℕ) :=
    (max_le hx hi').trans ((le_self_pow₀ hx (by decide : (99:ℕ) ≠ 0)).trans r.floor)
  have hs (s) (h : s ∈ T) :
      max 1 I ≤ (s:ℝ) ∧ (s:ℝ) ≤ 2*max 1 I ∧ d.Coprime s := by
    obtain ⟨h₁,h₂,h₃⟩ := hT s h
    have h₄ : 0 < s := by exact_mod_cast hi₀.trans_le h₁
    exact ⟨max_le (by exact_mod_cast h₄) h₁,
      h₂.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)),h₃⟩
  have h₀ : 0 ≤ broadCost u.R * (((⌊X^100⌋₊:ℕ):ℝ)^u.σ *
      bandSize (2*u.R^4*v.r^2) d (max 1 I)) := by
    unfold broadCost bandSize;positivity
  apply (g.aggregate (P := P) (w := fun s => component 1 (d*s))
    r.log (r.fine g j) h₀ hD hf (fun _ _ _ hf' => form_layer_nn hf' one_ne_zero _)
    (fun _ hu hf' => r.estimate.broad_folded hf' hu hd ha (le_max_left _ _) hb hs)).trans
  apply r.rack g j h₀ (by unfold rate;positivity)
  rw [mul_assoc (broadCost _),mul_assoc (_^u.σ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (r.band_size hi g d hd) (by positivity)) (by unfold broadCost;positivity)

theorem Ready.single (r : u.Ready X Y) (g : v.Access X u.W u.cut Y Y)
    (hs : S ≠ 0) (hd : 0 < D ∧ (D:ℝ) ≤ X^100)
    (hf : FabricJet u.k (u.page v j F D).surface (u.R+1) u.L) :
    form (tag S) (u.waveAt v j F D) (u.waveAt v j F D) ≤
      rackPrice Y * (v.U^2*v.H*v.discount) * (1 + v.K/S) := by
  have hk := g.good.kp g.price
  have hr := r.high
  have ha : 2*u.R^4*v.r^2 ≤ (⌊X^100⌋₊:ℕ) := by rw [g.good.rr g.price];exact r.range g.scale
  have h₀ : 0 ≤ broadCost u.R * (((⌊X^100⌋₊:ℕ):ℝ)^u.σ *
      (1+(2*u.R^4*v.r^2)/S)) := by unfold broadCost;positivity
  have hh := g.aggregate (I := ({0}:Finset ℕ)) (P := fun _ => u.page v j F D)
    (w := fun _ => tag S) (d := fun _ => D) r.log (r.fine g j) h₀
    (fun _ _ => hd) (fun _ _ => hf) (fun _ _ _ hf' => form_class_nn hf' hs)
    (fun f hu hf' => by rw [sum_singleton];exact r.estimate.broad_full hf' hu hs ha)
  rw [sum_singleton] at hh
  apply hh.trans (r.rack g j h₀ (by positivity) _)
  rw [mul_assoc (broadCost _),mul_assoc (_^u.σ)]
  apply mul_le_mul_of_nonneg_left _ (by unfold broadCost;positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [g.good.rr g.price,mul_add,mul_one,← mul_div_assoc]
  have := one_le_pow₀ r.rule.wide (n := 4)
  linarith

end Rig

end
end AdjacentPair.Projective

end FileOrbitRigBand

section FileOrbitRigError

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

namespace Rig

variable {u : Rig} {X Y : ℝ} {S D : ℕ} {v : Rack} {j : ℝ} {F : Spread}


lemma Ready.k_min (r : u.Ready X Y) (g : v.Good X u.W) (hz : v.Cusp S D) :
    1/X^10 ≤ v.K := by
  have hx := r.large_one
  have hq : (1:ℝ) ≤ v.q := by exact_mod_cast g.q
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hz.positive
  have hp := hz.price
  have hu := g.up
  have hj := g.jp
  have h₁ : 1 ≤ 2*v.P*X^2 :=
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hd).trans
      (((div_le_iff₀ g.bp).mp hz.upper).trans
        (mul_le_mul_of_nonneg_left g.width.2 (by positivity)))
  have h₂ : 1 ≤ 4*(v.U*v.P)*X^2 := by
    have he : 1 ≤ 2*v.U := by linarith [g.length.1]
    linarith [one_le_mul_of_one_le_of_one_le he h₁]
  have h₃ : v.J^2 ≤ 4*X^2 :=
    (pow_le_pow_left₀ hj.le (g.block.2.trans
      (mul_le_mul_of_nonneg_left g.length.2 (by norm_num))) 2).trans_eq (by ring)
  rw [Rack.K,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply h₃.trans
  calc
    _ ≤ (4*X^2)*(4*(v.U*v.P)*X^2) := le_mul_of_one_le_right (by positivity) h₂
    _ = v.U*v.P*(X^4*16) := by ring
    _ ≤ v.U*v.P*(X^4*X^6) := by
      have h₄ : 16 ≤ X^6 := (show 16 ≤ X by linarith [r.large]).trans
        (le_self_pow₀ hx (by decide))
      gcongr
    _ = _ := by rw [← pow_add]

lemma Ready.radius_bound (r : u.Ready X Y) (g : v.Access X u.W u.cut Y Y)
    (hz : v.Cusp S D) : v.r ≤ X^20 ∧ 1/v.r ≤ X^20 ∧ u.R ≤ X^20 := by
  have hx := r.large_one
  have hr := g.good.rp g.price
  have he := g.good.rr g.price
  have hu := r.k_min g.good hz
  have h₁ : 1 ≤ X^20 := one_le_pow₀ hx
  have h₂ : X^10 ≤ X^20 := pow_le_pow_right₀ hx (by decide)
  refine ⟨?_,?_,r.radius.trans (r.slow.trans (le_self_pow₀ hx (by decide)))⟩
  · nlinarith [he.trans_le g.scale]
  rw [div_le_iff₀ hr]
  have h₃ := (div_le_iff₀ (by positivity)).mp hu
  by_cases ha : 1 ≤ v.r
  · exact one_le_mul_of_one_le_of_one_le h₁ ha
  have h₄ : v.K ≤ v.r := by rw [← he];nlinarith
  exact h₃.trans ((mul_le_mul h₄ h₂ (by positivity) hr.le).trans_eq (by ring))

lemma Ready.tail_bound (r : u.Ready X Y) (g : v.Access X u.W u.cut Y Y)
    (hz : v.Cusp S D) (j : ℝ) :
    (u.loom v j).loss u.k u.A u.ε u.L ≤ 1/X^(1800:ℕ) := by
  unfold Loom.loss
  have hs : (u.loom v j).size = v.K := g.good.rr g.price
  rw [hs]
  exact r.tail _ (r.k_min g.good hz) g.scale

theorem Ready.approx (r : u.Ready X Y) (g : v.Access X u.W u.cut Y Y)
    (hz : v.Cusp S D) (hf : Woven u.k (u.R+1) F) (hj : |j| = 1)
    {z : ℂ} (hz' : ‖z‖ ≤ X^4) :
    ApproxFold (z • pane j (v.exitSum F u.W D))
      (z • (u.quietAt v j F D + u.waveAt v j F D)) v.r u.R (1/X^(1700:ℕ)) := by
  have hl := r.fine g j
  have hh := hz.approx g.good hf.compact hj hl (r.fabric g.good hz hj hf)
  change ApproxFold _ ((u.loom v j).model (u.page v j F D)
    (v.actual (u.loom v j) D)) _ _ _ at hh
  rw [hl.model_split] at hh
  apply ((hh.smul z).up _)
  have hx := r.large_one
  have hw := r.W.trans r.slow
  have hw' := r.early
  have h₁ := g.good.length.2
  have h₂ := g.good.height.2
  have h₃ := g.good.up
  have h₄ := g.good.hp
  have h₅ := hl.loss_nn
  have h₆ := r.tail_bound g hz j
  change ‖z‖ * (12*v.U*v.H*u.W * (4*X^2 * (u.loom v j).loss u.k u.A u.ε u.L)) ≤ _
  apply le_trans (b := X^4*(12*X*X*X*(4*X^2*(1/X^(1800:ℕ)))))
  · gcongr
  rw [show X^4*(12*X*X*X*(4*X^2*(1/X^(1800:ℕ)))) =
      48*X^9 / X^(1800:ℕ) by ring]
  have h₇ : 48 ≤ X^91 :=
    (show 48 ≤ X by linarith [r.large]).trans (le_self_pow₀ hx (by decide))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₇
    (by positivity : 0 ≤ X^9)) (by positivity)).trans
  rw [← pow_add,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]

end Rig

end
end AdjacentPair.Projective

end FileOrbitRigError

section FileOrbitBilling

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}
variable {u : Rig} {Y j : ℝ} {o : Bool} {F : Duo → Spread}

def factor (t : Stage) := t.B/(t.H*t.s)

def ticket (o : Bool) (a b h : ℕ) :=
  if o then (if Cross a b h then 1/Real.sqrt h else 0) else 1/((b:ℝ)*h)

def due (t : Stage) (ρ : ℝ) (o : Bool) :=
  if o then t.spreadCost ρ else 1+t.overhang

def work (t : Stage) (u : Rig) (q : Duo) (_a b c : ℕ) (J j : ℝ) (F : Duo → Spread) :=
  u.waveAt (t.run q.1 b c J u.W) j (F q) (foot q.2 b c)

def pauseWave (t : Stage) (u : Rig) (q : Duo) (a b c : ℕ) (J j : ℝ) (F : Duo → Spread) :=
  u.waveAt (t.rest c (tier q a b/c) J) j (F q) (tier q a b/c)

def receipt (t : Stage) (o : Bool) (a b h : ℕ) (E : ℝ) :=
  ticket o a b h * (t.factor^2 / ((a:ℝ)*b*h)) * E

def activeDue (t : Stage) (u : Rig) (J j : ℝ) (F : Duo → Spread) (o : Bool)
    (q : Duo) (a b c h : ℕ) :=
  t.receipt o a b h (form (component 1 (level q a b c h))
    (t.work u q a b c J j F) (t.work u q a b c J j F))

def restDue (t : Stage) (u : Rig) (J j : ℝ) (F : Duo → Spread) (o : Bool)
    (q : Duo) (a b c : ℕ) :=
  t.receipt o a b 1 (form (tag (tier q a b)) (t.pauseWave u q a b c J j F)
    (t.pauseWave u q a b c J j F))

lemma ticket_nonneg (o : Bool) (a b h : ℕ) : 0 ≤ ticket o a b h := by
  unfold ticket
  split_ifs <;> positivity

lemma receipt_nn {E : ℝ} (he : 0 ≤ E) : 0 ≤ t.receipt o a b h E :=
  mul_nonneg (mul_nonneg (ticket_nonneg _ _ _ _) (by positivity)) he

lemma receipt_mono {L M : ℝ} (he : L ≤ M) : t.receipt o a b h L ≤ t.receipt o a b h M :=
  mul_le_mul_of_nonneg_left he (mul_nonneg (ticket_nonneg _ _ _ _) (by positivity))

lemma Valid.due (ht : t.Valid X A ρ Z k) (hr : 1 ≤ ρ) (o : Bool) : 0 ≤ t.due ρ o := by
  have hh := ht.overhang_pos
  unfold Stage.due
  split
  · exact (ht.spread_pos hr).le
  positivity

lemma Valid.factor_pos (ht : t.Valid X A ρ Z k) : 0 < t.factor :=
  div_pos ht.bp (mul_pos ht.hp ht.sp)

lemma Valid.factor_sq (ht : t.Valid X A ρ Z k) :
    t.factor^2 * (t.U^2*t.H) = t.N := by
  have hu := ht.up
  have hH := ht.hp
  have hB := ht.bp
  rw [Stage.factor,div_pow,mul_pow,ht.scale,N]
  field_simp

lemma Valid.factor_lt (ht : t.Valid X A ρ Z k) (hx : 1000 ≤ X) :
    t.factor ≤ X^4 := by
  have hu := ht.sp
  have hh := ht.hp
  have h₁ : 1 ≤ t.H*t.s := by nlinarith [ht.height,ht.se.1]
  exact ((div_le_self ht.bp.le h₁).trans ht.be).trans (pow_le_pow_right₀ (by linarith) (by decide))

lemma Part.ticket (p : t.Part q a b c h) (ht : t.Valid X A ρ Z k) (ha : 1 ≤ A)
    (hr : 1 ≤ ρ) (hw : t.wide) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (W : ℝ) (o : Bool) :
    Stage.ticket o a b h * t.charge q.1 a b c h J W ≤ 12*A*t.due ρ o := by
  cases o
  · simpa only [Stage.ticket,due,Bool.false_eq_true,if_false,one_div,inv_mul_eq_div] using
      p.diagonal ht ha hw hj W
  simp only [Stage.ticket,due,if_true]
  split
  next hn =>
    rw [one_div,inv_mul_eq_div]
    exact p.cross ht ha hr hw hj W hn
  rw [zero_mul]
  have := ht.spread_pos hr
  positivity

lemma Aligned.rest_ticket (p : t.Aligned q a b) (ht : t.Valid X A ρ Z k) (ha : 1 ≤ A)
    (hr : 1 ≤ ρ) (hc : c ∣ tier q a b) (hj : 1 ≤ J) (o : Bool) :
    Stage.ticket o a b 1 * t.restingCharge q a b c J ≤ 12*A*t.due ρ o := by
  cases o
  · simpa only [Stage.ticket,due,Bool.false_eq_true,if_false,Nat.cast_one,mul_one,
      one_div,inv_mul_eq_div] using p.rest_diagonal ht ha hc hj
  simp only [Stage.ticket,due,if_true,Nat.cast_one,Real.sqrt_one,div_one]
  split
  next hn => rw [one_mul];exact p.rest_cross ht ha hr hc hj hn
  rw [zero_mul]
  have := ht.spread_pos hr
  positivity

end Stage

end
end AdjacentPair.Projective

end FileOrbitBilling
