import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastEven

/-!
将一次测量换成同时观察若干线性函数。逐个剩余等价类，
一端由最优区间的宽度给出上界，另一端反复移出完整切片。
-/
noncomputable section
namespace ContrastWidth

open ContrastEven ContrastSlice ContrastPeaks ContrastHeights ContrastOrbitMass
  ContrastFrames ContrastAtoms ContrastExchange Finset
open scoped Classical

variable {m k : ℕ} {p : ℝ} {R : Row m → Prop} {f : Row m →+ ℤ}
  {B : Row m →+ Row k} {M : ℤ}

def peak (p : ℝ) (m : ℕ) (M : ℤ) := (1-p-p)^m * (p/(1-p))^M.toNat

theorem weight_eq (hp : 0 < p) (hg : 0 < 1-p-p) (x : Row m) :
    weight p x = peak p m (size x) := by
  have e : size x = ↑(∑ i, (x i).natAbs) := by
    simp [size,Nat.cast_sum]
  unfold weight peak mass rate
  simp_rw [atom_eq hp hg]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,
    e,Int.toNat_natCast,(symmetric hp (by linarith)).2.2]
  rw [show 1-2*p=1-p-p by ring]

theorem widen (hp : 0 < p) (hg : 0 < 1-p-p)
    (rules : cover R f B) (base : ∀ z, R z → M ≤ size z)
    {x y : Row m} (rx : R x) (ry : R y) (ex : size x = M) (ey : size y = M) (h : f x ≤ f y)
    {w : ℝ} {b : Row k → ℝ} (hb : Summable b) (nn : ∀ t, 0 ≤ b t)
    (dom : ∀ z, R z → size z = M → box x y z →
      ∀ t, w * weight p (t-B z) ≤ b t) :
    w * (1 + (1-p-p) * ((f y : ℝ)-f x)) ≤ ∑' t, b t := by
  suffices aux : ∀ n : ℕ, ∀ z, R z → size z = M → f z - f x = n →
      ∀ g : Row k → ℝ, Summable g → (∀ t, 0 ≤ g t) →
      (∀ u, R u → size u = M → box x z u → ∀ t, w * weight p (t-B u) ≤ g t) →
      w * (1 + (1-p-p) * (n : ℝ)) ≤ ∑' t, g t by
    have he : (((f y-f x).toNat : ℕ) : ℝ) = (f y : ℝ) - f x := by
      rw [← Int.cast_sub]
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr h)
    rw [← he]
    exact aux _ y ry ey (Int.toNat_of_nonneg (sub_nonneg.mpr h)).symm _ hb nn dom
  intro n
  induction n with
  | zero =>
    intro z rz ez he g hs _ major
    have t : HasSum (weight p (m := k)) 1 := total (fun _ => hp) (fun _ => hp) (fun _ => hg)
    have u : HasSum (fun t => weight p (t-B x)) 1 := by
      simpa only [Function.comp_def,Equiv.coe_addRight,← sub_eq_add_neg] using
        ((Equiv.addRight (-B x)).hasSum_iff.mpr t)
    have bound := hasSum_le (major x rx ex (by intro i; omega)) (u.mul_left w) hs.hasSum
    simpa using bound
  | succ n ih =>
    intro z rz ez he g hs non major
    obtain ⟨d,hd,ed,visible,step⟩ := rules x z rx rz (by omega)
    have h := exchange hd
    have qx := base _ (step x rx).1
    have qz := base _ (step z rz).2
    have ev := parity (x := x) (d := d) (by omega)
    have inc := increase hp hg (visible ev) (B x) hs non (major x rx ex (by intro i; omega))
    let g' := fun t => min (g t) (g (t+B d))
    have sn : ∀ t, 0 ≤ g' t := fun t => le_min (non _) (non _)
    have ss : Summable g' := hs.of_nonneg_of_le sn (fun _ => min_le_left _ _)
    have low := ih (z-d) (step z rz).2 (by omega) (by rw [map_sub]; omega) g' ss sn (by
      intro u ru eu hu t
      obtain ⟨a,b',c⟩ := slide hd hu
      have e := exchange c
      have h1 := base _ (step u ru).1
      have r := major (u+d) (step u ru).1 (by omega) b' (t+B d)
      rw [map_add,add_sub_add_right_eq_sub] at r
      exact le_min (major u ru eu a t) r)
    rw [Nat.cast_succ]
    exact le_trans (le_of_eq (by ring : w * (1 + (1-p-p) * ((n : ℝ)+1)) =
      w * (1 + (1-p-p) * (n : ℝ)) + w * (1-p-p))) ((add_le_add_left low _).trans inc)

/-- 第二项可以有任意多个观测，也可以没有。无须把新坐标之和指定为原坐标。 -/
theorem compare (hp : 0 < p) (hg : 0 < 1-p-p)
    (rn : ∃ z, R z) (rules : cover R f B)
    {a : ℤ → ℝ} {b : Row k → ℝ} {A D : ℝ} (ha : HasSum a A) (hb : HasSum b D)
    (top : ∀ t, ∃ z, R z ∧ a t ≤ weight p z * atom p p (t-f z))
    (floor : ∀ z, R z → ∀ t, weight p z * weight p (t-B z) ≤ b t) : A ≤ D := by
  obtain ⟨M,x,y,rx,ry,ex,ey,base,bounds⟩ := endpoints rn f
  let q := p/(1-p)
  have lr := (bounds y ry ey).1
  obtain ⟨hq,hu,hn⟩ := symmetric hp (by linarith)
  have np : 0 ≤ M := ex ▸ positive x
  have upper : A ≤ peak p m M * factor q (f x) (f y) := by
    refine hasSum_le (fun t => ?_) ha ((interval hq.le hu lr).mul_left _)
    obtain ⟨z,hz,h⟩ := top t
    refine h.trans ?_
    rw [weight_eq hp hg,atom_eq hp hg]
    have cost := outside rules rx ry ex ey base bounds t z hz
    have gp : 0 ≤ gap (f x) (f y) t := le_max_left _ _
    change peak p m (size z) * (ContrastOrbitMass.norm q * q^(t-f z).natAbs) ≤
      peak p m M * (ContrastOrbitMass.norm q * q^(gap (f x) (f y) t).toNat)
    unfold peak
    rw [mul_mul_mul_comm, mul_mul_mul_comm ((1-p-p)^m) (_ ^ M.toNat), ← pow_add, ← pow_add]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hu.le ?_)
      (mul_nonneg (pow_nonneg hg.le _) (norm_pos hq.le hu).le)
    have qz := positive z
    apply (Nat.cast_le (α := ℤ)).mp
    simpa only [Nat.cast_add,Int.toNat_of_nonneg np,Int.toNat_of_nonneg gp,
      Int.toNat_of_nonneg qz,Int.natCast_natAbs] using cost
  apply upper.trans
  unfold factor
  have e : ContrastOrbitMass.norm q = 1-p-p := hn.trans (by ring)
  rw [e, ← hb.tsum_eq]
  have pos {n} (u : Row n) : 0 < weight p u := mass_pos (fun _ => hg) _
  refine widen hp hg rules base rx ry ex ey lr hb.summable
    (fun t => (mul_pos (pos x) (pos (t-B x))).le.trans (floor x rx t)) ?_
  intro z hz ez _
  rw [← ez, ← weight_eq hp hg]
  exact floor z hz

end ContrastWidth
