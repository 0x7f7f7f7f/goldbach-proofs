import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B027
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- OAI.NumberTheory.EllipticRank.Ambient.Basin.Hoist
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Plates
variable (z : Plates true) (h : Printing z.toSheets)

set_option synthInstance.maxSize 2048 in
abbrev stitch : Printing z.toSheets :=
  { h with
    vx := z.vx
    vy := z.vy
    vy₂ := z.vy₂
    ev := z.ev
    br := z.br
    res := z.res
    rad := z.rad
    legal_vx := z.legal_vx
    legal_vy := z.legal_vy
    legal_vy₂ := z.legal_vy₂
    legal_ev := z.legal_ev
    legal_br := z.legal_br
    legal_res := z.legal_res
    legal_rad := z.legal_rad }

set_option synthInstance.maxSize 2048 in
abbrev hoist : Plates true := ⟨z.toSheets, z.stitch h⟩

set_option synthInstance.maxSize 2048 in
theorem hoist_sections [s : SectionPage z] : SectionPage (z.hoist h) := by
  cases s
  constructor <;> assumption

set_option synthInstance.maxSize 2048 in
theorem hoist_cold [s : ColdPage z] : ColdPage (z.hoist h) := by
  cases s
  constructor <;> assumption

set_option synthInstance.maxSize 2048 in
theorem hoist_plus [s : PlusPage z] : PlusPage (z.hoist h) := by
  cases s
  constructor <;> assumption

end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.EllipticRank.Low.Amounts
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

variable {G L : Scale}
namespace Tune

variable {t : Tune G L} {A B : G.R} {x y : L.R}

set_option synthInstance.maxSize 2048 in
theorem Fix.eq (h : t.Fix A x) (k : t.Fix B y) (e : A = B) : x = y := by
  subst B
  exact Scale.R.eq_iff.mpr (AlmostEq.trans (AlmostEq.symm h) k)
set_option synthInstance.maxSize 2048 in
theorem Span.eq (h : t.Span A x) (k : t.Span B y) (e : A = B) : x = y := by
  subst B
  exact Scale.R.eq_iff.mpr (AlmostEq.trans (AlmostEq.symm h) k)

set_option synthInstance.maxSize 2048 in
theorem Fix.le (h : t.Fix A x) (k : t.Fix B y) (e : A ≤ B) : x ≤ y := by
  unfold Fix at *
  exact Scale.R.le_iff.mpr ((AlmostEq.congr_le h k).mp
    (AlmostLE.of_le (Scale.R.val_le.mpr e)))
set_option synthInstance.maxSize 2048 in
theorem Span.le (h : t.Span A x) (k : t.Span B y) (e : A ≤ B) : x ≤ y :=
  Fix.le (t := t) h k (by gcongr; exact t.pos.le)

set_option synthInstance.maxSize 2048 in
theorem fix0 (t : Tune G L) : t.Fix 0 0 := by
  unfold Fix
  rw [Scale.R.val_zero,Scale.R.val_zero]
  exact AlmostEq.refl _
set_option synthInstance.maxSize 2048 in
theorem fix1 (t : Tune G L) : t.Fix 1 1 := by
  unfold Fix
  rw [Scale.R.val_one,Scale.R.val_one]
  exact AlmostEq.refl _
set_option synthInstance.maxSize 2048 in
theorem fix2 (t : Tune G L) : t.Fix 2 2 := by
  unfold Fix
  rw [Scale.R.val_ofNat,Scale.R.val_ofNat]
  exact AlmostEq.refl _
set_option synthInstance.maxSize 2048 in
theorem fix3 (t : Tune G L) : t.Fix 3 3 := by
  unfold Fix
  rw [Scale.R.val_ofNat,Scale.R.val_ofNat]
  exact AlmostEq.refl _

set_option synthInstance.maxSize 2048 in
theorem Fix.add (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (A+B) (x+y) := by
  unfold Fix at *
  exact AlmostEq.add h k

set_option synthInstance.maxSize 2048 in
theorem Fix.sub (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (A-B) (x-y) := by
  unfold Fix at *
  exact AlmostEq.sub h k

set_option synthInstance.maxSize 2048 in
theorem Fix.mul (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (A*B) (x*y) := by
  unfold Fix at *
  exact AlmostEq.mul h k (AlmostEq.bounded h x.mod) (AlmostEq.bounded k y.mod)

set_option synthInstance.maxSize 2048 in
theorem Fix.max (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (max A B) (max x y) := by
  unfold Fix at *
  exact AlmostEq.max h k

set_option synthInstance.maxSize 2048 in
theorem Fix.min (h : t.Fix A x) (k : t.Fix B y) :
    t.Fix (min A B) (min x y) := by
  unfold Fix at *
  exact AlmostEq.min h k

set_option synthInstance.maxSize 2048 in
theorem Fix.half (h : t.Fix A x) : t.Fix (A/2) (x/2) := by
  unfold Fix at *
  rw [Scale.R.val_div,Scale.R.val_div,Scale.R.val_ofNat,Scale.R.val_ofNat,
    div_eq_mul_inv,div_eq_mul_inv]
  exact AlmostEq.mul_right h (L.mod_one.of_between (x:=(2 : Hy ℝ)⁻¹)
    (by norm_num) (by norm_num))

set_option synthInstance.maxSize 2048 in
theorem Fix.times (h : t.Fix A x) (k : t.Span B y) : t.Span (A*B) (x*y) := by
  rw [Span,mul_div_assoc]
  exact h.mul k

set_option synthInstance.maxSize 2048 in
theorem fix_res (t : Tune G L) {a : (fixed ℝ)} (m : L.Mod a) : t.Fix (G.res a) (L.res a) := by
  exact AlmostEq.trans
    (AlmostEq.symm (Scale.Tiny.mono (Scale.res_approx (m.mono t.le)) t.le))
    (Scale.res_approx m)

set_option synthInstance.maxSize 2048 in
theorem lift_fix (t : Tune G L) (x : L.R) : ∃ A, t.Fix A x :=
  ⟨_, by simpa using t.fix_res (a := x.val) x.mod⟩

end Tune

end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.EllipticRank.Low.AutoCore
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

set_option synthInstance.maxSize 2048 in
def Sends {G L} (_ : Tune G L) (P Q : Prop) := P → Q

set_option synthInstance.maxSize 2048 in
theorem Sends.atHigh {G L} (t : Tune G L) {P Q : Prop} (p : P) (s : Sends t P Q) : Q := s p

end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.RankCircuits.Collision.Dye.Newton
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision

namespace Newton

private lemma prime (d : ℤ) (hd : d ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ a : ℤ, (p : ℤ) ∣ a^2*d - 1 := by
  let a : ℤ := 2 * N.factorial
  have ha : 2 ≤ a := by unfold a; have := Nat.factorial_pos N; omega
  have h : (a*a*d).natAbs = a.natAbs * a.natAbs * d.natAbs := by simp [Int.natAbs_mul]
  have h4 : 2*2*1 ≤ (a*a*d).natAbs := h.symm ▸ Nat.mul_le_mul
    (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (show (a^2*d-1).natAbs ≠ 1 by rw [sq]; omega)
  have hdiv' : (p : ℤ) ∣ a^2*d-1 := Int.natCast_dvd.mpr hdiv
  refine ⟨p, hp, lt_of_not_ge (fun hle => ?_), a, hdiv'⟩
  have hfa : (p : ℤ) ∣ (N.factorial : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hle)
  have h1 : (p : ℤ) ∣ a^2*d := by rw [sq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hfa _) _) _

  have he := Int.dvd_sub h1 hdiv'
  rw [sub_sub_cancel] at he
  have : p ∣ 1 := by exact_mod_cast he
  exact hp.ne_one (Nat.eq_one_of_dvd_one this)

private lemma lift {p d b t : ℤ} (ht : 2*t = p+1) (hb : p ∣ b^2*d-1) (n : ℕ) :
    ∃ a, p^(n+1) ∣ a^2*d-1 := by
  induction n with
  | zero => exact ⟨b, by simpa⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    let x := a^2*d-1
    have h : p ∣ x := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) ha
    refine ⟨a*(1-t*x), ?_⟩
    rw [show (a*(1-t*x))^2*d-1 = x * (-p + x*(t^2*x+t^2-2*t)) by
      unfold x; linear_combination -(a^2*d-1) * ht, pow_succ]
    exact mul_dvd_mul ha (Int.dvd_add (show p ∣ -p from ⟨-1, by simp⟩) (dvd_mul_of_dvd_left h _))

private lemma reduce {a b d q : ℤ} (h : q ∣ a^2*d-1) (hab : q ∣ b-a) :
    q ∣ b^2*d-1 := by
  rw [show b^2*d-1 = (a^2*d-1)+(b-a)*((b+a)*d) by linear_combination]
  exact Int.dvd_add h (dvd_mul_of_dvd_left hab _)

theorem find (d : ℤ) (hd : d ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ max N 2 < p ∧
    ∀ e : ℕ, ∃ a : ℤ, 0 ≤ a ∧ a < (p:ℤ)^e ∧ (p:ℤ)^e ∣ a^2*d-1 := by
  obtain ⟨p,hp,hN,b,hb⟩ := prime d hd (max N 2)
  have odd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have ht : 2*((p:ℤ)/2+1) = p+1 := by omega
  refine ⟨p,hp,hN,fun e => ?_⟩
  obtain ⟨a,ha⟩ := lift ht hb e
  have hq : 0 < (p:ℤ)^e := pow_pos (by omega) e
  exact ⟨_, Int.emod_nonneg a hq.ne', Int.emod_lt_of_pos _ hq, reduce
    (dvd_trans (pow_dvd_pow _ (Nat.le_succ e)) ha) (by rw [Int.dvd_iff_emod_eq_zero]; simp)⟩

end Newton
end OAI.NumberTheory.RankCircuits.Collision

end
end

-- OAI.NumberTheory.RankCircuits.EC.Sign
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {p : Nat.Primes}

lemma Base.flip_false_iff_square (E : Base) :
    E.flip p = false ↔ IsSquare (E.rad : ZMod p.val) := by simp [Base.flip]

lemma RF.square_fixed_iff {x : RF p} {d : ℤ} (h : x^2 = d) :
    x^p.val = x ↔ IsSquare (d : ZMod p.val) := by
  rw [RF.pow_fixed,isSquare_iff_exists_sq]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c,(modMap p).injective (by rw [map_pow,map_intCast,h])⟩
  · rintro ⟨c,e⟩
    have eq : (modMap p c)^2 = x^2 := by rw [h,←map_pow,←e,map_intCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with z|z
    · exact ⟨_,z⟩
    · exact ⟨-c,by rw [map_neg,z,neg_neg]⟩

namespace Job.Radicand
variable {E : Env} (J : Job E)

def root : J.K := J.read E.root

lemma incl_root : J.incl (root J) = E.root := J.incl_read J.root_mem

lemma root_sq : root J ^ 2 = (E.rad : J.K) :=
  J.incl.injective (by rw [map_pow,map_intCast,incl_root,E.root_sq])

lemma root_ne : root J ≠ 0 := by
  intro z
  exact E.rad_ne (Int.cast_eq_zero (α := J.K) |>.mp (by rw [←root_sq,z]; ring))

lemma root_cases (σ : J.Gal) :
    σ (root J) = root J ∨ σ (root J) = -root J :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←map_pow,root_sq,map_intCast])

lemma root_unit (hd : ¬ (p.val : ℤ) ∣ E.rad) (V : FinEmb J.K p) :
    ‖V (root J)‖ = 1 := by
  rw [←J.fin_incl,incl_root,←World.v_fin]
  have q : ((World.fin (J.fin V)).v E.root)^2 = 1 := by
    rw [← map_pow,E.root_sq]
    exact (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_int_unit (J.fin V) _).mpr hd
  nlinarith [(World.fin (J.fin V)).v.nonneg E.root]

lemma frob_fix_iff (hp : p ∉ E.bad) {V : FinEmb J.K p} {σ : J.Gal}
    (h : IsFrobenius V σ) :
    σ (root J) = root J ↔ E.flip p = false := by
  have unit := root_unit J (E.clean_rad p hp) V
  let v := (World.fin (J.fin V)).v
  have u : v (J.incl (root J)) = 1 := by unfold v; rw [World.v_fin,J.fin_incl,unit]
  obtain ⟨x,hx⟩ := Red.of_int _ u.le
  have sq : x^2 = E.rad := (hx.pow 2).transfer (Red.int ..)
    (by rw [incl_root,E.root_sq])
  have red : Red (J.fin V) (J.incl (σ (root J))) (x^p.val) :=
    (hx.pow _).close (by
      rw [World.v_fin,map_sub,map_pow,J.fin_incl,J.fin_incl]
      exact h _ unit.le)

  rw [Base.flip_false_iff_square,←RF.square_fixed_iff sq]
  constructor
  · exact fun e => red.transfer hx (by rw [e])
  · intro e
    apply (root_cases J σ).resolve_right
    intro n
    have eq := red.transfer hx.neg (by rw [n,map_neg])
    rw [e,eq_neg_iff_add_eq_zero,←two_mul] at eq
    exact mul_ne_zero ((E.clean_good _ hp).smooth (RF p)).two (hx.unit.mpr u) eq

lemma frob_root (hp : p ∉ E.bad) {V : FinEmb J.K p} {σ : J.Gal}
    (h : IsFrobenius V σ) :
    σ (root J) = if E.flip p then -root J else root J := by
  rcases root_cases J σ with e | e
  · simp [e,(frob_fix_iff J hp h).mp e]
  · split
    · exact e
    · rename_i n; exact (frob_fix_iff J hp h).mpr (by simpa using n)

end Job.Radicand
end OAI.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.Pas.Pond
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth
variable {G : Scale}

namespace NSA.Piece
open Tally

private theorem slopeBound {x : Hy ℝ} (m : G.Mod x) (t : Hy ℝ) :
    G.Mod (if 0 < t then max (x-t) 0 else 0) := by
  split
  · rename_i h
    apply (m.max G.mod_zero).of_between (le_max_right _ _)
    exact max_le_max (sub_le_self _ h.le) le_rfl
  · exact G.mod_zero

private theorem slopePlot : Legal (fun (x : Hy ℝ) (m : G.Mod x) (t : Hy ℝ) =>
    2 * G.res' (if 0 < t then max (x - t) 0 else 0) (slopeBound m t)) := by
  refine legal_fun fun _ u a => plot_fun fun _ r _ _ => plot_fun fun P q t b => ?_
  have z := legal_auto (0 : Hy ℝ) P
  have w := Lift.plot_map₂ (fun x y : ℝ => x - y) ((a.reindex r).reindex q) b
  have v : Plot (fun i => if 0 < t i then max (u (r (q i)) - t i) 0 else 0) :=
    plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y : ℝ => x < y) z b))
    (Lift.plot_map₂ (fun x y : ℝ => max x y) w z) z
  exact (Scale.legal_mul.map (legal_auto (2 : G.R) P)).app
    ((G.legal_res'.map v).app (plot_proof _))

set_option synthInstance.maxSize 2048 in
def slope (x : (fixed ℝ)) (m : G.Mod x) : Piece G :=
  make (fun t => 2 * G.res' (if 0 < t then max (x-t) 0 else 0) (slopeBound m t))
    ((slopePlot.app (legal_auto x)).app (fun _ => plot_proof fun _ => m)) 0 x G.mod_zero m
    (by
      intro t h
      have z : (if 0 < t then max (x-t) 0 else 0) = 0 := by
        split
        · rename_i p
          exact max_eq_right (sub_nonpos.mpr (le_of_not_ge fun q => h ⟨p,q⟩))
        · rfl
      simp only [Scale.res',z,Scale.res_zero,mul_zero])
set_option synthInstance.maxSize 2048 in
theorem legal_slope : Legal (@slope G) := by
  refine legal_fun fun _ _ h => plot_fun fun P q _ k => ?_
  have u := h.reindex q
  have v := (slopePlot.map u).app k
  exact ((((((legal_make.map v).app (plot_proof _)).app (legal_auto (0 : Hy ℝ) P)).app u).app
    (plot_proof _)).app k).app (plot_proof _)

set_option synthInstance.maxSize 2048 in
theorem slope_val (x : (fixed ℝ)) (m : G.Mod x) (t) (mt : G.Mod t) :
    slope x m t = if 0 < t then 2 * max (G.res x - G.res t) 0 else 0 := by
  simp only [slope,make_val, Scale.res']
  split
  · rw [Scale.res_max (m.sub mt) G.mod_zero,Scale.res_sub m mt,Scale.res_zero]
  · rw [Scale.res_zero,mul_zero]

set_option synthInstance.maxSize 2048 in
theorem made_on (f : (fixed ℝ) → G.R) (l a b ma mb s) :
    (make f l a b ma mb s).On a b := s

set_option synthInstance.maxSize 2048 in
theorem integral_slope (x : (fixed ℝ)) (m : G.Mod x) :
    (slope x m).integral = max (G.res x) 0 ^ 2 := by
  rw [integral_eq G.mod_zero m (show (slope x m).On 0 x from made_on _ _ _ _ _ _ _)]
  let μ := G.line 0 x G.mod_zero m
  calc
    _ = 2 * (reval μ (fun _ => G.res x) - reval μ G.res) := by
      let p (t : (fixed ℝ)) := G.res x - slope x m t / 2
      have id₀ : Legal (fun t : Hy ℝ => t) := legal_fun fun _ _ h => h
      have e := reval_approx_on μ (f := p) (g := fun t => t) id₀ (by
        intro t h
        obtain ⟨l,u⟩ := Scale.line_supp h
        have mt := m.of_between l.le u
        have v := (Scale.res_le_iff mt m).mpr (AlmostLE.of_le u)
        have w : p t = G.res t := by
          rw [show p t = G.res x - slope x m t / 2 from rfl,
            slope_val x m t mt,ite_eq_left l,max_eq_left (sub_nonneg.mpr v)]
          ring
        rw [w]
        exact Scale.res_approx mt)
      have e' := reval_approx_on μ (f := G.res) (g := fun t => t) id₀ (by
        intro t h
        obtain ⟨l,u⟩ := Scale.line_supp h
        exact Scale.res_approx (m.of_between l.le u))
      rw [show reval μ G.res = reval μ p from Scale.R.eq_iff.mpr (e'.symm.trans e)]
      unfold p
      simp only [div_eq_inv_mul]
      have l := (slope x m).lv
      rw [reval_sub μ (legalK (G.res x)) (legal_bin Scale.legal_mul (legalK (2:G.R)⁻¹) l),
        reval_mul μ _ l]
      ring
    _ = _ := by
      rw [Scale.reval_line_const, Scale.reval_line_id,Scale.res_zero]
      rw [sub_zero,zero_add]
      rcases le_total (G.res x) 0 with h|h
      · rw [max_eq_right h]; ring
      · rw [max_eq_left h]; ring

end NSA.Piece

namespace HX.Obj
open Tally

variable {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

namespace Flag
variable (X : V.Flag) (f : (OAI.NumberTheory.RankCircuits.HX.Hom V W)) (Y : W.Flag)

set_option synthInstance.maxSize 2048 in
def stain (t u : (fixed ℝ)) : G.R :=
  if 0 < t then 2 * (f.image (X.cut (u+t))).leak (Y.cut u) else 0
set_option synthInstance.maxSize 2048 in
theorem legal_stain : Legal (@stain G _ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ w => plot_fun fun _ q _ p =>
    plot_fun fun _ s _ f => plot_fun fun _ t _ h => plot_fun fun _ j _ x => plot_fun fun P k _ y => ?_
  have a := (((((v.reindex r).reindex q).reindex s).reindex t).reindex j).reindex k
  have b := ((((w.reindex q).reindex s).reindex t).reindex j).reindex k
  have m := ((Hom.legal_image.map a).app b).app (((f.reindex t).reindex j).reindex k)
  have tx := x.reindex k
  have cutx := ((legal_cut.map a).app ((((p.reindex s).reindex t).reindex j).reindex k)).app
    (Lift.plot_map₂ (fun u t : ℝ => u + t) y tx)
  have cuty := ((legal_cut.map b).app ((h.reindex j).reindex k)).app y
  exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun u t : ℝ => u < t) (legal_auto (0 : Hy ℝ) P) tx))
    ((Scale.legal_mul.map (legal_auto (2:G.R) P)).app
      (((Sub.legal_leak.map b).app (m.app cutx)).app cuty)) (legal_auto (0:G.R) P)

set_option synthInstance.maxSize 2048 in
theorem stain_support {a b} (hx : X.box a) (hy : Y.box b)
    {t u} (z : X.stain f Y t u ≠ 0) :
    0 < t ∧ u+t ≤ a ∧ -b < u := by
  unfold stain at z
  split at z
  · refine ⟨by assumption, le_of_not_gt fun h => z ?_, lt_of_not_ge fun h => z ?_⟩
    · simp [hx.high h]
    · simp [hy.low h]
  · contradiction

set_option synthInstance.maxSize 2048 in
theorem stain_on {a b} (hx : X.box a) (hy : Y.box b) (t) :
    VanishesOutside (X.stain f Y t) (-max a b) (max a b) := by
  intro u e
  by_contra z
  obtain ⟨p,q,v⟩ := X.stain_support f Y hx hy z
  exact e ⟨lt_of_le_of_lt (neg_le_neg (le_max_right ..)) v,
    (le_add_of_nonneg_right p.le).trans (q.trans (le_max_left ..))⟩

set_option synthInstance.maxSize 2048 in
def stainRow (t : (fixed ℝ)) : Piece G :=
  ⟨X.stain f Y t, (((((legal_stain.app (legal_auto V)).app (legal_auto W)).app
    (legal_auto X)).app (legal_auto f)).app (legal_auto Y)).app (legal_auto t), by
    obtain ⟨_, m, _, x⟩ := X.exists_box
    obtain ⟨_, n, _, y⟩ := Y.exists_box
    exact ⟨_,m.max n,X.stain_on f Y x y t⟩⟩

set_option synthInstance.maxSize 2048 in
theorem stainRow_val (t u) :
    X.stainRow f Y t u = X.stain f Y t u := rfl

set_option synthInstance.maxSize 2048 in
theorem legal_stainRow : Legal (@stainRow G _ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ w => plot_fun fun _ q _ p =>
    plot_fun fun _ s _ f => plot_fun fun _ t _ h => plot_fun fun P j _ x => ?_
  have a := ((((v.reindex r).reindex q).reindex s).reindex t).reindex j
  have b := (((w.reindex q).reindex s).reindex t).reindex j
  have c := ((p.reindex s).reindex t).reindex j
  have d := h.reindex j
  obtain ⟨_,m,_,xs⟩ := boxes c.asLegal
  obtain ⟨_,n,_,ys⟩ := boxes d.asLegal
  have l := (((((legal_stain.map a).app b).app c).app ((f.reindex t).reindex j)).app d).app x
  rw [plot_iff_legal,Piece.legal_iff (I := P)]
  exact ⟨l.asLegal,_,m.max n,fun i => stain_on _ _ _ (xs i) (ys i) _⟩

set_option synthInstance.maxSize 2048 in
theorem stainRow_on {a b} (hx : X.box a) (hy : Y.box b) :
    VanishesOutside (fun t => (X.stainRow f Y t).integral) (-(a+b)) (a+b) := by
  intro t e
  change (X.stainRow f Y t).integral = _
  rw [← Piece.integral_zero (G:=G)]
  apply congrArg Piece.integral
  apply Piece.ext
  intro u
  rw [stainRow_val,Piece.zero_val]
  by_contra z
  obtain ⟨p,q,v⟩ := X.stain_support f Y hx hy z
  exact e ⟨by linarith,by linarith⟩

set_option synthInstance.maxSize 2048 in
def pond : Piece G :=
  ⟨fun t => (X.stainRow f Y t).integral, legal_fun fun _ _ u => Piece.legal_integral.map
    ((((((legal_stainRow.app (legal_auto V)).app (legal_auto W)).app (legal_auto X)).app
      (legal_auto f)).app (legal_auto Y)).map u), by
    obtain ⟨_, m, _, x⟩ := X.exists_box
    obtain ⟨_, n, _, y⟩ := Y.exists_box
    exact ⟨_,m.add n,X.stainRow_on f Y x y⟩⟩

set_option synthInstance.maxSize 2048 in
theorem pond_val (t) :
    X.pond f Y t = (X.stainRow f Y t).integral := rfl

set_option synthInstance.maxSize 2048 in
theorem legal_pond : Legal (@pond G _ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ w => plot_fun fun _ q _ p =>
    plot_fun fun _ s _ f => plot_fun fun P t _ h => ?_
  have a := (((v.reindex r).reindex q).reindex s).reindex t
  have b := ((w.reindex q).reindex s).reindex t
  have c := (p.reindex s).reindex t
  obtain ⟨_,m,_,xs⟩ := boxes c.asLegal
  obtain ⟨_,n,_,ys⟩ := boxes h.asLegal
  have l := ((((legal_stainRow.map a).app b).app c).app (f.reindex t)).app h
  rw [plot_iff_legal,Piece.legal_iff (I := P)]
  exact ⟨legal_fun fun _ _ u => plot_fun fun _ j _ x =>
    Piece.legal_integral.map (((l.asLegal.map u).reindex j).app x),
    _,m.add n,fun i => stainRow_on _ _ _ (xs i) (ys i)⟩

set_option synthInstance.maxSize 2048 in
def bleed := (X.pond f Y).integral

set_option synthInstance.maxSize 2048 in
theorem legal_bleed : Legal (@bleed G _ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ w => plot_fun fun _ q _ p =>
    plot_fun fun _ s _ f => plot_fun fun _ t _ h => ?_
  have a := (((v.reindex r).reindex q).reindex s).reindex t
  have b := ((w.reindex q).reindex s).reindex t
  exact Piece.legal_integral.map (((((legal_pond.map a).app b).app
    ((p.reindex s).reindex t)).app (f.reindex t)).app h)

set_option synthInstance.maxSize 2048 in
theorem stainRow_slide (t) (mt : G.Mod t) :
    (X.stainRow f Y t).integral =
      if 0 < t then 2 * (X.shift (-t) mt.neg).leak f Y else 0 := by
  split
  · rename_i e
    rw [leak_layer,← Piece.integral_smul]
    apply congrArg Piece.integral
    apply Piece.ext
    intro u
    rw [stainRow_val,Piece.smul_val,leakDensity_val,cut_shift,sub_neg_eq_add,stain,ite_eq_left e]
  · rename_i e
    rw [← Piece.integral_zero (G:=G)]
    apply congrArg Piece.integral
    apply Piece.ext
    intro u
    rw [stainRow_val,Piece.zero_val,stain,ite_eq_right e]

set_option synthInstance.maxSize 2048 in
theorem bleed_nonneg : 0 ≤ X.bleed f Y := by
  rw [bleed,← Piece.integral_zero (G:=G)]
  apply Piece.integral_le
  intro t
  rw [Piece.zero_val,pond_val,← Piece.integral_zero (G:=G)]
  apply Piece.integral_le
  intro u
  rw [Piece.zero_val,stainRow_val]
  unfold stain
  split
  · exact mul_nonneg (by norm_num) (Sub.leak_nonneg ..)
  · exact le_rfl

variable (Y : V.Flag)

set_option synthInstance.maxSize 2048 in
def pondSq := X.bleed (Hom.id V) Y

set_option synthInstance.maxSize 2048 in
def chordSq := X.pondSq Y + Y.pondSq X

set_option synthInstance.maxSize 2048 in
theorem legal_pondSq : Legal (@pondSq G _ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ x => plot_fun fun _ q _ y => ?_
  have a := (v.reindex r).reindex q
  exact ((((legal_bleed.map a).app a).app (x.reindex q)).app (Hom.legal_id.map a)).app y
set_option synthInstance.maxSize 2048 in
theorem legal_chordSq : Legal (@chordSq G _ C) := by
  refine legal_fun fun _ _ v => plot_fun fun _ r _ x => plot_fun fun _ q _ y => ?_
  have a := legal_pondSq.map ((v.reindex r).reindex q)
  exact (Scale.legal_add.map ((a.app (x.reindex q)).app y)).app ((a.app y).app (x.reindex q))

set_option synthInstance.maxSize 2048 in
theorem stain_id (t u) : X.stain (Hom.id V) Y t u =
    if 0 < t then 2 * (X.cut (u+t)).leak (Y.cut u) else 0 := by
  have e (u : V.Sub) : (Hom.id V).image u = u := by
    apply Sub.ext
    intro
    simp [Hom.mem_image]
  rw [stain,e]

set_option synthInstance.maxSize 2048 in
theorem pondSq_nonneg : 0 ≤ X.pondSq Y := bleed_nonneg ..
set_option synthInstance.maxSize 2048 in
theorem chordSq_nonneg : 0 ≤ X.chordSq Y := add_nonneg (pondSq_nonneg ..) (pondSq_nonneg ..)
set_option synthInstance.maxSize 2048 in
theorem chordSq_comm : X.chordSq Y = Y.chordSq X := add_comm ..

end Flag

namespace Frame.Code
variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

set_option synthInstance.maxSize 2048 in
theorem pondSq : X.pondSq Y = Scale.sum (fun i => max (x.res i - y.res i) 0 ^ 2 * F.mass i) := by
  calc
    _ = Scale.sum (fun i =>
          (Piece.slope _ ((x.mod i).sub (y.mod i))).integral * F.mass i) := by
      letI := G.small_hFinite F.index
      haveI := G.count_slim (HFinset.univ F.index)
      let u i := Piece.slope _ ((x.mod i).sub (y.mod i))
      have lu : Legal u := legal_fun fun _ _ p => (Piece.legal_slope.map
        (Lift.plot_map₂ (fun a b : ℝ => a - b) (x.legal_val.map p) (y.legal_val.map p))).app (plot_proof _)
      let z i := (u i).mulRight (F.mass i)
      have lz : Legal z := legal_fun fun _ _ p => (Piece.legal_mulRight.map (lu.map p)).app (F.legal_mass.map p)
      have e : (X.pond (Hom.id V) Y).integral =
          (Piece.mix (HMeasure.count (HFinset.univ F.index)) z lz).integral := by
        apply Piece.Layer.both
        apply Piece.Layer.withMod
        intro t mt
        change (X.stainRow (Hom.id V) Y t).integral = Scale.sum (fun i => z i t)
        rw [Flag.stainRow_slide _ _ _ _ mt,Flag.leak_id,(x.shift (-t) mt.neg).over y]
        split
        · rename_i h
          rw [← Scale.sum_mul _ ((x.shift (-t) mt.neg).legal_over_term y)]
          apply congrArg Scale.sum
          funext i
          unfold z u
          rw [Piece.mulRight_val,Piece.slope_val _ _ _ mt,ite_eq_left h,res_shift,
            Scale.res_sub (x.mod i) (y.mod i),Scale.res_neg,← mul_assoc]
          simp only [res,Scale.res',sub_eq_add_neg,add_right_comm]
        · rename_i h
          simp only [z,u,Piece.mulRight_val,Piece.slope_val _ _ _ mt,ite_eq_right h,
            zero_mul,Scale.sum_const,mul_zero]
      rw [Piece.integral_mix] at e
      refine e.trans ?_
      change Scale.sum (fun i => (z i).integral) = _
      apply congrArg Scale.sum
      funext i
      exact Piece.integral_mulRight _ _
    _ = _ := by
      apply congrArg Scale.sum
      funext i
      rw [Piece.integral_slope,Scale.res_sub (x.mod i) (y.mod i)]; rfl

set_option synthInstance.maxSize 2048 in
theorem chordSq :
    X.chordSq Y = Scale.sum (fun i => (x.res i - y.res i)^2 * F.mass i) := by
  rw [Flag.chordSq,x.pondSq y,y.pondSq x]
  have l {A B : V.Flag} (a : F.Code A) (b : F.Code B) :
      Legal (fun i => max (a.res i - b.res i) 0 ^ 2 * F.mass i) :=
    legal_bin Scale.legal_mul (legal_fun fun _ _ p => (Scale.legal_pow 2).map
      ((Scale.legal_max.map ((Scale.legal_sub.map (a.legal_res.map p)).app
        (b.legal_res.map p))).app (legal_auto 0 _))) F.legal_mass
  rw [← Scale.sum_add (l x y) (l y x)]
  apply congrArg Scale.sum
  funext i
  rcases le_total (x.res i) (y.res i) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring

end Frame.Code

namespace Flag
variable (X Y : V.Flag)

set_option synthInstance.maxSize 2048 in
theorem chordSq_eq :
    X.chordSq Y = X.pair X + Y.pair Y - 2 * X.pair Y := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [x.chordSq y,x.pair x, y.pair y,x.pair y]
  have a := legal_bin Scale.legal_mul (legal_bin Scale.legal_mul x.legal_res x.legal_res) F.legal_mass
  have b := legal_bin Scale.legal_mul (legal_bin Scale.legal_mul y.legal_res y.legal_res) F.legal_mass
  have c := legal_bin Scale.legal_mul (legal_bin Scale.legal_mul x.legal_res y.legal_res) F.legal_mass
  rw [← Scale.sum_add a b,← Scale.sum_mul 2 c,← Scale.sum_sub
    (legal_bin Scale.legal_add a b) (legal_bin Scale.legal_mul (legalK 2) c)]
  apply congrArg Scale.sum
  funext i
  ring

set_option synthInstance.maxSize 2048 in
theorem pondSq_eq : X.pondSq Y = (X ⊔ Y).chordSq Y := by
  obtain ⟨_,x,y,_⟩ := X.frame Y
  rw [x.pondSq y,(x.sup y).chordSq y]
  apply congrArg Scale.sum
  funext i
  rw [Frame.Code.res_sup,← max_sub_sub_right,sub_self]

set_option synthInstance.maxSize 2048 in
@[simp] theorem chordSq_self : X.chordSq X = 0 := by rw [chordSq_eq]; ring
set_option synthInstance.maxSize 2048 in
@[simp] theorem pondSq_self : X.pondSq X = 0 := by simp [pondSq_eq]

end Flag
end HX.Obj
end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.Scene.Ballast
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Scene

abbrev WeightSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

structure Ballast (S T : Scene) (k : ℕ) where
  y : S.Y → WeightSpace k → T.Y
  isApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : S.Apt E) : T.IsApt (fun v : WithLp 2 (E × WeightSpace k) => y (a.y v.fst) v.snd)

namespace Ballast

variable {S T : Scene} {k : ℕ} (b : Ballast S T k)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def apt (a : S.Apt E) : T.Apt (WithLp 2 (E × WeightSpace k)) := ⟨_, b.isApt a⟩

theorem apt_y (a : S.Apt E) (v) : (b.apt a).y v = b.y (a.y v.fst) v.snd := rfl

@[simp] theorem y_zero : b.y 0 0 = 0 := by
  let a : S.Apt ℝ := Classical.ofNonempty
  simpa [apt_y] using (b.apt a).y_zero

theorem y_smul {c : ℝ} (hc : 0 ≤ c) (x z) : b.y (c • x) (c • z) = c • b.y x z := by
  obtain ⟨a,v,rfl⟩ := exists_y x
  rw [← a.y_smul hc]
  exact (b.apt a).y_smul hc (WithLp.toLp 2 (v,z))

end OAI.NumberTheory.RankCircuits.Scene.Ballast
end
end

-- OAI.NumberTheory.EllipticRank.Low.Cross
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq

noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

variable {G L: Scale} {kx: Sig G} {ky: Sig L} {C: HX G kx} {D: HX L ky}
variable {X: C.Obj} {x: D.Obj}
variable {t: Tune G L}
variable {I: NSA.Obj.{0}} [G.Small I] [L.Small I]

namespace Tune

set_option synthInstance.maxSize 2048 in
theorem fix_sum_bridge (t: Tune G L) {F: I → G.R} {f: I → L.R} {g: I → (fixed ℝ)}
    (hg: Legal g) (h: ∀ i, (pinEq G.v (g i) ((F i).val))) (k: ∀ i, (pinEq L.v (g i) ((f i).val))) :
    t.Fix (Scale.sum F) (Scale.sum f):= by
  have:= L.small_hFinite I
  unfold Fix
  exact AlmostEq.trans (AlmostEq.symm (Scale.Tiny.mono (Scale.sum_approx hg h) t.le))
    (Scale.sum_approx hg k)

set_option synthInstance.maxSize 2048 in
theorem fix_sum_res (t: Tune G L) {g: I → (fixed ℝ)}
    (hg: Legal g) (h: ∀ i, L.Mod (g i)) :
    t.Fix (Scale.sum (fun i => G.res (g i))) (Scale.sum (fun i => L.res (g i))):=
  t.fix_sum_bridge hg (fun i => Scale.res_approx ((h i).mono t.le)) (fun i => Scale.res_approx (h i))

set_option synthInstance.maxSize 2048 in
theorem fix_sum {F: I → G.R} {f: I → L.R} (hF: Legal F)
    (h: ∀ i, t.Fix (F i) (f i)): t.Fix (Scale.sum F) (Scale.sum f):= by
  haveI:= Scale.Small.testable G I
  obtain ⟨g,hg,k⟩ := Legal.liftRes hF
  unfold Fix at h
  subst F
  exact t.fix_sum_bridge (g:= fun i => g i) (legal_ieval_const g) (fun i => Scale.res_approx (hg i))
    (fun i => AlmostEq.trans (Scale.Tiny.mono (Scale.res_approx (hg i)) t.le) (h i))

end Tune

namespace Portal
variable {a: Portal t X x}

set_option synthInstance.maxSize 2048 in
theorem meet {U: I → X.Sub} {u: I → x.Sub}
    (h: ∀ i, a.Matches (U i) (u i)) (hU: Legal U:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) (hu: Legal u:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
    a.Matches (HX.Obj.Sub.meet (fun i => U i)) (HX.Obj.Sub.meet (fun i => u i)):= by
  have lc: Legal (fun i => t.cell (U i)):= by
    refine legal_fun fun P _ k => ?_
    exact (((HX.Obj.Sub.legal_pi.map (legal_auto t.idx P)).app (plot_proof _)).app
      (legalK X P)).app (plot_fun fun _ r _ _ => (hU.map k).reindex r)
  have eqn: t.cell (HX.Obj.Sub.meet (fun i => U i)) = HX.Obj.Sub.meet (fun i => t.cell (U i)):= by
    apply HX.Obj.Sub.ext
    intro p
    rw [HX.Obj.Sub.mem_meet lc]
    unfold Tune.cell
    simp only [HX.Obj.Sub.mem_pi (legalK X) (legalK _),HX.Obj.Sub.mem_meet hU]
    exact forall_comm
  intro p
  rw [eqn, HX.Obj.Sub.mem_meet lc, HX.Obj.Sub.mem_meet hu]
  exact forall_congr' fun i => h i p

variable {Y: I → C.Obj} {y: I → D.Obj}
variable {b: ∀ i, Portal t (Y i) (y i)}

set_option synthInstance.maxSize 2048 in
theorem pi_ker {F: ∀ i, (HX.Hom X (Y i))} {f: ∀ i, (HX.Hom x (y i))}
    (h: ∀ i, a.Maps (b i) (F i) (f i)) (hY: Legal Y:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) (hy: Legal y:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot])
    (hF: Legal F:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) (hf: Legal f:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
    a.Matches (Hom.pi F).ker (Hom.pi f).ker:= by
  rw [Hom.ker_pi hY hF, Hom.ker_pi hy hf]
  exact meet (fun i => (h i).ker)
    (legal_fun fun P _ k => ((Hom.legal_ker.map (legal_auto X P)).app (hY.map k)).app (hF.map k))
    (legal_fun fun P _ k => ((Hom.legal_ker.map (legal_auto x P)).app (hy.map k)).app (hf.map k))

set_option synthInstance.maxSize 2048 in
theorem pi_rank {F: ∀ i, (HX.Hom X (Y i))} {f: ∀ i, (HX.Hom x (y i))}
    (h: ∀ i, a.Maps (b i) (F i) (f i)) (hY: Legal Y:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) (hy: Legal y:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot])
    (hF: Legal F:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) (hf: Legal f:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
    t.Span (Hom.pi F).range.dim (Hom.pi f).range.dim:= by
  have e:= a.dim.sub (pi_ker h hY hy hF hf).dim
  rwa [← (Hom.pi F).dim_ker_add_range, ← (Hom.pi f).dim_ker_add_range, add_sub_cancel_left, add_sub_cancel_left] at e

end Portal
end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.EllipticRank.Low.Score
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

namespace Tune
variable {G L: Scale} {t: Tune G L} {X Y: G.R} {x y: L.R}

set_option synthInstance.maxSize 2048 in
def Fits (t: Tune G L) (X: G.R):= L.Mod (X / t.unit).val

set_option synthInstance.maxSize 2048 in
def score (t: Tune G L) (X: G.R): L.R:= L.res (X / t.unit).val

set_option synthInstance.maxSize 2048 in
theorem Fits.span (h: t.Fits X): t.Span X (t.score X):=
  Scale.res_approx h

set_option synthInstance.maxSize 2048 in
theorem Span.fits (h: t.Span X x): t.Fits X:= by
  unfold Span Fits at *
  exact AlmostEq.bounded h x.mod

set_option synthInstance.maxSize 2048 in
theorem Span.score (h: t.Span X x): t.score X = x:=
  Scale.res_eq h

set_option synthInstance.maxSize 2048 in
theorem Fits.of_le (h: t.Fits X) (p: 0 ≤ Y) (e: Y ≤ X): t.Fits Y:= by
  unfold Fits at *
  have q:= Scale.R.val_le.mpr (div_le_div_of_nonneg_right e t.pos.le)
  exact h.of_between (by rw [← Scale.R.val_zero (G:=G)]; exact Scale.R.val_le.mpr (div_nonneg p t.pos.le)) q

set_option synthInstance.maxSize 2048 in
theorem legal_score {P: Probe} {X: P → G.R} (h: Legal X) (k: ∀ p, t.Fits (X p)) :
    Legal (fun p => t.score (X p)):= by
  have l: Legal (fun p => X p / t.unit):= legal_fun fun _ _ a =>
    (Scale.legal_div_const t.unit).map (h.map a)
  obtain ⟨g,hg⟩ := l.approxRes
  exact legal_of_approx (fun p => g p) (legal_ieval_const g)
    (fun p => AlmostEq.trans (Scale.Tiny.mono (hg p) t.le) (k p).span)

private theorem fixedLift (t: Tune G L) (z: L.R): t.Fix (G.res z.val) z:= by
  simpa only [Scale.res_val] using t.fix_res z.mod

set_option synthInstance.maxSize 2048 in
abbrev zoom (t: Tune G L) (s: Obs L): Obs G where
  q:= s.q
  le:= s.le.trans t.le
  unit:= G.res s.unit.val * t.unit
  pos:= mul_pos (lt_of_not_ge fun p => s.pos.not_ge ((t.fixedLift s.unit).le t.fix0 p)) t.pos

set_option synthInstance.maxSize 2048 in
theorem zoom_top_unit: (t.zoom ⊤).unit = t.unit:= by
  change G.res (1: L.R).val * t.unit = _
  simp

set_option synthInstance.maxSize 2048 in
theorem Span.vanish (h: t.Span X x) (s: Obs L) :
    (t.zoom s).Vanish X ↔ s.Vanish x:= by
  have e: G.res (s.unit⁻¹).val = (G.res s.unit.val)⁻¹:= by
    apply eq_inv_of_mul_eq_one_left
    rw [← Scale.res_mul ((s.unit⁻¹).mod.mono t.le) (s.unit.mod.mono t.le),
      ← Scale.R.val_mul,inv_mul_cancel₀ s.pos.ne',Scale.R.val_one,Scale.res_one]
  have k:= t.fixedLift (s.unit⁻¹)
  rw [e] at k
  have q: t.Fix (X / t.unit) x:= h
  have r:= q.mul k
  rw [← div_eq_mul_inv,← div_eq_mul_inv] at r
  rw [Obs.vanish_iff, Obs.vanish_iff]
  change s.q.Tiny (X / (G.res s.unit.val * t.unit)).val ↔ s.q.Tiny (x / s.unit).val
  rw [div_mul_eq_div_div_swap]
  have d:= Scale.Tiny.mono (G:=L) r s.le
  constructor
  · intro p; simpa only [sub_sub_cancel] using p.sub d
  · intro p; simpa only [sub_add_cancel] using d.add p

end Tune

end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.EllipticRank.Low.Smooth
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

variable {G L: Scale} {kx: Sig G} {ky: Sig L} {C: HX G kx} {D: HX L ky}
variable {X Y Z: C.Obj} {x y z: D.Obj}
variable {t: Tune G L}

namespace Portal
variable [C.Rolls] [D.Rolls]

variable {a: Portal t X x} {b: Portal t Y y} {c: Portal t Z z}
variable {F: (HX.Hom X Y)} {f: (HX.Hom x y)} {U U': X.Sub} {u u': x.Sub}
variable {V: Y.Sub} {v: y.Sub}

set_option synthInstance.maxSize 2048 in
theorem Gentle.mono (h: b.Gentle) (m: a.Maps b F f) (e: F.Injective) :
    a.Gentle where
  roll hU k:= by
    simpa only [← Hom.image_roll,e.preimage_image,(m.mono e).preimage_image]
      using m.preimage (h.roll (m.image hU) k)
  back hU k:= by
    simpa only [Hom.preimage_back,e.preimage_image,(m.mono e).preimage_image]
      using m.preimage (h.back (m.image hU) k)

set_option synthInstance.maxSize 2048 in
theorem Gentle.epi (h: a.Gentle) (m: a.Maps b F f) (e: F.Surjective) :
    b.Gentle where
  roll hV k:= by
    simpa only [Hom.image_roll,e.image_preimage,(m.epi e).image_preimage]
      using m.image (h.roll (m.preimage hV) k)
  back hV k:= by
    simpa only [← Hom.preimage_back,e.image_preimage,(m.epi e).image_preimage]
      using m.image (h.back (m.preimage hV) k)

set_option synthInstance.maxSize 2048 in
theorem Gentle.obj (h: a.Gentle) (k: a.Matches U u): k.obj.Gentle:=
  h.mono k.inc U.inc_injective
set_option synthInstance.maxSize 2048 in
theorem Gentle.quo (h: a.Gentle) (k: a.Matches U u): k.quo.Gentle:=
  h.epi k.proj U.proj_surjective

set_option synthInstance.maxSize 2048 in
theorem Gentle.free (h: a.Gentle) (k: a.Matches U u)
    {B s M m} (d: t.Fix B s) (n: t.Span M m) (p: U.Free B M) :
    u.Free s m where
  nonneg:= t.fix0.le d p.nonneg
  dim_roll r:= by
    obtain ⟨R,hR⟩ := t.lift_fix r
    exact (h.roll k hR).dim.eq (((d.sub (hR.max t.fix0)).max t.fix0).times n)
      (p.dim_roll R)
end Portal

end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.EllipticRank.Star.Hub
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

structure Hub (ρ: Type) [Zero ρ] where
  radius: ℝ
  dir: ρ
  radius_nonneg: 0 ≤ radius
  dir_zero: radius = 0 → dir = 0

theorem Hub.ext {ρ: Type} [Zero ρ] {x y: Hub ρ}
    (h0: x.radius = y.radius) (h1: x.dir = y.dir): x = y:= by
  cases x
  cases y
  cases h0
  cases h1
  rfl

namespace Hub

variable {ρ: Type} [Zero ρ]

instance: Zero (Hub ρ):= ⟨⟨0, 0, le_rfl, fun _ => rfl⟩⟩

@[simp] theorem radius_zero: (0: Hub ρ).radius = 0:= rfl

theorem radius_eq_zero {x: Hub ρ}: x.radius = 0 ↔ x = 0:=
  ⟨fun h => Hub.ext h (x.dir_zero h), fun h => by rw [h, radius_zero]⟩

theorem radius_pos {x: Hub ρ} (h: x ≠ 0): 0 < x.radius:=
  x.radius_nonneg.lt_of_ne (Ne.symm (mt radius_eq_zero.mp h))

def ray (r: ρ) (t: ℝ): Hub ρ:=
  if h: 0 < t then ⟨t, r, h.le, fun g => False.elim (h.ne' g)⟩ else 0

@[simp] theorem ray_zero (r: ρ): ray r 0 = 0:= by simp [ray]

theorem radius_ray (r: ρ) {t: ℝ} (h: 0 ≤ t): (ray r t).radius = t:= by
  rcases h.eq_or_lt with e|e
  · subst t; simp
  simp [ray, e]

theorem dir_ray (r: ρ) {t: ℝ} (h: 0 < t): (ray r t).dir = r:= by simp [ray, h]

@[simp] theorem ray_radius (x: Hub ρ): ray x.dir x.radius = x:= by
  by_cases h: x = 0
  · simp [h]
  exact Hub.ext (radius_ray _ x.radius_nonneg) (dir_ray _ (radius_pos h))

instance: SMul ℝ (Hub ρ):= ⟨fun t x => ray x.dir (t * x.radius)⟩

@[simp] theorem smul_zero (t: ℝ): t • (0: Hub ρ) = 0:=
  show ray _ (t * 0) = 0 by simp

instance: SMulZeroClass ℝ (Hub ρ) where smul_zero:= smul_zero

theorem smul_ray (a: ℝ) (r: ρ) {t: ℝ} (ht: 0 ≤ t) :
    a • ray r t = ray r (a * t):= by
  rcases ht.eq_or_lt with e|e
  · subst t; simp
  show ray (ray r t).dir (a * (ray r t).radius) = _
  rw [dir_ray _ e, radius_ray _ e.le]

open scoped Classical in
instance: Dist (Hub ρ):=
  ⟨fun x y => if x.dir = y.dir then |x.radius - y.radius| else x.radius + y.radius⟩

open scoped Classical in
theorem dist_eq (x y: Hub ρ) :
    dist x y = if x.dir = y.dir then |x.radius - y.radius| else x.radius + y.radius:= rfl

theorem dist_zero (x: Hub ρ): dist x 0 = x.radius:= by
  simp [dist_eq, abs_of_nonneg x.radius_nonneg]

theorem dist_swap (x y: Hub ρ): dist x y = dist y x:= by
  rw [dist_eq, dist_eq]
  split_ifs with h h' h'
  · exact abs_sub_comm _ _
  · exact (h' h.symm).elim
  · exact (h h'.symm).elim
  · exact add_comm _ _

theorem abs_le_dist (x y: Hub ρ): |x.radius - y.radius| ≤ dist x y:= by
  rw [dist_eq]; split
  · exact le_rfl
  · rw [abs_le]
    constructor <;> linarith [x.radius_nonneg, y.radius_nonneg]

instance: MetricSpace (Hub ρ) where
  dist_comm:= dist_swap
  dist_self x:= by simp [dist_eq]
  dist_triangle x y z:= by
    rw [dist_eq x z]; split
    · exact (abs_sub_le _ y.radius _).trans (add_le_add (abs_le_dist ..) (abs_le_dist ..))
    rename_i hz
    by_cases h: x.dir = y.dir
    · have f: y.dir ≠ z.dir:= h ▸ hz
      rw [dist_eq y z, ite_eq_right f]
      linarith [(abs_le.mp (abs_le_dist x y)).2]
    · rw [dist_eq x y, ite_eq_right h]
      linarith [(abs_le.mp (abs_le_dist y z)).1]
  eq_of_dist_eq_zero {x y}:= by
    rw [dist_eq]; split
    · rename_i h
      exact fun e => Hub.ext (sub_eq_zero.mp (abs_eq_zero.mp e)) h
    · intro e
      obtain ⟨h,g⟩ := (add_eq_zero_iff_of_nonneg x.radius_nonneg y.radius_nonneg).mp e
      rw [radius_eq_zero.mp h, radius_eq_zero.mp g]

theorem dist_ray (r: ρ) {t u: ℝ} (ht: 0 ≤ t) (hu: 0 ≤ u) :
    dist (ray r t) (ray r u) = |t - u| := by
  rcases ht.eq_or_lt with e|a
  · subst t; rw [dist_comm]; simp [dist_zero, radius_ray _ hu, abs_of_nonneg hu]
  rcases hu.eq_or_lt with e|b
  · subst u; simp [dist_zero, radius_ray _ ht, abs_of_nonneg ht]
  simp [dist_eq, dir_ray _ a, dir_ray _ b, radius_ray _ ht, radius_ray _ hu]

theorem dist_ray_ne {r s: ρ} (h: r ≠ s) {t u: ℝ} (ht: 0 ≤ t) (hu: 0 ≤ u) :
    dist (ray r t) (ray s u) = t + u:= by
  rcases ht.eq_or_lt with e|a
  · subst t; rw [dist_comm]; simp [dist_zero, radius_ray _ hu]
  rcases hu.eq_or_lt with e|b
  · subst u; simp [dist_zero, radius_ray _ ht]
  simp [dist_eq, dir_ray _ a, dir_ray _ b, radius_ray _ ht, radius_ray _ hu, h]

def line (r s: ρ) (t: ℝ): Hub ρ:= if 0 ≤ t then ray r t else ray s (-t)

theorem line_nonneg (r s: ρ) {t: ℝ} (ht: 0 ≤ t): line r s t = ray r t:= ite_eq_left ht

@[simp] theorem line_zero (r s: ρ): line r s 0 = 0:= by simp [line]

theorem line_nonpos (r s: ρ) {t: ℝ} (ht: t ≤ 0): line r s t = ray s (-t):= by
  rcases ht.eq_or_lt with e|a
  · simp [e]
  exact ite_eq_right a.not_ge

theorem line_neg (r s: ρ) (t: ℝ): line r s (-t) = line s r t:= by
  rcases le_total 0 t with h|h
  · rw [line_nonpos _ _ (neg_nonpos.mpr h), line_nonneg _ _ h, neg_neg]
  · rw [line_nonneg _ _ (neg_nonneg.mpr h), line_nonpos _ _ h]

theorem smul_line {a: ℝ} (ha: 0 ≤ a) (r s: ρ) (t: ℝ) :
    a • line r s t = line r s (a * t):= by
  rcases le_total 0 t with h|h
  · rw [line_nonneg _ _ h, line_nonneg _ _ (mul_nonneg ha h), smul_ray _ _ h]
  · rw [line_nonpos _ _ h, line_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos ha h),
      smul_ray _ _ (neg_nonneg.mpr h), mul_neg]

theorem isometry_line {r s: ρ} (h: r ≠ s): Isometry (line r s):= by
  apply Isometry.of_dist_eq
  intro x y
  rw [Real.dist_eq]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [line_nonneg _ _ hx, line_nonneg _ _ hy, dist_ray _ hx hy]
  · rw [line_nonneg _ _ hx, line_nonpos _ _ hy, dist_ray_ne h hx (by simpa using hy),
      abs_of_nonneg (by linarith)]
    ring
  · rw [line_nonpos _ _ hx, line_nonneg _ _ hy, dist_ray_ne h.symm (by simpa using hx) hy,
      abs_of_nonpos (by linarith)]
    ring
  · rw [line_nonpos _ _ hx, line_nonpos _ _ hy,
      dist_ray _ (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)]
    rw [show -x - -y = -(x-y) by ring, abs_neg]

theorem pair_line [Nontrivial ρ] (x y: Hub ρ) :
    ∃ r s: ρ, r ≠ s ∧ (∃ t, line r s t = x) ∧ ∃ t, line r s t = y:= by
  have hx (s: ρ): ∃ t, line x.dir s t = x:=
    ⟨x.radius, by rw [line_nonneg _ _ x.radius_nonneg, ray_radius]⟩
  by_cases h: x.dir = y.dir
  · obtain ⟨s,hs⟩ := exists_ne x.dir
    refine ⟨_,_,hs.symm,hx s,y.radius,?_⟩
    rw [line_nonneg _ _ y.radius_nonneg, h, ray_radius]
  refine ⟨_,_,h,hx _,-y.radius,?_⟩
  rw [line_neg, line_nonneg _ _ y.radius_nonneg, ray_radius]

end Hub

abbrev Ray:= Fin 3
abbrev Tripod:= Hub Ray

end OAI.NumberTheory.EllipticRank.Star
end
end

-- OAI.NumberTheory.RankCircuits.Collision.Dye.Bit
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision

open EC EC.Job.Radicand

lemma two_unit (p: Nat.Primes) (h: 2 < p.val): ‖(2: Cp p)‖ = 1:= by
  simpa using (cp_norm_nat_unit (p:= p) (x:= 2)).mpr (Nat.not_dvd_of_pos_of_lt (by decide) h)

namespace Sign

variable {E: Env} (J: Job E)
open Classical

def bit (σ: J.Gal): Bool:= decide (σ (root J) ≠ root J)

lemma action (σ: J.Gal) :
    σ (root J) = if bit J σ then -root J else root J:= by
  simp only [bit, decide_eq_true_eq, ne_eq, ite_not]
  split
  · assumption
  · exact (root_cases J σ).resolve_left ‹_›

lemma unique (σ: J.Gal) (b: Bool) :
    bit J σ = b ↔ σ (root J) = if b then -root J else root J:= by
  rw [action]

  have hn: root J ≠ -root J:= by rw [Ne, eq_neg_iff_add_eq_zero, ← two_mul]; exact mul_ne_zero (by norm_num) (root_ne J)
  cases b <;> cases bit J σ <;> simp [hn, hn.symm]

lemma mul (σ τ): bit J (σ * τ) = xor (bit J σ) (bit J τ):= by
  rw [unique, AlgEquiv.mul_apply, action J τ, apply_ite σ, map_neg, action J σ]
  cases bit J σ <;> cases bit J τ <;> simp

lemma one: bit J 1 = false:= by simp [bit]

lemma pow (σ: J.Gal) (n: ℕ): bit J (σ ^ n) = (bit J σ && n % 2 == 1):= by
  induction n with
  | zero => simp [one]
  | succ n ih =>
    rw [pow_succ, mul, ih]
    cases bit J σ
    · simp
    · rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod n 1 2,h]

lemma inertia (v: FinEmb J.K E.ell) (σ: J.Gal) (h: IsInertia v σ) :
    bit J σ = false:= by
  have h0:= root_unit J E.ell_rad v
  have hlt:= h _ h0.le
  rw [action] at hlt
  cases hb: bit J σ
  · rfl
  rw [hb, ite_eq_left rfl, map_neg, show -v (root J) - v (root J) = -(2*v (root J)) by ring, norm_neg, norm_mul, h0,
    two_unit _ (by have:= E.ell_large; omega), mul_one] at hlt
  exact (lt_irrefl _ hlt).elim

lemma frob [PlaceAPI] {p: Nat.Primes} (hp: p ∉ E.bad) (v: FinEmb J.K p) :
    bit J (frobeniusAt v) = E.flip p:=
  (unique ..).mpr (frob_root J hp (PlaceAPI.frobeniusAt_spec v))

end Sign
end OAI.NumberTheory.RankCircuits.Collision

end
end

-- OAI.NumberTheory.RankCircuits.EC.ArchMetric
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable (E: Model)

def archQ (P):= Real.log ‖E.T.gauge P P‖

lemma exp_archQ (P): Real.exp (E.archQ P) = ‖E.T.gauge P P‖ :=
  Real.exp_log (norm_pos_iff.mpr (E.T.gauge.ne_zero _ _))

lemma archQuad: Quadratic E.archQ:= by
  intro P Q
  rw [←Real.exp_eq_exp,Real.exp_add,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_add]
  simp only [exp_archQ, ← norm_mul, ← norm_pow]
  congr 1
  simp only [Bichar.add_left,Bichar.add_right,Bichar.sub_left,Bichar.sub_right]
  field_simp [E.T.gauge.ne_zero] <;> ring

def archD (P: Pt):= ‖E.T.sigma P.up‖ / Real.exp (E.archQ P)

lemma archMetric (z): ‖E.T.sigma z‖ = E.archD (pr z) * Real.exp (E.archQ (pr z)):= by
  rw [archD,div_mul_cancel₀ _ (Real.exp_pos _).ne']
  exact E.v_sigma_congr (.inf 1) (pr_up _).symm

lemma archD_nonneg (P): 0 ≤ E.archD P:= by unfold archD; positivity

lemma archD_eq_zero (P): E.archD P = 0 ↔ P = 0:= by simp [archD,pr_up]

lemma archFactor: ∃ f: Z → ℝ, Continuous f ∧ f 0 = 1 ∧ (∀ z, 0 ≤ f z) ∧
    ∀ z, E.archD (pr z) = ‖E.T.chart z‖ * f z:= by
  have hs: Continuous (dslope (theta E.T.tau) 0):= by
    rw [←continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨fun x _ ↦ (joint_theta _ _).slice.continuousAt.continuousWithinAt,
      (deriv_theta_zero _).differentiableAt⟩
  refine ⟨fun z ↦ ‖dslope (theta E.T.tau) 0 (E.T.coord z)‖ *
    Real.exp (-(Z.v z * (E.T.coord z).im) * Real.pi), ?_,?_,fun z ↦ by positivity, ?_⟩
  · have hc:= E.T.coord.continuous_of_finiteDimensional
    exact ((hs.comp hc).norm).mul (by fun_prop)
  · simp [(deriv_theta_zero _).deriv]
  intro z
  apply mul_right_cancel₀ (Real.exp_pos _).ne'
  rw [←E.archMetric z, Theta.sigma, E.exp_archQ, Theta.chart_def]
  have e: E.T.coord z * dslope (theta E.T.tau) 0 (E.T.coord z) = theta E.T.tau (E.T.coord z):= by
    simpa [theta_zero] using sub_smul_dslope (theta E.T.tau) 0 (E.T.coord z)
  rw [←e]
  change ‖_ * (Complex.exp _ * E.T.gauge _ _)‖ = _
  simp [Complex.norm_exp]
  ring

lemma archContinuous: Continuous E.archD:= by
  obtain ⟨f,c,-,-,e⟩ := E.archFactor
  rw [isQuotientMap_pr.continuous_iff]
  exact (E.T.chart.continuous.norm.mul c).congr (fun z ↦ (e z).symm)

private lemma bound_pos {α: Type*} [TopologicalSpace α] {s: Set α}
    {f: α → ℝ} (c: IsCompact s) (hf: Continuous f) (pos: ∀ x ∈ s, 0 < f x) :
    ∃ C: ℝ, 1 ≤ C ∧ ∀ x ∈ s, f x ∈ Set.Icc (1 / C) C:= by
  obtain ⟨A,a⟩ := c.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn
    (hf.continuousOn.inv₀ (fun x hx ↦ (pos x hx).ne'))
  simp only [Real.norm_eq_abs,Pi.inv_apply] at a b
  let C:= max 1 (max A B)
  have c1: 1 ≤ C:= le_max_left _ _
  have cp: 0 < C:= zero_lt_one.trans_le c1
  refine ⟨C,c1,fun x hx ↦ ?_⟩
  rw [Set.mem_Icc]
  have p:= pos x hx
  have ha: f x ≤ A:= by simpa only [abs_of_pos p] using a x hx
  have hb: (f x)⁻¹ ≤ B:= by simpa only [abs_of_pos (inv_pos.mpr p)] using b x hx
  have aC: A ≤ C:= (le_max_left A B).trans (le_max_right 1 _)
  have bC: B ≤ C:= (le_max_right A B).trans (le_max_right 1 _)
  have hbf: 1 ≤ C * f x:= by
    have t:= (div_le_iff₀ p).mp (show 1 / f x ≤ C from by
      simpa only [one_div] using hb.trans bC)
    simpa only [mul_comm] using t
  exact ⟨(div_le_iff₀ cp).mpr (by simpa only [mul_comm] using hbf),ha.trans aC⟩

lemma arch_compare: ∃ A: ℝ, 1 ≤ A ∧ ∀ P,
    E.archD P ≤ A * ‖P‖ ∧ ‖P‖ ≤ A * E.archD P:= by
  obtain ⟨f,c,z0,nn,e⟩ := E.archFactor
  obtain ⟨C,one,h⟩ := bound_pos (isCompact_closedBall (0: Z) (1/2)) c (by
    intro z hz
    apply (nn z).lt_of_ne
    intro eq
    have p:= (E.archD_eq_zero _).mp (by rw [e z, ←eq,mul_zero])
    have n:= norm_pr (z:= z) (by simpa using hz)
    rw [p,norm_zero,eq_comm,norm_eq_zero] at n
    exact zero_ne_one (eq.trans (by simp [n,z0])))
  let A:= ‖E.T.chart.toContinuousLinearMap‖
  let B:= ‖E.T.chart.symm.toContinuousLinearMap‖
  let D:= max 1 (max A B)
  have d1: 1 ≤ D:= le_max_left _ _
  have d0: 0 ≤ D:= zero_le_one.trans d1
  have c0: 0 < C:= zero_lt_one.trans_le one
  have hCD: 1 ≤ C*D:= by
    simpa only [one_mul] using mul_le_mul one d1 zero_le_one c0.le
  refine ⟨C*D,hCD,fun P ↦ ?_⟩
  obtain ⟨l,r⟩ := h P.up (by simpa [Pt.norm_up] using P.norm_le)
  have s:= e P.up; rw [pr_up] at s

  have a: ‖E.T.chart P.up‖ ≤ A * ‖P.up‖ :=
    E.T.chart.toContinuousLinearMap.le_opNorm _
  have b: ‖E.T.chart.symm (E.T.chart P.up)‖ ≤ B * ‖E.T.chart P.up‖ :=
    E.T.chart.symm.toContinuousLinearMap.le_opNorm _
  rw [ContinuousLinearEquiv.symm_apply_apply] at b
  rw [P.norm_up] at a b
  have aD: A ≤ D:= (le_max_left A B).trans (le_max_right 1 _)
  have bD: B ≤ D:= (le_max_right A B).trans (le_max_right 1 _)
  have af: ‖E.T.chart P.up‖ ≤ D * ‖P‖ :=
    a.trans (mul_le_mul_of_nonneg_right aD (norm_nonneg _))
  have bf: ‖P‖ ≤ D * ‖E.T.chart P.up‖ :=
    b.trans (mul_le_mul_of_nonneg_right bD (norm_nonneg _))
  have hcf: 1 ≤ C * f P.up:= by
    simpa only [mul_comm] using (div_le_iff₀ c0).mp l
  constructor
  · calc
      _ = ‖E.T.chart P.up‖ * f P.up:= s
      _ ≤ (D*‖P‖)*C:= mul_le_mul af r (nn _) (mul_nonneg d0 (norm_nonneg _))
      _ = _:= by ring
  · have hc: ‖E.T.chart P.up‖ ≤ C * E.archD P:= by
      rw [s]
      calc
        _ = ‖E.T.chart P.up‖ * 1:= by ring
        _ ≤ ‖E.T.chart P.up‖ * (C*f P.up):=
          mul_le_mul_of_nonneg_left hcf (norm_nonneg _)
        _ = _:= by ring
    calc
      _ ≤ D*‖E.T.chart P.up‖ := bf
      _ ≤ D*(C*E.archD P):= mul_le_mul_of_nonneg_left hc d0
      _ = _:= by ring

lemma arch_chord {P Q} (hp: P ≠ 0) (hq: Q ≠ 0) :
    E.archD (P+Q) * E.archD (P-Q) =
      E.archD P ^ 2 * E.archD Q ^ 2 * ‖E.T.x Q - E.T.x P‖ := by
  have a:= congrArg (fun x ↦ ‖x‖) (E.T.add_sigma' (u:= P.up) (v:= Q.up)
    (by simpa) (by simpa))
  simp only [norm_mul,norm_pow,E.archMetric,map_add,map_sub,pr_up] at a
  have he: Real.exp (E.archQ (P+Q)) * Real.exp (E.archQ (P-Q)) =
      Real.exp (E.archQ P)^2 * Real.exp (E.archQ Q)^2:= by
    rw [←Real.exp_add,E.archQuad P Q,two_mul,Real.exp_add,Real.exp_add]
    ring
  apply mul_right_cancel₀ (show Real.exp (E.archQ P)^2 *
      Real.exp (E.archQ Q)^2 ≠ 0 by positivity)
  calc
    _ = (E.archD (P+Q)*Real.exp (E.archQ (P+Q))) *
        (E.archD (P-Q)*Real.exp (E.archQ (P-Q))):= by rw [←he]; ring
    _ = (E.archD P*Real.exp (E.archQ P))^2 *
        (E.archD Q*Real.exp (E.archQ Q))^2 * ‖E.T.x Q - E.T.x P‖ := a
    _ = _:= by ring

lemma arch_x: ∃ C: ℝ, 1 ≤ C ∧ ∀ P, P ≠ 0 →
    E.archD P ^ 2 * max 1 ‖E.T.x P‖ ∈ Set.Icc (1/C) C:= by
  obtain ⟨Q,nq,x⟩ := E.T.x_surj 0
  let f P:= max (E.archD P ^ 2) (E.archD (P+Q) * E.archD (P-Q) / E.archD Q ^ 2)
  have c: Continuous f:= (E.archContinuous.pow _).max
    (((E.archContinuous.comp' (by fun_prop)).mul
      (E.archContinuous.comp' (by fun_prop))).div_const _)

  have pos {P} (ne: P ≠ 0): 0 < E.archD P:=
    lt_of_le_of_ne (E.archD_nonneg P) (Ne.symm ((E.archD_eq_zero _).not.mpr ne))
  obtain ⟨C,one,h⟩ := bound_pos isCompact_univ c (by
    intro P _
    rcases ne_or_eq P 0 with ne|rfl
    · exact (pow_pos (pos ne) 2).trans_le (le_max_left _ _)
    · unfold f; rw [zero_add,zero_sub]
      exact (div_pos (mul_pos (pos nq) (pos (neg_ne_zero.mpr nq))) (pow_pos (pos nq) 2)).trans_le
        (le_max_right _ _))
  refine ⟨C,one,fun P np ↦ ?_⟩
  have chord:= E.arch_chord np nq
  rw [x,zero_sub,norm_neg] at chord
  have hd: E.archD (P+Q)*E.archD (P-Q)/E.archD Q^2 =
      E.archD P^2*‖E.T.x P‖ := by
    rw [chord]
    field_simp [(pos nq).ne'] <;> ring
  have he: E.archD P^2 * max 1 ‖E.T.x P‖ = f P:= by
    change _ = max _ (E.archD (P+Q)*E.archD (P-Q)/E.archD Q^2)
    rw [hd]
    rcases le_total ‖E.T.x P‖ 1 with hx|hx
    · have hh: E.archD P^2 * ‖E.T.x P‖ ≤ E.archD P^2:= by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (E.archD P))
      rw [max_eq_left hx,max_eq_left hh,mul_one]
    · have hh: E.archD P^2 ≤ E.archD P^2 * ‖E.T.x P‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (E.archD P))
      rw [max_eq_right hx,max_eq_right hh]
  rw [he]
  exact h P (Set.mem_univ _)

lemma arch_transport (g: ℂ ≃+* ℂ): ∃ q: Pt → ℝ, Quadratic q ∧ ∀ z,
    (World.inf g).v (E.T.sigma z) = E.archD (E.auto g (pr z)) * Real.exp (q (pr z)):= by
  let d P:= E.archD (E.auto g P)
  have nz P: d P = 0 ↔ P = 0:= by simp [d,archD_eq_zero]
  let v:= (World.inf g).v
  let q (P: Pt):= Real.log (v (E.T.sigma P.up) / d P)
  have q0: q 0 = 0:= by simp [q]
  have eq (z): v (E.T.sigma z) = d (pr z) * Real.exp (q (pr z)):= by
    unfold q v; rw [E.v_sigma_congr _ (pr_up _)]
    by_cases h: pr z = 0
    · rw [(E.T.sigma_eq_zero z).mpr h,(nz _).mpr h,map_zero,zero_mul]
    · have dn: 0 < d (pr z):=
        lt_of_le_of_ne (E.archD_nonneg (E.auto g (pr z))) (Ne.symm ((nz _).not.mpr h))
      have vn: 0 < (World.inf g).v (E.T.sigma z):=
        (World.inf g).v.pos ((E.T.sigma_eq_zero z).not.mpr h)
      rw [Real.exp_log (div_pos vn dn),mul_div_cancel₀ _ dn.ne']

  have matchQ (x: E.Match g) :
      Real.exp (q (E.point x)) = ‖E.ratio x‖ * Real.exp (E.archQ (E.auto g (E.point x))):= by
    by_cases h: E.point x = 0
    · rw [h,q0,map_zero,E.archQuad.zero]
      have a:= congrArg (fun z ↦ ‖z‖) (E.ratio_sq h)
      simp only [norm_pow,norm_one] at a
      have h1: ‖E.ratio x‖ = 1:=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide: 2 ≠ 0)).mp a
      rw [h1,Real.exp_zero,one_mul]
    · have a:= eq (E.first x)
      unfold v at a
      rw [World.v_inf,E.sigma_ratio,norm_mul,E.archMetric,E.pr_second,E.pr_first] at a
      apply mul_left_cancel₀ ((nz _).not.mpr h)
      calc
        _ = ‖E.ratio x‖ * (E.archD (E.auto g (E.point x)) *
            Real.exp (E.archQ (E.auto g (E.point x)))):= a.symm
        _ = _:= by dsimp [d]; ring
  have quad (x y: E.Match g) :
      q (E.point x + E.point y) + q (E.point x - E.point y) =
        2*(q (E.point x) + q (E.point y)):= by
    have a:= congrArg (fun z ↦ ‖z‖) (E.ratio_parallelogram x y)
    simp only [norm_mul,norm_pow] at a
    have plus:= matchQ (x+y)
    rw [map_add,map_add] at plus
    have minus:= matchQ (x-y)
    rw [map_sub,map_sub] at minus
    have he: Real.exp (E.archQ (E.auto g (E.point x)+E.auto g (E.point y))) *
        Real.exp (E.archQ (E.auto g (E.point x)-E.auto g (E.point y))) =
        Real.exp (E.archQ (E.auto g (E.point x)))^2 *
          Real.exp (E.archQ (E.auto g (E.point y)))^2:= by
      rw [←Real.exp_add,E.archQuad (E.auto g (E.point x)) (E.auto g (E.point y)),
        two_mul,Real.exp_add,Real.exp_add]
      ring
    apply Real.exp_injective
    rw [Real.exp_add,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,
      plus,minus,matchQ x,matchQ y]
    calc
      _ = (‖E.ratio (x+y)‖ * ‖E.ratio (x-y)‖) *
          (Real.exp (E.archQ (E.auto g (E.point x)+E.auto g (E.point y))) *
           Real.exp (E.archQ (E.auto g (E.point x)-E.auto g (E.point y)))):= by ring
      _ = _:= by rw [a,he]; ring

  refine ⟨q,fun P Q ↦ ?_,eq⟩
  simpa only [←pr_first,first_transport,pr_up] using
    quad (E.transport g P.up) (E.transport g Q.up)

lemma arch_metric: ∃ C: ℝ, ∀ g, ∃ q d, E.MetricAt (.inf g) C q d:= by
  obtain ⟨A,a,c⟩ := E.arch_compare
  obtain ⟨B,b,x⟩ := E.arch_x
  refine ⟨max A B, fun g ↦ ?_⟩
  obtain ⟨q,quad,m⟩ := E.arch_transport g
  refine ⟨q,fun P ↦ E.archD (E.auto g P), a.trans (le_max_left ..),quad,m,?_,?_,?_,
    fun _ h ↦ h.elim⟩
  · exact fun P ↦ (c _).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (E.archD_nonneg _))
  · exact fun P ↦ (c _).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · intro P np
    obtain ⟨l,r⟩ := x (E.auto g P) (by simpa)
    rw [World.v_inf,←E.auto_x,Set.mem_Icc]
    exact ⟨(one_div_le_one_div_of_le (zero_lt_one.trans_le b) (le_max_right _ _)).trans l,
      r.trans (le_max_right _ _)⟩

end OAI.NumberTheory.RankCircuits.EC.Model
end
end

-- OAI.NumberTheory.RankCircuits.EC.Halo
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

variable (T: Theta) {n: ℕ}

def beam (x b z: Z): ℂ:=
  (T.psi (z+b) x / T.psi b x) / (T.sigma (z+b) / T.sigma b)

def halo (x: Grid n) (b y: Pt): ℂ:=
  T.beam x.up b.up (n • y.up)

end Theta

namespace Model

variable (E: Model) {g: ℂ ≃+* ℂ}

def flux (g): Bichar (E.Match g) ℂ where
  toFun z x:= E.polar g z x *
    (g (phase (E.first z) (E.first x)) / phase (E.second z) (E.second x))
  nz _ _:= by simp
  left x y z:= by simp only [map_add,Bichar.add_left,map_mul]; ring
  right x y z:= by simp only [map_add,Bichar.add_right,map_mul]; ring

lemma flux_def (z x: E.Match g) :
    E.flux g z x = E.cross z x *
      (g (phase (E.first z) (E.first x)) / phase (E.second z) (E.second x)):= rfl

lemma flux_period (z: E.Match g) {x} (hx: E.point x = 0) :
    E.flux g z x = 1:= by
  rw [flux_def,OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.cross_period E z hx,phase_swap,phase_swap (E.second x),map_inv₀]
  field_simp [phase.ne_zero, map_ne_zero_iff g] <;> ring

lemma psi_ratio (z x: E.Match g) :
    g (E.T.psi (E.first z) (E.first x)) =
      E.ratio z * E.ratio x * E.flux g z x * E.T.psi (E.second z) (E.second x):= by
  rw [Theta.psi,Theta.psi,map_mul,add_comm (E.first x),add_comm (E.second x),
    ←map_add,←map_add,sigma_ratio,flux_def,cross]
  field_simp [E.ratio_ne,phase.ne_zero] <;> ring

private lemma cancel
    (r s t u v a b c d: ℂ)
    (hr: r ≠ 0) (hs: s ≠ 0) (ht: t ≠ 0) (hv: v ≠ 0) :
    (r*s*(u*v)*a / (t*s*v*b)) / ((r*c) / (t*d)) =
      u * ((a/b)/(c/d)):= by
  rw [show r*s*(u*v)*a = (r*(s*v))*(u*a) by ring, mul_assoc t s,
    mul_div_mul_comm,mul_div_mul_right _ _ (mul_ne_zero hs hv),
    mul_div_mul_comm r c,mul_div_mul_left _ _ (div_ne_zero hr ht)]
  ring

lemma beam_ratio (x b z: E.Match g) :
    g (E.T.beam (E.first x) (E.first b) (E.first z)) =
      E.flux g z x * E.T.beam (E.second x) (E.second b) (E.second z):= by
  simp only [Theta.beam,←map_add,map_div₀,psi_ratio,sigma_ratio,Bichar.add_left]
  exact cancel _ _ _ _ _ _ _ _ _ (E.ratio_ne _) (E.ratio_ne _) (E.ratio_ne _) (Bichar.ne_zero _ _ _)

variable {n: ℕ}

lemma auto_beam {x b y x' b' y': Z} (mem: pr x ∈ grid n)
    (hx: E.auto g (pr x) = pr x')
    (hb: E.auto g (pr b) = pr b')
    (hy: E.auto g (pr y) = pr y') :
    g (E.T.beam x b (n • y)) = E.T.beam x' b' (n • y'):= by
  let X: E.Match g:= ⟨(x,x'),hx⟩
  let B: E.Match g:= ⟨(b,b'),hb⟩
  let Y: E.Match g:= ⟨(y,y'),hy⟩
  have h:= E.beam_ratio X B (n • Y)
  rw [map_nsmul E.first,map_nsmul E.second,Bichar.nsmul_left,←Bichar.nsmul_right,
    E.flux_period _ (by rw [map_nsmul]; exact mem), one_mul] at h
  exact h

lemma auto_halo {x x': Grid n} (hx: E.auto g x = (x': Pt)) (b y) :
    g (E.T.halo x b y) = E.T.halo x' (E.auto g b) (E.auto g y):=
  E.auto_beam x.up_mem (by simpa) (by simp) (by simp)

end Model

namespace Theta

variable (T: Theta)

lemma beam_label_shift {l} (hl: pr l = 0) (x b z) :
    T.beam x b (z+l) = phase l x ^ 2 * T.beam x b z:= by
  unfold beam
  rw [add_comm z l,add_assoc,T.psi_period_left hl,T.sigma_period hl]
  field_simp [mult_ne] <;> ring

lemma beam_base_shift {l} (hl: pr l = 0) (x b z) :
    T.beam x (l+b) z = T.beam x b z:= by
  unfold beam
  rw [add_left_comm z l,T.psi_period_left hl,T.psi_period_left hl,
    T.sigma_period hl,T.sigma_period hl]
  rw [mul_div_mul_right _ _ (pow_ne_zero _ (Bichar.ne_zero _ _ _)),mul_div_mul_comm,
    mul_div_mul_comm (mult _ _) (T.sigma _),
    mul_div_mul_left _ _ (div_ne_zero (mult_ne _ _) (mult_ne _ _))]

lemma beam_x_shift {l} (hl: pr l = 0) (x b z) :
    T.beam (l+x) b z = T.beam x b z:= by
  unfold beam
  rw [T.psi_period hl,T.psi_period hl,mul_div_mul_left _ _ (mult_ne _ _)]

variable {n: ℕ}

lemma halo_eq {x: Grid n} {u: Z} (hx: pr u = x.val) (b y: Z) :
    T.halo x (pr b) (pr y) = T.beam u b (n • y):= by
  let l:= (pr y).up - y
  have hl: pr l = 0:= by simp [l]
  unfold halo
  rw [← sub_add_cancel x.up u, T.beam_x_shift (by simp [hx]),
    ← sub_add_cancel (pr b).up b, T.beam_base_shift (by simp),
    show (pr y).up = y+l by simp [l], smul_add, T.beam_label_shift (by simp [hl]),
    phase.nsmul_left, ← phase.nsmul_right, phase_sq_period hl (by rw [map_nsmul,hx]; exact x.prop),
    one_mul]

lemma halo_add_grid (x: Grid n) (b y) (t: Grid n) :
    T.halo x b (y+t.val) = Grid.chi n x t * T.halo x b y:= by
  obtain ⟨b,rfl⟩ := pr_surjective b
  obtain ⟨y,rfl⟩ := pr_surjective y
  rw [←t.pr_up, ← map_add, T.halo_eq x.pr_up, T.halo_eq x.pr_up,
    smul_add, T.beam_label_shift (by rw [map_nsmul,t.pr_up]; exact t.prop),
    Grid.chi_def, phase.nsmul_left, pow_mul]

lemma halo_zero (x: Grid n) {b} (hb: b ≠ 0) (hx: x.val + b ≠ 0) :
    T.halo x b 0 = 1:= by
  obtain ⟨b,rfl⟩ := pr_surjective b
  rw [←map_zero pr,T.halo_eq x.pr_up,smul_zero,beam,zero_add,
    div_self (by simpa),div_self (by simpa),div_one]

lemma zero_halo {b y} (hb: b ≠ 0) (hy: n • y + b ≠ 0) :
    T.halo (0: Grid n) b y = 1:= by
  obtain ⟨b,rfl⟩ := pr_surjective b
  obtain ⟨y,rfl⟩ := pr_surjective y
  rw [T.halo_eq (u:=0) (by simp),beam,psi_zero_right,psi_zero_right,
    div_self (div_ne_zero (by simpa) (by simpa))]

lemma beam_swap (x b z) :
    T.beam x b z = T.beam z b x * phase z x ^ 2:= by
  simp only [beam,psi,Bichar.add_left]
  rw [add_left_comm x z,phase_swap x z]
  field_simp [phase.ne_zero] <;> ring

def ray (n: ℕ) (x b y: Z): ℂ:=
  T.psi (x+b) (n • y) / (T.sigma (x+b) / T.sigma b) * phase (-(n • x)) y ^ 2

lemma halo_ray {x: Grid n} {u: Z} (hx: pr u = x.val) (b y: Z) :
    T.halo x (pr b) (pr y) = T.ray n u b y / T.psi b (n • y):= by
  rw [T.halo_eq hx,beam_swap,beam,ray,phase_swap (n • y) u,phase.neg_left,
    phase.nsmul_left,phase.nsmul_right]
  ring

lemma ray_sec {x} (hx: pr x ∈ grid n) (b) :
    T.Sec ((n:ℤ)^2) (n • b) (T.ray n x b):= by
  have e: pr (-(n • x)) = 0:= by rw [map_neg,map_nsmul, mem_grid.mp hx, neg_zero]
  exact ((((T.sec_psi _).pull_nat n).div_const _).mul (T.sec_phase_sq e)).adjust
    (by simp) (by rw [smul_add]; abel)

end Theta
end OAI.NumberTheory.RankCircuits.EC
end
end

-- OAI.NumberTheory.RankCircuits.EC.Rational
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {p: Nat.Primes}

lemma rational_fixed {z: ℂ} (hz: ∀ g: Aut.G, g z = z) :
    ∃ q: ℚ, (q: ℂ) = z:=
  exists_of_fixed (algebraMap ℚ ℂ) (fun g _ => hz g)

lemma v_den (e: ℂ ≃+* Cp p) (q: ℚ) :
    (World.fin e).v q.den * max 1 ((World.fin e).v q) = 1:= by
  obtain ⟨a,b,h⟩ := q.isCoprime_num_den
  have k: (a:ℂ) * q.num + b * q.den = 1:= by exact_mod_cast h
  have k': (q:ℂ) * q.den = q.num:= by exact_mod_cast q.mul_den_eq_num
  let v:= (World.fin e).v
  change v (q.den:ℂ) * max 1 (v (q:ℂ)) = 1
  have vi (z: ℤ): v (z:ℂ) ≤ 1:= by
    change (World.fin e).v (z:ℂ) ≤ 1
    rw [World.v_int_fin]
    exact IsUltrametricDist.norm_intCast_le_one _ z
  have hn:= vi q.num
  have hd: v (q.den:ℂ) ≤ 1:= by
    change (World.fin e).v (q.den:ℂ) ≤ 1
    rw [World.v_nat_fin]
    exact IsUltrametricDist.norm_natCast_le_one _ q.den
  have hm: v (q:ℂ) * v (q.den:ℂ) = v (q.num:ℂ):= by
    have h:= congrArg v k'
    rw [map_mul] at h
    exact h
  have hmax: max (v (q.num:ℂ)) (v (q.den:ℂ)) = 1:= by
    apply le_antisymm (max_le hn hd)
    calc
      1 = v ((a:ℂ)*q.num + b*q.den):= by rw [k,map_one]
      _ ≤ max (v ((a:ℂ)*q.num)) (v ((b:ℂ)*q.den)):= by
        simpa only [World.loss_fin,one_mul] using
          (World.fin e).v_add ((a:ℂ)*q.num) ((b:ℂ)*q.den)
      _ = max (v (a:ℂ)*v (q.num:ℂ)) (v (b:ℂ)*v (q.den:ℂ)):= by rw [map_mul,map_mul]
      _ ≤ _:= max_le_max
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (vi a) (v.nonneg (q.num:ℂ)))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (vi b) (v.nonneg (q.den:ℂ)))
  rcases le_total (v (q:ℂ)) 1 with hq|hq
  · rw [max_eq_left hq,mul_one]
    have hND: v (q.num:ℂ) ≤ v (q.den:ℂ):= by
      rw [←hm]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (v.nonneg (q.den:ℂ))
    simpa only [max_eq_right hND] using hmax
  · rw [max_eq_right hq,mul_comm,hm]
    have hDN: v (q.den:ℂ) ≤ v (q.num:ℂ):= by
      rw [←hm]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (v.nonneg (q.den:ℂ))
    simpa only [max_eq_left hDN] using hmax

def boundedRats (C: ℝ): Set ℂ:=
  {z | (∀ g: Aut.G, g z = z) ∧
    (∀ p: Nat.Primes, ∀ e: ℂ ≃+* Cp p, (World.fin e).v z ≤ 1) ∧
    (World.inf 1).v z ≤ C}

lemma nonempty_ringEquiv_Cp (p: Nat.Primes): Nonempty (ℂ ≃+* Cp p):= inferInstance

lemma finite_boundedRats (C): (boundedRats C).Finite:= by
  obtain ⟨n,hn⟩ := exists_int_gt C
  refine ((Set.finite_Icc (-n) n).image Int.cast).subset ?_
  rintro z ⟨fixed,pad,arch⟩
  obtain ⟨q,rfl⟩ := rational_fixed fixed
  have d: q.den = 1:= by
    by_contra ne
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨e⟩ := nonempty_ringEquiv_Cp ⟨p,hp⟩
    have h:= v_den e q
    erw [max_eq_left (pad _ e),mul_one,World.v_nat_unit] at h
    exact h dvd
  have m: (q.num: ℂ) = q:= by exact_mod_cast (q.den_eq_one_iff.mp d)
  refine ⟨q.num, ?_, m⟩
  rw [← m,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.inf_int] at arch
  exact abs_le.mp (by exact_mod_cast arch.trans hn.le)

namespace Model

def Rational (E: Model) (P: Pt): Prop:=
  ∀ g, E.auto g P = P

namespace Rational
variable {E: Model} {P: Pt}

lemma nsmul (h: E.Rational P) (n: ℕ): E.Rational (n • P):=
  fun g => by rw [map_nsmul,h]

lemma coords (h: E.Rational P) :
    ∃ x y: ℚ, (x:ℂ) = E.T.x P ∧ (y:ℂ) = E.T.y P:= by
  obtain ⟨x,hx⟩ := rational_fixed (z:=E.T.x P) (fun _ => by rw [← E.auto_x,h])
  obtain ⟨y,hy⟩ := rational_fixed (z:=E.T.y P) (fun _ => by rw [← E.auto_y,h])
  exact ⟨x,y,hx,hy⟩

lemma denominator (h: E.Rational P) (ne: P ≠ 0) :
    ∃ d: ℂ, d ≠ 0 ∧ (∀ g: Aut.G, g d = d) ∧
      ∀ p: Nat.Primes, ∀ e: ℂ ≃+* Cp p, (World.fin e).v d = E.rho (.fin e) P:= by
  obtain ⟨x,y,hx,hy⟩ := h.coords
  refine ⟨(y.den: ℂ) / x.den, by simp, by simp, ?_⟩
  intro p e
  have a:= v_den e x
  have b:= v_den e y
  rw [hx] at a
  rw [hy] at b
  have hxpos: 0 < max 1 ((World.fin e).v (E.T.x P)):=
    zero_lt_one.trans_le (le_max_left _ _)
  have hypos: 0 < max 1 ((World.fin e).v (E.T.y P)):=
    zero_lt_one.trans_le (le_max_left _ _)
  have ha:= mul_right_cancel₀ hxpos.ne' (a.trans (E.rho_x (.fin e) ne).symm)
  have hb:= mul_right_cancel₀ hypos.ne' (b.trans (E.rho_y (.fin e) ne).symm)
  rw [map_div₀,hb,ha]
  have rpos:= E.rho_pos (.fin e) ne
  field_simp [rpos.ne'] <;> ring

lemma rho_lt (h: E.Rational P) {e: ℂ ≃+* Cp p}
    (he: E.rho (.fin e) P < 1) (f: ℂ ≃+* Cp p): E.rho (.fin f) P < 1:= by
  obtain ⟨x,_,hx,_⟩ := h.coords
  refine (E.rho_le_one ..).lt_of_ne ?_
  have hh:= he.ne
  rw [Ne, OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_eq_one, ← hx, World.v_rat_fin] at hh ⊢
  exact hh

lemma disk (h: E.Rational P) (p: Nat.Primes) :
    ∃ n: ℕ, 0 < n ∧ ∀ e: ℂ ≃+* Cp p, E.rho (.fin e) (n • P) < 1:= by
  obtain ⟨e⟩ := nonempty_ringEquiv_Cp p
  let Q (n: ℕ):= (n+1) • P
  by_cases H: ∃ n, E.rho (.fin e) (Q n) < 1
  · obtain ⟨n,hn⟩ := H
    exact ⟨n+1,n.succ_pos,(h.nsmul _).rho_lt hn⟩
  have unit (n): E.rho (.fin e) (Q n) = 1:=
    (E.rho_le_one ..).antisymm (not_lt.mp fun lt => H ⟨_,lt⟩)
  have rat (n): E.Rational (Q n):= h.nsmul _
  choose x y hx hy using fun n => (rat n).coords
  let z n: ℚ_[p.val] × ℚ_[p.val]:= (x n, y n)
  have bd (n): z n ∈ Metric.closedBall 0 1:= by
    have k:= (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E) _ (unit n)
    rw [← hx,← hy,World.v_rat_fin,World.v_rat_fin] at k
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le k.1 k.2
  have pos: 0 < Real.sqrt ((World.fin e).v (discriminant E.a E.b)):=
    Real.sqrt_pos.mpr ((World.fin e).v.pos (by exact_mod_cast E.disc_ne))
  obtain ⟨_,_,f,hf,hz⟩ := (isCompact_closedBall ..).tendsto_subseq bd
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq _ pos
  obtain ⟨m,n,mn,d⟩ : ∃ m n, m < n ∧ dist (z n) (z m) <
      Real.sqrt ((World.fin e).v (discriminant E.a E.b)):=
    ⟨_,_,hf (Nat.lt_succ_self k),hk _ (Nat.le_succ _) _ le_rfl⟩
  have lo:= (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_lower E) _ (unit n) (unit m)
  rw [← hx,← hx,← hy,← hy,← Rat.cast_sub,← Rat.cast_sub,
    World.v_rat_fin,World.v_rat_fin,Rat.cast_sub,Rat.cast_sub] at lo
  rw [dist_eq_norm,Prod.norm_def] at d
  have lt:= lo.trans_lt d
  refine ⟨(n+1)-(m+1), by omega, (h.nsmul _).rho_lt (e:=e) ?_⟩
  rw [sub_nsmul _ (by omega), ← sub_eq_add_neg]
  exact (mul_lt_iff_lt_one_right pos).mp lt

end Rational
end Model
end OAI.NumberTheory.RankCircuits.EC
end
end

-- OAI.NumberTheory.RankCircuits.EC.Sampling
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E: Geo) (w: World)

section

variable {ι: Type*} [Fintype ι] {L: ℝ}

lemma avoidance (X: ι → Pt) (hL: 1 ≤ L)
    (sep: ∀ i j, i ≠ j → 1 ≤ E.rho w (X i - X j) * L)
    {κ: Type*} [Fintype κ] (P: κ → Pt) (n: Fintype.card κ < Fintype.card ι) :
    ∃ i, ∀ k, 1 ≤ E.delta w (X i - P k) * (E.slack w ^ 2 * L):= by
  by_contra! h
  choose k hk using h
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt k n
  have hi:= hk i; rw [eq] at hi
  have s:= sep i j ne
  rw [show X i - X j = (X i - P (k j)) - (X j - P (k j)) by abel] at s
  let A:= X i - P (k j)
  let B:= X j - P (k j)
  have z:= zero_le_one.trans (E.one_le_slack w)
  have a (Y: Pt) (b: E.delta w Y * (E.slack w ^ 2 * L) < 1) :
      E.slack w * E.rho w Y * L < 1:= by
    refine lt_of_le_of_lt ?_ b
    calc
      _ ≤ E.slack w * (E.slack w * E.delta w Y) * L:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (E.delta_compare w Y).2 z)
          (zero_le_one.trans hL)
      _ = _:= by ring
  have u:= (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_sub_rules E.toModel w A B).1
  have v:= s.trans (mul_le_mul_of_nonneg_right (u.trans
    (mul_le_mul_of_nonneg_right (E.slack_basic w).2
      ((E.rho_nonneg w A).trans (le_max_left _ _)))) (zero_le_one.trans hL))
  rcases max_choice (E.rho w A) (E.rho w B) with r|r
  · rw [r] at v; exact (a A hi).not_ge v
  · rw [r] at v; exact (a B (hk j)).not_ge v

variable {d: ℤ} {z: Z} {f: Z → ℂ}

lemma sample_bound (X: ι → Z) (hL: 1 ≤ L)
    (sep: ∀ i j, i ≠ j → 1 ≤ E.rho w (pr (X i) - pr (X j)) * L)

    (hf: E.T.Sec d z f) (hd: d.toNat < Fintype.card ι)
    {R} (h: ∀ i, w.v (f (X i)) / E.weight w d z (X i) ≤ R) (x) :
    let B:= R * (E.slack w ^ 3 * L)^d.toNat
    w.v (f x) / E.weight w d z x ≤ B ∧
      ∀ y, f y = 0 → w.v (f x) / E.weight w d z x ≤ B * E.rho w (pr x - pr y):= by
  obtain ⟨P,c,hc,e⟩ := E.cost_bound_factor w hf
  obtain ⟨i,hi⟩ := E.avoidance w _ hL sep P (by simpa)
  let M:= E.slack w ^ 3 * L
  let fct u k:= E.delta w (pr u - P k)
  let H k:= fct (X i) k * M
  have z₀:= zero_le_one.trans (E.one_le_slack w)
  have m: 0 ≤ M:= mul_nonneg (pow_nonneg z₀ _) (zero_le_one.trans hL)
  have upper: c * ∏ k, H k ≤ R * M^d.toNat:= by
    have h':= h i; rw [e] at h'
    simpa [H,fct,Finset.prod_mul_distrib,←mul_assoc] using
      mul_le_mul_of_nonneg_right h' (pow_nonneg m d.toNat)
  have low (k): E.slack w ≤ H k:= by
    have a:= hi k
    unfold H fct M
    convert mul_le_mul_of_nonneg_left a z₀ using 1 <;> ring
  have prod (s: Finset (Fin d.toNat)): (∏ k ∈ s, fct x k) ≤ ∏ k ∈ s, H k:=
    Finset.prod_le_prod₀ (fun _ _ ↦ E.delta_nonneg ..) (fun k _ ↦ (E.delta_le ..).trans (low k))

  dsimp only
  rw [e]
  refine ⟨(mul_le_mul_of_nonneg_left (prod _) hc).trans upper,fun y hy ↦
    le_trans ?_ (mul_le_mul_of_nonneg_right upper (E.rho_nonneg ..))⟩
  rcases eq_or_ne c 0 with rfl|ne
  · simp
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have y0:= e y
  rw [hy,map_zero,zero_div] at y0
  obtain ⟨k,mem,hk⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp y0.symm).resolve_left ne)
  have eq:= sub_eq_zero.mp ((E.delta_eq_zero ..).mp hk)
  rw [eq, ← Finset.mul_prod_erase _ _ mem,← Finset.mul_prod_erase _ H mem,
    mul_right_comm (H k)]
  exact mul_le_mul ((E.delta_compare ..).1.trans
      (mul_le_mul_of_nonneg_right (low k) (E.rho_nonneg ..))) (prod _)
    (Finset.prod_nonneg fun _ _ ↦ E.delta_nonneg ..) (mul_nonneg (z₀.trans (low k)) (E.rho_nonneg ..))

end

variable {d: ℤ} {z: Z} {f: Z → ℂ}

lemma grid_sep [Mist.Ultra w.v] {n: ℕ} (hn: w.v (n:ℂ) = 1)
    (i j: Grid n) (ne: i ≠ j) :
    E.rho w ((i:Pt) - j) = 1:=
  E.rho_grid_unit w hn ((grid n).sub_mem i.property j.property)
    (sub_ne_zero.mpr (mt Subtype.ext ne))

lemma grid_max [Mist.Ultra w.v] (good: E.slack w = 1)
    {n: ℕ} (hn: w.v (n:ℂ) = 1)
    (hf: E.T.Sec d z f) (hd: d < (n^2: ℕ))
    {R} (h: ∀ i: Grid n, w.v (f i.up) ≤ R) (x) :
    w.v (f x) / E.weight w d z x ≤ R:= by
  have: NeZero n:= ⟨by rintro rfl; simp at hn⟩
  have b:= E.sample_bound w (fun i: Grid n ↦ i.up) le_rfl
    (fun i j ne ↦ by simp [E.grid_sep w hn i j ne])
    hf (by rw [Grid.card]; have: 0 < n^2:= pow_pos (NeZero.pos _) _; omega) (R:= R)
    (fun i ↦ by
      rw [E.weight_tors,div_one]
      · exact h i
      · rw [Grid.pr_up]; exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨n,NeZero.pos _,i.property⟩)
    x
  simpa [good] using b.1

lemma packing (n: ℕ) :
    ∃ k: ℕ, n < k^2 ∧ ∀ i j: Grid k, i ≠ j →
      1 ≤ E.rho w ((i:Pt)-j) * (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w) (n+1):= by
  cases w with
  | inf g =>
    refine ⟨n+1, by nlinarith, fun i j ne ↦ ?_⟩
    rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_inf,mul_comm,←Nat.cast_add_one]
    exact E.rho_grid _ (Nat.succ_pos _) ((grid _).sub_mem i.property j.property)
      (sub_ne_zero.mpr (mt Subtype.ext ne))
  | @fin p e =>
    obtain ⟨q,l,qpr⟩ := Nat.exists_infinite_primes (max (n+1) (p.val+1))
    have unit:= (World.v_nat_unit e q).mpr
      (mt (Nat.prime_dvd_prime_iff_eq p.prop qpr).mp (by omega))
    refine ⟨q,lt_of_lt_of_le (show n < q by omega) (by nlinarith),fun i j ne ↦ ?_⟩
    rw [E.grid_sep _ unit i j ne]; simp

lemma avoid_points {ι: Type*} [Fintype ι] (P: ι → Pt) :
    ∃ Q, ∀ i, 1 ≤ E.delta w (Q-P i) * (E.slack w ^ 2 * (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w) (Fintype.card ι + 1)):= by
  obtain ⟨k,l,h⟩ := E.packing w (Fintype.card ι)
  have: NeZero k:= ⟨by rintro rfl; simp at l⟩
  obtain ⟨i,b⟩ := E.avoidance w _ (by cases w <;> simp [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss]) h P (by rw [Grid.card]; exact l)
  exact ⟨_,b⟩

lemma vanish_bound (hf: E.T.Sec d z f) {R} (h: ∀ x, w.v (f x) / E.weight w d z x ≤ R)
    {y} (hy: f y = 0) (x) :
    w.v (f x) / E.weight w d z x ≤
      R * (E.slack w ^ 3 * (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w) (d.toNat + 1)) ^ d.toNat * E.rho w (pr x - pr y):= by
  obtain ⟨k,l,s⟩ := E.packing w d.toNat
  have: NeZero k:= ⟨by rintro rfl; simp at l⟩
  simp_rw [← Grid.pr_up] at s
  exact (E.sample_bound w _ (by cases w <;> simp [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss]) s hf (by rw [Grid.card]; exact l)
    (fun _ ↦ h _) x).2 y hy

section

variable [Mist.Ultra w.v] (good: E.slack w = 1)
include good

lemma pair_unit {ι: Type*} [Fintype ι] (P: ι → Pt) (z: Z) :
    ∃ a b, a+b=z ∧ E.delta w (pr a) = 1 ∧ E.delta w (pr b) = 1 ∧
      ∀ i, E.delta w (P i + pr a) = 1 ∧ E.delta w (P i + pr b) = 1:= by
  let P': Option ι → Pt:= (Option.elim · 0 P)
  let S: Option ι ⊕ Option ι → Pt:= Sum.elim (fun i ↦ -P' i) (fun i ↦ P' i + pr z)
  obtain ⟨Q,h⟩ := E.avoid_points w S
  obtain ⟨a,rfl⟩ := pr_surjective Q

  have u i: E.delta w (pr a - S i) = 1:= by
    apply le_antisymm ((E.delta_le w _).trans good.le)
    simpa only [good,one_pow,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_ultra,mul_one] using h i
  have v (i: Option ι) :
      E.delta w (P' i + pr a) = 1 ∧ E.delta w (P' i + pr (z-a)) = 1:= by
    rw [add_comm,← sub_neg_eq_add,map_sub,←add_sub_assoc]
    exact ⟨u (.inl i),by rw [←delta_neg,neg_sub]; exact u (.inr i)⟩
  obtain ⟨da,db⟩ := v none
  exact ⟨a,z-a,by abel,by simpa [P'] using da,by simpa [P'] using db,fun i ↦ v (some i)⟩

end

structure Flat (d: ℤ) (z: Z) (f: Z → ℂ): Prop where
  sec: E.T.Sec d z f
  bound: ∀ x, w.v (f x) / E.weight w d z x ≤ 1

def Fills {ι: Type*} (X: ι → Z) (d: ℤ) (z: Z): Prop:=
  ∃ f, E.Flat w d z f ∧ ∀ i, w.v (f (X i)) / E.weight w d z (X i) = 1

lemma fills_add {ι: Type*} (X: ι → Z) {d' z'}
    (h: E.Fills w X d z) (h': E.Fills w X d' z'): E.Fills w X (d+d') (z+z'):= by
  obtain ⟨f,h,a⟩ := h
  obtain ⟨g,k,b⟩ := h'

  refine ⟨_,⟨h.sec.mul k.sec,fun x => ?_⟩,fun i => ?_⟩
  · rw [map_mul,E.weight_add,← div_mul_div_comm]
    exact (mul_le_mul (h.bound x) (k.bound x)
      (div_nonneg (w.v.nonneg _) (E.weight_pos ..).le) zero_le_one).trans (one_mul _).le
  · rw [map_mul,E.weight_add,← div_mul_div_comm,a i,b i,one_mul]

lemma fills [Mist.Ultra w.v] (good: E.slack w = 1)
    {ι: Type*} [Fintype ι] (X: ι → Z) (hd: 2 ≤ d): E.Fills w X d z:= by
  have single (a) (s: E.delta w (pr a) = 1)
      (t: ∀ i, E.delta w (pr (X i) + pr a) = 1): E.Fills w X 1 a:= by
    have na: pr a ≠ 0:= fun h => one_ne_zero (s.symm.trans ((E.delta_eq_zero ..).mpr h))
    exact ⟨_,⟨(E.T.sec_psi a).div_const (E.T.sigma a),
      fun x ↦ by rw [E.cost_psi_ratio w na,s,div_one]; exact (E.delta_le ..).trans good.le⟩,
      fun i ↦ by rw [E.cost_psi_ratio w na, t i,s,div_one]⟩
  induction d,hd using Int.leInduction generalizing z with
  | base =>
    obtain ⟨a,b,rfl,da,db,p⟩ := E.pair_unit w good (fun i ↦ pr (X i)) z
    exact E.fills_add w X (single a da (fun i ↦ (p i).1)) (single b db (fun i ↦ (p i).2))
  | succ d hd ih =>
    obtain ⟨a,b,rfl,-,db,p⟩ := E.pair_unit w good (fun i ↦ pr (X i)) z
    exact E.fills_add w X ih (single b db (fun i ↦ (p i).2))

end OAI.NumberTheory.RankCircuits.EC.Geo
end
end

-- OAI.NumberTheory.RankCircuits.EC.Tune
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open AddSubgroup Aut

namespace Model
variable (E: Model) {g: Aut.G} {ι: Type*}

lemma ratio_fixed {b: ι → E.Match g}
    (h: ∀ i, E.ratio (b i) = 1)
    (h': ∀ i j, i ≠ j → E.ratio (b i + b j) = 1)
    {z} (hz: z ∈ AddSubgroup.closure (Set.range b)) :
    E.ratio z = 1:= by
  have hp: ∀ x ∈ AddSubgroup.closure (Set.range b),
      ∀ y ∈ AddSubgroup.closure (Set.range b), E.polar g x y = 1:= by
    intro x hx y hy
    induction hx,hy using closure_induction₂
    case mem x y hx hy =>
      rcases hx with ⟨i,rfl⟩
      rcases hy with ⟨j,rfl⟩
      by_cases e: i = j
      · rw [e,OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.polar_self,h,one_pow]
      simpa [OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.ratio_add,h] using h' i j e
    all_goals simp [Bichar.add_left,Bichar.add_right, Bichar.neg_left,Bichar.neg_right, *]
  induction hz using closure_induction with
  | mem _ hx => exact hx.elim fun i e => e ▸ h i
  | zero => simp
  | add _ _ hx hy ih jh => rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.ratio_add,hp _ hx _ hy,ih,jh]; simp
  | neg _ _ ih => rw [ratio_neg,ih]

lemma lead_fixed {b: ι → Z}
    (hp: ∀ i, E.auto g (pr (b i)) = pr (b i))
    (h: ∀ i, g (E.T.lead (b i)) = E.T.lead (b i))
    (h': ∀ i j, i ≠ j → g (E.T.lead (b i + b j)) = E.T.lead (b i + b j))
    {z} (hz: z ∈ AddSubgroup.closure (Set.range b)) :
    g (E.T.lead z) = E.T.lead z:= by
  let f (i): E.Match g:= ⟨(b i, b i),hp i⟩
  obtain ⟨x,hx,h₁,h₂⟩ : ∃ x ∈ AddSubgroup.closure (Set.range f),
      E.first x = z ∧ E.second x = z:= by
    induction hz using closure_induction with
    | mem _ hb =>
      obtain ⟨i,rfl⟩ := hb
      exact ⟨f i, subset_closure (Set.mem_range_self _),rfl,rfl⟩
    | zero => exact ⟨0,zero_mem _,by simp⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨x,hx,rfl,h₂⟩ := ih
      obtain ⟨y,hy,rfl,k₂⟩ := jh
      exact ⟨_,add_mem hx hy,by simp [h₂,k₂]⟩
    | neg _ _ ih =>
      obtain ⟨x,hx,rfl,h₂⟩ := ih
      exact ⟨_,neg_mem hx,by simp [h₂]⟩
  rw [← h₁, lead_ratio, E.ratio_fixed _ _ hx, one_mul, h₁,h₂]
  · exact fun i => (div_eq_one_iff_eq (E.T.lead_ne _)).mpr (h i)
  · exact fun i j e => (div_eq_one_iff_eq (by simp)).mpr (h' i j e)

end Model

lemma lead_sq_congr (T: Theta) {z w}
    (hz: pr (bar z) = 0) (h: pr z = pr w) :
    T.lead z ^ 2 = T.lead w ^ 2:= by
  have hp: pr (w-z) = 0:= by simp [h]
  have hb: phase (w-z) z ^ 2 = 1:= by
    simpa using phase_sq_period hp hz
  conv => rhs; rw [← sub_add_cancel w z, T.lead_period hp]
  rw [mult,mul_pow,mul_pow,eps_sq hp,hb,one_mul,one_mul]

namespace Base

structure Tune (E: Base) (ι: Type) where
  gen: ι → Z
  generates: AddSubgroup.closure (Set.range gen) = E.seed.comap pr
  bar_ok: ∀ z, pr z ∈ E.seed → pr (bar z) = 0
  fixed: ∀ (g: G) z, pr z ∈ E.seed → g (E.T.lead z) = E.T.lead z

variable (E: Base)

abbrev condN (n: ℕ):= n^2 * 2

inductive Deck (n: ℕ): ℂ → Prop where
  | root: Deck n E.root
  | unity (z: ℂ) (hz: z ^ condN n = 1): Deck n z
  | x (P: Pt) (hp: P ∈ E.level n): Deck n (E.T.x P)
  | y (P: Pt) (hp: P ∈ E.level n): Deck n (E.T.y P)
  | lead (z: Z) (hz: pr z ∈ E.level n): Deck n (E.T.lead z)

def field (n: ℕ):= Subfield.closure {z | E.Deck n z}
def Fix (n: ℕ):= fixes (E.field n)

variable {n: ℕ} {g: G}

lemma in_field {z: ℂ} (hz: E.Deck n z): z ∈ E.field n:=
  Subfield.subset_closure hz

lemma mem_Fix
    (root: g E.root = E.root)
    (unity: ∀ z: ℂ, z ^ condN n = 1 → g z = z)
    (point: ∀ P ∈ E.level n, E.auto g P = P)
    (lead: ∀ z, pr z ∈ E.level n → g (E.T.lead z) = E.T.lead z) :
    g ∈ E.Fix n:= by
  apply fixes_closure
  intro x hx
  cases hx with
  | root => exact root
  | unity _ h => exact unity _ h
  | x P h => rw [← E.auto_x, point _ h]
  | y P h => rw [← E.auto_y, point _ h]
  | lead z h => exact lead _ h

lemma of_Fix {z: ℂ} (hg: g ∈ E.Fix n) (hz: E.Deck n z): g z = z:=
  hg _ (E.in_field hz)

lemma fix_point (hg: g ∈ E.Fix n) {P} (hp: P ∈ E.level n) :
    E.auto g P = P:=
  (E.auto_congr (h:=1) (E.of_Fix hg (.x _ hp)) (E.of_Fix hg (.y _ hp))).trans
    (E.auto_one _)

lemma root_pm (g: G): g E.root = E.root ∨ g E.root = -E.root:= by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, E.root_sq, map_intCast]

namespace Tune

variable {E} {ι: Type} (T: Tune E ι)
include T

lemma phase_field {z w} (hz: pr z ∈ E.level n) (hw: pr w ∈ E.level n) :
    phase z w ∈ E.field n:= by
  apply E.in_field
  apply Deck.unity
  rw [condN,sq]
  apply phase_pow_one <;> rw [← map_nsmul] <;>
    apply T.bar_ok <;> rw [map_nsmul] <;> assumption

lemma ratio_pow (x: E.Match g) (hx: E.point x ∈ E.level n) :
    E.ratio x ^ condN n = 1:= by
  have hx': pr (E.first (n • x)) ∈ E.seed:= by
    rw [Model.pr_first,map_nsmul]
    exact hx
  rw [condN,pow_mul,← Model.ratio_nsmul,Model.ratio,T.fixed _ _ hx',div_pow]
  rw [lead_sq_congr _ (T.bar_ok _ hx')
    (show _ = pr (E.second (n • x)) by rw [← Model.match_eq, E.seed_fixed _ _ hx'])]
  simp

lemma diagonal_pow {z} (hz: pr z ∈ E.level n) (hg: E.auto g (pr z) = pr z) :
    (g (E.T.lead z) / E.T.lead z) ^ condN n = 1:=
  T.ratio_pow (g:=g) ⟨(z,z),hg⟩ hz

lemma match_in_field (x: E.Match g) (hx: E.point x ∈ E.level n) :
    g (E.T.lead (E.first x)) ∈ E.field n:= by
  rw [Model.lead_ratio]
  exact mul_mem (E.in_field (.unity _ (T.ratio_pow _ hx))) (E.in_field
    (.lead _ (by rw [Model.pr_second,E.auto_level]; exact hx)))

lemma stable (n: ℕ): Stable (E.field n):= by
  apply stable_closure
  intro g x hx
  cases hx with
  | root =>
    rcases E.root_pm g with e|e <;> rw [e]
    · exact E.in_field .root
    · exact (E.field n).neg_mem (E.in_field .root)
  | unity _ h => exact E.in_field (.unity _ (by rw [← map_pow, h, map_one]))
  | x P h => rw [← E.auto_x]; exact E.in_field (.x _ ((E.auto_level _).mpr h))
  | y P h => rw [← E.auto_y]; exact E.in_field (.y _ ((E.auto_level _).mpr h))
  | lead z h => exact T.match_in_field (E.transport g z) h

def gens (n: ℕ): ι → Z:= Z.frac n ∘ T.gen

variable [NeZero n]

lemma mem_closure {z} :
    z ∈ AddSubgroup.closure (Set.range (T.gens n)) ↔ pr z ∈ E.level n:= by
  rw [gens, Set.range_comp, ← AddMonoidHom.map_closure,T.generates, E.mem_level,
    ← map_nsmul]
  constructor
  · rintro ⟨w,h,rfl⟩
    rw [Z.nsmul_frac]
    exact h
  · exact fun h => ⟨_,h,Z.frac_nsmul _ _⟩

lemma gens_mem (i): pr (T.gens n i) ∈ E.level n:=
  T.mem_closure.mp (subset_closure (Set.mem_range_self _))

lemma fixes_level (h: ∀ i, E.auto g (pr (T.gens n i)) = pr (T.gens n i))
    (P) (hp: P ∈ E.level n): E.auto g P = P:= by
  obtain ⟨z,rfl⟩ := pr_surjective P
  rw [← T.mem_closure] at hp
  induction hp using closure_induction with
  | mem _ hx => exact hx.elim fun i e => e ▸ h i
  | zero => simp
  | add _ _ _ _ ih jh => simp [ih,jh]
  | neg _ _ ih => simp [ih]

end Tune
end Base
end OAI.NumberTheory.RankCircuits.EC
end
end

-- OAI.NumberTheory.RankCircuits.Pas.PondLayer
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Piece.Layer
open Growth
variable {G: Scale}

def bothSmall (s: G.R) (t u: (fixed ℝ)): Prop:= OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (t) (1) ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (u) (1)

instance (s: G.R) (t: (fixed ℝ)): Rule (Rule.Goal (R:= pinLE s) t) where
  Goal u x y:= x ≤ y ∨ (pinLE (s) (x) (y) ∧ bothSmall s t u)
  at_zero _:= Or.inl le_rfl
  up h:= by
    unfold bothSmall at h
    by_cases m: OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (t) (1)
    · exact Or.inr ⟨integral_ale (fun u => (h u).imp_right fun z => ⟨z.1,z.2.2⟩),m⟩
    · exact Or.inl (integral_le fun u => by (have wdH0:= m; have wdH1:= h u; first | ring | grind))

instance (s: G.R) (t: (fixed ℝ)): Rule (Rule.Goal (R:= pinEq s) t) where
  Goal u x y:= x = y ∨ (pinEq (s) (x) (y) ∧ bothSmall s t u)
  at_zero _:= Or.inl rfl
  up h:= by
    unfold bothSmall at h
    by_cases m: OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (t) (1)
    · exact Or.inr ⟨Rule.up (R:= pinEq s)
        (fun u => (h u).imp_right fun z => ⟨z.1,z.2.2⟩),m⟩
    · exact Or.inl (congrArg Piece.integral (Piece.ext fun u => by (have wdH0:= m; have wdH1:= h u; first | ring | grind)))

instance (t: (fixed ℝ)): Rule (Rule.Goal (G:= G) (R:= LE.le) t):=
  (inferInstance: Rule (G:= G) LE.le)

instance (t: (fixed ℝ)): Rule (Rule.Goal (G:= G) (R:= Eq) t):=
  (inferInstance: Rule (G:= G) Eq)

end OAI.NumberTheory.RankCircuits.NSA.Piece.Layer

namespace OAI.NumberTheory.RankCircuits

end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.EllipticRank.Low.Auto
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open OAI.NumberTheory.RankCircuits.Square

namespace Tune
end Tune
namespace Portal
namespace Matches
end Matches
namespace Maps
end Maps
end Portal
namespace Render
end Render

namespace Rules

variable {G L: Scale} {kx: Sig G} {ky: Sig L} {C: HX G kx} {D: HX L ky}
variable {X Y Z: C.Obj} {x y z: D.Obj}
variable {t: Tune G L}

variable {a: Portal t X x} {b: Portal t Y y} {c: Portal t Z z}
variable {F: (HX.Hom X Y)} {f: (HX.Hom x y)} {U U': X.Sub} {u u': x.Sub}
variable {V: Y.Sub} {v: y.Sub}

set_option synthInstance.maxSize 2048 in
theorem and {A B P Q} (h: Sends t A P) (k: Sends t B Q) :
    Sends t (A ∧ B) (P ∧ Q):= fun p => ⟨h p.1,k p.2⟩

set_option synthInstance.maxSize 2048 in
theorem sub_eq (h: a.Matches U u) (k: a.Matches U' u') :
    Sends t (U = U') (u = u'):= h.eq k
set_option synthInstance.maxSize 2048 in
theorem sub_le (h: a.Matches U u) (k: a.Matches U' u') :
    Sends t (U ≤ U') (u ≤ u'):= h.le k

set_option synthInstance.maxSize 2048 in
theorem map_eq {H g} (h: a.Maps b F f) (k: a.Maps b H g) :
    Sends t (F = H) (f = g):= h.eq k

set_option synthInstance.maxSize 2048 in
theorem span_eq {A B m n} (h: t.Span A m) (k: t.Span B n) :
    Sends t (A = B) (m = n):= h.eq k
set_option synthInstance.maxSize 2048 in
theorem span_le {A B m n} (h: t.Span A m) (k: t.Span B n) :
    Sends t (A ≤ B) (m ≤ n):= h.le k

set_option synthInstance.maxSize 2048 in
theorem mono (h: a.Maps b F f): Sends t F.Injective f.Injective:= h.mono
set_option synthInstance.maxSize 2048 in
theorem epi (h: a.Maps b F f): Sends t F.Surjective f.Surjective:= h.epi
set_option synthInstance.maxSize 2048 in
theorem bij (h: a.Maps b F f): Sends t F.Bijective f.Bijective:= h.bij

set_option synthInstance.maxSize 2048 in
theorem mounts {W w} {d: Portal t W w}
    {H: (HX.Hom Z W)} {g: (HX.Hom z w)}
    {P: (HX.Hom U.obj Z)} {p: (HX.Hom u.obj z)}
    {Q: (HX.Hom V.obj W)} {q: (HX.Hom v.obj w)}
    (hU: a.Matches U u) (hV: b.Matches V v)
    (h: a.Maps b F f) (k: c.Maps d H g)
    (l: hU.obj.Maps c P p) (r: hV.obj.Maps d Q q) :
    Sends t (Mounts F H P Q) (Mounts f g p q):= by
  rintro ⟨s,e⟩
  exact ⟨(h.image hU).le hV s,
    (r.comp (h.subMap hU hV s _)).eq (k.comp l) e⟩

set_option synthInstance.maxSize 2048 in
theorem free [C.Rolls] [D.Rolls] (h: a.Gentle) (k: a.Matches U u)
    {B s M m} (d: t.Fix B s) (n: t.Span M m) :
    Sends t (U.Free B M) (u.Free s m):=
  h.free k d n

end Rules

namespace Render

variable {z: Plates false} {r: Scope z.toParams} {b: KitParts r.drop}
variable (f: Render z r b)

set_option synthInstance.maxSize 2048 in
theorem unit_mul {A x} (h: f.tune.Fix A x) :
    f.tune.Span (z.unit * A) (b.out.unit * x):= by
  unfold Tune.Span
  rw [← f.unit, mul_comm _ A, mul_div_cancel_right₀ _ f.tune.pos.ne', f.one, one_mul]
  exact h

set_option synthInstance.maxSize 2048 in
theorem fix_B: f.tune.Fix z.B b.out.B:= by
  refine f.tune.fix_res ?_
  exact z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans r.bigger).le

set_option synthInstance.maxSize 2048 in
theorem middle (x p) {U u} (h: (f.V x).Matches U u) :
    (f.Vy x p).Matches (z.onMiddle p U) (b.out.onMiddle p u):= by
  exact (f.slice x p).image ((f.film x p).inc.preimage (f.double x p h))

end Render

end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.EllipticRank.Star.Grove
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

abbrev Grove:= ℕ →₀ Tripod

def On (U: Set ℕ) (x: Grove): Prop:= ∀ i, i ∉ U → x i = 0

theorem On.mono {U V: Set ℕ} {x: Grove} (h: On U x) (hUV: U ⊆ V): On V x:=
  fun i hi => h i (mt (@hUV i) hi)

theorem on_support (x: Grove): On (↑x.support) x:=
  fun _ hi => not_not.mp (mt Finsupp.mem_support_iff.mpr hi)

def sqGap (x y: Grove): ℝ:= ∑ᶠ i, dist (x i) (y i) ^ 2

theorem sqGap_eq {x y: Grove} {s: Finset ℕ} (hx: On ↑s x) (hy: On ↑s y) :
    sqGap x y = ∑ i ∈ s, dist (x i) (y i) ^ 2:= by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  by_contra hn
  apply hi
  simp [hx i hn, hy i hn]

theorem On.reindex {U: Set ℕ} {x: Grove} (h: On U x) (e: ℕ ↪ ℕ) :
    On (e '' U) (x.embDomain e):= by
  intro i hi
  by_cases g: i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := g
    have hj: j ∉ U:= fun q => hi ⟨_,q,rfl⟩
    simpa using h j hj
  · exact Finsupp.embDomain_of_notMem_range _ _ _ g

theorem sqGap_reindex (e: ℕ ↪ ℕ) (x y: Grove) :
    sqGap (x.embDomain e) (y.embDomain e) = sqGap x y:= by
  let s:= x.support ∪ y.support
  have hx: On (↑s) x:= (on_support x).mono fun i hi => Finset.mem_union_left _ hi
  have hy: On (↑s) y:= (on_support y).mono fun i hi => Finset.mem_union_right _ hi
  have hx': On (↑(s.map e)) (x.embDomain e):= by simpa using hx.reindex e
  have hy': On (↑(s.map e)) (y.embDomain e):= by simpa using hy.reindex e
  rw [sqGap_eq hx' hy', sqGap_eq hx hy, Finset.sum_map]; simp

theorem reindex_smul (e: ℕ ↪ ℕ) (t: ℝ) (x: Grove) :
    (t • x).embDomain e = t • x.embDomain e:= by
  apply Finsupp.ext
  intro i
  by_cases g: i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := g
    simp
  simp [Finsupp.embDomain_of_notMem_range _ _ _ g]

section
variable {ι: Type} [Fintype ι]

def plant (e: ι ↪ ℕ) (f: ι → Tripod): Grove:=
  (Finsupp.equivFunOnFinite.symm f).embDomain e

@[simp] theorem plant_apply (e: ι ↪ ℕ) (f: ι → Tripod) (i: ι) :
    plant e f (e i) = f i:= by simp [plant]

theorem on_plant (e: ι ↪ ℕ) (f: ι → Tripod) :
    On (Set.range e) (plant e f):=
  fun _ => Finsupp.embDomain_of_notMem_range _ _ _

theorem plant_eq_iff (e: ι ↪ ℕ) (f: ι → Tripod) (x: Grove) :
    plant e f = x ↔ On (Set.range e) x ∧ ∀ i, f i = x (e i):= by
  refine ⟨?_,fun ⟨h,g⟩ => ?_⟩
  · rintro rfl
    exact ⟨on_plant _ _, by simp⟩
  apply Finsupp.ext
  intro i
  by_cases hi: i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [plant_apply, g]
  rw [h i hi, on_plant _ _ i hi]

theorem sqGap_plant (e: ι ↪ ℕ) (f g: ι → Tripod) :
    sqGap (plant e f) (plant e g) = ∑ i, dist (f i) (g i) ^ 2:= by
  have h (f): On ↑(Finset.univ.map e) (plant e f):= by simpa using on_plant e f
  rw [sqGap_eq (h _) (h _), Finset.sum_map]
  simp

def chart (e: ι ↪ ℕ) (r s: ι → Ray) (x: EuclideanSpace ℝ ι): Grove:=
  plant e fun i => Hub.line (r i) (s i) (x i)

@[simp] theorem chart_apply (e: ι ↪ ℕ) (r s: ι → Ray) (x: EuclideanSpace ℝ ι) (i: ι) :
    chart e r s x (e i) = Hub.line (r i) (s i) (x i):= plant_apply ..

theorem on_chart (e: ι ↪ ℕ) (r s: ι → Ray) (x: EuclideanSpace ℝ ι) :
    On (Set.range e) (chart e r s x):= on_plant _ _

theorem pair_chart (e: ι ↪ ℕ) {x y: Grove} (hx: On (Set.range e) x)
    (hy: On (Set.range e) y) :
    ∃ r s: ι → Ray, (∀ i, r i ≠ s i) ∧
      (∃ v, chart e r s v = x) ∧ ∃ w, chart e r s w = y:= by
  choose r s h g k using fun i => Hub.pair_line (x (e i)) (y (e i))
  choose v hv using g
  choose w hw using k
  exact ⟨r, s, h, ⟨WithLp.toLp _ v, (plant_eq_iff ..).mpr ⟨hx,hv⟩⟩,
    WithLp.toLp _ w, (plant_eq_iff ..).mpr ⟨hy,hw⟩⟩

end

open scoped Classical

def overlay (x y: Grove): Grove:=
  Finsupp.zipWith (fun a b => if a = 0 then b else a) (by simp) x y

theorem overlay_left {x y: Grove} {i: ℕ} (h: y i = 0): overlay x y i = x i:= by
  change (if x i = 0 then y i else x i) = _
  split
  · exact h.trans (by symm; assumption)
  · rfl

theorem overlay_right {x y: Grove} {i: ℕ} (h: x i = 0): overlay x y i = y i:= ite_eq_left h

theorem zero_overlay (x: Grove): overlay 0 x = x:= Finsupp.ext fun _ => overlay_right rfl

theorem overlay_zero (x: Grove): overlay x 0 = x:= Finsupp.ext fun _ => overlay_left rfl

theorem on_overlay {x y: Grove} {U V: Set ℕ} (hx: On U x) (hy: On V y) :
    On (U ∪ V) (overlay x y):= by
  intro i hi
  simp only [Set.mem_union, not_or] at hi
  rw [overlay_left (hy i hi.2), hx i hi.1]

theorem smul_overlay {x y: Grove} {U V: Set ℕ}
    (hx: On U x) (hy: On V y) (h: Disjoint U V) (t: ℝ) :
    t • overlay x y = overlay (t • x) (t • y):= by
  apply Finsupp.ext
  intro i
  rw [Finsupp.smul_apply]
  by_cases hi: i ∈ U
  · have g:= hy i (Set.disjoint_left.mp h hi)
    rw [overlay_left g, overlay_left (y:= t • y) (i:= i) (by simp [g]), Finsupp.smul_apply]
  · have g:= hx i hi
    rw [overlay_right g, overlay_right (x:= t • x) (i:= i) (by simp [g]), Finsupp.smul_apply]

theorem sqGap_overlay {x x' y y': Grove} {U V: Set ℕ}
    (hx: On U x) (hx': On U x') (hy: On V y) (hy': On V y') (h: Disjoint U V) :
    sqGap (overlay x y) (overlay x' y') = sqGap x x' + sqGap y y':= by
  let s:= x.support ∪ x'.support ∪ (y.support ∪ y'.support)
  have hx₁: On ↑s x:= (on_support x).mono fun _ g =>
    Finset.mem_union_left _ (Finset.mem_union_left _ g)
  have hx₂: On ↑s x':= (on_support x').mono fun _ g =>
    Finset.mem_union_left _ (Finset.mem_union_right _ g)
  have hy₁: On ↑s y:= (on_support y).mono fun _ g =>
    Finset.mem_union_right _ (Finset.mem_union_left _ g)
  have hy₂: On ↑s y':= (on_support y').mono fun _ g =>
    Finset.mem_union_right _ (Finset.mem_union_right _ g)
  have h₁: On ↑s (overlay x y):= by simpa using on_overlay hx₁ hy₁
  have h₂: On ↑s (overlay x' y'):= by simpa using on_overlay hx₂ hy₂
  rw [sqGap_eq h₁ h₂, sqGap_eq hx₁ hx₂, sqGap_eq hy₁ hy₂, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi: i ∈ U
  · have g:= Set.disjoint_left.mp h hi
    rw [overlay_left (hy i g), overlay_left (hy' i g), hy i g, hy' i g]; simp
  · rw [overlay_right (hx i hi), overlay_right (hx' i hi), hx i hi, hx' i hi]; simp

end OAI.NumberTheory.EllipticRank.Star
end
end

-- OAI.NumberTheory.RankCircuits.Collision.Dye.Approx
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision.Sign

open Square EC EC.Job.Radicand
open Classical
variable {E: Env} (J: Job E) (p: Nat.Primes)

def value (σ: J.Gal): J.K:= if bit J σ then -1 else 1

private theorem close {x: Cp p} {d: ℝ} (hp: 2 < p.val) (h: ‖1-x^2‖ ≤ d) :
    ‖1-x‖ ≤ d ∨ ‖1-(-x)‖ ≤ d:= by
  rw [show 1-x^2 = (1-x)*(1-(-x)) by ring, norm_mul] at h
  have w:= IsUltrametricDist.norm_add_le_max (1-x) (1-(-x))
  rw [show 1-x+(1-(-x)) = 2 by ring, two_unit p hp, le_max_iff] at w
  rcases w with w|w
  · exact .inr ((le_mul_of_one_le_left (by positivity) w).trans h)
  · exact .inl ((le_mul_of_one_le_right (by positivity) w).trans h)

private theorem integral: IsIntegral ℤ (root J):= by
  have h: IsIntegral ℤ ((root J)^2):= by rw [root_sq]; exact isIntegral_intCast _
  exact IsIntegral.of_pow (by decide) h

private theorem size: house (root J) ≤ |(E.rad:ℝ)| + 1:= by
  refine house_le.mpr ⟨by positivity, fun σ => ?_⟩
  apply le_trans _ (Real.add_one_le_exp _)
  have e: ‖σ (root J)‖^2 = |(E.rad: ℝ)| := by
    rw [← norm_pow, ← map_pow, root_sq, map_intCast, Complex.norm_intCast]
  nlinarith [sq_nonneg (‖σ (root J)‖-1)]

def Letter (e: ℕ): Prop:=
  ∃ c: J.K, IsIntegral ℤ c ∧
    house c ≤ e * Real.log p.val + (|(E.rad:ℝ)| + 1) ∧
    ∃ f: FinEmb J.K p → Prop, ∀ (v: FinEmb J.K p) (σ: J.Gal),
      ‖v (σ (value J σ - if f v then -c else c))‖ ≤ ‖(p.val: Cp p)^e‖

private theorem letter (hp: 2 < p.val) (e: ℕ) {a: ℤ} (ha: 0 ≤ a)
    (hu: a < (p.val: ℤ)^e) (hd: (p.val: ℤ)^e ∣ a^2*E.rad-1) :
    Letter J p e:= by
  let c: J.K:= a * root J
  refine ⟨c, (isIntegral_intCast a).mul (integral J),
    (house_mul ..).trans (add_le_add ?_ (size J)), ?_⟩
  · have hp': 1 ≤ (p.val:ℝ):= by exact_mod_cast p.prop.one_lt.le
    refine house_le.mpr ⟨mul_nonneg (by positivity) (Real.log_nonneg hp'), fun σ => ?_⟩
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), map_intCast, Complex.norm_intCast,
      abs_of_nonneg (by exact_mod_cast ha)]
    exact_mod_cast hu.le

  · let d:= ‖(p.val: Cp p)^e‖
    let f:= fun v: FinEmb J.K p => ¬ ‖1-v c‖ ≤ d
    refine ⟨f, fun v σ => ?_⟩
    let: Decidable (f v):= Classical.propDecidable _
    have h: ‖1-v (if f v then -c else c)‖ ≤ d:= by
      split
      · rw [map_neg]
        refine (close p hp ?_).resolve_left ‹f v›
        rw [norm_sub_rev, ← map_pow, show c^2 = ((a^2*E.rad: ℤ): J.K) by
          unfold c; rw [mul_pow,root_sq]; push_cast; rfl, map_intCast,
          show ((a^2*E.rad: ℤ): Cp p) - 1 = ((a^2*E.rad-1: ℤ): Cp p) by simp]
        obtain ⟨r, hr⟩ := hd
        rw [hr]
        push_cast
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((cp_norm_int ..).le.trans (Padic.norm_int_le_one _))
      · exact not_not.mp ‹¬f v›
    have ec: σ c = if bit J σ then -c else c:= by
      unfold c
      rw [map_mul,map_intCast,action J σ]
      split <;> simp
    set b:= if f v then -c else c
    change ‖v (σ (value J σ - b))‖ ≤ _
    have eb: σ b = if bit J σ then -b else b:= by
      unfold b
      by_cases hv: f v <;> cases hb: bit J σ <;> simp [hv, ec, hb]
    rw [map_sub σ, eb, value]
    cases bit J σ
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), map_one, map_sub, map_one]; exact h
    · rw [ite_eq_left rfl, ite_eq_left rfl, map_neg, map_one,
        show -1 - -b = -(1-b) by ring, map_neg, norm_neg, map_sub, map_one]
      exact h

theorem exists_prime (E: Env): ∃ p: Nat.Primes, E.C < p.val ∧ ∀ J e, Letter (E:= E) J p e:= by
  obtain ⟨p,hp,h,hs⟩ := Newton.find E.rad E.rad_ne E.C
  refine ⟨⟨p,hp⟩, (le_max_left _ _).trans_lt h, fun J e => ?_⟩
  obtain ⟨a,ha,hu,hd⟩ := hs e
  exact letter J _ ((le_max_right _ _).trans_lt h) e ha hu hd

end OAI.NumberTheory.RankCircuits.Collision.Sign

end
end

-- OAI.NumberTheory.RankCircuits.Pas.PondView
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC}

namespace Arena.Obj
open HX.Obj
variable (V: C.View g) {X Y: V.carrier.Flag} {hx: X.Fits g} {hy: Y.Fits g}

theorem chordSq_project: (V.project X hx).d (V.project Y hy) ^ 2 = V.read (X.chordSq Y):= by
  rw [Pt.d_sq, ← Pt.pair_self, ← Pt.pair_self, pair_project, pair_project, pair_project, Flag.chordSq_eq]
  have xa:= V.small_pair hx hx
  have ya:= V.small_pair hy hy
  have z:= V.small_pair hx hy
  have add {a b} (l: V.Small a) (r: V.Small b): V.Small (a+b):= by
    unfold HX.Chart.Small HX.Chart.rel
    rw [add_div,Scale.R.val_add]
    exact l.add r
  rw [two_mul, two_mul, ← V.read_add z z, ← V.read_add xa ya, ← V.read_sub (add xa ya) (add z z)]

theorem pondSq_project :
    (V.project X hx).tail (V.project Y hy) 0 ^ 2 = V.read (X.pondSq Y):= by
  rw [Pt.tail, Pt.shift_zero, ← project_sup, chordSq_project, Flag.pondSq_eq]

end Arena.Obj

namespace HX.Chart
open HX.Obj
variable (V: C.Chart g) {X Y: V.carrier.Flag}

theorem small_chordSq (hx: X.Fits g) (hy: Y.Fits g): V.Small (X.chordSq Y):= by
  rw [Flag.chordSq_eq,two_mul]
  unfold Small rel
  rw [sub_div,add_div,add_div,Scale.R.val_sub,Scale.R.val_add,Scale.R.val_add]
  exact ((V.small_pair hx hx).add (V.small_pair hy hy)).sub
    ((V.small_pair hx hy).add (V.small_pair hx hy))

theorem small_pondSq (hx: X.Fits g) (hy: Y.Fits g): V.Small (X.pondSq Y):= by
  rw [Flag.pondSq_eq]
  exact V.small_chordSq (hx.sup hy) hy

end HX.Chart

namespace HX.Obj.Flag
open Piece.Layer
variable {V W: C.Obj} {X: V.Flag} {Y: W.Flag}

theorem Fits.stain_eq_zero (hx: X.Fits g) (hy: Y.Fits g) {s: G.R} {t u}
    (far: ¬ bothSmall s t u)
    (m: OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (g.v) (1):= by (first | ring | grind))
    {f: (OAI.NumberTheory.RankCircuits.HX.Hom V W)}: X.stain f Y t u = 0:= by
  obtain ⟨a,ma,x⟩ := hx
  obtain ⟨b,mb,y⟩ := hy
  unfold bothSmall at far
  by_contra z
  obtain ⟨p,q,r⟩ := X.stain_support f Y x y z
  have ht: g.Mod t:= (ma.add mb).of_between p.le (by linarith)
  have hu: g.Mod u:= by
    rcases le_total 0 u with v|v
    · exact ma.of_between v ((le_add_of_nonneg_right p.le).trans q)
    · have k:= mb.of_between (neg_nonneg.mpr v) (neg_le.mpr r.le)
      simpa only [neg_neg] using k.neg
  exact far ⟨Grow.change ht m,Grow.change hu m⟩

variable {κD: HX.Sig G} {D: HX G κD} {V' W': D.Obj} {X': V'.Flag} {Y': W'.Flag}
  {s c: G.R} {f: (OAI.NumberTheory.RankCircuits.HX.Hom V W)} {f': (OAI.NumberTheory.RankCircuits.HX.Hom V' W')}

theorem bleed_nonneg_stain (X: V.Flag) (f: (OAI.NumberTheory.RankCircuits.HX.Hom V W)) (Y: W.Flag) (t u) :
    0 ≤ X.stain f Y t u:= by
  unfold stain
  split
  · exact mul_nonneg (by norm_num) (Sub.leak_nonneg ..)
  · exact le_rfl

set_option maxHeartbeats 600000 in
theorem Fits.bleed_ale (hx: X.Fits g) (hy: Y.Fits g) (p: 0 ≤ c)
    (h: ∀ t u, u < t → pinLE (s) ((f.image (X.cut t)).leak (Y.cut u)) (
          c * (f'.image (X'.cut t)).leak (Y'.cut u)))
    (m: OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (g.v) (1):= by (first | ring | grind)) :
    pinLE (s) (X.bleed f Y) (c * X'.bleed f' Y'):= by
  unfold bleed
  rw [← Piece.integral_smul]
  apply Piece.Layer.both
  intro t
  rw [Piece.smul_val,pond_val,pond_val,← Piece.integral_smul]
  apply Piece.Layer.both
  intro u
  rw [Piece.smul_val,stainRow_val,stainRow_val]
  dsimp only [Rule.Goal]
  by_cases z: bothSmall s t u
  · right; refine ⟨?_,z⟩
    unfold stain
    split
    · rename_i e
      have a:= h (u+t) u (lt_add_of_pos_right _ e)
      rw [mul_left_comm c 2,two_mul,two_mul]
      exact AlmostLE.add a a
    · rw [mul_zero]; exact AlmostLE.refl _
  · left; rw [hx.stain_eq_zero hy z m]; exact mul_nonneg p (bleed_nonneg_stain ..)

theorem Fits.pondSq_ale {Y: V.Flag} {Y': V'.Flag}
    (hx: X.Fits g) (hy: Y.Fits g) (p: 0 ≤ c)
    (h: ∀ t u, u < t → pinLE (s) ((X.cut t).leak (Y.cut u)) (c * (X'.cut t).leak (Y'.cut u)))
    (m: OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (g.v) (1):= by (first | ring | grind)) :
    pinLE (s) (X.pondSq Y) (c * X'.pondSq Y'):= by
  refine hx.bleed_ale hy p (fun t u e => ?_) m
  have e₁: (Hom.id V).image (X.cut t) = X.cut t:= by apply Sub.ext; intro; simp [Hom.mem_image]
  have e₂: (Hom.id V').image (X'.cut t) = X'.cut t:= by apply Sub.ext; intro; simp [Hom.mem_image]
  rw [e₁,e₂]
  exact h t u e

theorem Fits.chordSq_ale {Y: V.Flag} {Y': V'.Flag}
    (hx: X.Fits g) (hy: Y.Fits g) (p: 0 ≤ c)
    (h: ∀ t u, u < t → pinLE (s) ((X.cut t).leak (Y.cut u)) (c * (X'.cut t).leak (Y'.cut u)))
    (k: ∀ t u, u < t → pinLE (s) ((Y.cut t).leak (X.cut u)) (c * (Y'.cut t).leak (X'.cut u)))
    (m: OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (g.v) (1):= by (first | ring | grind)) :
    pinLE (s) (X.chordSq Y) (c * X'.chordSq Y'):= by
  rw [chordSq,chordSq,mul_add]
  exact AlmostLE.add (hx.pondSq_ale hy p h m) (hy.pondSq_ale hx p k m)

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.EllipticRank.Low.Preflight
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square

section
variable {G L: Scale} {kx: Sig G} {ky: Sig L} {C: HX G kx} {D: HX L ky}
variable {X: C.Obj} {x: D.Obj}
variable {t: Tune G L}

set_option synthInstance.maxSize 2048 in
theorem sends_on (a: Portal t X x) {P: RadialView X} {p: RadialView x} {l r}
    (h: ∀ b, a.Maps a (P b) (p b)) (k: Legal p) :
    Sends t (P.On l r) (p.On l r):=
  fun e => ⟨k,
    fun i j => ((h i).comp (h j)).eq (h _) (e.comp i j),
    (h l).eq (a.zero a) e.left, (h r).eq a.id e.right⟩

open Classical in
set_option synthInstance.maxSize 2048 in
theorem span_cond (A: Prop) [Decidable A]
    {u v: G.R} {c d: L.R} (h: t.Span u c) (k: t.Span v d) :
    t.Span (if A then u else v) (if A then c else d):= by
  split <;> assumption

end

set_option synthInstance.maxSize 2048 in
structure Crew (z: Plates true): Prop where
  fly_mask_le {s p m} :
    z.Live s → z.Has p → z.Valid m → ∀ U f, (z.fly s p m m (z.mask f)).image U ≤ U
  Y_off {s}: ¬ z.Live s → ∀ p m, z.Y s p m = z.Vy s.mu p
  ht_v (x: (fixed ℝ)): z.height (z.v x) = 0
  vx_desc {x y A}: z.Pass x y A →
    ∃ h: Descends (z.V x) (z.V y) (z.track A), z.vx x y A = h.hom
  vy₂_desc {p x y A}: z.Has p → z.Pass x y A →
    ∃ h: Descends (z.V₂ x p) (z.V₂ y p) (z.track A), z.vy₂ p x y A = h.hom

namespace Render

variable {z: Plates false} {ρ: Scope z.toParams} {o: KitParts ρ.drop}
variable (F: Render z ρ o)
include F

set_option synthInstance.maxSize 2048 in
theorem flies {s p m n A} :
    z.Flies s p m n A ↔ o.out.Flies s p m n A:= by
  let pred (P: z.Passports): Prop:= (readProp _ (fun η => η.1.1.1.1.1.2 η.1.1.1.1.2 η.1.1.1.2 η.1.1.2 η.1.2 η.2) (push _ (fun η => FinEmb η.1.1.1.1.1.1.2.K η.1.1.2 → (η.1.1.1.1.1.1.2.K ≃ₐ[ℚ] η.1.1.1.1.1.1.2.K) → Matrix η.1.1.1.1.1.2 η.1.1.1.1.1.2 η.1.1.1.1.1.1.2.K) _ (push _ (fun _ => Gauge) _ (push _ (fun _ => Gauge) _ (push _ (fun _ => Nat.Primes) _ (push _ (fun _ => Stamp) _ (push _ (fun η => Stamp → (p: Nat.Primes) → Gauge → Gauge → (FinEmb η.1.2.K p → (η.1.2.K ≃ₐ[ℚ] η.1.2.K) → Matrix η.2 η.2 η.1.2.K) → Prop) _ (push _ (fun _ => Type) _ (push _ (fun _ => Square.StationField) _ empty z.k) z.L) P) s) p) m) n) A))
  change pred z.permit ↔ pred o.out.permit
  rw [F.permit]

set_option synthInstance.maxSize 2048 in
theorem sends_flies {s p m n A} :
    Sends F.tune (z.Flies s p m n A) (o.out.Flies s p m n A):= F.flies.mp

set_option synthInstance.maxSize 2048 in
theorem pass {x y A} (h: o.out.Pass x y A): z.Pass x y A:=
  ⟨h.left,h.right,h.ok,h.covers⟩

set_option synthInstance.maxSize 2048 in
theorem mod {x} (h: o.out.G.Mod x): z.G.Mod x:= by
  change ρ.L.Mod x at h
  exact h.mono ρ.le

end Render
end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.EllipticRank.Star.Scene
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.RankCircuits

variable {E F: Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure IsFlat (a: E → Grove): Prop where
  zero: a 0 = 0
  smul {t: ℝ}: 0 ≤ t → ∀ v, a (t • v) = t • a v
  gap (v w): sqGap (a v) (a w) = dist v w ^ 2
  axes: ∃ U: Set ℕ, U.Finite ∧ ∀ v, On U (a v)

theorem IsFlat.sub {a: E → Grove} (ha: IsFlat a) (f: F →ₗᵢ[ℝ] E) :
    IsFlat (a ∘ f) where
  zero:= by simp [ha.zero]
  smul ht v:= by rw [Function.comp_apply, map_smul, ha.smul ht]; rfl
  gap v w:= by rw [Function.comp_apply, Function.comp_apply, ha.gap, f.dist_map]
  axes:= ha.axes.imp fun _ ⟨h,g⟩ => ⟨h,fun _ => g _⟩

theorem IsFlat.reindex {a: E → Grove} (ha: IsFlat a) (e: ℕ ↪ ℕ) :
    IsFlat (fun v => (a v).embDomain e) where
  zero:= by simp [ha.zero]
  smul ht v:= by rw [ha.smul ht, reindex_smul]
  gap v w:= by rw [sqGap_reindex, ha.gap]
  axes:= by
    obtain ⟨U,h,g⟩ := ha.axes
    exact ⟨_, h.image e, fun v => (g v).reindex e⟩

theorem IsFlat.prod {a: E → Grove} {b: F → Grove} (ha: IsFlat a) (hb: IsFlat b)
    {U V: Set ℕ} (ha': ∀ v, On U (a v)) (hb': ∀ v, On V (b v)) (h: Disjoint U V) :
    IsFlat (fun v: WithLp 2 (E × F) => overlay (a v.fst) (b v.snd)) where
  zero:= by simp [ha.zero, hb.zero, zero_overlay]
  smul ht v:= by
    rw [smul_overlay (ha' _) (hb' _) h, ← ha.smul ht, ← hb.smul ht]
    rfl
  gap v w:= by
    rw [sqGap_overlay (ha' _) (ha' _) (hb' _) (hb' _) h, ha.gap, hb.gap]
    simp only [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  axes:= by
    obtain ⟨_,h₁,g₁⟩ := ha.axes
    obtain ⟨_,h₂,g₂⟩ := hb.axes
    exact ⟨_, h₁.union h₂, fun v => on_overlay (g₁ _) (g₂ _)⟩

theorem flat_chart {ι: Type} [Fintype ι] (e: ι ↪ ℕ) {r s: ι → Ray}
    (h: ∀ i, r i ≠ s i): IsFlat (chart e r s) where
  zero:= (plant_eq_iff ..).mpr ⟨fun _ _ => rfl, by simp⟩
  smul ht v:= by
    refine (plant_eq_iff ..).mpr ⟨?_, ?_⟩
    · intro i hi
      rw [Finsupp.smul_apply, on_chart _ _ _ _ i hi, Hub.smul_zero]
    · intro i
      rw [Finsupp.smul_apply, chart_apply, Hub.smul_line ht]; rfl
  gap v w:= by
    rw [chart, chart, sqGap_plant, PiLp.dist_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    rw [(Hub.isometry_line (h i)).dist_eq]
  axes:= ⟨_, Set.finite_range e, fun _ => on_chart _ _ _ _⟩

def branch (i: ℕ) (r s: Ray) (t: ℝ): Grove:=
  Finsupp.single i (Hub.line r s t)

theorem on_branch (i: ℕ) (r s: Ray) (t: ℝ): On {i} (branch i r s t):= by
  intro j hj
  have: i ≠ j:= Ne.symm hj
  simp [branch, this]

theorem flat_branch (i: ℕ) {r s: Ray} (h: r ≠ s): IsFlat (branch i r s) where
  zero:= by simp [branch]
  smul ht v:= by
    apply Finsupp.ext
    intro j
    by_cases hij: i = j
    · simp [branch, hij, Hub.smul_line ht, smul_eq_mul]
    simp [branch, hij]
  gap v w:= by
    have g (v): On ↑({i}: Finset ℕ) (branch i r s v):= by
      rw [Finset.coe_singleton]
      exact on_branch _ _ _ _
    rw [sqGap_eq (g _) (g _), Finset.sum_singleton]
    simp [branch, (Hub.isometry_line h).dist_eq]
  axes:= ⟨_, Set.finite_singleton _, fun _ => on_branch _ _ _ _⟩

theorem flat_cover (x: Grove) :
    ∃ a: ℝ → Grove, IsFlat a ∧ ∃ t, a t = x:= by
  let e: x.support ↪ ℕ:= Function.Embedding.subtype _
  have hx: On (Set.range e) x:= (on_support x).mono (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
  obtain ⟨r,s,h,⟨v,hv⟩,-⟩ := pair_chart e hx hx
  by_cases g: v = 0
  · rw [g, (flat_chart e h).zero] at hv
    have f:= flat_branch 0 (show (0: Ray) ≠ 1 from by decide)
    exact ⟨_, f, 0, f.zero.trans hv⟩
  have p:= norm_pos_iff.mpr g
  have q: ‖‖v‖⁻¹ • v‖ = 1:= by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  refine ⟨_, (flat_chart e h).sub (LinearIsometry.toSpanSingleton ℝ _ q), ‖v‖, ?_⟩
  rw [Function.comp_apply, LinearIsometry.toSpanSingleton_apply,
    smul_smul, mul_inv_cancel₀ p.ne', one_smul, hv]

abbrev scene: Scene where
  Y:= Grove
  IsApt:= IsFlat
  map_zero:= IsFlat.zero
  map_smul ha:= ha.smul
  sub:= IsFlat.sub
  cover:= flat_cover

theorem isFlat_apt [FiniteDimensional ℝ E] (a: scene.Apt E): IsFlat a.y:= a.property

def ballast (k: ℕ): scene.Ballast scene k:=
  let e: Fin k ↪ ℕ:= ⟨Fin.val, Fin.val_injective⟩
  let f: ℕ ↪ ℕ:= ⟨(· + k), fun _ _ => Nat.add_right_cancel⟩
  let r: Fin k → Ray:= fun _ => 0
  let s: Fin k → Ray:= fun _ => 1
  { y:= fun x v => overlay (Finsupp.embDomain f x) (chart e r s v)
    isApt:= fun a => by
      have h: ∀ i, r i ≠ s i:= fun _ => show (0: Ray) ≠ 1 from by decide
      refine ((isFlat_apt a).reindex f).prod (flat_chart e h)
        (U:= Set.range f) (fun _ _ => Finsupp.embDomain_of_notMem_range _ _ _)
        (fun _ => on_chart _ _ _ _) ?_
      rw [Set.disjoint_left]
      rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
      change j.val = i + k at hj
      omega }

end OAI.NumberTheory.EllipticRank.Star
end
end

-- OAI.NumberTheory.RankCircuits.Glissando.lake_unit
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pinLE
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Glissando

open NSA Growth HX HX.Obj

variable {g G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {X: C.Obj}
  {I: Obj.{0}} {Y: I → H.Obj}
private theorem resGrow (gg: g ≤ G): Grow (G.res g.v).val g.v 1:= by
  apply AlmostEq.bounded _ (Grow.base_of_le (le_refl |(G.res g.v).val|))
  exact fun e => Scale.res_approx (Scale.le_def.mp gg) (Grow.change e (G.res g.v).mod)

set_option synthInstance.maxSize 2048 in
theorem lake (gg: g ≤ G) (S: HFinset I) [G.Light S] {c d: G.R}
    {B: (fixed ℝ)} (gb: g.Mod B) (db: 0 ≤ d)
    {U V: X.Flag} (ub: U.box B) (vb: V.box B)
    (T W: ∀ i, (Y i).Flag) (ly: Legal Y) (lt: Legal T) (lw: Legal W)
    (cuts: ∀ t u, pinLE (G.res g.v) (c * (U.cut t).leak (V.cut u)) (
          Scale.sumOn S (fun i => ((T i).cut t).leak ((W i).cut u)) + d)) :
    pinLE (G.res g.v) (c * U.pondSq V) (
          Scale.sumOn S (fun i => (T i).pondSq (W i)) +
         2 * d * (4 * |G.res B|)^2):= by
  let a:= 2 * |B|
  have ga: g.Mod a:= by unfold a; rw [two_mul]; exact gb.abs.add gb.abs
  have ma:= ga.mono gg
  let P:= Piece.pulse (-a) a ma.neg ma 1
  have area: P.integral = 4 * |G.res B| := by
    rw [Piece.integral_pulse,mul_one]
    have m:= gb.mono gg
    rw [Scale.res_neg,show a = |B| + |B| from two_mul _,
      Scale.res_add m.abs m.abs,Scale.res_abs m,max_eq_left (by linarith [abs_nonneg (G.res B)])]
    ring
  haveI:= G.count_slim S
  let μ:= HMeasure.count S
  let Z i:= (T i).pond (Hom.id (Y i)) (W i)
  let R t i:= (T i).stainRow (Hom.id (Y i)) (W i) t
  have lZ: Legal Z:= by
    refine legal_fun fun _ _ k => ?_
    have v:= ly.map k
    exact ((((Flag.legal_pond.map v).app v).app (lt.map k)).app (Hom.legal_id.map v)).app (lw.map k)
  have lR (t): Legal (R t):= by
    refine legal_fun fun J _ k => ?_
    have v:= ly.map k
    exact (((((Flag.legal_stainRow.map v).app v).app (lt.map k)).app (Hom.legal_id.map v)).app
      (lw.map k)).app (legal_auto t J)
  rw [← area,pow_two,← mul_assoc (2*d),← Piece.integral_smul P (2*d*P.integral)]
  unfold Flag.pondSq Flag.bleed Scale.sumOn
  rw [← Piece.integral_mix μ Z lZ,← Piece.integral_add,← Piece.integral_smul]
  apply Piece.Layer.both
  intro t
  rw [Piece.smul_val,Flag.pond_val,Piece.add_val,Piece.Layer.mix_val,Piece.smul_val]
  simp only [Z,Flag.pond_val]
  rw [mul_right_comm (2*d) P.integral,← Piece.integral_smul P (2*d*P t),
    ← Piece.integral_mix μ (R t) (lR t),← Piece.integral_add,← Piece.integral_smul]
  apply Piece.Layer.both
  intro u
  rw [Piece.smul_val,Flag.stainRow_val,Piece.add_val,Piece.Layer.mix_val,Piece.smul_val,mul_assoc (2*d)]
  dsimp only [Piece.Layer.Rule.Goal,R,Flag.stainRow_val]
  rcases eq_or_ne (U.stain (Hom.id X) V t u) 0 with e | e
  · left
    rw [e,mul_zero]
    have p (v): 0 ≤ P v:= by rw [Piece.pulse_val]; split <;> simp
    apply add_nonneg
    · apply reval_nonneg
      · exact legal_fun fun J _ p => (Piece.legal_val.map ((lR t).map p)).app (legal_auto u J)
      intro; exact Flag.bleed_nonneg_stain ..
    exact mul_nonneg (by positivity) (mul_nonneg (p _) (p _))
  obtain ⟨ht,hu,hb⟩ := U.stain_support _ V ub vb e
  have ut: -a < t ∧ t ≤ a:= by unfold a; constructor <;> linarith [le_abs_self B,abs_nonneg B]
  have uu: -a < u ∧ u ≤ a:= by unfold a; constructor <;> linarith [le_abs_self B,abs_nonneg B]
  right
  have sm (x) (b: -a < x ∧ x ≤ a): Grow (G.res g.v).val x 1:=
    Grow.change (Grow.trans (Grow.of_abs_le ((abs_le.mpr ⟨b.1.le,b.2⟩).trans (le_abs_self a))) ga)
      (resGrow gg)
  refine ⟨?_,sm t ut,sm u uu⟩
  simp only [P,Piece.pulse_val,ite_eq_left uu,ite_eq_left ut,mul_one,Flag.stain_id,ite_eq_left ht]
  have l: Legal (fun i => ((T i).cut (u+t)).leak ((W i).cut u)):= by
    refine legal_fun fun J _ p => ?_
    have v:= ly.map p
    exact ((Sub.legal_leak.map v).app (((Flag.legal_cut.map v).app (lt.map p)).app
      (legal_auto (u+t) J))).app (((Flag.legal_cut.map v).app (lw.map p)).app (legal_auto u J))
  rw [mul_left_comm c 2,reval_mul μ 2 l,← mul_add,two_mul,two_mul]
  exact AlmostLE.add (cuts _ _) (cuts _ _)

end OAI.NumberTheory.RankCircuits.Glissando
end
end

-- OAI.NumberTheory.RankCircuits.Pas.Delta.Spill
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Arena
variable {G g: Scale} {κC: HX.Sig G} {C: HX G κC} {κD: HX.Sig G} {D: HX G κD} {V: C.Obj} {W: D.Obj}

namespace HX.Obj.Flag

variable (X Y: V.Flag)

set_option synthInstance.maxSize 2048 in
lemma chordSq_d: X.chordSq Y = X.d Y ^ 2:= by rw [chordSq_eq,d_sq_pair]
set_option synthInstance.maxSize 2048 in
lemma pondSq_tail: X.pondSq Y = X.tail Y 0 ^ 2:=
  (by rw [tail,finePt,finePt, Arena.Obj.pondSq_project,V.read_fine])

set_option synthInstance.maxSize 2048 in
lemma nd_sq_chord: X.nd Y ^ 2 = X.chordSq Y / V.volumeUnit:= by rw [nd_sq,chordSq_d]
set_option synthInstance.maxSize 2048 in
lemma ntail_sq_pond: X.ntail Y 0 ^ 2 = X.pondSq Y / V.volumeUnit:=
  by rw [ntail_sq,pondSq_tail]

end HX.Obj.Flag

namespace Pas

set_option synthInstance.maxSize 2048 in
structure Spill (g: Scale) (c: G.R) (X Y: V.Flag) (X' Y': W.Flag): Prop where
  le: g ≤ G
  nn: 0 ≤ c
  fx: X.Fits g
  fy: Y.Fits g
  cut (t u: (fixed ℝ)) (h: u ≤ t) :
    pinLE (G.res g.v) ((X.cut t).leak (Y.cut u) / V.volumeUnit) (
          c * ((X'.cut t).leak (Y'.cut u) / W.volumeUnit))

namespace Spill

variable {c: G.R} {X Y: V.Flag} {X' Y': W.Flag} (h: Spill g c X Y X' Y')
include h

set_option synthInstance.maxSize 2048 in
lemma ntail_sq :
    pinLE (G.res g.v) (X.ntail Y 0 ^ 2) (c * X'.ntail Y' 0 ^ 2):= by
  rw [Flag.ntail_sq_pond,Flag.ntail_sq_pond]
  unfold Flag.pondSq Flag.bleed
  rw [← Piece.integral_div,← Piece.integral_div,← Piece.integral_smul]
  apply Piece.Layer.both
  intro t
  rw [Piece.smul_val,Piece.div_val,Piece.div_val,Flag.pond_val,Flag.pond_val,
    ← Piece.integral_div,← Piece.integral_div,← Piece.integral_smul]
  apply Piece.Layer.both
  intro u
  rw [Piece.smul_val,Piece.div_val,Piece.div_val,Flag.stainRow_val,Flag.stainRow_val]
  dsimp only [Piece.Layer.Rule.Goal]
  by_cases a: Piece.Layer.bothSmall (G.res g.v) t u
  · right; refine ⟨?_,a⟩
    rw [Flag.stain_id,Flag.stain_id]
    split
    · rename_i p
      rw [mul_div_assoc,mul_div_assoc,mul_left_comm c]
      have v:= h.cut (u+t) u (le_add_of_nonneg_right p.le)
      rw [two_mul,two_mul]
      exact AlmostLE.add v v
    · simp only [zero_div,mul_zero]
      exact AlmostLE.refl _
  · left; rw [h.fx.stain_eq_zero h.fy a (Glissando.resGrow h.le),zero_div]
    exact mul_nonneg h.nn (div_nonneg (Flag.bleed_nonneg_stain ..) W.volumeUnit_pos.le)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 600000 in
lemma nd_sq (k: Spill g c Y X Y' X') :
    pinLE (G.res g.v) (X.nd Y ^ 2) (c * X'.nd Y' ^ 2):= by
  rw [Flag.nd_sq_chord,Flag.nd_sq_chord,Flag.chordSq,Flag.chordSq, add_div,add_div, mul_add]
  simp only [← Flag.ntail_sq_pond]
  exact Growth.AlmostLE.add h.ntail_sq k.ntail_sq

omit h in
set_option synthInstance.maxSize 2048 in
lemma root {a b k: G.R} (pb: 0 ≤ b) (p: 0 ≤ c)
    (h: pinLE (k) (a^2) (c * b^2)) :
    pinLE (k) (a) (c.sqrt * b):= by
  let d:= c.sqrt * b
  have e: d^2 = c * b^2:= by unfold d; rw [mul_pow,c.sqrt_props.2,max_eq_left p]
  have q:= mul_nonneg c.sqrt_props.1 pb
  have l: (max (a-d) 0)^2 ≤ max (a^2 - d^2) 0:= by
    rcases le_total a d with r|r
    · rw [max_eq_right (sub_nonpos.mpr r),sq,zero_mul]; exact le_max_right _ _
    rw [max_eq_left (sub_nonneg.mpr r)]
    exact le_trans (by nlinarith [mul_nonneg q (sub_nonneg.mpr r)]) (le_max_left (a^2-d^2) 0)
  rw [← e] at h
  change pinLE (k) (a) (d)
  intro v
  have t:= Grow.mul v v
  rw [one_mul,← sq] at t
  apply h
  exact t.trans (Grow.of_abs_le (by rw [abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (le_max_right _ _)]; exact l))

set_option synthInstance.maxSize 2048 in
lemma ntail :
    pinLE (G.res g.v) (X.ntail Y 0) (c.sqrt * X'.ntail Y' 0):=
  root (Pt.tail_nonneg ..) h.nn h.ntail_sq

set_option synthInstance.maxSize 2048 in
lemma nd (k: Spill g c Y X Y' X') :
    pinLE (G.res g.v) (X.nd Y) (c.sqrt * X'.nd Y'):=
  root (Pt.d_nonneg ..) h.nn (h.nd_sq k)

set_option synthInstance.maxSize 2048 in
lemma nowe :
    pinLE (G.res g.v) (X.nowe Y 0) (c * X'.nowe Y' 0):= by
  rw [Flag.nowe_zero,Flag.nowe_zero]
  rw [Flag.over_layer,Flag.over_layer,← Piece.integral_div,← Piece.integral_div,← Piece.integral_smul]
  apply Piece.integral_ale
  intro t
  rw [Piece.smul_val,Piece.div_val,Piece.div_val,Flag.overDensity_val,Flag.overDensity_val]
  rcases eq_or_ne ((X.cut t).leak (Y.cut t)) 0 with e|n
  · left
    rw [e,zero_div]
    exact mul_nonneg h.nn (div_nonneg (Sub.leak_nonneg ..) W.volumeUnit_pos.le)
  right
  refine ⟨h.cut t t le_rfl, ?_⟩
  obtain ⟨a,ma,x⟩ := h.fx
  obtain ⟨b,mb,y⟩ := h.fy
  have l: t ≤ a:= le_of_not_gt fun e => n (by simp [x.high e])
  have r: -b < t:= lt_of_not_ge fun e => n (by simp [y.low e])
  have v: g.Mod t:= Grow.trans (Grow.of_abs_le ((abs_le.mpr
    ⟨(neg_le_neg (le_max_right _ _)).trans r.le,l.trans (le_max_left _ _)⟩).trans
    (le_abs_self _))) (ma.max mb)
  exact Grow.change v (Glissando.resGrow h.le)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 600000 in
lemma nd₁ (k: Spill g c Y X Y' X') :
    pinLE (G.res g.v) (X.nd₁ Y) (c * X'.nd₁ Y'):= by
  unfold Flag.nd₁ Pt.d₁
  rw [mul_add]
  exact Growth.AlmostLE.add h.nowe k.nowe

end Spill

namespace Spill

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 600000 in
lemma normalize {k a b c: G.R} (x y: V.Sub) (u v: W.Sub)
    (pos: 0 < a)
    (l: OAI.NumberTheory.RankCircuits.Growth.Grow (k) (1) (a * V.volumeUnit))
    (vol: pinLE (k) (b * W.volumeUnit) (c * (a * V.volumeUnit)))
    (leak: pinLE (k) (a * x.leak y) (b * u.leak v)) :
    pinLE (k) (x.leak y / V.volumeUnit) (c * (u.leak v / W.volumeUnit)):= by
  let f:= u.leak v / W.volumeUnit
  have np: 0 ≤ f:= div_nonneg (Sub.leak_nonneg ..) W.volumeUnit_pos.le
  have sm: OAI.NumberTheory.RankCircuits.Growth.Grow (k) (f) (1):= by
    have j: f ≤ 1:= (div_le_one W.volumeUnit_pos).mpr
      ((u.leak_le_dim v).trans (u.dim_le.trans W.dim_le_volumeUnit))
    exact Grow.of_abs_le (by rw [abs_of_nonneg np,abs_one]; exact j)
  have j: pinLE (k) (a * x.leak y) (c * (a * V.volumeUnit) * f):= by
    apply Growth.AlmostLE.trans leak
    rw [show u.leak v = W.volumeUnit * f from
      (mul_div_cancel₀ _ W.volumeUnit_pos.ne').symm, ← mul_assoc]
    exact Growth.AlmostLE.mul_right_nonneg vol np sm
  have p:= mul_pos pos V.volumeUnit_pos
  have r:= Growth.AlmostLE.mul_right_nonneg j (inv_nonneg.mpr p.le) (Grow.inv_bounded l)
  rw [show a * x.leak y * (a * V.volumeUnit)⁻¹ = x.leak y / V.volumeUnit by
        rw [mul_inv]; field_simp,
      mul_right_comm _ f, mul_inv_cancel_right₀ p.ne'] at r
  exact r

end Spill
end Pas
end OAI.NumberTheory.RankCircuits
end
end
