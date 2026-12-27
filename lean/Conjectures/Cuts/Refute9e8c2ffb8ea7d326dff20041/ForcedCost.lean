import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Probes

/- The forced table exceeds every moderate support bound at one of the standard coordinates. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

open FiniteModel

def inputD (z : Hy Board) (t : Hy ℕ) : Z :=
  hyMap₂ (fun a k => frame (startD a k)) z t

def inputB (z : Hy Board) (t : Hy ℕ) : Z :=
  hyMap₂ (fun a k => frame (startB a k)) z t

structure Computation (A : Z) (F : Hy ℕ → Z) (X : Hy ℕ → Hy ℕ → Z) : Prop where
  legal : ∀ (Q : Probe) (s t : Q → Hy ℕ),
    IsInternal (A := Q.obj) (B := fixed ℕ) s →
    IsInternal (A := Q.obj) (B := fixed ℕ) t →
    P751.Coded (I := Q.obj) (fun q => X (s q) (t q))
  init : ∀ b, X 0 (b + 1) = P751.zero
  start : X 0 0 = A
  base : ∀ t, t < XTR.iterCap → X t 0 = A → X (t + 1) 0 = A
  shift : ∀ t, t < XTR.iterCap → ∀ b,
    X (t + 1) (b + 1) = joinZ (X t (b + 1)) (meetZ (X t b) (F t))

end WriteObstruction

end

noncomputable section

open P751 Module
open scoped Classical

namespace WriteObstruction

open Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W2 W2.HX W2.ScaleExt GermKit

open W1.ScaleSeq (Q QN Qbits)
open Conjectures.Bsd.ErXtrClean.XTR.Player (real_le_iff real_nat_nn scaleOf_mod)

theorem cap_small : XTR.ledgerD.Mod (hnatToReal XTR.iterCap) := by
  have bound (a b : Hy ℕ) :
      hyMap₂ (· ^ ·) (std (2 : ℕ)) (hyMap₂ (· / ·) a b) ≤
        hyMap (fun k : ℕ => 2 ^ k) a := by
    obtain ⟨j, x, y, rfl, rfl⟩ := hy_pair_germ a b
    rw [← germ_const j, hyMap₂_germ, hyMap₂_germ, hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i =>
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self (x i) (y i)))
  have h : XTR.iterCap ≤ QN 510000000 :=
    bound (Qbits 510000000) (W1.idx ^ 680000000)
  rw [XTR.ledgerD, W3.XTR.ledgerD, W3.XTR.qScale, scaleOf_mod]
  refine ⟨1, ?_⟩
  rw [pow_one, abs_one, mul_one, abs_of_nonneg (real_nat_nn _)]
  exact (real_le_iff.mpr h).trans ((le_abs_self (Q 510000000)).trans (le_max_right _ _))

end WriteObstruction

end

noncomputable section

open P751 Module
open scoped Classical

namespace WriteObstruction

open Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W2 W2.HX W2.ScaleExt GermKit

open FiniteModel

theorem line_sub {z : Hy FiniteModel.Board} (t : Hy ℕ) :
    P (hyMap FiniteModel.frame (firstSpace z)) * P (inputD z t) = P (inputD z t) ∧
    P (hyMap FiniteModel.frame (secondSpace z)) * P (inputB z t) = P (inputB z t) := by
  obtain ⟨j, a, k, rfl, rfl⟩ := hy_pair_germ z t
  simp only [P, firstSpace, secondSpace, inputD, inputB, hyMap_germ, hyMap₂_germ,
    gmul, germ_eq]
  constructor
  · exact Eventually.of_forall fun i => (P751.Std.fixed ..).mpr
      (Submodule.map_mono (mark_le (a i).p (k i)))
  · exact Eventually.of_forall fun i => (P751.Std.fixed ..).mpr
      (Submodule.map_mono ((a i).c.sub (k i)))

theorem line_guard (z : Hy FiniteModel.Board) (t : Hy ℕ) :
    Guards z 1 (inputD z t) (inputB z t) := by
  obtain ⟨j, a, k, rfl, rfl⟩ := hy_pair_germ z t
  change Guards _ (std 1) _ _
  rw [← germ_const j]
  simp only [Guards, inputD, inputB, hyMap₂_germ, hyPred₂_iff]
  exact Eventually.of_forall fun i => guard_input (a i) (k i)

theorem coded_input {I : Obj.{0}} (t : Arr I (fixed ℕ)) (z : Hy FiniteModel.Board) :
    Coded (fun i => inputD z (ieval t i)) ∧ Coded (fun i => inputB z (ieval t i)) := by
  have ht : Coded (I := I) (fun i => (ieval t i : Hy ℕ)) := by
    unfold Coded
    convert (eval_enc t).map (dyn (fun n : ℕ => n)) using 1
    funext i
    obtain ⟨j, v, hv⟩ := hy_single_germ (ieval t i)
    dsimp only
    rw [payFixed _ hv.symm, ← hv]
    simp only [germ, Equiv.apply_symm_apply, pay, GermKit.G.map_g, dyn_mk]
  exact ⟨(Coded.const I z).map₂ ht (fun a k => frame (startD a k)),
    (Coded.const I z).map₂ ht (fun a k => frame (startB a k))⟩

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace Deck

variable {H : Scale} (D : Deck H)

def axisRegion : D.Region (line H) where
  lo _ := P751.full _
  hi _ := P751.full _
  bound := by
    refine ⟨1, zero_le_one, mod_one H, fun n => ?_⟩
    change Guards (D.z n) 1 ((D.dl n).wire (line H)).z ((D.dr n).wire (line H)).z
    rw [Factor.on_line, Factor.on_line]
    exact Guards.complete (D.z n)

def gate (t : Hy ℕ) : D.Region (line H) where
  lo n := ⟨inputD (D.z n) t, by
    rw [Factor.on_line]
    exact (line_sub (z := D.z n) t).1⟩
  hi n := ⟨inputB (D.z n) t, by
    rw [Factor.on_line]
    exact (line_sub (z := D.z n) t).2⟩
  bound := ⟨1, zero_le_one, mod_one H, fun n => line_guard (D.z n) t⟩

theorem axis_measure : D.measure D.axisRegion = 1 := by
  change D.weights.mass (D.cost (A := line H) (fun _ => P751.full _) (fun _ => P751.full _)) = 1
  rw [D.full_cost, D.weights.unit]

theorem gate_legal : LegalFam (I := fixed ℕ) D.gate := by
  intro Q t
  apply (D.region_plot (Q := Q) (fun i => D.gate (ieval t i))).mpr
  exact ⟨fun n => (coded_input t (D.z n)).1, fun n => (coded_input t (D.z n)).2,
    1, zero_le_one, mod_one H, fun i n => line_guard (D.z n) (ieval t i)⟩

theorem axis_all (s : Obs H) (U : D.Region (line H)) :
    D.sees s U ≤ D.sees s D.axisRegion := by
  intro x _ n
  exact ⟨pin_fix (x n).1, pin_fix (x n).2⟩

end Deck

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

open FiniteModel
open P751.Std (Flat)

namespace FiniteModel

/-- Only inputs strictly before the final time affect a cut. -/
theorem framed_cut (A : Flat) (F : ℕ → Flat) (G : ℕ → L) (t k : ℕ)
    (agree : ∀ i < t, (F i).val = G i) :
    (ff (frame A) (fun i => frame (F i)) t k).val =
      Submodule.map slot (stepCut A.val G t k) := by
  rw [ff_val]
  change stepCut (A.val.map slot) (fun i => (F i).val.map slot) t k = _
  induction t generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [stepCut, stepCut, Submodule.map_bot]
  | succ t ih =>
    have prev : ∀ i < t, (F i).val = G i :=
      fun i hi => agree i (Nat.lt_succ_of_lt hi)
    cases k with
    | zero => rfl
    | succ k =>
      rw [stepCut, stepCut, ih (k + 1) prev, ih k prev, agree t (Nat.lt_succ_self t),
        Submodule.map_sup, Submodule.map_inf slot slot_inj]

theorem cut_deficit (a : Board) (b : ℝ)
    (h : Guard a b
      (ff (frame a.p.D) (fun i => frame (startD a i)) a.p.t a.p.k)
      (ff (frame a.c.B) (fun i => frame (startB a i)) a.p.t a.p.k)) :
    P751.Std.dim a.p.D ≤ b + 1 := by
  apply guard_deficit h
  · have agree : ∀ i < a.p.t, (startD a i).val = a.p.F i := by
      intro i hi
      change a.p.mark i = _
      rw [Pattern.mark, ite_eq_left hi]
    rw [framed_cut _ (startD a) a.p.F _ _ agree]
    exact ⟨a.p.v, a.p.run, rfl⟩
  · intro u hu
    rw [framed_cut _ (startB a) a.c.Y _ _ (fun _ _ => rfl)] at hu
    obtain ⟨v, hv, he⟩ := hu
    exact slot_inj he ▸ hv

end FiniteModel

namespace Computation

theorem moderate_of_le {n m : Hy ℕ} (h : n ≤ m)
    (hm : XTR.ledgerD.Mod (hnatToReal m)) : XTR.ledgerD.Mod (hnatToReal n) := by
  obtain ⟨j, a, b, rfl, rfl⟩ := hy_pair_germ n m
  apply P751.mod_le hm
  · change std (0 : ℝ) ≤ hyMap (fun k : ℕ => (k : ℝ)) (germ j a)
    rw [← germ_const j, hyMap_germ, gle]
    exact Eventually.of_forall fun _ => Nat.cast_nonneg _
  · simp only [hnatToReal, hyMap_germ, gle] at h ⊢
    exact h.mono fun _ hi => Nat.cast_le.mpr hi

theorem input_eval (F : Board → ℕ → Flat) (z : Hy Board) (t : Hy ℕ) :
    hyMap₂ F z t = hyMap₂ (fun f i => f i) (hyMap F z) t := by
  obtain ⟨j, a, b, rfl, rfl⟩ := hy_pair_germ z t
  rw [hyMap_germ, hyMap₂_germ, hyMap₂_germ]

theorem at_cut {j : Stage} (a : Sample → Board) (A : Board → Flat)
    (F : Board → ℕ → Flat) {X : Hy ℕ → Hy ℕ → Z}
    (h : Computation (hyMap frame (hyMap A (germ j a)))
      (hyMap₂ (fun z i => frame (F z i)) (germ j a)) X)
    (short : germ j (fun i => (a i).p.t) < XTR.iterCap)
    (m : XTR.ledgerD.Mod (hnatToReal XTR.iterCap)) :
    X (germ j (fun i => (a i).p.t)) (germ j (fun i => (a i).p.k)) =
      germ j (fun i => ff (frame (A (a i))) (fun k => frame (F (a i) k))
        (a i).p.t (a i).p.k) := by
  rw [hyMap_germ, hyMap_germ] at h
  refine chain_unique (fun i => frame (A (a i))) (fun i k => frame (F (a i) k))
    (fun i => (a i).p.t) X h.legal (moderate_of_le short.le m) h.init h.start
    (fun t ht => h.base t (ht.trans short)) ?_ (fun i => (a i).p.k) (fun i => (a i).p.kt)
  intro t ht b
  have e := h.shift t (ht.trans short) b
  rw [input_eval, hyMap_germ] at e
  exact e

end Computation

theorem necessary_cost (z : Hy Board) (short : Short z)
    (m : XTR.ledgerD.Mod (hnatToReal XTR.iterCap)) (X Y : Hy ℕ → Hy ℕ → Z)
    (l : Computation (hyMap frame (firstSpace z)) (inputD z) X)
    (r : Computation (hyMap frame (secondSpace z)) (inputB z) Y)
    (c : Hy ℝ)
    (cost : ∀ t k, t ≤ XTR.iterCap → k ≤ XTR.iterCap → Guards z c (X t k) (Y t k)) :
    dim (firstSpace z) ≤ c + 1 := by
  obtain ⟨j, a, b, rfl, rfl⟩ := hy_pair_germ z c
  rw [Short, hyMap_germ] at short
  have hk : germ j (fun i => (a i).p.k) ≤ germ j (fun i => (a i).p.t) :=
    (gle _ _).mpr (Eventually.of_forall fun i => (a i).p.kt)
  have h := cost _ _ short.le (hk.trans short.le)
  rw [Computation.at_cut a boardD startD l short m,
    Computation.at_cut a boardB startB r short m] at h
  simp only [Guards, hyMap₂_germ, hyPred₂_iff] at h
  rw [dim, firstSpace, hyMap_germ, hyMap_germ,
    show (1 : Hy ℝ) = germ j (fun _ => 1) from (germ_const j _).symm, gadd, gle]
  exact h.mono fun i hi => cut_deficit (a i) (b i) hi

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

namespace Deck

open FiniteModel

private theorem full_step {H : Scale} (a : Factor H) (U V : Zone (a.wire (line H)))
    (inc : P V.z * P U.z = P U.z) (h : U.z = hyMap frame a.z) :
    V.z = hyMap frame a.z := by
  rw [← a.on_line] at h ⊢
  rw [h] at inc
  exact anti _ _ inc V.sub

theorem no_table (D : Deck XTR.ledgerD) (short : ∀ n, Short (D.z n))
    (wide : Wide XTR.ledgerD D.z) (m : XTR.ledgerD.Mod (hnatToReal XTR.iterCap))
    (X : Hy ℕ → Hy ℕ → D.Region (line XTR.ledgerD))
    (legal : ∀ (Q : Probe) (s t : Q → Hy ℕ),
      IsInternal (A := Q.obj) (B := fixed ℕ) s →
      IsInternal (A := Q.obj) (B := fixed ℕ) t →
      Plot (I := Q) (fun q => X (s q) (t q)))
    (init : ∀ b, X 0 (b + 1) = D.nullRegion _)
    (start : X 0 0 = D.axisRegion)
    (base : ∀ t, t < XTR.iterCap → D.sees ⊤ (X t 0) ≤ D.sees ⊤ (X (t + 1) 0))
    (shift : ∀ t, t < XTR.iterCap → ∀ b,
      X (t + 1) (b + 1) = D.sum (X t (b + 1)) (D.meet (X t b) (D.gate t))) : False := by
  have tested (Q : Probe) (s t : Q → Hy ℕ)
      (hs : IsInternal (A := Q.obj) (B := fixed ℕ) s)
      (ht : IsInternal (A := Q.obj) (B := fixed ℕ) t) :
      D.Tested (I := Q.obj) (A := fun _ => line XTR.ledgerD) (fun q => X (s q) (t q)) :=
    (D.region_plot (Q := Q) (fun q => X (s q) (t q))).mp (legal Q s t hs ht)
  let bound (t k : Hy ℕ) (c : Hy ℝ) :=
    ∀ n, Guards (D.z n) c ((X t k).lo n).z ((X t k).hi n).z
  obtain ⟨c, _, hc, guards⟩ := uniform_grid bound
    (fun Q s t hs ht => (tested Q s t hs ht).2.2) m
  obtain ⟨n, hn⟩ := wide (c + 1) (mod_add hc (mod_one _))
  let left := fun t b => ((X t b).lo n).z
  let right := fun t b => ((X t b).hi n).z
  have inc (t : Hy ℕ) (ht : t < XTR.iterCap) :=
    (D.seen_top _ _).mp (base t ht) n
  have l : Computation (hyMap frame (firstSpace (D.z n))) (inputD (D.z n)) left := by
    refine ⟨fun Q s t hs ht => (tested Q s t hs ht).1 n, ?_, ?_, ?_, ?_⟩
    · intro b
      exact congrArg (fun U => (U.lo n).z) (init b)
    · exact (congrArg (fun U => (U.lo n).z) start).trans (D.dl n).on_line
    · intro t ht
      exact full_step (D.dl n) ((X t 0).lo n) ((X (t + 1) 0).lo n) (inc t ht).1
    · intro t ht b
      exact congrArg (fun U => (U.lo n).z) (shift t ht b)
  have r : Computation (hyMap frame (secondSpace (D.z n))) (inputB (D.z n)) right := by
    refine ⟨fun Q s t hs ht => (tested Q s t hs ht).2.1 n, ?_, ?_, ?_, ?_⟩
    · intro b
      exact congrArg (fun U => (U.hi n).z) (init b)
    · exact (congrArg (fun U => (U.hi n).z) start).trans (D.dr n).on_line
    · intro t ht
      exact full_step (D.dr n) ((X t 0).hi n) ((X (t + 1) 0).hi n) (inc t ht).2
    · intro t ht b
      exact congrArg (fun U => (U.hi n).z) (shift t ht b)
  exact hn.not_ge (necessary_cost (D.z n) (short n) m left right l r c
    (fun t k ht hk => guards t k ht hk n))

end Deck

end WriteObstruction

end
