import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Setup

/- Uniqueness of the internal cut table and the recurrence forced by Writes. -/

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

def ff (A : P751.Std.Flat) (F : ℕ → P751.Std.Flat) (t k : ℕ) : P751.Std.Flat :=
  ⟨stepCut A.val (fun i => (F i).val) t k, by
    apply Submodule.finiteDimensional_of_le (S₂ := A.val)
    induction t generalizing k with
    | zero => cases k <;> simp [stepCut]
    | succ t ih =>
      cases k with
      | zero => exact le_refl _
      | succ k => exact sup_le (ih (k + 1)) (inf_le_left.trans (ih k))⟩

theorem ff_val (A : P751.Std.Flat) (F : ℕ → P751.Std.Flat) (t k : ℕ) :
    (ff A F t k).val = stepCut A.val (fun i => (F i).val) t k := rfl

namespace ChainProof

def meet (a b : P751.Std.Flat) : P751.Std.Flat :=
  ⟨a.val ⊓ b.val, Submodule.finiteDimensional_of_le inf_le_left⟩

end ChainProof

def meetZ : P751.Z → P751.Z → P751.Z := hyMap₂ ChainProof.meet

def joinZ : P751.Z → P751.Z → P751.Z := hyMap₂ P751.Std.join

namespace ChainProof

theorem finite_unique (A : P751.Std.Flat) (F : ℕ → P751.Std.Flat) (n : ℕ)
    (Y : ℕ → ℕ → P751.Std.Flat)
    (init : ∀ b < n, Y 0 (b + 1) = P751.Std.zero)
    (start : Y 0 0 = A)
    (base : ∀ t < n, Y t 0 = A → Y (t + 1) 0 = A)
    (shift : ∀ t < n, ∀ b < n,
      Y (t + 1) (b + 1) = P751.Std.join (Y t (b + 1)) (meet (Y t b) (F t))) :
    ∀ t ≤ n, ∀ k ≤ n, Y t k = ff A F t k := by
  intro t
  induction t with
  | zero =>
    intro _ k hk
    cases k with
    | zero => exact start
    | succ k => exact init k hk
  | succ t ih =>
    intro ht k hk
    have prev := ih (Nat.le_of_succ_le ht)
    cases k with
    | zero =>
      have h : ff A F t 0 = A := by cases t <;> rfl
      exact base t ht ((prev 0 (Nat.zero_le n)).trans h)
    | succ k =>
      rw [shift t ht k hk, prev (k + 1) hk, prev k (Nat.le_of_succ_le hk)]
      rfl

end ChainProof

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

namespace ChainProof

open GermKit

abbrev Grid (m : ℕ) := Fin (m + 1) × Fin (m + 1)

theorem grid_probe {j : Stage} (n : Sample → ℕ)
    (small : XTR.ledgerD.Mod (hnatToReal (germ j n))) :
    ∃ Q : Probe, Q.obj.token = g j (fun i => Grid (n i)) := by
  let I := Obj.ofToken (g j (fun i => Grid (n i)))
  have ht : I.token = g j (fun i => Grid (n i)) := Obj.token_ofToken _
  refine ⟨⟨I, P751.test (H := XTR.ledgerD) ⟨?_, ?_⟩⟩, ht⟩
  · exact (finiteAt ht).mpr (Eventually.of_forall fun _ => inferInstance)
  · have h := mod_add small (mod_one XTR.ledgerD)
    have hsize : hnatToReal (hcard I) =
        (hnatToReal (germ j n) + 1) * (hnatToReal (germ j n) + 1) := by
      rw [cardAt ht, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ,
        show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const j _).symm,
        gadd, gmul]
      apply congrArg (germ j)
      funext i
      simp only [Grid, Nat.card_prod, Nat.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    change XTR.ledgerD.Mod (hnatToReal (hcard I))
    rw [hsize]
    exact mod_mul h h

theorem read_table {j : Stage} {a : Sample → Type} {I : Obj.{0}}
    (f : ∀ i, a i → ℕ) (r : Reidx j) (v : ∀ i, a (r i))
    {x : I} (hx : payload x = pay r.stage v) :
    P751.get (table j f) x = germ r.stage (fun i => f (r i) (v i)) := by
  rw [P751.get, hx, table_pay]
  rfl

def cell (m t b : ℕ) : Grid m :=
  (⟨min t m, Nat.lt_succ_of_le (min_le_right _ _)⟩,
   ⟨min b m, Nat.lt_succ_of_le (min_le_right _ _)⟩)

def Represents (j : Stage) (n : Sample → ℕ) (X : Hy ℕ → Hy ℕ → P751.Z)
    (Y : Sample → ℕ → ℕ → P751.Std.Flat) : Prop :=
  ∀ (r : Reidx j) (t b : Sample → ℕ), (∀ i, t i ≤ n (r i)) → (∀ i, b i ≤ n (r i)) →
    X (germ r.stage t) (germ r.stage b) = germ r.stage (fun i => Y (r i) (t i) (b i))

/-- One table represents all entries, including at every subsequent reindexing. -/
theorem joint_table {j : Stage} (n : Sample → ℕ) (X : Hy ℕ → Hy ℕ → P751.Z)
    (legal : ∀ (Q : Probe) (s t : Q → Hy ℕ),
      IsInternal (A := Q.obj) (B := fixed ℕ) s →
      IsInternal (A := Q.obj) (B := fixed ℕ) t →
      P751.Coded (I := Q.obj) (fun q => X (s q) (t q)))
    (small : XTR.ledgerD.Mod (hnatToReal (germ j n))) :
    ∃ (r : Reidx j) (Y : Sample → ℕ → ℕ → P751.Std.Flat),
      Represents r.stage (fun i => n (r i)) X Y := by
  obtain ⟨Q, hQ⟩ := grid_probe n small
  let s (i : Sample) (v : Grid (n i)) := v.1.val
  let t (i : Sample) (v : Grid (n i)) := v.2.val
  obtain ⟨u, hu⟩ := get_rep (legal Q _ _ (get_code Q.obj (table j s)).arr
    (get_code Q.obj (table j t)).arr)
  let r := Reidx.grow (Stage.le_joint_left j (GermKit.support u))
  obtain ⟨f, hf⟩ := support_le (d := u) (j := r.stage) (Stage.le_joint_right ..)
  refine ⟨r, fun i a b => f i (D.mk _ (cell (n (r i)) a b)), ?_⟩
  intro q a b ha hb
  let v (i : Sample) := cell (n (r (q i))) (a i) (b i)
  let x : Q := pack (atStage hQ (r.comp q)) v
  have hx : payload x = pay q.stage v := payPack _ _
  have hs : P751.get (table j s) x = germ q.stage a := by
    rw [read_table s (r.comp q) v hx]
    exact congrArg (germ q.stage) (funext fun i => min_eq_left (ha i))
  have ht : P751.get (table j t) x = germ q.stage b := by
    rw [read_table t (r.comp q) v hx]
    exact congrArg (germ q.stage) (funext fun i => min_eq_left (hb i))
  rw [← hs, ← ht, ← hu x, ← hf]
  exact get_g (a := fun i => Grid (n (r i))) q v hx

end ChainProof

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

namespace ChainProof

open GermKit

def sameStage (j : Stage) : Reidx j := ⟨j, fun i => i, le_rfl, EventuallyEq.rfl⟩

theorem rebase {α : Type} {j : Stage} (r : Reidx j) (f : Sample → α) :
    germ j f = germ r.stage (fun i => f (r i)) :=
  congrArg (germEquiv α).symm (g_reidx r f).symm

theorem zero_at (j : Stage) : (0 : Hy ℕ) = germ j (fun _ => 0) :=
  (germ_const j _).symm

theorem succ_at {j : Stage} (f : Sample → ℕ) :
    germ j f + 1 = germ j (fun i => f i + 1) := by
  rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const j _).symm, gadd]

theorem lt_at {j : Stage} {t n : Sample → ℕ} (h : ∀ i, t i < n i) :
    germ j t < germ j n :=
  (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall h)

/-- Choose a violating index in every sample after reindexing. -/
theorem transfer {j : Stage} {α : Type} (P R : Sample → α → Prop)
    (h : ∀ (r : Reidx j) (x : Sample → α), (∀ i, P (r i) (x i)) →
      ∀ᶠ i in NSA.base r.stage, R (r i) (x i)) :
    ∀ᶠ i in NSA.base j, ∀ x, P i x → R i x := by
  by_contra hn
  obtain ⟨r, _, hr⟩ := reindex_of_eventually (Ultrafilter.eventually_not.mpr hn)
  have bad : ∀ i, ∃ x, P (r i) x ∧ ¬ R (r i) x := by
    intro i
    obtain ⟨x, hx⟩ := not_forall.mp (hr i)
    exact ⟨x, not_imp.mp hx⟩
  choose x hx hbad using bad
  obtain ⟨i, hi⟩ := (h r x hx).exists
  exact hbad i hi

theorem table_unique {j : Stage} (A : Sample → P751.Std.Flat)
    (F : Sample → ℕ → P751.Std.Flat) (n : Sample → ℕ) (X : Hy ℕ → Hy ℕ → P751.Z)
    (Y : Sample → ℕ → ℕ → P751.Std.Flat) (rep : Represents j n X Y)
    (init : ∀ b, X 0 (b + 1) = P751.zero)
    (start : X 0 0 = germ j A)
    (base : ∀ t, t < germ j n → X t 0 = germ j A → X (t + 1) 0 = germ j A)
    (shift : ∀ t, t < germ j n → ∀ b, X (t + 1) (b + 1) =
      joinZ (X t (b + 1)) (meetZ (X t b) (hyMap₂ (fun f i => f i) (germ j F) t))) :
    ∀ k : Sample → ℕ, (∀ i, k i ≤ n i) →
      X (germ j n) (germ j k) = germ j (fun i => ff (A i) (F i) (n i) (k i)) := by
  have hstart : ∀ᶠ i in NSA.base j, Y i 0 0 = A i := by
    apply germ_eq.mp
    have hr := rep (sameStage j) (fun _ => 0) (fun _ => 0)
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    rw [← zero_at] at hr
    exact hr.symm.trans start
  have hinit : ∀ᶠ i in NSA.base j, ∀ b < n i, Y i 0 (b + 1) = P751.Std.zero := by
    apply transfer (fun i b => b < n i) (fun i b => Y i 0 (b + 1) = P751.Std.zero)
    intro r b hb
    have h := init (germ r.stage b)
    rw [zero_at r.stage, succ_at, rep r _ _ (fun _ => Nat.zero_le _) hb,
      P751.zero, ← germ_const r.stage, germ_eq] at h
    exact h
  have hbase : ∀ᶠ i in NSA.base j, ∀ t < n i, Y i t 0 = A i → Y i (t + 1) 0 = A i := by
    have h := transfer (j := j) (fun i t => t < n i ∧ Y i t 0 = A i)
      (fun i t => Y i (t + 1) 0 = A i) (by
        intro r t ht
        have hlt (i : Sample) := (ht i).1
        have h := base (germ r.stage t)
        rw [rebase r n, rebase r A, zero_at r.stage, succ_at,
          rep r t _ (fun i => (hlt i).le) (fun _ => Nat.zero_le _),
          rep r _ _ hlt (fun _ => Nat.zero_le _)] at h
        exact germ_eq.mp (h (lt_at hlt) (germ_eq.mpr (Eventually.of_forall fun i => (ht i).2))))
    exact h.mono fun _ hi t ht he => hi t ⟨ht, he⟩
  have hshift : ∀ᶠ i in NSA.base j, ∀ t < n i, ∀ b < n i,
      Y i (t + 1) (b + 1) = P751.Std.join (Y i t (b + 1)) (meet (Y i t b) (F i t)) := by
    have h := transfer (j := j) (fun i (x : ℕ × ℕ) => x.1 < n i ∧ x.2 < n i)
      (fun i x => Y i (x.1 + 1) (x.2 + 1) =
        P751.Std.join (Y i x.1 (x.2 + 1)) (meet (Y i x.1 x.2) (F i x.1))) (by
        intro r x hx
        let t := fun i => (x i).1
        let b := fun i => (x i).2
        have ht : ∀ i, t i < n (r i) := fun i => (hx i).1
        have hb : ∀ i, b i < n (r i) := fun i => (hx i).2
        have h := shift (germ r.stage t) (by rw [rebase r n]; exact lt_at ht) (germ r.stage b)
        rw [succ_at, succ_at, rebase r F, rep r _ _ ht hb,
          rep r _ _ (fun i => (ht i).le) hb, rep r _ _ (fun i => (ht i).le) (fun i => (hb i).le),
          meetZ, joinZ, hyMap₂_germ, hyMap₂_germ, hyMap₂_germ, germ_eq] at h
        exact h)
    exact h.mono fun _ hi t ht b hb => hi (t, b) ⟨ht, hb⟩
  intro k hk
  have hr := rep (sameStage j) n k (fun _ => le_rfl) hk
  refine hr.trans (germ_eq.mpr ?_)
  filter_upwards [hinit, hstart, hbase, hshift] with i hi hs hb hf
  exact finite_unique (A i) (F i) (n i) (Y i) hi hs hb hf _ le_rfl _ (hk i)

end ChainProof

open ChainProof in
theorem chain_unique {j : Stage} (A : Sample → P751.Std.Flat)
    (F : Sample → ℕ → P751.Std.Flat) (n : Sample → ℕ) (X : Hy ℕ → Hy ℕ → P751.Z)
    (legal : ∀ (Q : Probe) (s t : Q → Hy ℕ),
      IsInternal (A := Q.obj) (B := fixed ℕ) s →
      IsInternal (A := Q.obj) (B := fixed ℕ) t →
      P751.Coded (I := Q.obj) (fun q => X (s q) (t q)))
    (small : XTR.ledgerD.Mod (hnatToReal (germ j n)))
    (init : ∀ b, X 0 (b + 1) = P751.zero)
    (start : X 0 0 = germ j A)
    (base : ∀ t, t < germ j n → X t 0 = germ j A → X (t + 1) 0 = germ j A)
    (shift : ∀ t, t < germ j n → ∀ b, X (t + 1) (b + 1) =
      joinZ (X t (b + 1)) (meetZ (X t b) (hyMap₂ (fun f i => f i) (germ j F) t))) :
    ∀ k : Sample → ℕ, (∀ i, k i ≤ n i) →
      X (germ j n) (germ j k) = germ j (fun i => ff (A i) (F i) (n i) (k i)) := by
  obtain ⟨r, Y, rep⟩ := joint_table n X legal small
  rw [rebase r A] at start
  rw [rebase r n, rebase r A] at base
  rw [rebase r n, rebase r F] at shift
  intro k hk
  rw [rebase r n, rebase r k, rebase r (fun i => ff (A i) (F i) (n i) (k i))]
  exact table_unique (fun i => A (r i)) (fun i => F (r i)) (fun i => n (r i)) X Y rep
    init start base shift (fun i => k (r i)) (fun i => hk (r i))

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

open ChainProof GermKit in
theorem uniform_grid (cost : Hy ℕ → Hy ℕ → Hy ℝ → Prop)
    (h : ∀ (Q : Probe) (s t : Q → Hy ℕ),
      IsInternal (A := Q.obj) (B := fixed ℕ) s →
      IsInternal (A := Q.obj) (B := fixed ℕ) t →
      ∃ b : Hy ℝ, 0 ≤ b ∧ XTR.ledgerD.Mod b ∧ ∀ q, cost (s q) (t q) b)
    (small : XTR.ledgerD.Mod (hnatToReal XTR.iterCap)) :
    ∃ b : Hy ℝ, 0 ≤ b ∧ XTR.ledgerD.Mod b ∧
      ∀ n m, n ≤ XTR.iterCap → m ≤ XTR.iterCap → cost n m b := by
  generalize XTR.iterCap = cap at small ⊢
  obtain ⟨j, N, rfl⟩ := hy_single_germ cap
  obtain ⟨Q, hQ⟩ := grid_probe N small
  let s (i : Sample) (v : Grid (N i)) := v.1.val
  let t (i : Sample) (v : Grid (N i)) := v.2.val
  obtain ⟨b, hb, hmod, hc⟩ := h Q _ _ (get_code Q.obj (table j s)).arr
    (get_code Q.obj (table j t)).arr
  refine ⟨b, hb, hmod, ?_⟩
  intro n m hn hm
  obtain ⟨k, x, y, rfl, rfl⟩ := hy_pair_germ n m
  let r := Reidx.grow (Stage.le_joint_left j k)
  let p := Reidx.grow (Stage.le_joint_right j k)
  rw [rebase p x, rebase r N] at hn
  rw [rebase p y, rebase r N] at hm
  have hx := (gle (j := r.stage) (fun i => x (p i)) (fun i => N (r i))).mp hn
  have hy := (gle (j := r.stage) (fun i => y (p i)) (fun i => N (r i))).mp hm
  let v (i : Sample) := cell (N (r i)) (x (p i)) (y (p i))
  let q : Q := pack (atStage hQ r) v
  have hq : payload q = pay r.stage v := payPack _ _
  have hs : P751.get (table j s) q = germ k x := by
    rw [read_table s r v hq, rebase p x]
    exact germ_eq.mpr (hx.mono fun _ hi => min_eq_left hi)
  have ht : P751.get (table j t) q = germ k y := by
    rw [read_table t r v hq, rebase p y]
    exact germ_eq.mpr (hy.mono fun _ hi => min_eq_left hi)
  rw [← hs, ← ht]
  exact hc q

end WriteObstruction

end

noncomputable section

open scoped Classical

namespace WriteObstruction

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal Conjectures.Bsd.R12EngineLift
open W1 (Scale)
open W2 W2.ScaleExt GermKit
open W2.HX (Sig)
open Conjectures.Bsd.ErXtrClean.XTR (ceilR le_ceilR int_neg)
open Conjectures.Bsd.ErXtrClean.XTR.Player (internal_le nat_z_nn nat_z_real real_one_nat)

namespace BinaryProof

variable {H : Scale} {κ : Sig H} {C : HXSysGlobal H κ} {O : C.Obj}

def cut (a : O.Sub) (x : Hy ℝ) : O.Sub :=
  if x ≤ 0 then ⊤ else if x ≤ 1 then a else ⊥

theorem patch_level {Q : Probe} {x : Q → fixed ℝ} (hx : IsInternal x) (c : Hy ℝ)
    {a b : Q → O.Sub} (ha : Plot (I := Q) a) (hb : Plot (I := Q) b) :
    Plot (I := Q) (fun q => if (x q : Hy ℝ) ≤ c then a q else b q) := by
  obtain ⟨u, hu⟩ := internal_le hx (internalConst Q.obj (B := fixed ℝ) c)
  refine Space.patch _ u ha hb ?_ ?_
  · intro q h
    simp only [ite_eq_left ((hu q).mp h)]
  · intro q h
    simp only [ite_eq_right (mt (hu q).mpr h)]

theorem legal_cuts (F : Hy ℕ → O.Sub) (l : LegalFam (I := fixed ℕ) F) :
    LegalFam (fun i : fixed ℕ => fun x : fixed ℝ => cut (F i) x) := by
  intro P u Q v x hx
  have hF : Plot (I := Q) (fun q => F (ieval u (ieval v q))) := by
    have h := l Q (icomp u v)
    simp only [compEval] at h
    exact h
  have htop : Plot (I := Q) (fun _ => (⊤ : O.Sub)) :=
    (C.zoneAll _).legal_all _ Q
  have hbot : Plot (I := Q) (fun _ => (⊥ : O.Sub)) :=
    (C.zoneAll _).legal_all _ Q
  exact patch_level hx 0 htop (patch_level hx 1 hF hbot)

theorem decreasing (a : O.Sub) : Antitone (cut a) := by
  intro x y h
  unfold cut
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx]
    exact le_top
  rw [ite_eq_right hx, ite_eq_right (mt h.trans hx)]
  by_cases hy : y ≤ 1
  · rw [ite_eq_left hy, ite_eq_left (h.trans hy)]
  · rw [ite_eq_right hy]
    exact bot_le

theorem ceil_test (x : Hy ℝ) (n : ℤ) :
    ceilR x ≤ std (n : ℝ) ↔ x ≤ std (n : ℝ) := by
  refine ⟨(le_ceilR x).trans, ?_⟩
  obtain ⟨j, f, rfl⟩ := hy_single_germ x
  rw [← germ_const j, ceilR, hintToReal, hyMap_germ, hyMap_germ]
  intro h
  apply (hyPred₂_iff (· ≤ ·)).mpr
  filter_upwards [(hyPred₂_iff (· ≤ ·)).mp h] with i hi
  exact Int.cast_le.mpr (Int.ceil_le.mpr hi)

theorem whole (a : O.Sub) (x : Hy ℝ) : cut a (ceilR x) = cut a x := by
  have hz : ceilR x ≤ 0 ↔ x ≤ 0 := by
    have h := ceil_test x 0
    rw [Int.cast_zero] at h
    exact h
  have ho : ceilR x ≤ 1 ↔ x ≤ 1 := by
    have h := ceil_test x 1
    rw [Int.cast_one] at h
    exact h
  simp only [cut, hz, ho]

theorem unit_radius (H : Scale) : H.Mod (hintToReal (hnatToInt 1)) := by
  rw [nat_z_real, real_one_nat]
  exact mod_one H

theorem flags (F : Hy ℕ → O.Sub) (l : LegalFam (I := fixed ℕ) F) :
    ∃ Y : fixed ℕ → Flag O, Flag.LegalFamily Y ∧
      (∀ i, (Y i).ZOn (-(hnatToInt 1)) (hnatToInt 1)) ∧
      ∀ i x, (Y i).cut x = cut (F i) x := by
  refine Conjectures.Bsd.R12EngineLift.XTR.decode_integer (nat_z_nn 1) (unit_radius H)
    (fun i : fixed ℕ => cut (F i)) (legal_cuts F l)
    (fun i => decreasing _) (fun i => whole _) ?_ ?_
  · intro i x h
    rw [int_neg, nat_z_real, real_one_nat] at h
    exact ite_eq_left (h.trans (neg_nonpos.mpr zero_le_one))
  · intro i x h
    rw [nat_z_real, real_one_nat] at h
    rw [cut, ite_eq_right (zero_lt_one.trans h).not_ge, ite_eq_right h.not_ge]

end BinaryProof

end WriteObstruction

end

noncomputable section

open scoped Classical

namespace WriteObstruction

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal Conjectures.Bsd.R12EngineLift
open W1 (Scale)
open W2 W2.ScaleExt GermKit
open W2.HX (Sig)
open Conjectures.Bsd.ErXtrClean.XTR (iterCap)
open Conjectures.Bsd.ErXtrClean.XTR.Player (nat_z_nn real_one_nat real_add_nat real_nat_nn)

namespace BinaryProof

variable {H : Scale} {κ : Sig H} {C : HXSysGlobal H κ} {O : C.Obj}

theorem real_zero : hnatToReal 0 = 0 := by
  change hyMap (fun n : ℕ => (n : ℝ)) (std 0) = std 0
  rw [hyMap_std, Nat.cast_zero]

theorem internal_real {I : Obj.{0}} {t : I → fixed ℕ} (ht : IsInternal t) :
    IsInternal (A := I) (B := fixed ℝ) (fun i => hnatToReal (t i)) := by
  have e : (fun i => hnatToReal (t i)) =
      (fun i => hyMap₂ (fun a _ : ℕ => (a : ℝ)) (t i) (t i)) := by
    funext i
    obtain ⟨j, f, h⟩ := hy_single_germ (t i)
    rw [← h, hnatToReal, hyMap_germ, hyMap₂_germ]
  rw [e]
  exact Conjectures.Bsd.ErXtrClean.XTR.Scan.binaryInternal _ ht ht

theorem read_plot {X : Solo → fixed ℕ → Flag O} (hx : Flag.LegalField X)
    (Q : Probe) (s t : Q → fixed ℕ) (hs : IsInternal (A := Q.obj) s)
    (ht : IsInternal (A := Q.obj) t) :
    Plot (I := Q) (fun q => (X solo (s q)).cut (hnatToReal (t q))) := by
  have h := (hx Q _ s (internalConst Q.obj solo) hs).1
  have hm := h Q (iid Q.obj) _ (internal_real ht)
  simp only [idEval] at hm
  exact hm

variable {A Y Z : Flag O} {a : O.Sub}

theorem keep (h : Flag.Adds A Y Z) (hy : ∀ x, Y.cut x = cut a x) (x : Hy ℝ) :
    A.cut x ≤ Z.cut x := by
  have k := (h x _).mp le_rfl x 0 (by simp)
  rwa [hy, cut, ite_eq_left le_rfl, inf_top_eq] at k

theorem step (h : Flag.Adds A Y Z) (hy : ∀ x, Y.cut x = cut a x) (x : Hy ℝ) :
    Z.cut (x+1) = A.cut (x+1) ⊔ (A.cut x ⊓ a) := by
  apply le_antisymm
  · apply (h (x+1) _).mpr
    intro u v huv
    rw [hy, cut]
    by_cases low : v ≤ 0
    · have hu := huv.trans (add_le_of_nonpos_right low)
      exact inf_le_left.trans ((A.antitone hu).trans le_sup_left)
    rw [ite_eq_right low]
    by_cases mid : v ≤ 1
    · rw [ite_eq_left mid]
      have hu : x ≤ u := le_of_add_le_add_right (huv.trans (add_le_add le_rfl mid))
      exact (inf_le_inf (A.antitone hu) le_rfl).trans le_sup_right
    · rw [ite_eq_right mid]
      exact inf_le_right.trans bot_le
  · refine sup_le (keep h hy _) ?_
    have k := (h (x+1) _).mp le_rfl x 1 le_rfl
    rwa [hy, cut, ite_eq_right zero_lt_one.not_ge, ite_eq_left le_rfl] at k

end BinaryProof

theorem binary_table {H : Scale} {κ : Sig H} {C : HXSysGlobal H κ} [EngineHxLaws C] {O : C.Obj}
    (w : Conjectures.Bsd.R12EngineLift.XTR.Writes O) (F : Hy ℕ → O.Sub)
    (l : LegalFam (I := fixed ℕ) F) :
    ∃ X : Hy ℕ → Hy ℕ → O.Sub,
      (∀ (Q : Probe) (s t : Q → Hy ℕ), IsInternal (A := Q.obj) (B := fixed ℕ) s →
        IsInternal (A := Q.obj) (B := fixed ℕ) t →
        Plot (I := Q) (fun q => X (s q) (t q))) ∧
      (∀ b, X 0 (b+1) = ⊥) ∧ X 0 0 = ⊤ ∧
      (∀ t, t < Conjectures.Bsd.ErXtrClean.XTR.iterCap → X t 0 ≤ X (t+1) 0) ∧
      (∀ t, t < Conjectures.Bsd.ErXtrClean.XTR.iterCap → ∀ b,
        X (t+1) (b+1) = X t (b+1) ⊔ (X t b ⊓ F t)) := by
  let _ : Testable Solo := smallFixed Unit
  obtain ⟨Y, ly, byY, hy⟩ := BinaryProof.flags F l
  have lf : Flag.LegalField (I := Solo) (J := fixed ℕ) (fun _ i => Y i) :=
    ly.field (fun _ i => i) (fun _ _ _ _ hi => hi)
  obtain ⟨X, hx, _, zero, add⟩ := w O (Conjectures.Bsd.R12EngineLift.XTR.Stack.refl O)
    Solo iterCap (hnatToInt 1) le_rfl (nat_z_nn 1) (BinaryProof.unit_radius H)
    (fun _ i => Y i) lf (fun _ => byY)
  refine ⟨fun s t => (X solo s).cut (hnatToReal t), BinaryProof.read_plot hx, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro b
    rw [zero, Conjectures.Bsd.R12EngineLift.Flag.zeroCut, real_add_nat, real_one_nat]
    exact ite_eq_right (add_pos_of_nonneg_of_pos (real_nat_nn b) zero_lt_one).not_ge
  · rw [BinaryProof.real_zero, zero, Conjectures.Bsd.R12EngineLift.Flag.zeroCut, ite_eq_left le_rfl]
  · intro t ht
    exact BinaryProof.keep (add solo t ht) (hy t) _
  · intro t ht b
    rw [real_add_nat b, real_one_nat]
    exact BinaryProof.step (add solo t ht) (hy t) _

end WriteObstruction

end
