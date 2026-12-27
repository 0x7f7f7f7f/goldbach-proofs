import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Setup

/- Construction and rigidity of a marked representation of a binary cut. -/

noncomputable section

open P751 Module
open scoped Classical

namespace WriteObstruction

namespace PatternProof

structure Carries (t : ℕ) (A : L) (F : ℕ → L) (B : L) (Y : ℕ → L) (f : E) : Prop where
  base : ∀ a ∈ A, f a ∈ B
  flag : ∀ i < t, ∀ a ∈ F i, f a ∈ Y i

theorem Carries.comp {t : ℕ} {A B C : L} {F Y Z : ℕ → L} {f g : E}
    (hg : Carries t B Y C Z g) (hf : Carries t A F B Y f) :
    Carries t A F C Z (g.comp f) :=
  ⟨fun a ha => hg.base _ (hf.base a ha),
   fun i hi a ha => hg.flag i hi _ (hf.flag i hi a ha)⟩

theorem cut_zero (A : L) (F : ℕ → L) (t : ℕ) : stepCut A F t 0 = A := by
  cases t <;> rfl

theorem Carries.cut {t : ℕ} {A B : L} {F Y : ℕ → L} {f : E}
    (h : Carries t A F B Y f) (k : ℕ) {x : V} (hx : x ∈ stepCut A F t k) :
    f x ∈ stepCut B Y t k := by
  induction t generalizing k x with
  | zero =>
    cases k with
    | zero => exact h.base _ hx
    | succ k => simp [stepCut] at hx ⊢; rw [hx, map_zero]
  | succ t ih =>
    have h' : Carries t A F B Y f := ⟨h.base, fun i hi => h.flag i (by omega)⟩
    cases k with
    | zero => exact h.base _ hx
    | succ k =>
      rw [stepCut] at hx ⊢
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_, ih h' _ hy, _, ⟨ih h' _ hz.1,
        h.flag t (by omega) _ hz.2⟩, rfl⟩

theorem cut_above (A : L) (F : ℕ → L) {t k : ℕ} (h : t < k) :
    stepCut A F t k = ⊥ := by
  induction t generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ t ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [stepCut, ih (show t < k + 1 by omega), ih (show t < k by omega)]
      simp

theorem cut_diag (A : L) (F : ℕ → L) (t : ℕ) (x : V) :
    x ∈ stepCut A F t t ↔ x ∈ A ∧ ∀ i < t, x ∈ F i := by
  induction t with
  | zero => simp [stepCut]
  | succ t ih =>
    rw [stepCut, cut_above A F (Nat.lt_succ_self t), bot_sup_eq, Submodule.mem_inf, ih]
    exact ⟨fun h => ⟨h.1.1, fun i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (h.1.2 i) (fun e => e.symm ▸ h.2)⟩,
      fun h => ⟨⟨h.1, fun i hi => h.2 i (by omega)⟩, h.2 t (by omega)⟩⟩

def ExactAt (t k : ℕ) (p : Pattern) : Prop :=
  p.t = t ∧ p.k = k ∧ finrank ℚ p.D.val = t.choose k ∧
    p.v ∉ stepCut p.D.val p.F t (k + 1)

theorem boundary (t k : ℕ) (hk : k = 0 ∨ k = t) : ∃ p, ExactAt t k p := by
  let u : V := Finsupp.single 0 1
  let A : L := P751.Std.unit.val
  let F : ℕ → L := fun _ => if k = 0 then ⊥ else A
  have hu : u ∈ A := Submodule.subset_span (Set.mem_singleton u)
  have hn : u ≠ 0 := by simp [u]
  have hf : ∀ i, F i ≤ A := by
    intro i
    simp only [F]
    split <;> simp
  have hr : u ∈ stepCut A F t k := by
    by_cases h : k = 0
    · rw [h, cut_zero]
      exact hu
    · rw [hk.resolve_left h, cut_diag]
      exact ⟨hu, fun i _ => by simpa [F, h] using hu⟩
  have hupp : u ∉ stepCut A F t (k + 1) := by
    rcases hk with h | h
    · have he : F = fun _ => ⊥ := by simp [F, h]
      rw [he, h]
      have hz : stepCut A (fun _ => ⊥) t 1 = ⊥ := by
        clear hr
        induction t with
        | zero => rfl
        | succ t ih => rw [stepCut, ih]; simp
      rw [hz]
      exact fun hm => hn ((Submodule.mem_bot ℚ).mp hm)
    · rw [h, cut_above A F (Nat.lt_succ_self t)]
      exact fun hm => hn ((Submodule.mem_bot ℚ).mp hm)
  refine ⟨⟨P751.Std.unit, F, hf, u, hu, hn, t, k, by omega, hr, ?_, ?_⟩,
    rfl, rfl, ?_, hupp⟩
  · intro B Y _ x hx
    have hb : x ∈ B ∧ (k ≠ 0 → ∀ i < t, x ∈ Y i) := by
      by_cases h : k = 0
      · rw [h, cut_zero] at hx
        exact ⟨hx, fun h' => (h' h).elim⟩
      · rw [hk.resolve_left h, cut_diag] at hx
        exact ⟨hx.1, fun _ => hx.2⟩
    let f : E := (Finsupp.lapply (R := ℚ) (M := ℚ) (0 : ℕ)).smulRight x
    refine ⟨f, ?_, fun a _ => B.smul_mem (a 0) hb.1, ?_⟩
    · change (u 0) • x = x
      simp [u]
    · intro i hi a ha
      by_cases h : k = 0
      · simp [F, h] at ha
        rw [ha, map_zero]
        exact (Y i).zero_mem
      · exact (Y i).smul_mem (a 0) (hb.2 h i hi)
  · intro f fix _ _ a ha
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
      (show a ∈ Submodule.span ℚ ({u} : Set V) from ha)
    exact ⟨_, A.smul_mem c hu, by rw [map_smul, fix]⟩
  · change finrank ℚ (Submodule.span ℚ ({u} : Set V)) = t.choose k
    rw [finrank_span_singleton hn]
    rcases hk with h | h <;> simp [h]

end PatternProof

end WriteObstruction

end

noncomputable section

open P751 Module
open scoped Classical

namespace WriteObstruction

namespace PatternProof

structure Blocks where
  l : E
  r : E
  fst : E
  snd : E
  fl (x : V) : fst (l x) = x
  fr (x : V) : fst (r x) = 0
  sl (x : V) : snd (l x) = 0
  sr (x : V) : snd (r x) = x

theorem have_blocks : Nonempty Blocks := by
  obtain ⟨p, e, h⟩ := P751.Std.splitEx Bool
  refine ⟨⟨e false, e true, p false, p true, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    intro x
    rw [← mul_apply_eq_comp, h]
    simp

namespace Blocks

variable (s : Blocks)

def join (A B : L) : L := A.map s.l ⊔ B.map s.r

def pair (x y : V) : V := s.l x + s.r y

theorem fst_pair (x y : V) : s.fst (s.pair x y) = x := by
  rw [pair, map_add, s.fl, s.fr, add_zero]

theorem snd_pair (x y : V) : s.snd (s.pair x y) = y := by
  rw [pair, map_add, s.sl, s.sr, zero_add]

theorem in_l {A B : L} {x : V} (h : x ∈ A) : s.l x ∈ s.join A B :=
  le_sup_left (a := A.map s.l) (show s.l x ∈ A.map s.l from ⟨x, h, rfl⟩)

theorem in_r {A B : L} {y : V} (h : y ∈ B) : s.r y ∈ s.join A B :=
  le_sup_right (b := B.map s.r) (show s.r y ∈ B.map s.r from ⟨y, h, rfl⟩)

theorem in_pair {A B : L} {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    s.pair x y ∈ s.join A B :=
  (s.join A B).add_mem (s.in_l hx) (s.in_r hy)

theorem parts {A B : L} {z : V} (hz : z ∈ s.join A B) :
    s.fst z ∈ A ∧ s.snd z ∈ B ∧ s.pair (s.fst z) (s.snd z) = z := by
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
  change s.fst (s.pair x y) ∈ A ∧ s.snd (s.pair x y) ∈ B ∧
    s.pair (s.fst (s.pair x y)) (s.snd (s.pair x y)) = s.pair x y
  rw [s.fst_pair, s.snd_pair]
  exact ⟨hx, hy, rfl⟩

def space (p q : Pattern) : P751.Std.Flat :=
  ⟨s.join p.D.val q.D.val, by unfold join; infer_instance⟩

theorem dim_space (p q : Pattern) :
    finrank ℚ (s.space p q).val = finrank ℚ p.D.val + finrank ℚ q.D.val := by
  have il : Function.Injective s.l := Function.LeftInverse.injective s.fl
  have ir : Function.Injective s.r := Function.LeftInverse.injective s.sr
  have hbot : p.D.val.map s.l ⊓ q.D.val.map s.r = ⊥ := by
    apply eq_bot_iff.mpr
    rintro z ⟨⟨x, _, rfl⟩, ⟨y, _, he⟩⟩
    have h := congrArg s.fst he
    rw [s.fr, s.fl] at h
    rw [← h, map_zero]
    exact Submodule.zero_mem _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (p.D.val.map s.l) (q.D.val.map s.r)
  rw [hbot, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective s.l il p.D.val).finrank_eq,
      ← (Submodule.equivMapOfInjective s.r ir q.D.val).finrank_eq] at h
  exact h

def flags (t : ℕ) (p q : Pattern) (i : ℕ) : L :=
  if i < t then s.join (p.F i) (q.F i) else Submodule.span ℚ ({s.r q.v} : Set V)

theorem last (t : ℕ) (p q : Pattern) : s.r q.v ∈ s.flags t p q t := by
  rw [flags, ite_eq_right (lt_irrefl _)]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem sub (t : ℕ) (p q : Pattern) (i : ℕ) : s.flags t p q i ≤ (s.space p q).val := by
  rw [flags]
  split
  · intro z hz
    obtain ⟨hx, hy, he⟩ := s.parts hz
    rw [← he]
    exact s.in_pair (p.sub i hx) (q.sub i hy)
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (s.in_r q.hv))

theorem incl_l (t : ℕ) (p q : Pattern) :
    Carries t p.D.val p.F (s.space p q).val (s.flags t p q) s.l := by
  refine ⟨fun _ hx => s.in_l hx, ?_⟩
  intro i hi x hx
  rw [flags, ite_eq_left hi]
  exact s.in_l hx

theorem incl_r (t : ℕ) (p q : Pattern) :
    Carries t q.D.val q.F (s.space p q).val (s.flags t p q) s.r := by
  refine ⟨fun _ hx => s.in_r hx, ?_⟩
  intro i hi x hx
  rw [flags, ite_eq_left hi]
  exact s.in_r hx

theorem proj_l (t : ℕ) (p q : Pattern) :
    Carries t (s.space p q).val (s.flags t p q) p.D.val p.F s.fst := by
  refine ⟨fun _ hx => (s.parts hx).1, ?_⟩
  intro i hi x hx
  rw [flags, ite_eq_left hi] at hx
  exact (s.parts hx).1

theorem proj_r (t : ℕ) (p q : Pattern) :
    Carries t (s.space p q).val (s.flags t p q) q.D.val q.F s.snd := by
  refine ⟨fun _ hx => (s.parts hx).2.1, ?_⟩
  intro i hi x hx
  rw [flags, ite_eq_left hi] at hx
  exact (s.parts hx).2.1

end Blocks

end PatternProof

end WriteObstruction

end

noncomputable section

open P751 Module
open scoped Classical

namespace WriteObstruction

namespace PatternProof

theorem Carries.sub {t : ℕ} {A B : L} {F Y : ℕ → L} {f g : E}
    (hf : Carries t A F B Y f) (hg : Carries t A F B Y g) :
    Carries t A F B Y (f - g) :=
  ⟨fun _ hx => B.sub_mem (hf.base _ hx) (hg.base _ hx),
   fun i hi x hx => (Y i).sub_mem (hf.flag i hi x hx) (hg.flag i hi x hx)⟩

/-- An automorphism of the finite space preserving each flag
also preserves each flag in the reverse direction. -/
theorem inverse_on (p : Pattern) {a : E} (ha : Carries p.t p.D.val p.F p.D.val p.F a)
    (fix : a p.v = p.v) :
    ∃ g : E, Carries p.t p.D.val p.F p.D.val p.F g ∧ ∀ x ∈ p.D.val, a (g x) = x := by
  let b : Module.End ℚ p.D.val := a.restrict ha.base
  have onto : Function.Surjective b := by
    intro x
    obtain ⟨y, hy, he⟩ := p.rigid a fix ha.base ha.flag x x.property
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have inj := LinearMap.injective_iff_surjective.mpr onto
  let e := LinearEquiv.ofBijective b ⟨inj, onto⟩
  let π := (P751.Std.P p.D).codRestrict p.D.val (P751.Std.pm p.D)
  let g : E := p.D.val.subtype.comp (e.symm.toLinearMap.comp π)
  have gm (x : V) : g x ∈ p.D.val := (e.symm (π x)).property
  have right (x : V) (hx : x ∈ p.D.val) : a (g x) = x := by
    have he : a (g x) = P751.Std.P p.D x :=
      congrArg Subtype.val (e.apply_symm_apply (π x))
    exact he.trans (P751.Std.pf p.D hx)
  refine ⟨g, ⟨fun x _ => gm x, ?_⟩, right⟩
  intro i hi x hx
  let _ := Submodule.finiteDimensional_of_le (p.sub i)
  let c : Module.End ℚ (p.F i) := a.restrict (ha.flag i hi)
  have injD {y z : V} (hy : y ∈ p.D.val) (hz : z ∈ p.D.val) (h : a y = a z) :
      y = z :=
    congrArg Subtype.val (inj (a₁ := ⟨y, hy⟩) (a₂ := ⟨z, hz⟩) (Subtype.ext h))
  have ic : Function.Injective c := by
    intro y z h
    exact Subtype.ext (injD (p.sub i y.property) (p.sub i z.property) (congrArg Subtype.val h))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective ic ⟨x, hx⟩
  have hxy : a (g x) = a y :=
    (right x (p.sub i hx)).trans (congrArg Subtype.val hy).symm
  rw [injD (gm x) (p.sub i y.property) hxy]
  exact y.property

namespace Blocks

variable (s : Blocks) {p q : Pattern} {t k : ℕ}

/-- The right mark cannot move along its line: the compensating
displacement would land in the next cut of the right space. -/
theorem fix_right (hp : ExactAt t (k+1) p) (hq : ExactAt t k q) (f : E)
    (hf : Carries (t+1) (s.space p q).val (s.flags t p q)
      (s.space p q).val (s.flags t p q) f)
    (fix : f (s.pair p.v q.v) = s.pair p.v q.v) : f (s.r q.v) = s.r q.v := by
  have hz := hf.flag t (Nat.lt_succ_self t) _ (s.last t p q)
  rw [flags, ite_eq_right (lt_irrefl _)] at hz
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hz
  have old : Carries t (s.space p q).val (s.flags t p q)
      (s.space p q).val (s.flags t p q) f :=
    ⟨hf.base, fun i hi => hf.flag i (by omega)⟩
  have hrun := p.run
  rw [hp.1, hp.2.1] at hrun
  have hc : s.snd (f (s.l p.v)) ∈ stepCut q.D.val q.F t (k+1) :=
    ((s.proj_r t p q).comp (old.comp (s.incl_l t p q))).cut _ hrun
  have he := congrArg s.snd fix
  rw [s.snd_pair, pair, map_add, ← hd, map_add, map_smul, s.sr] at he
  have hv : s.snd (f (s.l p.v)) = (1 - d) • q.v := by
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq he
  rw [hv] at hc
  have h1 : d = 1 := by
    by_contra hn
    exact hq.2.2.2 ((Submodule.smul_mem_iff _ (sub_ne_zero.mpr (Ne.symm hn))).mp hc)
  rw [← hd, h1, one_smul]

theorem onto (ht : p.t = t) (hu : q.t = t) (f : E)
    (hf : Carries t (s.space p q).val (s.flags t p q)
      (s.space p q).val (s.flags t p q) f)
    (hl : f (s.l p.v) = s.l p.v) (hr : f (s.r q.v) = s.r q.v) :
    ∀ z ∈ (s.space p q).val, ∃ w ∈ (s.space p q).val, f w = z := by
  let a := s.fst.comp (f.comp s.l)
  have ha : Carries t p.D.val p.F p.D.val p.F a :=
    (s.proj_l t p q).comp (hf.comp (s.incl_l t p q))
  have af : a p.v = p.v := by
    change s.fst (f (s.l p.v)) = _
    rw [hl, s.fl]
  obtain ⟨g, hg, right⟩ := inverse_on p (a := a) (ht.symm ▸ ha) af
  rw [ht] at hg
  -- Correct the first component, then apply rigidity on the second.
  let b := s.fst.comp (f.comp s.r)
  have hb : Carries t q.D.val q.F p.D.val p.F b :=
    (s.proj_l t p q).comp (hf.comp (s.incl_r t p q))
  let j := s.r - s.l.comp (g.comp b)
  have hj : Carries t q.D.val q.F (s.space p q).val (s.flags t p q) j :=
    (s.incl_r t p q).sub ((s.incl_l t p q).comp (hg.comp hb))
  have vanish (y : V) (hy : y ∈ q.D.val) : s.fst (f (j y)) = 0 := by
    change s.fst (f (s.r y - s.l (g (b y)))) = 0
    rw [map_sub, map_sub]
    exact sub_eq_zero.mpr (right _ (hb.base y hy)).symm
  let d := s.snd.comp (f.comp j)
  have hd : Carries t q.D.val q.F q.D.val q.F d :=
    (s.proj_r t p q).comp (hf.comp hj)
  have df : d q.v = q.v := by
    change s.snd (f (s.r q.v - s.l (g (s.fst (f (s.r q.v)))))) = q.v
    rw [hr, s.fr, map_zero, map_zero, sub_zero, hr, s.sr]
  rw [← hu] at hd
  intro z hz
  let x := g (s.fst z)
  have hx := hg.base _ (s.parts hz).1
  have hlx : s.l x ∈ (s.space p q).val := s.in_l hx
  let w := z - f (s.l x)
  have hw : w ∈ (s.space p q).val := (s.space p q).val.sub_mem hz (hf.base _ hlx)
  have hw0 : s.fst w = 0 := by
    rw [show w = z - f (s.l x) from rfl, map_sub]
    exact sub_eq_zero.mpr (right _ (s.parts hz).1).symm
  obtain ⟨y, hy, he⟩ := q.rigid d df hd.base hd.flag _ (s.parts hw).2.1
  have hjy := hj.base _ hy
  have eq : f (j y) = w := by
    have hrec := (s.parts (hf.base _ hjy)).2.2
    change s.snd (f (j y)) = s.snd w at he
    rw [vanish y hy, he, ← hw0] at hrec
    exact hrec.symm.trans (s.parts hw).2.2
  refine ⟨s.l x + j y, (s.space p q).val.add_mem hlx hjy, ?_⟩
  rw [map_add, eq]
  exact add_sub_cancel _ _

end Blocks

end PatternProof

end WriteObstruction

end

noncomputable section

open P751 Module
open scoped Classical

namespace WriteObstruction

namespace PatternProof
namespace Blocks

variable (s : Blocks) {p q : Pattern} {t k : ℕ}

theorem extend (hp : ExactAt t (k+1) p) (hq : ExactAt t k q)
    (B : L) (Y : ℕ → L) (inside : ∀ i, Y i ≤ B) (x : V)
    (hx : x ∈ stepCut B Y (t+1) (k+1)) :
    ∃ f : E, f (s.pair p.v q.v) = x ∧
      Carries (t+1) (s.space p q).val (s.flags t p q) B Y f := by
  rw [stepCut] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have up := p.universal B Y inside y
  have uq := q.universal B Y inside z
  rw [hp.1, hp.2.1] at up
  rw [hq.1, hq.2.1] at uq
  obtain ⟨a, ha, ma, fa⟩ := up hy
  obtain ⟨b, hb, mb, fb⟩ := uq hz.1
  let f := a.comp s.fst + b.comp s.snd
  refine ⟨f, ?_, ?_, ?_⟩
  · change a (s.fst (s.pair p.v q.v)) + b (s.snd (s.pair p.v q.v)) = _
    rw [s.fst_pair, s.snd_pair, ha, hb]
  · intro w hw
    exact B.add_mem (ma _ (s.parts hw).1) (mb _ (s.parts hw).2.1)
  · intro i hi w hw
    rw [flags] at hw
    by_cases h : i < t
    · rw [ite_eq_left h] at hw
      exact (Y i).add_mem (fa i h _ (s.parts hw).1) (fb i h _ (s.parts hw).2.1)
    · rw [ite_eq_right h] at hw
      have hei : i = t := by omega
      subst i
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_smul]
      apply (Y t).smul_mem
      change a (s.fst (s.r q.v)) + b (s.snd (s.r q.v)) ∈ Y t
      rw [s.fr, s.sr, map_zero, zero_add, hb]
      exact hz.2

theorem next_cut (hp : ExactAt t (k+1) p) (q : Pattern) :
    s.pair p.v q.v ∉ stepCut (s.space p q).val (s.flags t p q) (t+1) (k+1+1) := by
  intro h
  rw [stepCut] at h
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp h
  have hy' := hy.2
  rw [flags, ite_eq_right (lt_irrefl _)] at hy'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy'
  have he' := congrArg s.fst he
  rw [map_add, map_smul, s.fr, smul_zero, add_zero, s.fst_pair] at he'
  apply hp.2.2.2
  rw [← he']
  exact (s.proj_l t p q).cut _ hx

theorem combine (s : Blocks) (hp : ExactAt t (k+1) p) (hq : ExactAt t k q) :
    ∃ r, ExactAt (t+1) (k+1) r := by
  have hn : s.pair p.v q.v ≠ 0 := by
    intro he
    have h := congrArg s.fst he
    rw [s.fst_pair, map_zero] at h
    exact p.ne h
  have hk := q.kt
  rw [hq.1, hq.2.1] at hk
  refine ⟨⟨s.space p q, s.flags t p q, s.sub t p q, s.pair p.v q.v,
      s.in_pair p.hv q.hv, hn, t+1, k+1, Nat.succ_le_succ hk, ?_, ?_, ?_⟩,
    rfl, rfl, ?_, s.next_cut hp q⟩
  · have hx := p.run
    have hy := q.run
    rw [hp.1, hp.2.1] at hx
    rw [hq.1, hq.2.1] at hy
    rw [stepCut]
    exact Submodule.mem_sup.mpr ⟨_, (s.incl_l t p q).cut _ hx, _,
      ⟨(s.incl_r t p q).cut _ hy, s.last t p q⟩, rfl⟩
  · intro B Y inside x hx
    obtain ⟨f, fix, hf⟩ := s.extend hp hq B Y inside x hx
    exact ⟨f, fix, hf.base, hf.flag⟩
  · intro f fix base flag
    have hr := s.fix_right hp hq f ⟨base, flag⟩ fix
    rw [pair, map_add, hr] at fix
    exact s.onto hp.1 hq.1 f ⟨base, fun i hi => flag i (by omega)⟩ (add_right_cancel fix) hr
  · change finrank ℚ (s.space p q).val = (t+1).choose (k+1)
    rw [s.dim_space, hp.2.2.1, hq.2.2.1, Nat.choose_succ_succ, add_comm]

end Blocks

theorem all_patterns (t k : ℕ) (h : k ≤ t) : ∃ p, ExactAt t k p := by
  induction t generalizing k with
  | zero => exact boundary 0 k (Or.inl (by omega))
  | succ t ih =>
    cases k with
    | zero => exact boundary _ _ (Or.inl rfl)
    | succ k =>
      by_cases he : k = t
      · exact boundary _ _ (Or.inr (by omega))
      obtain ⟨p, hp⟩ := ih (k+1) (by omega)
      obtain ⟨q, hq⟩ := ih k (by omega)
      obtain ⟨s⟩ := have_blocks
      exact s.combine hp hq

theorem lower (m : ℕ) : 2^m ≤ (2*m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ 2 m]
    change 2^m * 2 ≤ (2*m).succ.succ.choose m.succ
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ (2*m) m]
    rw [mul_two]
    exact Nat.add_le_add (ih.trans (Nat.choose_le_choose m (Nat.le_succ (2*m))))
      (ih.trans (Nat.le_add_right _ _))

end PatternProof

theorem pattern_exists (m : ℕ) :
    ∃ p : Pattern, p.t = 2*m ∧ p.k = m ∧ 2^m ≤ finrank ℚ p.D.val ∧
      finrank ℚ p.D.val ≤ 4^m := by
  obtain ⟨p, ht, hk, hd, _⟩ := PatternProof.all_patterns (2*m) m (by omega)
  refine ⟨p, ht, hk, ?_⟩
  rw [hd]
  exact ⟨PatternProof.lower m, Nat.centralBinom_le_four_pow m⟩

end WriteObstruction

end
