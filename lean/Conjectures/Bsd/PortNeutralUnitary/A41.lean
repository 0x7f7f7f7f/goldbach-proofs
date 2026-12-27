import Conjectures.Bsd.PortNeutralUnitary.A40

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C08.Approx.Readout.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
namespace Readout
variable {R : Type*} [Ring R] {I L : Type*}

def op (list : List I) (a : I → R) : R := (list.map a).prod

@[simp] theorem op_nil (a : I → R) : op [] a = 1 := rfl

@[simp] theorem op_cons (i : I) (list : List I) (a : I → R) :
    op (i :: list) a = a i * op list a := rfl

theorem op_congr {a b : I → R} {list : List I} (h : ∀ i ∈ list, a i = b i) :
    op list a = op list b :=
  congrArg List.prod (List.map_congr_left h)

def word (p : I → L → R) (list : List I) (x : I → L) :=
  op list fun i => p i (x i)

theorem op_fix {list : List I} {a : I → R} {v : R}
    (h : ∀ i ∈ list, a i * v = v) : op list a * v = v := by
  induction list with
  | nil => simp
  | cons i list ih =>
    rw [op_cons, mul_assoc, ih (fun j hj => h j (by simp [hj])), h i (by simp)]

def Separator (f : L → R) : Prop := ∀ v : R, (∀ l, f l * v = 0) → v = 0

theorem separator_of_meas [Fintype L] {f : L → R}
    (hf : CompleteOrthogonalIdempotents f) : Separator f := by
  intro v h
  have hz : (∑ l, f l) * v = 0 := by simp [Finset.sum_mul, h]
  simpa [hf.complete] using hz

theorem separator_word [Nonempty L] {p : I → L → R}
    (h : ∀ i, Separator (p i)) {list : List I} (nd : list.Nodup) :
    Separator (word p list) := by
  classical
  induction list with
  | nil =>
    intro v hv
    simpa [word] using hv (Classical.ofNonempty)
  | cons i list ih =>
    obtain ⟨hi, nd⟩ := List.nodup_cons.mp nd
    intro v hv
    apply ih nd
    intro x
    apply h i
    intro l
    have hh := hv (Function.update x i l)
    rw [word, op_cons, Function.update_self, mul_assoc] at hh
    rw [word, op_congr (b := fun j => p j (Function.update x i l j))]
    · exact hh
    · intro j hj
      rw [Function.update_of_ne (by rintro rfl; contradiction)]
variable [Lab R]

theorem Separator.bound [Fintype L] {f : L → R} (hf : Separator f) (U : Cut R) :
    mass U ≤ ∑ l, out (f l) U := by
  have he : Finset.univ.inf (fun l => ker (f l)) = ⊥ := by
    refine le_bot_iff.mp ?_
    intro v hv
    exact Cut.mem_bot.mpr (hf v (fun l =>
      mem_ker.mp (Cut.mem_inf_finset.mp hv l (Finset.mem_univ _))))
  exact (U.mass_inf_kers Finset.univ f).trans (by rw [he]; simp)
section

def intersection (a : I → R) (U : Cut R) (s : Finset I) :=
  U ⊓ s.inf fun i => im (a i)

@[simp] theorem mem_intersection {a : I → R} {U : Cut R} {s : Finset I} {v : R} :
    v ∈ intersection a U s ↔ v ∈ U ∧ ∀ i ∈ s, v ∈ im (a i) := by simp [intersection]
variable [DecidableEq I]

theorem refine_bound (a : I → R) (ha : ∀ i, IsIdempotentElem (a i))
    (U : Cut R) (s : Finset I) (i : I) :
    out (a i) (intersection a U s) ≤
      mass (intersection a U (insert i s)) + leak (a i) U +
        ∑ j ∈ s, out (cm (a j) (a i)) U := by
  let V := intersection a U s
  have hv : V ≤ U := inf_le_left
  obtain ⟨p, hp⟩ := U.exists_proj
  let d := (1-p)*a i
  have he : leak (a i) U = out d U := leak.proj hp _
  let W := (V ⊓ ker d) ⊓ s.inf (fun j => ker (cm (a j) (a i)))
  have hw : W ≤ V := inf_le_left.trans inf_le_left
  have bd : mass V ≤ mass W + leak (a i) U + ∑ j ∈ s, out (cm (a j) (a i)) U := by
    have b := ((V ⊓ ker d).mass_inf_kers s (fun j => cm (a j) (a i))).trans
      (add_le_add (le_refl (mass W))
        (Finset.sum_le_sum fun _ _ => out.mono _ (inf_le_left.trans hv)))
    linarith only [b, he, out.nullity d V, out.mono d hv]
  have into : W.map (a i) ≤ intersection a U (insert i s) := by
    intro v hv'
    obtain ⟨w, hw', rfl⟩ := Cut.mem_map.mp hv'
    rw [mem_intersection, hp.test]
    refine ⟨one_sub_zero.mp ?_, ?_⟩
    · rw [← mul_assoc]
      exact mem_ker.mp hw'.1.2
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact mul_mem_im ..
      · have fix := (mem_im_idem (ha j)).mp
          ((mem_intersection.mp (hw hw')).2 j hj)
        have hz := mem_ker.mp (Cut.mem_inf_finset.mp hw'.2 j hj)
        rw [cm, sub_mul, mul_assoc, mul_assoc, fix, sub_eq_zero] at hz
        exact (mem_im_idem (ha j)).mpr hz
  have bi : out (a i) W ≤ _ := mass_mono into
  linarith only [bd, bi, out.lipschitz (a i) hw]

theorem op_bound (a : I → R) (ha : ∀ i, IsIdempotentElem (a i))
    (list : List I) (U : Cut R) {z : ℝ} (hz : 0 ≤ z)
    (leakage : ∀ i, leak (a i) U ≤ z)
    (error : ∀ i j, out (cm (a i) (a j)) U ≤ z) :
    out (op list a) U ≤ mass (intersection a U list.toFinset) + list.length^2 * z := by
  induction list with
  | nil => simpa [intersection] using out.le 1 U
  | cons i list ih =>
    let V := intersection a U list.toFinset
    have hv : V ≤ U.map (op list a) := by
      intro v hv
      obtain ⟨hu, h⟩ := mem_intersection.mp hv
      exact Cut.mem_map.mpr ⟨v, hu, op_fix fun j hj =>
        (mem_im_idem (ha j)).mp (h _ (by simpa))⟩
    rw [op_cons, out.mul, List.toFinset_cons, List.length_cons]
    push_cast
    have step := (refine_bound a ha U list.toFinset i).trans (add_le_add
      (add_le_add le_rfl (leakage i)) (Finset.sum_le_sum fun _ _ => error _ _))
    rw [Finset.sum_const, nsmul_eq_mul] at step
    have card : (list.toFinset.card : ℝ) ≤ 2 * list.length := by
      exact_mod_cast list.toFinset_card_le.trans (by omega)
    unfold out at ih
    linarith only [ih, step, out.lipschitz (a i) hv, mul_le_mul_of_nonneg_right card hz]
end
section
variable [Fintype I]

def joint (p : I → L → R) (U : Cut R) (x : I → L) :=
  intersection (fun i => p i (x i)) U Finset.univ

@[simp] theorem mem_joint {p : I → L → R} {U : Cut R} {x : I → L} {v : R} :
    v ∈ joint p U x ↔ v ∈ U ∧ ∀ i, v ∈ im (p i (x i)) := by simp [joint]
variable [Fintype L] {p : I → L → R}
variable (hp : ∀ i, CompleteOrthogonalIdempotents (p i))
include hp

theorem joint_bound [Nonempty L] [DecidableEq I]
    (U : Cut R) {z : ℝ} (hz : 0 ≤ z)
    (leakage : ∀ i k, leak (p i k) U ≤ z)
    (error : ∀ i j k l, out (cm (p i k) (p j l)) U ≤ z) :
    mass U ≤ (∑ x, mass (joint p U x)) +
      Fintype.card (I → L) * ((Fintype.card I : ℝ)^2 * z) := by
  have hs := separator_word (fun i => separator_of_meas (hp i))
    (Finset.nodup_toList Finset.univ)
  refine (hs.bound U).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simpa only [joint, word, Finset.toList_toFinset, Finset.length_toList, Finset.card_univ]
    using op_bound (fun i => p i (x i)) (fun i => (hp i).idem _)
      Finset.univ.toList U hz (fun _ => leakage ..) (fun _ _ => error ..)
open Classical in
theorem word_select {U : Cut R} {x : I → L} {v : R} (hv : v ∈ joint p U x)
    (list : List I) (y : I → L) :
    word p list y * v = if ∀ i ∈ list, y i = x i then v else 0 := by
  induction list with
  | nil => simp [word]
  | cons i list ih =>
    unfold word at *
    rw [op_cons, mul_assoc, ih]
    simp only [List.forall_mem_cons]
    by_cases h : ∀ j ∈ list, y j = x j
    · simp only [ite_eq_left h, and_iff_left h]
      split
      · next e =>
          rw [e]
          exact (mem_im_idem ((hp i).idem _)).mp ((mem_joint.mp hv).2 _)
      · next e => exact test_im_zero ((hp i).ortho e) ((mem_joint.mp hv).2 _)
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2), mul_zero]

theorem joint_direct (U : Cut R) : Cut.Direct (joint p U) := by
  classical
  intro y
  refine ⟨word p Finset.univ.toList y, ?_, ?_⟩
  · intro v hv
    rw [word_select hp hv, ite_eq_left (by simp)]
  · intro x ne v hv
    rw [mem_ker, word_select hp hv, ite_eq_right]
    exact fun h => ne.symm (funext fun i => h i (by simp))
end

theorem kernel_weights [DecidableEq L] (f : L → R) (s : Finset L) (U : Cut R)
    (h : ∀ v ∈ U, (∀ i ∈ s, f i * v = 0) → v = 0) :
    ∃ w : L → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = mass U ∧
      ∀ t : Finset L, ∀ V : Cut R, V ≤ U →
        (∀ i ∈ s, i ∉ t → V ≤ ker (f i)) →
        mass V ≤ ∑ i ∈ s, if i ∈ t then w i else 0 := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have hu : U = ⊥ := le_bot_iff.mp
      (fun v hv => Cut.mem_bot.mpr (h v hv (by simp)))
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp [hu], ?_⟩
    intro t V hv _
    simpa [hu] using mass_mono hv
  | @insert i s hi ih =>
    obtain ⟨w, nn, total, dom⟩ := ih (U ⊓ ker (f i)) (by
      intro v hv hk
      apply h v hv.1
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact mem_ker.mp hv.2
      · exact hk _ hj)
    let w' := Function.update w i (out (f i) U)
    have same j (hj : j ∈ s) : w' j = w j :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have here : w' i = out (f i) U := Function.update_self ..
    refine ⟨w', ?_, ?_, ?_⟩
    · intro j
      by_cases e : j=i
      · rw [e, here]; exact out.nn ..
      · simpa [w', e] using nn j
    · rw [Finset.sum_insert hi, here, Finset.sum_congr rfl same, total, add_comm,
        out.nullity]
    · intro t V hv hk
      have bound := dom t (V ⊓ ker (f i)) (inf_le_inf_right _ hv)
        (fun j hj hj' => inf_le_left.trans (hk j (Finset.mem_insert_of_mem hj) hj'))
      rw [Finset.sum_insert hi, here]
      have e : (∑ j ∈ s, if j ∈ t then w' j else 0) =
          ∑ j ∈ s, if j ∈ t then w j else 0 :=
        Finset.sum_congr rfl fun j hj => by rw [same j hj]
      rw [e]
      split
      · rw [← out.nullity (f i) V, add_comm]
        exact add_le_add (out.mono _ hv) bound
      · next h =>
          simpa [inf_eq_left.mpr (hk i (Finset.mem_insert_self ..) h)] using bound

omit [Lab R] in
theorem op_comm (list : List I) (a : I → R) {g : R}
    (h : ∀ i ∈ list, Commute g (a i)) : Commute g (op list a) := by
  induction list with
  | nil => simp
  | cons i list ih =>
    rw [op_cons]
    exact (h i (by simp)).mul_right (ih fun j hj => h _ (by simp [hj]))

omit [Lab R] in
theorem op_zero (list : List I) (nd : list.Nodup) (a : I → R) {v : R} {i : I}
    (h : Pairwise fun i j => Commute (a i) (a j))
    (hi : i ∈ list) (hv : a i * v = 0) : op list a * v = 0 := by
  induction list with
  | nil => simp at hi
  | cons j list ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.mp nd
    rw [op_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [(op_comm _ _ (g := a i) (fun k hk =>
        h (by rintro rfl; contradiction))).eq, mul_assoc, hv, mul_zero]
    · rw [mul_assoc, ih nd hi, mul_zero]

theorem shadow [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    (probe : I → L → R) (sep : ∀ i, Separator (probe i))
    (comm : ∀ ⦃i j⦄, i ≠ j → ∀ a b, Commute (probe i a) (probe j b))
    (U : Cut R) :
    ∃ w : (I → L) → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = mass U ∧
      ∀ {K : Type} (t : Finset (I → L)) (s : Finset K) (V : K → Cut R),
        Cut.Direct V → (∀ k ∈ s, V k ≤ U) →
        (∀ k ∈ s, ∀ x ∉ t, ∃ i, V k ≤ ker (probe i (x i))) →
        ∑ k ∈ s, mass (V k) ≤ ∑ x ∈ t, w x := by
  classical
  obtain ⟨w, nn, total, dom⟩ := kernel_weights (word probe Finset.univ.toList)
    Finset.univ U (fun v _ hv => separator_word sep (Finset.nodup_toList _)
      v (fun _ => hv _ (Finset.mem_univ _)))
  refine ⟨w, nn, total, ?_⟩
  intro K t s V hd hv hf
  rw [← hd.mass_sup]
  refine (dom t _ (Finset.sup_le hv) ?_).trans (by simp)
  intro x _ hx
  apply Finset.sup_le
  intro k hk v hv'
  obtain ⟨i,hi⟩ := hf k hk x hx
  rw [mem_ker, word]
  exact op_zero _ (Finset.nodup_toList _) _ (fun _ _ h => comm h _ _)
    (by simp : i ∈ _) (mem_ker.mp (hi hv'))
end Readout
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Square.lean
section
section
noncomputable section
open Finset
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
namespace Side

def start : Side → Pin
  | c | u => .x
  | d => .r
  | v => .y

def stop : Side → Pin
  | c => .y
  | u => .r
  | d | v => .s

lemma ne (e : Side) : e.start ≠ e.stop := by cases e <;> decide

lemma no (e f : Side) : ¬(e.start = f.stop ∧ e.stop = f.start) := by
  cases e <;> cases f <;> decide
end Side
open Tag

def obs₁ {L : Type} (l : Tag → L) : Obs L := (l (link .x),l (link .r),l (side .u))

def obs₂ {L : Type} (l : Tag → L) : Obs L := (l (link .y),l (link .s),l (side .v))
section
variable {R : Type*} [Ring R] {V : Cut R} {f g : R}

lemma Cut.Fixed.mul (h : V.Fixed f) (h' : V.Fixed g) : V.Fixed (f*g) :=
  fun _ hv ↦ by rw [mul_assoc, h' hv, h hv]

lemma Cut.Fixed.out_bound [Lab R] (h : V.Fixed f) {U : Cut R} (hu : V ≤ U) :
    mass V ≤ out f U :=
  mass_mono fun _ hv ↦ mem_map.mpr ⟨_,hu hv,h hv⟩
end
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}
variable [LinearOrder I]

structure Square (W : Arena E G) (good : I → Prop) where
  A : Corner R
  s : I → ℕ
  s' : I → ℕ
  n₁ : Nice W good A s
  n₂ : Nice W good A s'
  pin : Pin → ℕ
  inj : Function.Injective pin
  away : ∀ a, pin a ∉ A.zone
namespace Square
variable {W : Arena E G} {good : I → Prop} (S : Square W good) {i j : I}

def site (i j : I) : Pin → ℕ
  | .x => S.s i
  | .y => S.s j
  | .r => S.s' i
  | .s => S.s' j

def extP (e : Side) := E.p (S.pin e.start) (S.pin e.stop)

def p (i j : I) : Tag → L → R
  | link a => E.p (S.site i j a) (S.pin a)
  | side e => S.extP e

def joint (i j : I) := Readout.joint (S.p i j) S.A.cut

lemma meas (i j : I) (a) : CompleteOrthogonalIdempotents (S.p i j a) := by
  cases a <;> exact E.meas ..

lemma direct (i j : I) : Cut.Direct (S.joint i j) :=
  Readout.joint_direct (S.meas i j) _

lemma sub (i j l) : S.joint i j l ≤ S.A.cut :=
  fun _ h ↦ (Readout.mem_joint.mp h).1

lemma fix (i j l a) : (S.joint i j l).Fixed (S.p i j a (l a)) :=
  fun _ h ↦ (mem_im_idem ((S.meas ..).idem _)).mp ((Readout.mem_joint.mp h).2 a)

lemma ext_on (e a) : On S.A.zoneᶜ (S.extP e a) := E.on (S.away _) (S.away _) _

def tol := t.z * mass S.A.cut

lemma tol_nn : 0 ≤ S.tol := mul_nonneg t.hz.le S.A.mass_pos.le

lemma ext_small {f : R} (loc : On S.A.zoneᶜ f) (low : rk f ≤ t.β) :
    out f S.A.cut ≤ S.tol := by
  rw [out.local_mul S.A.loc loc disjoint_compl_left]
  exact mul_le_mul_of_nonneg_right (low.trans t.outside) S.A.mass_pos.le

lemma fresh {a b} (hne : a ≠ b) : Away S.A.zone (S.pin a) (S.pin b) :=
  ⟨S.away a, S.away b, S.inj.ne hne⟩
section
variable (hi : good i) (hj : good j)
include hi hj

lemma site_good (a) :
    ∃ s k, Nice W good S.A s ∧ good k ∧ S.site i j a = s k := by
  cases a
  · exact ⟨_,_,S.n₁,hi,rfl⟩
  · exact ⟨_,_,S.n₁,hj,rfl⟩
  · exact ⟨_,_,S.n₂,hi,rfl⟩
  · exact ⟨_,_,S.n₂,hj,rfl⟩

lemma leakage (a b) : leak (S.p i j a b) S.A.cut ≤ S.tol := by
  cases a with
  | link a =>
    obtain ⟨s,k,h,hk,he⟩ := S.site_good hi hj a
    rw [p, he]
    exact h.leakage hk (S.away a) _
  | side e =>
    refine (leak.bound (S.A.loc.preserved (S.ext_on e b) disjoint_compl_left)
      le_rfl).trans ?_
    rw [sub_self]
    exact S.tol_nn

lemma error (a b k l) :
    out (cm (S.p i j a k) (S.p i j b l)) S.A.cut ≤ S.tol := by
  have mix (u e k l) :
      out (cm (S.p i j (link u) k) (S.extP e l)) S.A.cut ≤ S.tol := by
    obtain ⟨s,r,h,hr,he⟩ := S.site_good hi hj u
    rw [p,he]
    exact h.link_outside hr (S.fresh e.ne) _ _ _
  rcases a with a|a <;> rcases b with b|b
  · rcases eq_or_ne a b with rfl|hne
    · rw [cm_zero (by exact E.same ..), out.zero]
      exact S.tol_nn
    · obtain ⟨s,r,h,hr,he⟩ := S.site_good hi hj a
      obtain ⟨s',r',h',_,he'⟩ := S.site_good hi hj b
      rw [p,p,he,he']
      exact h.link_pair hr (S.fresh hne) (h'.mem r') _ _
  · exact mix a b k l
  · rw [out.cm_symm]
    exact mix b a l k
  · exact S.ext_small ((S.ext_on ..).cm (S.ext_on ..))
      ((E.pair (S.inj.ne a.ne) (S.inj.ne b.ne) (fun h ↦
        a.no b ⟨S.inj h.1,S.inj h.2⟩) ..).trans t.base)
end

lemma ext_square (l) (big : S.tol < mass (S.joint i j l)) :
    dist (E.k (l (side .c)) * E.k (l (side .v)))
      (E.k (l (side .u)) * E.k (l (side .d))) ≤ 2*g.δ := by
  by_contra! bad
  have fix := (((S.fix i j l (side .c)).mul (S.fix i j l (side .v))).mul
    (S.fix i j l (side .d))).mul (S.fix i j l (side .u))
  refine (not_le.mpr big) ((fix.out_bound (S.sub ..)).trans ?_)
  refine S.ext_small ((((S.ext_on .c _).mul (S.ext_on .v _)).mul
    (S.ext_on .d _)).mul (S.ext_on .u _)) ?_
  exact E.square (S.inj.ne Side.c.ne) (S.inj.ne Side.v.ne)
    (S.inj.ne (by decide)) (S.inj.ne Side.u.ne) (S.inj.ne Side.d.ne) bad

lemma sync [Bi K] (hi : good i) (arc : G.Arc i j)
    (l) (big : S.tol < mass (S.joint i j l)) :
    Sync g E.k (W.label i j) (obs₁ l) (obs₂ l) := by
  have test₁ : W.test i j (l (link .x)) (l (side .c)) (l (link .y)) := by
    by_contra bad
    have fix := ((S.fix i j l (link .x)).mul (S.fix i j l (side .c))).mul
      (S.fix i j l (link .y))
    exact (not_le.mpr big) ((fix.out_bound (S.sub ..)).trans
      (S.n₁.bad hi (S.fresh Side.c.ne) arc bad))
  have test₂ : W.test i j (l (link .r)) (l (side .d)) (l (link .s)) := by
    by_contra bad
    have fix := ((S.fix i j l (link .r)).mul (S.fix i j l (side .d))).mul
      (S.fix i j l (link .s))
    exact (not_le.mpr big) ((fix.out_bound (S.sub ..)).trans
      (S.n₂.bad hi (S.fresh Side.d.ne) arc bad))
  exact Bi.glue (S.ext_square _ big) test₁ test₂
open Finset
open Finset

def heavy (i j : I) : Finset (Tag → L) := {l | S.tol < mass (S.joint i j l)}

lemma heavy_sync [Bi K] (hi : good i) (arc : G.Arc i j) {l} (hl : l ∈ S.heavy i j) :
    Sync g E.k (W.label i j) (obs₁ l) (obs₂ l) :=
  S.sync hi arc l (mem_filter.mp hl).2

lemma heavy_bound [Nonempty L] (hi : good i) (hj : good j) :
    (1 - t.ξ) * mass S.A.cut ≤ ∑ l ∈ S.heavy i j, mass (S.joint i j l) := by
  have total : mass S.A.cut ≤ (∑ l, mass (S.joint i j l)) +
      size (Tag → L) * ((size Tag)^2 * S.tol) :=
    Readout.joint_bound (S.meas i j) S.A.cut S.tol_nn (S.leakage hi hj) (S.error hi hj)
  have gap : (∑ l, mass (S.joint i j l)) - (∑ l ∈ S.heavy i j, mass (S.joint i j l))
      ≤ size (Tag → L) * S.tol := by
    rw [heavy,sum_filter,← sum_sub_distrib]
    refine size.sum_le fun l ↦ ?_
    split
    · rw [sub_self]; exact S.tol_nn
    · next h => rw [sub_zero]; exact not_lt.mp h
  unfold tol at total gap
  linarith only [total,gap,mul_le_mul_of_nonneg_right t.read S.A.mass_pos.le]
end Square
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Shadow.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
variable {R : Type*} [Ring R]
section
variable {M N : Type*} {p : M → R} {q : N → R} {i : M} {j : N}

def both (p : M → R) (q : N → R) (k : M × N) := p k.1 * q k.2

lemma Readout.Separator.both (hp : Readout.Separator p) (hq : Readout.Separator q) :
    Readout.Separator (both p q) :=
  fun v h ↦ hq _ fun j ↦ hp _ fun i ↦ by rw [← mul_assoc]; exact h (i,j)

structure Pick (U : Cut R) (p : M → R) (i : M) : Prop where
  fix : U.Fixed (p i)
  kill {k v} : k ≠ i → v ∈ U → p k * v = 0
variable {U : Cut R}

lemma Pick.of_meas (hp : OrthogonalIdempotents p) (hu : U.Fixed (p i)) :
    Pick U p i :=
  ⟨hu, fun h hv ↦ by rw [← hu hv]; exact tail_zero (hp.ortho h) _⟩

lemma Pick.both (hp : Pick U p i) (hq : Pick U q j) : Pick U (both p q) (i,j) where
  fix := hp.fix.mul hq.fix
  kill := by
    rintro ⟨k,l⟩ v h hv
    change p k * q l * v = 0
    rw [mul_assoc]
    rcases eq_or_ne l j with rfl|hne
    · rw [hq.fix hv]
      exact hp.kill (fun he ↦ h (Prod.ext he rfl)) hv
    · rw [hq.kill hne hv,mul_zero]
end
variable [Lab R]
namespace Cut
variable {U : Cut R} {p : R}

lemma Fixed.move (h : U.Fixed p) (σ : Equiv.Perm ℕ) : (U.move σ).Fixed (ren σ p) := by
  intro x hx
  have a := congrArg (ren σ) (h (mem_move.mp hx))
  rwa [map_mul, Lab.ren_symm] at a

lemma Direct.move {J : Type*} {V : J → Cut R} (h : Direct V) (σ : Equiv.Perm ℕ) :
    Direct (fun i ↦ (V i).move σ) := by
  intro i
  obtain ⟨p,hp,kill⟩ := h i
  refine ⟨ren σ p,hp.move _,fun j hne x hx ↦ mem_ker.mpr ?_⟩
  have a := congrArg (ren σ) (mem_ker.mp (kill j hne (mem_move.mp hx)))
  rwa [map_mul, Lab.ren_symm, map_zero] at a
end Cut

private lemma shadow_law {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    (probe : I → L → R) (sep : ∀ i, Readout.Separator (probe i))
    (comm : ∀ ⦃i j⦄, i ≠ j → ∀ a b, Commute (probe i a) (probe j b))
    (A : Corner R) :
    ∃ P : Law (I → L),
      ∀ {J : Type} (e : (I → L) → Prop) (s : Finset J) (V : J → Cut R),
        Cut.Direct V → (∀ k ∈ s, V k ≤ A.cut) →
        (∀ k ∈ s, ∀ x, ¬e x → ∃ i, V k ≤ ker (probe i (x i))) →
        ∑ k ∈ s, mass (V k) ≤ (P.avg fun x ↦ mark (e x)) * mass A.cut := by
  classical
  obtain ⟨w,nn,total,h⟩ := Readout.shadow probe sep comm A.cut
  refine ⟨⟨fun x ↦ w x / mass A.cut, fun x ↦ div_nonneg (nn x) A.mass_pos.le,
    by simp only [div_eq_mul_inv, ← Finset.sum_mul, total]; exact mul_inv_cancel₀ A.mass_pos.ne'⟩,
    fun e s V dir le test ↦ ?_⟩
  rw [Law.event_sum]
  change _ ≤ (∑ x ∈ _, w x / mass A.cut) * mass A.cut
  simp only [div_eq_mul_inv, ← Finset.sum_mul, inv_mul_cancel_right₀ A.mass_pos.ne']
  exact h _ s V dir le fun k hk x hx ↦ test k hk x fun he ↦
    hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
open Set Tag
open scoped BigOperators
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {E : Input t R} {G : Web I t.d}
variable [LinearOrder I] {W : Arena E G} {good : I → Prop}
namespace Square

lemma pick (S : Square W good) (i j l a) :
    Pick (S.joint i j l) (S.p i j a) (l a) :=
  Pick.of_meas (S.meas ..).toOrthogonalIdempotents (S.fix ..)

structure Labelling (S : Square W good) where
  sep : ∀ i j, S.s i ≠ S.s' j
  pt : I × Bool → ℕ
  inj : Function.Injective pt
  away : ∀ i, pt i ∉ S.A.zone
namespace Labelling
variable {S : Square W good} (D : Labelling S)

def probe (i : I) : Obs L → R :=
  let x := D.pt (i,false)
  let y := D.pt (i,true)
  both (E.p (S.s i) x) (both (E.p (S.s' i) y) (E.p x y))

lemma separator (i) : Readout.Separator (D.probe i) :=
  let h x y := Readout.separator_of_meas (E.meas x y)
  (h _ _).both ((h _ _).both (h _ _))

lemma on (i l) : On ({S.s i, S.s' i} ∪ range (fun b ↦ D.pt (i,b))) (D.probe i l) :=
  (E.on (Or.inl (Or.inl rfl)) (Or.inr ⟨false,rfl⟩) _).mul
    ((E.on (Or.inl (Or.inr rfl)) (Or.inr ⟨true,rfl⟩) _).mul
      (E.on (Or.inr ⟨false,rfl⟩) (Or.inr ⟨true,rfl⟩) _))

lemma comm : ∀ ⦃i j⦄, i ≠ j → ∀ a b, Commute (D.probe i a) (D.probe j b) := by
  have cross i j : Disjoint ({S.s i, S.s' i} : Set ℕ) (range (fun b ↦ D.pt (j,b))) := by
    refine disjoint_left.mpr ?_
    rintro _ hx ⟨b,rfl⟩
    exact D.away _ (insert_subset (S.n₁.mem i)
      (singleton_subset_iff.mpr (S.n₂.mem i)) hx)
  intro i j h a b
  apply (D.on i a).comm (D.on j b)
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  refine ⟨⟨?_,cross i j⟩,(cross j i).symm,?_⟩
  · simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff,
      mem_singleton_iff, not_or]
    exact ⟨⟨S.n₁.inj.ne h,D.sep i j⟩,(D.sep j i).symm,S.n₂.inj.ne h⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    exact h (congrArg Prod.fst (D.inj hb.symm))

private def idx (i j : I) : Pin → I × Bool
  | .x => (i,false)
  | .r => (i,true)
  | .y => (j,false)
  | .s => (j,true)

lemma rename {i j} (h : i ≠ j) :
    ∃ σ : Equiv.Perm ℕ, S.A.cut.move σ = S.A.cut ∧
      ∀ l, Pick ((S.joint i j l).move σ) (D.probe i) (obs₁ l) ∧
           Pick ((S.joint i j l).move σ) (D.probe j) (obs₂ l) := by
  have inj : Function.Injective (idx i j) := by
    intro a b
    cases a <;> cases b <;> simp [idx,h,h.symm]
  obtain ⟨σ,hσ,pt⟩ := Colors.extend S.A.fin S.inj (D.inj.comp inj) S.away
    (fun _ ↦ D.away _)
  refine ⟨σ,S.A.loc.fixed hσ, fun l ↦ ?_⟩
  have link_fix (a) (mem : S.site i j a ∈ S.A.zone) :
      Pick ((S.joint i j l).move σ) (E.p (S.site i j a) ((D.pt ∘ idx i j) a)) (l (link a)) := by
    have f := (S.fix i j l (link a)).move σ
    rw [Square.p,E.rename,hσ mem,pt] at f
    exact Pick.of_meas (E.meas ..).toOrthogonalIdempotents f
  have side_fix (e : Side) :
      Pick ((S.joint i j l).move σ) (E.p ((D.pt ∘ idx i j) e.start)
        ((D.pt ∘ idx i j) e.stop)) (l (side e)) := by
    have f := (S.fix i j l (side e)).move σ
    rw [Square.p,extP,E.rename,pt,pt] at f
    exact Pick.of_meas (E.meas ..).toOrthogonalIdempotents f
  exact ⟨(link_fix .x (S.n₁.mem i)).both ((link_fix .r (S.n₂.mem i)).both (side_fix .u)),
    (link_fix .y (S.n₁.mem j)).both ((link_fix .s (S.n₂.mem j)).both (side_fix .v))⟩
end Labelling
variable [Fintype I] [Nonempty L] (S : Square W good)

lemma shadow (sep : ∀ i j, S.s i ≠ S.s' j) :
    ∃ P : Law (I → Obs L),
    ∀ i j, i ≠ j → ∀ (e : Obs L → Obs L → Prop) (s : Finset (Tag → L)),
      (∀ l ∈ s, e (obs₁ l) (obs₂ l)) →
      ∑ l ∈ s, mass (S.joint i j l) ≤
        (P.avg fun x ↦ mark (e (x i) (x j))) * mass S.A.cut := by
  obtain ⟨pt, inj, away⟩ := Colors.fresh S.A.fin (I × Bool)
  let D : Labelling S := ⟨sep,pt,inj,away⟩
  obtain ⟨P,h⟩ := shadow_law D.probe D.separator D.comm S.A
  refine ⟨P, fun i j hne e s he ↦ ?_⟩
  obtain ⟨σ,hσ,pick⟩ := D.rename hne
  refine le_trans ?_ (h (fun x ↦ e (x i) (x j)) s _ ((S.direct i j).move σ)
    (fun l _ ↦ (Cut.move_mono σ (S.sub i j l)).trans_eq hσ) ?_)
  · simp
  · intro l hl x hx
    by_cases hi : x i = obs₁ l
    · have hj : x j ≠ obs₂ l := fun hj ↦ hx (by rw [hi,hj]; exact he l hl)
      exact ⟨j,fun _ hv ↦ mem_ker.mpr ((pick l).2.kill hj hv)⟩
    · exact ⟨i,fun _ hv ↦ mem_ker.mpr ((pick l).1.kill hi hv)⟩

theorem predict [Nonempty I] [Bi K] (sep : ∀ i j, S.s i ≠ S.s' j)
    (hits : G.Hits t.τ) (most : 𝔼 i, mark (¬good i) ≤ t.ξ) :
    ∃ D : Rule g L I, good D.j ∧
      ∃ r : I → ℝ, (∀ i, 0 ≤ r i) ∧ (𝔼 i, r i ≤ 2*g.ρ) ∧
        ∀ i, good i → i ≠ D.j → ∀ s : Finset (Tag → L),
          (∀ l ∈ s, D.error E.k i (obs₁ l) (obs₂ l)) →
          ∑ l ∈ s, mass (S.joint i D.j l) ≤ r i * mass S.A.cut := by
  obtain ⟨P,h⟩ := S.shadow sep
  obtain ⟨D,hj,herr⟩ := t.rule hits good most P E.k (by
    intro i j hi hj hlt hn
    refine ⟨W.label i j, le_of_mul_le_mul_right ?_ S.A.mass_pos⟩
    exact (S.heavy_bound hi hj).trans (h i j hlt.ne _ _ fun l hl ↦
      S.heavy_sync hi ⟨hlt.le,hn⟩ hl))
  exact ⟨D,hj,_,fun i ↦ P.nonneg fun _ ↦ mark.nn, herr,
    fun i hi ne s he ↦ h i _ ne (fun x y ↦ good i ∧ D.error E.k i x y) s
      (fun l hl ↦ ⟨hi,he l hl⟩)⟩
end Square
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Rig.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Set
variable {R : Type*} [Ring R]
section
variable {M : Type*} [Fintype M] {p : M → R}

def weighted (p : M → R) (n : M → ℕ) := ∑ i, (n i : R) * p i

lemma Pick.act {U : Cut R} {i} (h : Pick U p i) (n : M → ℕ) {v} (hv : v ∈ U) :
    weighted p n * v = ↑(n i) * v := by
  rw [weighted,Finset.sum_mul,Finset.sum_eq_single i]
  · rw [mul_assoc,h.fix hv]
  · intro k _ hne
    rw [mul_assoc,h.kill hne hv,mul_zero]
  · exact fun he ↦ (he (Finset.mem_univ i)).elim
variable [Lab R]

lemma on_weighted {s} (hp : ∀ i, On s (p i)) (n : M → ℕ) : On s (weighted p n) :=
  Lab.on_sum fun i _ ↦ (Lab.on_natCast ..).mul (hp i)

lemma Corner.fix (A : Corner R) : A.cut.Fixed A.p := fun _ h ↦ (mem_im_idem A.idem).mp h

lemma Corner.act {U : Cut R} {i} (A : Corner R) (hu : U ≤ A.cut) (h : Pick U p i)
    (n : M → ℕ) {v} (hv : v ∈ U) :
    A.p * weighted p n * v = ↑(n i) * v := by
  rw [mul_assoc,h.act n hv,cross (Nat.cast_commute _ _).symm,A.fix (hu hv)]
end
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable [Lab R]
variable {E : Input t R} {G : Web I t.d}
namespace Input

def digit (E : Input t R) (q : K → Fin g.n) (x y : ℕ) :=
  weighted (E.p x y) fun l ↦ (q (E.k l)).val

lemma digit_on (E : Input t R) {s} {x y} (hx : x ∈ s) (hy : y ∈ s) (q) :
    On s (E.digit q x y) := on_weighted (E.on hx hy) _

lemma ren_digit (E : Input t R) (q x y) (σ : Equiv.Perm ℕ) :
    ren σ (E.digit q x y) = E.digit q (σ x) (σ y) := by
  simp [digit, weighted, E.rename]
end Input
variable [LinearOrder I] [Fintype I] {W : Arena E G} {η : ℝ}

def Plan.zone (P : Plan W η) : Set ℕ := {P.x,P.z}

structure Rig (P : Plan W η) where
  B : Corner R
  s : I → ℕ
  nice : Nice W P.good B s
  apart : Disjoint P.A.zone B.zone
  away : Away B.zone P.x P.z
  c : Pin → ℕ
  inj : Function.Injective c
  fresh : Disjoint (P.zone ∪ (P.A.zone ∪ B.zone)) (range c)

lemma Plan.rig (P : Plan W η) : Nonempty (Rig P) := by
  obtain ⟨σ,_,d,_⟩ := Colors.copies (s := P.zone) (by simp [zone]) P.A.fin P.away.disj Unit
  let B := P.A.move (σ ())
  have hd : Disjoint (P.zone ∪ P.A.zone) B.zone := d ()
  have ha : Away B.zone P.x P.z :=
    ⟨disjoint_left.mp hd (.inl (.inl rfl)), disjoint_left.mp hd (.inl (.inr rfl)), P.away.ne⟩
  obtain ⟨c,inj,f⟩ := Colors.fresh ((show P.zone.Finite by simp [zone]).union
    (P.A.fin.union B.fin)) Pin
  refine ⟨⟨B, _, P.nice.move (σ ()), hd.mono_left subset_union_right, ha, c, inj, ?_⟩⟩
  exact disjoint_right.mpr (by rintro _ ⟨i,rfl⟩; exact f i)
namespace Rig
variable {P : Plan W η} (H : Rig P)

def wing := H.B.zone ∪ range H.c

def pin (a : Pin) := if a = .x then P.x else H.c a

def y := H.c .y

lemma wing_fin : H.wing.Finite := H.B.fin.union (finite_range _)

lemma wing_apart : Disjoint P.A.zone H.wing :=
  disjoint_union_right.mpr ⟨H.apart,
    H.fresh.mono_left (subset_union_left.trans subset_union_right)⟩

lemma free : Disjoint (P.A.zone ∪ H.wing) P.zone := by
  rw [disjoint_union_left,wing,disjoint_union_left]
  exact ⟨P.away.disj.symm, H.away.disj.symm, (H.fresh.mono_left subset_union_left).symm⟩

lemma ym : H.y ∈ H.wing := .inr (mem_range_self _)

lemma yout : H.y ∉ H.B.zone :=
  fun h ↦ disjoint_left.mp H.fresh (.inr (.inr h)) (mem_range_self _)

def sq : Square W P.good where
  A := P.A.join H.B H.apart
  s := P.s
  s' := H.s
  n₁ := P.nice.join H.apart
  n₂ := H.nice.join_right H.apart
  pin := H.pin
  inj := by
    have hx a : H.c a ≠ P.x := fun he ↦
      disjoint_left.mp H.fresh (.inl (.inl he)) (mem_range_self a)
    intro a b
    unfold pin
    split <;> split
    · next ha hb => exact fun _ ↦ ha.trans hb.symm
    · exact fun h ↦ (hx b h.symm).elim
    · exact fun h ↦ (hx a h).elim
    · exact fun h ↦ H.inj h
  away a := by
    change H.pin a ∉ P.A.zone ∪ H.B.zone
    unfold pin
    split
    · exact fun h ↦ h.elim P.away.left H.away.left
    · exact fun h ↦ disjoint_left.mp H.fresh (.inr h) (mem_range_self _)

lemma sq_away : Away H.sq.A.zone P.x P.z :=
  ⟨fun h ↦ Or.elim h P.away.left H.away.left,
    fun h ↦ Or.elim h P.away.right H.away.right, P.away.ne⟩

lemma sep (i j) : H.sq.s i ≠ H.sq.s' j := by
  change P.s i ≠ H.s j
  exact fun he ↦ disjoint_left.mp H.apart (P.nice.mem i) (he.symm ▸ H.nice.mem j)

lemma cut_eq : H.sq.A.cut = P.A.cut ⊓ H.B.cut := Corner.cut_join H.apart
open Tag
variable (D : Rule g L I)

def model := P.A.p * E.digit D.q (P.s D.j) H.y

lemma model_on : On (P.A.zone ∪ H.wing) (H.model D) :=
  (P.A.on.mono subset_union_left).mul (E.digit_on (Or.inl (P.nice.mem _)) (Or.inr H.ym) D.q)

lemma preserve : Cut.map (H.model D) H.sq.A.cut ≤ H.sq.A.cut := by
  rw [H.cut_eq]
  have loc : On H.B.zoneᶜ (H.model D) := by
    have sub := subset_compl_iff_disjoint_right.mpr H.apart
    exact (P.A.on.mono sub).mul (E.digit_on (sub (P.nice.mem _)) H.yout _)
  refine Cut.map_inf_le ?_ (H.B.loc.preserved loc disjoint_compl_left)
  exact (Cut.map_le_im ..).trans (im_le.mpr (mul_mem_im P.A.p _))

lemma model_act {i l v} (hv : v ∈ H.sq.joint i D.j l) :
    H.model D * v = ↑(D.q (E.k (l (link .y)))).val * v :=
  P.A.act ((H.sq.sub i D.j l).trans (by rw [H.cut_eq]; exact inf_le_left))
    (H.sq.pick i D.j l (link .y)) (fun a ↦ (D.q (E.k a)).val) hv

def aux (i) :=
  let p := H.sq.p i D.j
  both (p (link .r)) (both (p (side .u)) (both (p (link .s)) (p (side .v))))

lemma aux_on (i v) : On (H.wing ∪ P.zone) (H.aux D i v) := by
  have hp a : H.sq.pin a ∈ H.wing ∪ P.zone := by
    change H.pin a ∈ _
    unfold pin
    split
    · exact .inr (.inl rfl)
    · exact .inl (.inr (mem_range_self _))
  have hs i : H.s i ∈ H.wing ∪ P.zone := .inl (.inl (H.nice.mem i))
  exact (E.on (hs i) (hp .r) _).mul
    ((E.on (hp .x) (hp .r) _).mul
      ((E.on (hs D.j) (hp .s) _).mul (E.on (hp .y) (hp .s) _)))

def ins (i : I) : Sel L t.d → R
  | .inl a => H.B.p * weighted (H.aux D i)
      fun (r,u,s,v) ↦ (D.guess i (a,r,u) s v).val
  | .inr _ => 0

lemma ins_on (i k) : On (H.wing ∪ P.zone) (H.ins D i k) := by
  cases k
  · exact (H.B.on.mono (fun _ h ↦ Or.inl (Or.inl h))).mul (on_weighted (H.aux_on D i) _)
  · exact Lab.on_zero _

lemma ins_fix (i k) : H.B.p * H.ins D i k = H.ins D i k := by
  cases k
  · exact tail H.B.idem _
  · exact mul_zero _

lemma ins_act {i l w} (hw : w ∈ H.sq.joint i D.j l) (a) :
    H.ins D i (.inl a) * w =
      ↑(D.guess i (a,l (link .r),l (side .u)) (l (link .s)) (l (side .v))).val * w :=
  let p := H.sq.pick i D.j l
  H.B.act ((H.sq.sub i D.j l).trans (by rw [H.cut_eq]; exact inf_le_right))
    ((p (link .r)).both ((p (side .u)).both ((p (link .s)).both (p (side .v)))))
    (fun (r,u,s,v) ↦ (D.guess i (a,r,u) s v).val) hw

def diff (i k) := W.row P.s P.x P.z i k * (H.ins D i k - H.model D)

lemma ordinary {i l w} (hw : w ∈ H.sq.joint i D.j l) (a)
    (h : a = l (link .x) → ¬ D.error E.k i (obs₁ l) (obs₂ l)) :
    H.diff D i (.inl a) * w = 0 := by
  rw [diff,mul_assoc, sub_mul, H.ins_act D hw, H.model_act D hw]
  rcases eq_or_ne a (l (link .x)) with rfl|hne
  · have eq := not_ne_iff.mp (h rfl)
    simp only [obs₁,obs₂] at eq
    rw [eq,sub_self,mul_zero]
  have hk : W.row P.s P.x P.z i (.inl a) * w = 0 :=
    (H.sq.pick ..).kill hne hw
  rw [mul_sub, cross (Nat.cast_commute _ _).symm, hk,
    cross (Nat.cast_commute _ _).symm, hk, mul_zero,mul_zero, sub_self]

lemma penalty {i} (hi : P.good i) (c) :
    out (H.diff D i (.inr c)) H.sq.A.cut ≤ t.ξ * mass H.sq.A.cut := by
  have h0 : Cut.map (0 : R) H.sq.A.cut ≤ H.sq.A.cut :=
    (Cut.map_le_im ..).trans (im_le.mpr (Cut.zero_mem _))
  rw [diff, out.mul]
  refine (out.mono _ (Cut.map_sub_le h0 (H.preserve D))).trans ?_
  exact (H.sq.n₁.pen hi H.sq_away c).trans (mul_le_mul_of_nonneg_right t.floor
    H.sq.A.mass_pos.le)
end Rig
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Kernel.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
namespace Kernel

theorem propagate {t : ℕ} (m : Finset (Fin t) → Finset (Fin t) → ℝ)
    {c b u κ : ℝ} (ht : 0 < (t : ℝ))
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hb : b = (t : ℝ)*c) (hu : 0 ≤ u)
    (hκ : 0 < κ) (large : 1 ≤ κ^2*t)
    (base : ∀ s, m ∅ s ≤ max (b-s.card) 0 * u)
    (step : ∀ k i, i ∉ k → ∀ s, Disjoint (insert i k) s →
      m (insert i k) s ≤ (1-c)*m k s + c*m k (insert i s)) :
    m Finset.univ ∅ ≤ κ * (t*u) := by
  let z := κ*t
  have hz : 0 < z := mul_pos hκ ht
  have spin (k s) (hd : Disjoint k s) :
      2*z*m k s ≤ ((b-s.card-k.card*c)^2 + k.card*c*(1-c) + z^2)*u := by
    induction k using Finset.induction_on generalizing s with
    | empty =>
      refine (mul_le_mul_of_nonneg_left (base s) (by positivity)).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hu
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
      rcases max_choice (b-s.card) 0 with h|h
      · rw [h]
        linarith only [sq_nonneg (b-s.card-z)]
      · rw [h, mul_zero]
        positivity
    | @insert i k hi ih =>
      refine (mul_le_mul_of_nonneg_left (step k i hi s hd) (by positivity)).trans ?_
      obtain ⟨hn, hd⟩ := Finset.disjoint_insert_left.mp hd
      have e := add_le_add
        (mul_le_mul_of_nonneg_left (ih s hd) (sub_nonneg.mpr hc'))
        (mul_le_mul_of_nonneg_left (ih _ (Finset.disjoint_insert_right.mpr ⟨hi, hd⟩)) hc)
      convert e using 1
      · ring
      · rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hn]
        push_cast
        ring
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*z)
  refine (spin Finset.univ ∅ (by simp)).trans ?_
  rw [← mul_assoc κ, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu
  simp only [hb, Finset.card_empty, Nat.cast_zero, sub_zero, Finset.card_univ,
    Fintype.card_fin, sub_self]
  have hc'' : c*(1-c) ≤ 1 := by linarith only [sq_nonneg (c-1/2)]
  dsimp [z]
  linarith only [mul_le_mul_of_nonneg_right large ht.le, mul_le_mul_of_nonneg_left hc'' ht.le]
variable {R : Type*} [Ring R] [Lab R] {t b h : ℕ}

theorem mds_bound (C : Code R t b h) (hb : b ≤ t)
    (s : Finset (Fin t)) (U W : Cut R)
    (hu : U ≤ im C.code)
    (hs : ∀ i ∈ s, U ≤ ker (C.cell i))
    (hw : U ≤ W)
    (hw' : W.Local {h}ᶜ) :
    mass U ≤ max ((b : ℝ)-s.card) 0 * ((t : ℝ)⁻¹ * mass W) := by
  obtain ⟨v, hv, hv'⟩ : ∃ v : Finset (Fin t), s ⊆ v ∧ v.card = max b s.card := by
    apply Finset.exists_superset_card_eq (le_max_right ..)
    exact max_le (by simpa) (Finset.card_le_univ _)
  have he : U ⊓ (v \ s).inf (fun i => ker (C.cell i)) = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    apply Cut.mem_bot.mpr
    refine C.mds v (by rw [hv']; exact le_max_left ..) x
      ((mem_im_idem C.code_idem).mp (hu hx.1)) ?_
    intro i hi
    apply mem_ker.mp
    by_cases h : i ∈ s
    · exact hs _ h hx.1
    · exact Cut.mem_inf_finset.mp hx.2 i (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  refine (U.mass_inf_kers (v \ s) C.cell).trans ?_
  have card : ((v \ s).card : ℝ) = max ((b : ℝ)-s.card) 0 := by
    rw [Finset.card_sdiff_of_subset hv, Nat.cast_sub (Finset.card_le_card hv), hv',
      Nat.cast_max, ← max_sub_sub_right, sub_self]
  rw [he, mass_bot, zero_add, ← card]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  refine (out.mono _ hw).trans ?_
  rw [out.local_mul hw' (C.loc i) disjoint_compl_right, C.mass, Fintype.card_fin]

theorem bound (C : Code R t b h) (W : Cut R)
    (u : R) (probe : Fin t → R)
    (hrow : ∀ i, As (C.cell i) u (probe i))
    (away : Fin t → Set ℕ)
    (hc : ∀ i, h ∈ away i)
    (hpair : ∀ i j, i ≠ j → On (away i) (probe j))
    (hw : ∀ i, W.Local (away i))
    (hw' : W.Local {h}ᶜ)
    (rate : ∀ i (Z : Cut R), Z.Local (away i) →
      (b / (t : ℝ)) * mass Z ≤ out (probe i) Z)
    {κ : ℝ} (ht : 0 < t) (hb : b ≤ t)
    (hκ : 0 < κ) (large : 1 ≤ κ^2*t) :
    mass (W ⊓ im C.code ⊓ ker u) ≤ κ * mass W := by
  let edge i := probe i * C.cell i
  let Z := W ⊓ im C.code
  let cut (k s : Finset (Fin t)) :=
    Z ⊓ k.inf (fun i => ker (edge i)) ⊓ s.inf (fun i => ker (C.cell i))
  have he : Z ⊓ ker u ≤ cut Finset.univ ∅ := by
    simp only [cut, Finset.inf_empty, inf_top_eq]
    refine le_inf inf_le_left (inf_le_right.trans (Finset.le_inf ?_))
    intro i _ x hx
    unfold edge
    rw [mem_ker, ← (hrow i).comm.eq, ← (hrow i).eq,
      mul_assoc, mem_ker.mp hx, mul_zero]
  refine (mass_mono he).trans ?_
  have hp : 0 < (t : ℝ) := by exact_mod_cast ht
  have bdy (s : Finset (Fin t)) :
      mass (cut ∅ s) ≤ max ((b : ℝ)-s.card) 0 * ((t : ℝ)⁻¹ * mass W) :=
    mds_bound C hb s (cut ∅ s) W
      (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (fun _ hi => inf_le_right.trans (Finset.inf_le hi))
      (inf_le_left.trans (inf_le_left.trans inf_le_left)) hw'
  refine (propagate (c := b / (t : ℝ)) (fun k s => mass (cut k s)) hp
    (by positivity) ((div_le_one hp).mpr (by exact_mod_cast hb))
    (mul_div_cancel₀ _ hp.ne').symm
    (mul_nonneg (by positivity) (mass_nn W))
    hκ large bdy ?_).trans (by rw [mul_inv_cancel_left₀ hp.ne'])
  intro k i hi s _
  have ht' := Set.singleton_subset_iff.mpr (hc i)
  have ne : (away i).Nonempty := ⟨_, hc i⟩
  have cell j := (C.loc j).mono ht'
  have hz : Z.Local (away i) :=
    (hw i).inf (C.code_loc.mono ht').im ne
  have hl : (cut k s).Local (away i) :=
    (hz.inf (Cut.local_inf_finset ne (fun j hj =>
      ((hpair i j (by rintro rfl; contradiction)).mul (cell j)).ker ne)) ne).inf
        (Cut.local_inf_finset ne (fun j _ => (cell j).ker ne)) ne
  have key : (b / (t : ℝ)) * out (C.cell i) (cut k s) ≤ out (edge i) (cut k s) := by
    unfold edge
    rw [out.mul]
    exact rate i _ (hl.map (cell i))
  have h1 : cut (insert i k) s = cut k s ⊓ ker (edge i) := by
    simp only [cut, Finset.inf_insert]; ac_rfl
  have h2 : cut k (insert i s) = cut k s ⊓ ker (C.cell i) := by
    simp only [cut, Finset.inf_insert]; ac_rfl
  rw [h1, h2, eq_sub_of_add_eq (out.nullity _ _), eq_sub_of_add_eq (out.nullity _ _)]
  linarith only [key]
end Kernel
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Amplify.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open scoped BigOperators
open Set

structure Frame (R : Type*) [Ring R] [Lab R] (I : Type) [Fintype I] where
  core : Set ℕ
  wing : Set ℕ
  A : R
  B : R
  m : R
  patch : I → Set ℕ
  rate : ℝ
  κ : ℝ
  ζ : ℝ
  cutA : IsIdempotentElem A
  cutB : IsIdempotentElem B
  locA : On core A
  locB : On wing B
  locM : On (core ∪ wing) m
  preserveM : Cut.map m (im (A * B)) ≤ im (A * B)
  core_fin : core.Finite
  wing_fin : wing.Finite
  apart : Disjoint core wing
  patch_core (i) : patch i ⊆ core
  κ_pos : 0 < κ
namespace Frame
variable {R : Type*} [Ring R] [Lab R] {I : Type} [Fintype I]
variable (F : Frame R I)

def J := im (F.A * F.B)

theorem locJ : F.J.Local (F.core ∪ F.wing) :=
  ((F.locA.mono subset_union_left).mul (F.locB.mono subset_union_right)).im

structure Zone (s : Set ℕ) : Prop where
  finite : s.Finite
  fresh : Disjoint (F.core ∪ F.wing) s

def field (s : Set ℕ) := F.core ∪ (F.wing ∪ s)

def region (s : Set ℕ) (i : I) := F.patch i ∪ (F.wing ∪ s)

theorem field_mono {s t : Set ℕ} (h : s ⊆ t) : F.field s ⊆ F.field t :=
  union_subset_union Subset.rfl (union_subset_union Subset.rfl h)

theorem region_mono {s t : Set ℕ} (h : s ⊆ t) (i : I) :
    F.region s i ⊆ F.region t i :=
  union_subset_union Subset.rfl (union_subset_union Subset.rfl h)

structure Seed (s : Set ℕ) (u v : I → R) : Prop extends F.Zone s where
  loc_u (i) : On (F.region s i) (u i)
  loc_v (i) : On (F.wing ∪ s) (v i)
  wing_v (i) : F.B * v i = v i
  high : 𝔼 i, out (u i) F.J ≤ (F.rate + F.κ) * mass F.J
  err : 𝔼 i, out (u i * (v i - F.m)) F.J ≤ F.ζ * mass F.J
  low (W : Cut R) : W.Local sᶜ → F.rate * mass W ≤ 𝔼 i, out (u i) W

structure Play (s : Set ℕ) (u v : R) : Prop extends F.Zone s where
  loc_u : On (F.field s) u
  loc_v : On (F.wing ∪ s) v
  mix : Mix (F.region s) s u
  wing_v : F.B * v = v
  high : out u F.J ≤ (F.rate + F.κ) * mass F.J
  err : out (u * (v - F.m)) F.J ≤ F.ζ * mass F.J

structure Row (s : Set ℕ) (u v : R) : Prop extends F.Play s u v where
  low (W : Cut R) : W.Local sᶜ → F.rate * mass W ≤ out u W

structure Block (s : Set ℕ) (u v e : R) : Prop extends F.Play s u v where
  idem : IsIdempotentElem e
  loc : On s e
  live : s.Nonempty
  rank : rk e = F.rate
  kernel (W : Cut R) :
    W.Local sᶜ → mass (W ⊓ im e ⊓ ker u) ≤ F.κ * mass W
variable {F} {s t : Set ℕ}

theorem Zone.core (h : F.Zone s) : Disjoint F.core s :=
  h.fresh.mono_left subset_union_left

theorem Zone.wing (h : F.Zone s) : Disjoint F.wing s :=
  h.fresh.mono_left subset_union_right

theorem Zone.away (h : F.Zone s) : F.core ∪ F.wing ⊆ sᶜ :=
  fun _ hx hy => disjoint_left.mp h.fresh hx hy
section
variable {K : Type*} [Fintype K] {j : ℕ}

theorem intoPlay {C : Cells R K j} {u v : R} {uu vv : K → R}
    (z : F.Zone s) (hj : j ∈ s)
    (hu : C.By u uu) (hv : C.By v vv)
    (lu : ∀ i, On (F.field s) (uu i)) (lv : ∀ i, On (F.wing ∪ s) (vv i))
    (wing_v : ∀ i, F.B * vv i = vv i)
    (mix : Mix (F.region s) s u)
    (high : 𝔼 i, out (uu i) F.J ≤ (F.rate + F.κ)*mass F.J)
    (err : 𝔼 i, out (uu i * (vv i - F.m)) F.J ≤ F.ζ*mass F.J) :
    F.Play s u v := by
  have h0 : F.core ∪ F.wing ⊆ {j}ᶜ :=
    z.away.trans (compl_subset_compl.mpr (singleton_subset_iff.mpr hj))
  refine ⟨z, hu.on (.inr (.inr hj)) lu, hv.on (.inr hj) lv, mix, ?_, ?_, ?_⟩
  · exact ((C.by_const (F.locB.mono (subset_union_right.trans h0))).mul hv).eq hv wing_v
  · rw [hu.out (F.locJ.mono h0)]; exact high
  · rw [(hu.mul (hv.sub (C.by_const (F.locM.mono h0)))).out (F.locJ.mono h0)]
    exact err
end

theorem wing_subset (F : Frame R I) (s) : F.wing ∪ s ⊆ F.field s :=
  subset_union_right

theorem region_subset (F : Frame R I) (s) (i) : F.region s i ⊆ F.field s :=
  union_subset_union (F.patch_core _) Subset.rfl

theorem Zone.freshColor (z : F.Zone s) :
    ∃ j, F.field s ⊆ {j}ᶜ ∧ F.Zone (insert j s) := by
  obtain ⟨j, hj⟩ := (F.core_fin.union (F.wing_fin.union z.finite)).exists_notMem
  refine ⟨j, ?_, z.finite.insert j, ?_⟩
  · intro x hx he
    rw [mem_singleton_iff] at he
    exact hj (he ▸ hx)
  · rw [disjoint_left]
    intro x hx h
    rcases h with rfl|h
    · exact hj ((union_subset_union Subset.rfl subset_union_left) hx)
    · exact disjoint_left.mp z.fresh hx h

theorem Seed.toRow [HasCodes R] [Nonempty I] {u v : I → R} (h : F.Seed s u v) :
    ∃ t a b, F.Row t a b := by
  obtain ⟨j, hd, z⟩ := h.toZone.freshColor
  obtain ⟨C⟩ := HasCodes.cells (R := R) I j
  have lu i := (h.loc_u i).mono (F.region_subset ..)
  have hu := C.by_roll (fun i => (lu i).mono hd)
  have hv := C.by_roll (fun i => (h.loc_v i).mono ((F.wing_subset _).trans hd))
  have hs := subset_insert j s
  have hj := mem_insert j s
  refine ⟨_, _, _, intoPlay z hj hu hv
    (fun i => (lu i).mono (F.field_mono hs))
    (fun i => (h.loc_v i).mono (union_subset_union Subset.rfl hs))
    h.wing_v (Mix.selector hu hj fun i => (h.loc_u i).mono (F.region_mono hs i))
    h.high h.err, ?_⟩
  intro W hW
  rw [hu.out (hW.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hj)))]
  exact h.low W (hW.mono (compl_subset_compl.mpr hs))

theorem Row.move {a b : R} (h : F.Row s a b)
    (σ : Equiv.Perm ℕ) (fix : EqOn σ id (F.core ∪ F.wing))
    (fresh : Disjoint (F.core ∪ F.wing) (σ '' s)) :
    F.Row (σ '' s) (ren σ a) (ren σ b) := by
  have ms : MapsTo σ s (σ '' s) := mapsTo_image ..
  have ff {t : Set ℕ} (ht : t ⊆ F.core ∪ F.wing) : MapsTo σ t t :=
    fun _ hx => by rw [fix (ht hx)]; exact hx
  have mv := (ff subset_union_right).union_union ms
  refine ⟨⟨⟨h.finite.image _, fresh⟩, h.loc_u.move ((ff subset_union_left).union_union mv),
    h.loc_v.move mv, h.mix.move
      (fun i => (ff ((F.patch_core i).trans subset_union_left)).union_union mv) ms,
    ?_, ?_, ?_⟩, ?_⟩
  · rw [← F.locB.fixed (fix.mono subset_union_right), ← map_mul, h.wing_v]
  · nth_rw 1 [← F.locJ.fixed fix]
    rw [out.move]; exact h.high
  · rw [← F.locM.fixed fix, ← map_sub, ← map_mul]
    nth_rw 1 [← F.locJ.fixed fix]
    rw [out.move]; exact h.err
  · intro W hW
    have mh : MapsTo σ.symm (σ '' s)ᶜ sᶜ := by
      intro x hx hx'
      exact hx ⟨_, hx', σ.apply_symm_apply _⟩
    have lo := h.low _ (hW.move mh)
    rw [Cut.mass_move, ← out.move σ, Cut.move_symm] at lo
    exact lo

theorem Row.copies {a b : R} (h : F.Row s a b) (n : ℕ) :
    ∃ (zone : Fin n → Set ℕ) (u v : Fin n → R),
      (∀ i, F.Row (zone i) (u i) (v i)) ∧ Pairwise (fun i j => Disjoint (zone i) (zone j)) := by
  obtain ⟨σ, fix, fresh, pair⟩ :=
    Colors.copies (F.core_fin.union F.wing_fin) h.finite h.fresh (Fin n)
  exact ⟨_, _, _, fun i => h.move _ (fix i)
    ((fresh i).mono_left subset_union_left), pair⟩

theorem amplifyRows [HasCodes R] {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (large : 1 ≤ F.κ ^ 2 * n) (rate : k / (n : ℝ) = F.rate)
    (zone : Fin n → Set ℕ) (u v : Fin n → R)
    (row : ∀ i, F.Row (zone i) (u i) (v i))
    (pair : Pairwise (fun i j => Disjoint (zone i) (zone j))) :
    ∃ s a b e, F.Block s a b e := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have zu : F.Zone (⋃ i, zone i) :=
    ⟨finite_iUnion fun i => (row i).finite, disjoint_iUnion_right.mpr fun i => (row i).fresh⟩
  obtain ⟨j, hd, z⟩ := zu.freshColor
  obtain ⟨C⟩ := HasCodes.code (R := R) j hn hk
  have hj := mem_insert j (⋃ i, zone i)
  have all i := subset_iUnion zone i
  have mono i := (all i).trans (subset_insert j _)
  have dis i := (F.field_mono (all i)).trans hd
  have hu := C.by_roll (fun i => (row i).loc_u.mono (dis i))
  have hv := C.by_roll (fun i =>
    (row i).loc_v.mono ((F.wing_subset _).trans (dis i)))
  have play := intoPlay z hj hu hv
    (fun i => (row i).loc_u.mono (F.field_mono (mono i)))
    (fun i => (row i).loc_v.mono (union_subset_union Subset.rfl (mono i)))
    (fun i => (row i).wing_v)
    (Mix.average hu hj (fun i =>
      (row i).mix.mono (F.region_mono (mono i)) (mono i)))
    (Finset.expect_le Finset.univ_nonempty fun i _ => (row i).high)
    (Finset.expect_le Finset.univ_nonempty fun i _ => (row i).err)
  refine ⟨_, _, _, _, play, C.code_idem,
    C.code_loc.mono (singleton_subset_iff.mpr hj), ⟨_, hj⟩,
    C.code_mass.trans rate, ?_⟩
  intro W hW
  refine Kernel.bound C _ _ u hu.spec (fun i => (zone i)ᶜ) ?_ ?_
    (fun i => hW.mono (compl_subset_compl.mpr (mono i)))
    (hW.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hj)))
    ?_ hn hk F.κ_pos large
  · exact fun i h => dis i (.inr (.inr h)) rfl
  · intro i j ne
    apply (row j).loc_u.mono
    rw [field, ← union_assoc]
    exact union_subset (row i).away (fun _ hj hi => disjoint_left.mp (pair ne) hi hj)
  · rw [rate]
    exact fun i => (row i).low

theorem Seed.amplify [HasCodes R] [Nonempty I] {u v : I → R} (h : F.Seed s u v)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (large : 1 ≤ F.κ ^ 2 * n) (rate : k / (n : ℝ) = F.rate) :
    ∃ t a b e, F.Block t a b e := by
  obtain ⟨_, _, _, row⟩ := h.toRow
  obtain ⟨_, _, _, rows, pair⟩ := row.copies n
  exact amplifyRows hn hk large rate _ _ _ rows pair
end Frame
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Repair.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Set
open scoped BigOperators
variable {R : Type*} [Ring R] [Lab R]

structure Star (core side : Set ℕ) (A r : R) (y : ℕ) (d : R)
    (σ : Equiv.Perm ℕ) (η : ℝ) : Prop where
  finite : side.Finite
  apart : Disjoint core side
  has : y ∈ side
  locA : On core A
  locR : On (side \ {y}) r
  locD : On (core ∪ side) d
  idemA : IsIdempotentElem A
  idemR : IsIdempotentElem r
  posA : 0 < rk A
  posR : 0 < rk r
  preserve : Cut.map d (im A ⊓ im r) ≤ im A ⊓ im r
  fixed : EqOn σ id core
  fresh : Disjoint (core ∪ side) (σ '' side)
  comm : out (cm d (ren σ d)) (im A ⊓ im r ⊓ im (ren σ r))
    ≤ η * mass (im A ⊓ im r ⊓ im (ren σ r))
namespace Frame
variable {I : Type} [Fintype I] {F : Frame R I} {s : Set ℕ} {u v e : R}

def side (F : Frame R I) (s : Set ℕ) := F.wing ∪ s

theorem Zone.apart (z : F.Zone s) : Disjoint F.core (F.side s) := by
  rw [side, disjoint_union_right]
  exact ⟨F.apart, z.core⟩

theorem zone_subset (F : Frame R I) (s) : s ⊆ F.field s :=
  subset_union_right.trans subset_union_right

theorem center_subset (F : Frame R I) (s) : F.core ∪ F.wing ⊆ F.field s :=
  union_subset_union Subset.rfl subset_union_left

theorem J_eq (F : Frame R I) : F.J = im F.A ⊓ im F.B :=
  Cut.im_mul F.cutA (F.locA.comm F.locB F.apart)

theorem Block.sound (h : F.Block s u v e) :
    Sound F.J s e u v F.κ := by
  refine ⟨h.idem, h.loc, F.locJ.mono h.away, h.kernel, ?_⟩
  rw [F.J_eq]
  apply Cut.map_inf_le (F.locA.im.preserved h.loc_v h.apart.symm)
  exact (Cut.map_le_im ..).trans (im_le.mpr (mem_im.mpr ⟨_, h.wing_v⟩))

theorem Block.repaired (h : F.Block s u v e) :
    ∃ d, On (F.field s) d ∧ Correct F.J s e u v d F.κ :=
  h.sound.correct h.loc_u (h.loc_v.mono (F.wing_subset _))
    (F.locJ.mono (F.center_subset _)) (F.zone_subset _)
    (h.live.mono (F.zone_subset _)) (h.rank.symm ▸ h.high)

structure Twin (F : Frame R I) (s : Set ℕ) (σ : Equiv.Perm ℕ) : Prop
    extends F.Zone s where
  fixed : EqOn σ id F.core
  disj : Disjoint (F.field s) (σ '' F.side s)

theorem Zone.twin (z : F.Zone s) : ∃ σ, F.Twin s σ := by
  obtain ⟨σ, fix, dis, _⟩ := Colors.copies F.core_fin (F.wing_fin.union z.finite)
    z.apart Unit
  exact ⟨σ (), z, fix (), dis ()⟩
variable {σ : Equiv.Perm ℕ}

def domain (F : Frame R I) (σ : Equiv.Perm ℕ) := F.J ⊓ im (ren σ F.B)
namespace Twin

theorem maps_core (h : F.Twin s σ) {t : Set ℕ} (ht : t ⊆ F.core) :
    MapsTo σ t t := fun _ hx => by rw [h.fixed (ht hx)]; exact hx

theorem disj' (h : F.Twin s σ) : Disjoint (σ '' F.field s) (F.side s) := by
  rw [field, image_union, disjoint_union_left]
  exact ⟨h.apart.mono_left (h.maps_core Subset.rfl).image_subset,
    h.disj.symm.mono_right (F.wing_subset _)⟩

theorem sep (h : F.Twin s σ) : F.field s ⊆ (σ '' s)ᶜ :=
  fun _ hx hσ => disjoint_left.mp h.disj hx (image_mono subset_union_right hσ)

theorem sep' (h : F.Twin s σ) : σ '' F.field s ⊆ sᶜ :=
  fun _ hx hx' => disjoint_left.mp h.disj' hx (.inr hx')

theorem domain_eq (h : F.Twin s σ) : F.domain σ = F.J.move σ ⊓ im F.B := by
  rw [domain, F.J_eq, Cut.move_inf, Cut.move_im, Cut.move_im, F.locA.fixed h.fixed]
  ac_rfl

theorem pass (h : F.Twin s σ) (b : F.Block s u v e)
    {d : R} (loc : On (F.field s) d) (c : Correct F.J s e u v d F.κ) :
    Correct (F.domain σ) s e u v d F.κ ∧
    Correct (F.domain σ) (σ '' s) (ren σ e) (ren σ u) (ren σ v) (ren σ d) F.κ := by
  have lv := b.loc_v.mono (F.wing_subset _)
  have lj := F.locJ.mono (F.center_subset s)
  constructor
  · exact c.extend b.loc_u lv loc lj (F.zone_subset _)
      ((F.locB.rename σ).mono
        (fun _ hx hh => disjoint_left.mp h.disj hh (image_mono subset_union_left hx)))
      (F.cutB.map _)
  · rw [h.domain_eq]
    exact (c.move σ).extend (b.loc_u.rename _) (lv.rename _) (loc.rename _)
      (lj.move (mapsTo_image ..)) (image_mono (F.zone_subset _))
      (F.locB.mono (fun _ hx hh => disjoint_left.mp h.disj' hh (.inl hx))) F.cutB
end Twin
open Classical in
def congestion (F : Frame R I) : ℝ :=
  𝔼 i, 𝔼 j, if Disjoint (F.patch i) (F.patch j) then (0:ℝ) else 1

theorem Twin.u_comm (h : F.Twin s σ) (b : F.Block s u v e)
    {T : Cut R} (hT : T.Local sᶜ) (hT' : T.Local (σ '' s)ᶜ) :
    out (cm (ren σ u) u) T ≤ F.congestion * mass T := by
  classical
  rw [out.cm_symm]
  let reg := fun j => F.patch j ∪ σ '' F.side s
  have m : Mix reg (σ '' s) (ren σ u) :=
    b.mix.move (fun j => (h.maps_core (F.patch_core j)).union_union
      (mapsTo_image ..)) (mapsTo_image ..)
  refine (Mix.cross b.mix m hT hT' ((b.loc_u.rename _).mono h.sep')
    (fun i => (F.region_subset s i).trans h.sep)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (mass_nn T)
  apply Finset.expect_le_expect
  intro i _
  apply Finset.expect_le_expect
  intro j _
  have he : Disjoint (F.region s i) (reg j) ↔ Disjoint (F.patch i) (F.patch j) := by
    unfold reg
    rw [disjoint_union_right, and_iff_left (h.disj.mono_left (F.region_subset s i)),
      region, disjoint_union_left, ← side,
      and_iff_left (h.apart.symm.mono_right (F.patch_core j))]
  simp only [he, le_refl]

theorem Twin.d_comm (h : F.Twin s σ) (b : F.Block s u v e)
    {d : R} (loc : On (F.field s) d) (c : Correct F.J s e u v d F.κ)
    {η : ℝ} (sat : F.congestion + 6*F.κ ≤ η * F.rate^2) :
    out (cm d (ren σ d)) (F.domain σ ⊓ im e ⊓ im (ren σ e))
      ≤ η * mass (F.domain σ ⊓ im e ⊓ im (ren σ e)) := by
  obtain ⟨c1,c2⟩ := h.pass b loc c
  have test := c1.comm c2 (loc.mono h.sep) ((loc.rename σ).mono h.sep')
    (b.loc_u.mono h.sep)
    (b.loc_v.comm (loc.rename _) h.disj'.symm)
    (loc.comm (b.loc_v.rename _) h.disj)
    ((b.loc_v.mono (F.wing_subset _)).comm (b.loc_v.rename _) h.disj) F.κ_pos.le
  have le : (F.domain σ ⊓ im e).Local (σ '' s)ᶜ :=
    c2.away.inf_idem_local
      (b.loc.mono ((F.zone_subset _).trans h.sep))
      (c1.away.preserved b.loc disjoint_compl_right) b.idem
  rw [le.mass_inf_idem c2.loc disjoint_compl_left c2.idem,
      c1.away.mass_inf_idem b.loc disjoint_compl_left b.idem, Lab.rk_ren, b.rank]
  refine (out.mono _ (inf_le_left.trans inf_le_left)).trans (test.trans ?_)
  linarith only [h.u_comm b c1.away c2.away,
    mul_le_mul_of_nonneg_right sat (mass_nn (F.domain σ))]

theorem Seed.star [HasCodes R] [Nonempty I] {u v : I → R} (h : F.Seed s u v)
    {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (large : 1 ≤ F.κ ^ 2 * n) (rate : k / (n : ℝ) = F.rate)
    (posA : 0 < rk F.A) (posB : 0 < rk F.B)
    {y : ℕ} (hy : y ∈ F.wing) (away : On (F.wing \ {y}) F.B)
    {η μ : ℝ}
    (sat : F.congestion + 6*F.κ ≤ η * F.rate^2)
    (ok : F.ζ + 3*F.κ ≤ μ * F.rate) :
    ∃ side r d σ, Star F.core side F.A r y d σ η ∧
      out (d - F.m) (im F.A ⊓ im r) ≤ μ * mass (im F.A ⊓ im r) := by
  have hn' := hk.trans_le hn
  obtain ⟨t,_,_,e,b⟩ := h.amplify hn' hn large rate
  obtain ⟨σ,hσ⟩ := b.twin
  obtain ⟨d,loc,c⟩ := b.repaired
  have comm := F.locB.comm b.loc b.wing
  have hi : im (F.B*e) = im F.B ⊓ im e := Cut.im_mul F.cutB comm
  have hp : im F.A ⊓ im (F.B*e) = F.J ⊓ im e := by rw [hi, F.J_eq, inf_assoc]
  refine ⟨F.side t, F.B*e, d, σ,
    ⟨F.wing_fin.union b.finite, b.apart, .inl hy, F.locA, ?_, loc, F.cutA, commute_idem F.cutB b.idem comm,
      posA, ?_, ?_, hσ.fixed, hσ.disj, ?_⟩, ?_⟩
  · apply Lab.On.mul
    · exact away.mono fun _ hx => ⟨.inl hx.1, hx.2⟩
    · exact b.loc.mono fun _ hx => ⟨.inr hx,
        fun he => disjoint_left.mp b.wing ((mem_singleton_iff.mp he).symm ▸ hy) hx⟩
  · rw [F.locB.rk_mul b.loc b.wing, b.rank, ← rate]
    exact mul_pos posB (div_pos (by exact_mod_cast hk) (by exact_mod_cast hn'))
  · rw [hp]
    exact (Cut.map_mono _ inf_le_left).trans c.into_d
  · have eqn : im F.A ⊓ im (F.B*e) ⊓ im (ren σ (F.B*e)) =
        F.domain σ ⊓ im e ⊓ im (ren σ e) := by
      rw [hp, ← Cut.move_im, hi, Cut.move_inf, Cut.move_im, Cut.move_im, domain]
      ac_rfl
    rw [eqn]
    exact hσ.d_comm b loc c sat
  · rw [hp, c.away.mass_inf_idem b.loc disjoint_compl_left b.idem, b.rank]
    linarith only [c.approx F.m (F.locM.mono b.away) F.preserveM, b.err,
      mul_le_mul_of_nonneg_right ok (mass_nn F.J)]
end Frame
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Solve.lean
section
section
noncomputable section
open Finset
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Finset
open Finset Tag
open scoped Classical BigOperators

private lemma charge {R : Type*} [Ring R] [Lab R] {J L : Type} [Fintype L]
    {V : J → Cut R} {s : Finset J} {U : Cut R}
    (sub : ∀ j, V j ≤ U) (dir : Cut.Direct V)
    {gap : ℝ} (total : mass U - (∑ j ∈ s, mass (V j)) ≤ gap)
    (f : L → R) (key : J → L) (bad : J → Prop) [DecidablePred bad]
    (zero : ∀ j a, (a = key j → ¬bad j) → ∀ w ∈ V j, f a * w = 0) :
    ∑ a, out (f a) U ≤ size L * gap + ∑ j ∈ s.filter bad, mass (V j) := by
  have one a : out (f a) U ≤ gap + ∑ j ∈ s, out (f a) (V j) := by
    have hv : s.sup V ≤ U := Finset.sup_le fun j _ ↦ sub j
    refine (out.lipschitz _ hv).trans ?_
    rw [dir.mass_sup, add_comm gap]
    refine add_le_add ?_ total
    rw [out,Cut.map_sup_finset]
    exact Cut.mass_sup_finset_le ..
  have free j a (h : a = key j → ¬bad j) : out (f a) (V j) = 0 := by
    rw [out,Cut.map_eq_bot (zero j a h),mass_bot]
  refine (sum_le_sum fun a _ ↦ one a).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [sum_comm, sum_filter]
  refine sum_le_sum fun j _ ↦ ?_
  rw [sum_eq_single_of_mem (key j) (mem_univ _) (fun a _ h ↦
    free j a (fun he ↦ (h he).elim))]
  split
  · exact out.le ..
  · next h => exact (free j _ (fun _ ↦ h)).le
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}
variable [LinearOrder I] [Fintype I] {W : Arena E G} {η : ℝ} {P : Plan W η}
namespace Rig
variable [Nonempty I] [Nonempty L]

omit [Nonempty I] in
private lemma err_site (H : Rig P) (D : Rule g L I) (hj : P.good D.j)
    {i} (hi : P.good i) {r : ℝ}
    (pred : ∀ s : Finset (Tag → L), (∀ l ∈ s, D.error E.k i (obs₁ l) (obs₂ l)) →
      ∑ l ∈ s, mass (H.sq.joint i D.j l) ≤ r * mass H.sq.A.cut) :
    ∑ k, out (H.diff D i k) H.sq.A.cut ≤
      (r + size (Sel L t.d) * t.ξ) * mass H.sq.A.cut := by
  rw [Fintype.sum_sum_type,size.sel]
  have ordinary := charge (H.sq.sub i D.j) (H.sq.direct i D.j)
    (s := H.sq.heavy i D.j) (gap := t.ξ * mass H.sq.A.cut)
    (by linarith only [H.sq.heavy_bound hi hj])
    (fun a ↦ H.diff D i (.inl a)) (fun l ↦ l (link .x))
    (fun l ↦ D.error E.k i (obs₁ l) (obs₂ l))
    (fun _ a h _ hw ↦ H.ordinary D hw a h)
  exact (add_le_add (ordinary.trans (add_le_add le_rfl
    (pred _ fun _ h ↦ (mem_filter.mp h).2)))
    (size.sum_le (H.penalty D hi))).trans_eq (by ring)

private lemma err [Bi K] (H : Rig P) :
    ∃ D : Rule g L I, P.good D.j ∧
      𝔼 k : I × Sel L t.d, out (H.diff D k.1 k.2) H.sq.A.cut ≤
        5*g.ρ / size (Sel L t.d) * mass H.sq.A.cut := by
  obtain ⟨D,hj,r,nn,havg,pred⟩ := H.sq.predict H.sep P.hits P.most
  let bad i := ¬ P.good i ∨ i = D.j
  have hb : 𝔼 i, mark (bad i) ≤ t.ξ + t.ξ := by
    refine le_trans (expect_le_expect fun i _ ↦ mark.or (p := bad i)
      (q := ¬ P.good i) (r := i = D.j) id) ?_
    rw [expect_add_distrib]
    refine add_le_add P.most (le_of_mul_le_mul_left ?_ (size.pos I))
    rw [size.mul_avg]
    refine le_trans ?_ P.diag
    rw [sum_eq_single_of_mem D.j (mem_univ _) (fun _ _ h ↦ mark.zero h)]
    exact mark.le_one
  refine ⟨D,hj,le_of_mul_le_mul_left ?_ (size.pos (Sel L t.d))⟩
  rw [pair_avg, mul_expect, ← mul_assoc, mul_div_cancel₀ _ (size.pos _).ne']
  simp only [size.mul_avg]
  have step i : ∑ k, out (H.diff D i k) H.sq.A.cut ≤
      (r i + size (Sel L t.d) * (t.ξ + mark (bad i))) * mass H.sq.A.cut := by
    by_cases h : bad i
    · rw [mark.one h, mul_add, mul_one]
      refine (size.sum_le (fun _ ↦ out.le ..)).trans
        (mul_le_mul_of_nonneg_right ?_ H.sq.A.mass_pos.le)
      exact le_add_of_nonneg_left (mul_nonneg (size.nn _) t.hξ.le)
        |>.trans (le_add_of_nonneg_left (nn i))
    rw [mark.zero h, add_zero]
    unfold bad at h
    push Not at h
    exact H.err_site D hj h.1 (pred i h.1 h.2)
  refine le_trans (expect_le_expect fun i _ ↦ step i) ?_
  rw [← expect_mul, expect_add_distrib, ← mul_expect, expect_add_distrib, Fintype.expect_const]
  refine mul_le_mul_of_nonneg_right ((add_le_add havg
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (size.nn _))).trans ?_) H.sq.A.mass_pos.le
  linarith only [t.fine]
end Rig
namespace Rig

private def frame (H : Rig P) (D : Rule g L I) : Frame R (I × Sel L t.d) where
  core := P.A.zone
  wing := H.wing
  A := P.A.p
  B := H.B.p
  m := H.model D
  patch k := G.patch P.s k.1
  rate := P.rate
  κ := P.κ
  ζ := 5*g.ρ / size (Sel L t.d)
  cutA := P.A.idem
  cutB := H.B.idem
  locA := P.A.on
  locB := H.B.on.mono Set.subset_union_left
  locM := H.model_on D
  preserveM := H.preserve D
  core_fin := P.A.fin
  wing_fin := H.wing_fin
  apart := H.wing_apart
  patch_core k := P.nice.patch k.1
  κ_pos := P.hκ
variable [Nonempty I] [Nonempty L]

private lemma seed [Bi K] (H : Rig P) :
    ∃ D : Rule g L I, P.good D.j ∧ ∃ u v, (H.frame D).Seed P.zone u v := by
  obtain ⟨D, hj, err⟩ := H.err
  refine ⟨D,hj,W.rows P.s P.x P.z,fun k ↦ H.ins D k.1 k.2,
    ⟨⟨by simp [Plan.zone],H.free⟩,?_,fun k ↦ H.ins_on D k.1 k.2,
      fun k ↦ H.ins_fix D k.1 k.2,?_,err,P.low⟩⟩
  · intro k
    exact W.on (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      Set.subset_union_left k.2
  · change W.mean P.s P.x P.z (P.A.join H.B H.apart).cut ≤
      (P.rate + P.κ) * mass (P.A.join H.B H.apart).cut
    rw [P.nice.mean_join _ H.away, Corner.mass_join, mul_left_comm (P.rate + P.κ)]
    exact mul_le_mul_of_nonneg_left P.high H.B.pos.le

private lemma congestion (H : Rig P) (D : Rule g L I) :
    (H.frame D).congestion ≤ P.κ := by
  let clash i j := ¬Disjoint (G.patch P.s i) (G.patch P.s j)
  unfold Frame.congestion
  refine expect_le univ_nonempty fun k _ ↦ ?_
  have one a : (if Disjoint ((H.frame D).patch k) ((H.frame D).patch a) then (0:ℝ) else 1) ≤
      mark (clash k.1 a.1) := by
    split
    · exact mark.nn
    · next h => exact (mark.one h).ge
  refine le_trans (expect_le_expect fun a _ ↦ one a) ?_
  rw [pair_avg]
  simp only [Fintype.expect_const]
  refine le_of_mul_le_mul_left ?_ (size.pos I)
  rw [size.mul_avg]
  exact (G.clash P.nice.inj k.1).trans P.sparse
end Rig

structure Solution (W : Arena E G) (η : ℝ) where
  A : Corner R
  s : I → ℕ
  good : I → Prop
  j : I
  nice : Nice W good A s
  hj : good j
  q : K → Fin g.n
  close : ∀ x, dist x (g.v (q x)) ≤ g.ε / 10
  y : ℕ
  side : Set ℕ
  r : R
  d : R
  σ : Equiv.Perm ℕ
  star : Star A.zone side A.p r y d σ η
  error :
    out (d - A.p * E.digit q (s j) y) (A.cut ⊓ im r) ≤
      20*g.ρ * mass (A.cut ⊓ im r)
variable [Bi K] [Nonempty L] [HasCodes R]

lemma Plan.solve [Nonempty I] (P : Plan W η) : Nonempty (Solution W η) := by
  obtain ⟨H⟩ := P.rig
  obtain ⟨D,hj,u,v,h⟩ := H.seed
  obtain ⟨_,_,hk,hn,large,rate⟩ := P.code
  obtain ⟨side,r,d,σ,star,error⟩ := h.star hk hn large rate P.A.pos H.B.pos H.ym
    (H.B.on.mono fun _ hm ↦
      ⟨.inl hm, fun he ↦ H.yout ((Set.mem_singleton_iff.mp he) ▸ hm)⟩)
    ((add_le_add (H.congestion D) le_rfl).trans P.sat) P.ok
  exact ⟨⟨P.A,P.s,P.good,D.j,P.nice,hj,D.q,D.close,H.y,side,r,d,σ,star,error⟩⟩

theorem Input.solve (E : Input t R) (hη : 0 < η) :
    ∃ (J : Type) (_ : LinearOrder J) (G : Web J t.d) (W : Arena E G),
      Nonempty (Solution W η) := by
  obtain ⟨J,_,_,_,G,W,⟨P⟩⟩ := E.plan hη
  exact ⟨J,inferInstance,G,W,P.solve⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Stock.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Set

lemma Colors.merge {s t : Set ℕ} (hs : s.Finite) (ht : t.Finite) (d : Disjoint s t)
    {σ τ : Equiv.Perm ℕ} (e : Disjoint (σ '' s) (τ '' t)) :
    ∃ π : Equiv.Perm ℕ, EqOn π σ s ∧ EqOn π τ t := by
  let := ht.fintype
  obtain ⟨u, h, k⟩ := Colors.extend (hs.image σ)
    (σ.injective.comp (Subtype.val_injective (p := (· ∈ t))))
    (τ.injective.comp (Subtype.val_injective (p := (· ∈ t))))
    (fun x ⟨_, hi, hh⟩ => disjoint_left.mp d hi ((σ.injective hh).symm ▸ x.2))
    (fun x => disjoint_right.mp e ⟨_, x.2, rfl⟩)
  exact ⟨σ.trans u, fun _ hi => h ⟨_, hi, rfl⟩, fun i hi => k ⟨i, hi⟩⟩

abbrev Vertex := Fin 3

inductive Wing
| here : Vertex → Wing
| aux : Bool → Bool → Wing
deriving DecidableEq, Fintype

inductive Tile
| core : Vertex → Tile
| wing : Wing → Tile
deriving DecidableEq, Fintype
open Tile
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d} [LinearOrder I]
variable {W : Arena E G} {η : ℝ} {S : Solution W η}

def Solution.palette (S : Solution W η) : Tile → Set ℕ
  | .core _ => S.A.zone
  | .wing _ => S.side

structure Stock (S : Solution W η) where
  place : Tile → Equiv.Perm ℕ
  apart : Pairwise (fun i j => Disjoint (place i '' S.palette i) (place j '' S.palette j))

lemma Solution.stock (S : Solution W η) : Nonempty (Stock S) := by
  obtain ⟨p, -, -, h⟩ := Colors.copies finite_empty (S.A.fin.union S.star.finite)
    (empty_disjoint _) Tile
  have sub (i) : S.palette i ⊆ S.A.zone ∪ S.side := by
    cases i
    · exact subset_union_left
    · exact subset_union_right
  exact ⟨p, fun {i j} ne => (h ne).mono (image_mono (sub i)) (image_mono (sub j))⟩

def Solution.B (S : Solution W η) : Corner R :=
  ⟨S.side \ {S.y}, S.r, S.star.finite.sdiff, S.star.locR, S.star.idemR, S.star.posR⟩
namespace Stock
variable (P : Stock S)

def zone (i : Tile) := P.place i '' S.palette i

def tile : Tile → Corner R
  | .core v => S.A.move (P.place (core v))
  | .wing w => S.B.move (P.place (wing w))

lemma sub (i) : (P.tile i).zone ⊆ P.zone i := by
  cases i
  · exact Subset.rfl
  · exact image_mono sdiff_subset

lemma sep {i j} (ne : i ≠ j) : Disjoint (P.zone i) (P.zone j) := P.apart ne

lemma cw (v w) : Disjoint (P.zone (core v)) (P.zone (wing w)) := P.sep (by simp)

lemma pair_exists (v w) :
    ∃ π : Equiv.Perm ℕ, EqOn π (P.place (core v)) S.A.zone ∧
      EqOn π (P.place (wing w)) S.side :=
  Colors.merge S.A.fin S.star.finite S.star.apart (P.cw v w)

def pair (v w) := (P.pair_exists v w).choose

lemma pair_core (v w) : EqOn (P.pair v w) (P.place (core v)) S.A.zone :=
  (P.pair_exists v w).choose_spec.1

lemma pair_wing (v w) : EqOn (P.pair v w) (P.place (wing w)) S.side :=
  (P.pair_exists v w).choose_spec.2

def pin (w) := P.place (wing w) S.y

lemma pin_in (w) : P.pin w ∈ P.zone (wing w) := ⟨_, S.star.has, rfl⟩

lemma pin_inj : Function.Injective P.pin := fun w w' e => by
  by_contra ne
  exact disjoint_left.mp (P.sep (fun h => ne (Tile.wing.inj h))) (P.pin_in w) (e.symm ▸ P.pin_in w')

lemma pin_out (w i) : P.pin w ∉ (P.tile i).zone := by
  by_cases h : wing w = i
  · subst i
    rintro ⟨_, ⟨_, ne⟩, e⟩
    exact ne ((P.place _).injective e)
  · exact fun hw => disjoint_left.mp (P.sep h) (P.pin_in _) (P.sub i hw)

def cuts (J : Finset Tile) := J.inf (fun i => (P.tile i).cut)

def area (J : Finset Tile) : Set ℕ := {x | ∃ i ∈ J, x ∈ (P.tile i).zone}

lemma area_insert (i J) : P.area (insert i J) = (P.tile i).zone ∪ P.area J := by
  ext; simp [area]

lemma area_disjoint {i J} (h : i ∉ J) : Disjoint (P.zone i) (P.area J) :=
  disjoint_left.mpr fun _ hx ⟨j, hj, hy⟩ =>
    disjoint_left.mp (P.sep (fun (e : i = j) => h (e.symm ▸ hj))) hx (P.sub j hy)

lemma assembled (J) : ∃ A : Corner R, A.zone = P.area J ∧ A.cut = P.cuts J := by
  induction J using Finset.induction with
  | empty =>
    refine ⟨⟨∅, 1, finite_empty, Lab.on_one _, one_mul _, by simp⟩, ?_, ?_⟩
    · simp [area]
    · simp [Corner.cut, cuts]
  | insert i J h ih =>
    obtain ⟨B, hz, hc⟩ := ih
    have d : Disjoint (P.tile i).zone B.zone := hz.symm ▸
      (P.area_disjoint h).mono_left (P.sub i)
    refine ⟨(P.tile i).join B d, ?_, ?_⟩
    · rw [P.area_insert, ← hz]; rfl
    · rw [Corner.cut_join, hc, cuts, cuts, Finset.inf_insert]

def all := (P.assembled Finset.univ).choose

def U := P.all.cut

lemma all_area : P.all.zone = P.area Finset.univ := (P.assembled _).choose_spec.1

lemma all_cut : P.U = P.cuts Finset.univ := (P.assembled _).choose_spec.2

lemma le_U {V : Cut R} : V ≤ P.U ↔ ∀ i, V ≤ (P.tile i).cut := by
  rw [P.all_cut, cuts, Finset.le_inf_iff]; simp

lemma sub_tile (i) : P.U ≤ (P.tile i).cut := P.le_U.mp le_rfl i

lemma pin_outside (w) : P.pin w ∉ P.all.zone := by
  rw [P.all_area]; exact fun ⟨i, _, h⟩ => P.pin_out w i h

def site (v) := P.place (core v) ∘ S.s

lemma nice (v) : Nice W S.good P.all (P.site v) := by
  let i := core v
  let J := Finset.univ.erase i
  have e : insert i J = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  obtain ⟨B, bz, bc⟩ := P.assembled J
  have d : Disjoint (P.tile i).zone B.zone := bz.symm ▸
    (P.area_disjoint (Finset.notMem_erase i _)).mono_left (P.sub i)
  let A := (P.tile i).join B d
  have stage : Nice W S.good (P.tile i) (P.site v) := S.nice.move _
  have h : Nice W S.good A (P.site v) := stage.join d
  have z : P.all.zone = A.zone := by rw [P.all_area, ← e, P.area_insert, ← bz]; rfl
  have c : P.all.cut = A.cut := by
    change P.U = _
    rw [P.all_cut, ← e, cuts, Finset.inf_insert]
    exact (Corner.cut_join d).trans (by rw [bc]; rfl) |>.symm
  exact ⟨h.inj, fun j => z.symm ▸ h.mem j, fun hj ha => by
    rw [c]; exact h.low hj (z ▸ ha)⟩

def region (J : Finset Tile) : Set ℕ := {x | ∃ i ∈ J, x ∈ P.zone i}

lemma zone_sub {i J} (h : i ∈ J) : P.zone i ⊆ P.region J := fun _ x => ⟨_,h,x⟩

lemma amplify {f : R} {z : ℝ} (J) (loc : On (P.region J) f)
    (h : out f (P.cuts J) ≤ z * mass (P.cuts J)) :
    out f P.U ≤ z * mass P.U := by
  obtain ⟨A, az, ac⟩ := P.assembled J
  obtain ⟨B, bz, bc⟩ := P.assembled Jᶜ
  have d : Disjoint (P.region J) B.zone := by
    rw [bz]
    exact disjoint_left.mpr fun _ ⟨i, hi, hx⟩ =>
      disjoint_left.mp (P.area_disjoint (by simpa using hi)) hx
  have d' : Disjoint A.zone B.zone := by
    rw [az]; apply d.mono_left; exact fun _ ⟨i, hi, hx⟩ => ⟨i, hi, P.sub i hx⟩
  have e : (A.join B d').cut = P.U := by
    rw [Corner.cut_join, ac, bc, P.all_cut, cuts, cuts, cuts, ← Finset.inf_union]
    simp
  rw [← e, Corner.out_join d' (loc.mono (disjoint_left.mp d)), Corner.mass_join, ac, mul_left_comm z]
  exact mul_le_mul_of_nonneg_left h (Lab.rk_nn _)

def D (v w) := ren (P.pair v w) S.d

lemma D_on {v w s} (h : P.zone (core v) ⊆ s) (k : P.zone (wing w) ⊆ s) :
    On s (P.D v w) :=
  S.star.locD.move <| by
    rintro x (a|b)
    · rw [P.pair_core v w a]; exact h ⟨_,a,rfl⟩
    · rw [P.pair_wing v w b]; exact k ⟨_,b,rfl⟩

lemma ren_r (v w) : ren (P.pair v w) S.r = (P.tile (wing w)).p :=
  Lab.ren_eq (S.star.locR.mono sdiff_subset) (P.pair_wing v w)

lemma ren_A (v w) : ren (P.pair v w) S.A.p = (P.tile (core v)).p :=
  Lab.ren_eq S.A.on (P.pair_core v w)

def model (v w) := (P.tile (core v)).p * E.digit S.q (P.site v S.j) (P.pin w)

lemma error (v w) :
    out (P.D v w - P.model v w) P.U ≤ 20*g.ρ * mass P.U := by
  apply P.amplify {core v, wing w}
  · apply (P.D_on (P.zone_sub (by simp)) (P.zone_sub (by simp))).sub
    apply ((P.tile (core v)).on.mono ((P.sub _).trans (P.zone_sub (by simp)))).mul
    apply E.digit_on
    · exact ⟨core v, by simp, _, S.nice.mem S.j, rfl⟩
    · exact ⟨wing w, by simp, P.pin_in _⟩
  have h := S.error
  rw [← Cut.mass_move (P.pair v w), ← out.move (P.pair v w), map_sub, map_mul,
    E.ren_digit, P.pair_core v w (S.nice.mem _), P.pair_wing v w S.star.has, Cut.move_inf,
    Corner.cut, Cut.move_im, Cut.move_im, P.ren_r, P.ren_A] at h
  rw [cuts, Finset.inf_insert, Finset.inf_singleton]
  exact h

private lemma pair_twice (v) {w w'} (ne : w ≠ w') :
    ∃ τ : Equiv.Perm ℕ, EqOn τ (P.pair v w) (S.A.zone ∪ S.side) ∧
      EqOn (S.σ.trans τ) (P.pair v w') (S.A.zone ∪ S.side) := by
  let f := S.σ.symm.trans (P.pair v w')
  have d : Disjoint (P.pair v w '' (S.A.zone ∪ S.side)) (f '' (S.σ '' S.side)) := by
    have e : f '' (S.σ '' S.side) = P.pair v w' '' S.side := by
      rw [image_image]; simp [f]
    rw [e, image_union, (P.pair_core v w).image_eq, (P.pair_wing v w).image_eq,
      (P.pair_wing v w').image_eq, disjoint_union_left]
    exact ⟨P.cw v w', P.sep (by simpa using ne)⟩
  obtain ⟨τ,h,k⟩ := Colors.merge (S.A.fin.union S.star.finite) (S.star.finite.image _) S.star.fresh d
  refine ⟨τ,h,?_⟩
  rintro x (a|b)
  · rw [Equiv.trans_apply, S.star.fixed a, id_eq, h (Or.inl a), P.pair_core v w a, P.pair_core v w' a]
  · rw [Equiv.trans_apply, k ⟨_,b,rfl⟩]
    simp [f]

lemma star (v) {w w'} (ne : w ≠ w') :
    out (cm (P.D v w) (P.D v w')) P.U ≤ η * mass P.U := by
  let J : Finset Tile := {core v, wing w, wing w'}
  apply P.amplify J
  · have a : On (P.region J) (P.D v w) :=
      P.D_on (P.zone_sub (by simp [J])) (P.zone_sub (by simp [J]))
    have b : On (P.region J) (P.D v w') :=
      P.D_on (P.zone_sub (by simp [J])) (P.zone_sub (by simp [J]))
    exact (a.mul b).sub (b.mul a)
  obtain ⟨τ,h,k⟩ := P.pair_twice v ne
  have z := S.star.comm
  have r := (S.star.locR.mono sdiff_subset).mono (subset_union_right (s := S.A.zone))
  rw [← Cut.mass_move τ, ← out.cm_move τ, Cut.move_inf, Cut.move_inf,
    Cut.move_im, Cut.move_im, Cut.move_im, ← Lab.ren_trans, ← Lab.ren_trans,
    Lab.ren_eq S.star.locD h, Lab.ren_eq S.star.locD k,
    Lab.ren_eq (S.A.on.mono subset_union_left) h, Lab.ren_eq r h, Lab.ren_eq r k,
    P.ren_A, P.ren_r, P.ren_r, inf_assoc] at z
  unfold J
  rw [cuts, Finset.inf_insert, Finset.inf_insert, Finset.inf_singleton]
  exact z
end Stock
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Template.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]
open Chart Word Set

omit [C.FlatRects] [Ready C] in
private lemma chart_exists {v : Word C} {p : Cyl C} (pv : p ∈ v.has)
    (id : IsIdempotentElem p) :
    ∃ X : C.Ob, ∃ x : Chart X, x.word = v ∧ x.e = p := by
  obtain ⟨f,rfl⟩ := pv
  have ff : (Sheet.Arr.comp f.arr f.arr) = f.arr :=
    congrArg Hom.arr (show f*f = f from v.cyl_injective ((map_mul ..).trans id))
  let i := v.ob.incl f.arr.im
  have ti := v.ob.incl_on f.arr.im
  change (Sheet.Arr.On i _ _) at ti
  have mi : i.Mono := mono_incl ..
  have e : f.arr.im = i.im := (im_incl (by exact le_trans (im_le_full f.arr) (Eq.mpr (congrArg (fun x => x.full ≤ v.ob.full) (Hom.tgt_arr f)) (le_refl v.ob.full)))).symm
  obtain ⟨g,tg,h⟩ := (exists_comp_eq_iff mi (by exact Eq.trans (Hom.tgt_arr f) (Eq.symm (tgt_incl v.ob f.arr.im)))).mpr e.le
  have r : (Sheet.Arr.comp g i) = (v.ob.sub f.arr.im).id := by
    apply mi.cancel (by exact Eq.trans (Eq.trans (tgt_comp g i) (Eq.trans (on_iff.mp tg).right (Eq.trans (src_incl v.ob f.arr.im) (congrArg (fun x => v.ob.sub x) e)))) (Eq.symm (Eq.trans (src_incl v.ob f.arr.im) (congrArg (fun x => v.ob.sub x) e)))) (by exact Eq.trans (Eq.trans (tgt_id (v.ob.sub f.arr.im)) (congrArg (fun x => v.ob.sub x) e)) (Eq.symm (Eq.trans (src_incl v.ob f.arr.im) (congrArg (fun x => v.ob.sub x) e))))
    (focus (rewrite [comp_id, ← comp_assoc, h]; rotate_left; exact Eq.trans (Eq.trans (src_incl v.ob f.arr.im) (congrArg (fun x => v.ob.sub x) (Eq.trans e (congrArg (fun x => (v.ob.incl x).im) e)))) (Eq.symm (congrArg (fun x => v.ob.sub x) (Eq.trans e (congrArg (fun x => (v.ob.incl x).im) e)))); try with_reducible rfl))
    refine Arr.ext (by exact Eq.trans (Eq.trans (src_comp f.arr i) (Eq.trans (src_incl v.ob f.arr.im) (congrArg (fun x => v.ob.sub x) e))) (Eq.symm (Eq.trans (src_incl v.ob f.arr.im) (congrArg (fun x => v.ob.sub x) e)))) (by exact Eq.trans (Eq.trans (tgt_comp f.arr i) (Hom.tgt_arr f)) (Eq.symm (tgt_incl v.ob f.arr.im))) fun x => ?_
    obtain ⟨y, -, hy⟩ := Arr.mem_im.mp (e.symm.le (i.apply_mem_im x))
    rw [comp_apply, ← hy, ← comp_apply, ff]
  let z : Chart (v.ob.sub f.arr.im) := ⟨v,i,g,ti,by exact on_iff.mpr ⟨Eq.trans (on_iff.mp tg).left (Hom.src_arr f), Eq.trans (Eq.trans (on_iff.mp tg).right (Eq.trans (src_incl v.ob f.arr.im) (congrArg (fun x => v.ob.sub x) e))) (Eq.symm (congrArg (fun x => v.ob.sub x) e))⟩,r⟩
  exact ⟨_,z,rfl,congrArg v.cyl (Hom.ext ((z.lift_one).trans h))⟩

private lemma scaled (B : Corner (Cyl C)) (u : Word C)
    {s : Set ℕ} (sub : B.zone ⊆ s) (ne : s.Nonempty)
    (a : Letter C) (avoid : a.color ∉ B.zone)
    {r : ℝ} (pr : 0 < r) :
    ∃ X : C.Ob, ∃ x : Chart X, X.rk = r ∧ x.e = B.p ∧
      x.word.colors ⊆ s ∧ a ∉ x.word.set ∧
      ∀ b ∈ u.set, b.color ∈ s → b ≠ a → b ∈ x.word.set := by
  obtain ⟨v,h,p⟩ := B.on
  obtain ⟨w,e⟩ := Word.of_set
    (v.fin.union ((u.fin.inter_of_left (Letter.color ⁻¹' s)).sdiff (t := {a})))
  have vw : v ≤ w := by rw [le_iff,e]; exact subset_union_left
  have aw : a ∉ w.set := by
    rw [e]; exact fun hx => hx.elim (fun hv => avoid (h ⟨_,hv,rfl⟩)) (fun hx => hx.2 rfl)
  have hw : w.colors ⊆ s := by
    rintro _ ⟨b,hb,rfl⟩
    rw [e] at hb
    exact hb.elim (fun hv => sub (h ⟨_,hv,rfl⟩)) (fun hx => hx.1.2)
  obtain ⟨X,x,wx,ex⟩ := chart_exists (has_mono vw p) B.idem
  subst w
  have xp : 0 < X.rk := by
    have hx := x.mass_cut
    rw [Chart.cut, ex, mass_im, eq_div_iff x.word.pos.ne'] at hx
    rw [← hx]; exact mul_pos B.pos x.word.pos
  obtain ⟨Y,yr⟩ := Ready.scale (C := C) _ (div_pos pr xp)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨n,fresh⟩ := ((x.word.fin.insert a).image Letter.idx).exists_notMem
  let b : Letter C := ⟨i,n,Y, yr.symm ▸ div_pos pr xp⟩
  have nb : b ∉ insert a x.word.set := fun hb => fresh ⟨_,hb,rfl⟩
  have d : (Chart.Apart (x) (Chart.full (single b))) :=
    show Disjoint _ (single b).set from by
      rw [set_single, disjoint_singleton_right]
      exact fun hb => nb (.inr hb)
  refine ⟨_, (Chart.join (x) (Chart.full (single b)) (by exact d)), ?_, ?_, ?_, ?_⟩
  · change (X*Y).rk = _
    rw [rk_mul, yr, mul_div_cancel₀ _ xp.ne']
  · rw [join_e, ex, full_e, mul_one]
  · change (x.word.join (single b) d).colors ⊆ _
    erw [colors_join]
    exact union_subset hw (by simpa [colors,b])
  · change a ∉ (x.word.join (single b) d).set ∧
      ∀ l ∈ u.set, _ → _ → l ∈ (x.word.join (single b) d).set
    erw [set_join,set_single]
    refine ⟨fun h => h.elim aw (fun h => nb (.inl (Eq.symm h))), fun l hl hs ne => .inl ?_⟩
    rw [e]
    exact .inr ⟨⟨hl,hs⟩, ne⟩
variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}
variable {M : Contest C t} {I : Type} [LinearOrder I] {G : Web I t.d}
  {W : Arena M.input G} {η : ℝ} {S : Solution W η}

def Contest.point (M : Contest C t) (y : ℕ) : Chart M.X :=
  Chart.full (M.vertex y)

structure Template (M : Contest C t) {W : Arena M.input G} (S : Solution W η) where
  A : C.Ob
  F : C.Ob
  rkA : A.rk = M.X.rk
  rkF : F.rk = M.X.rk⁻¹
  a : Chart A
  f : Chart F
  colors_a : a.word.colors ⊆ S.A.zone
  colors_f : f.word.colors ⊆ S.side
  ea : a.e = S.A.p
  ef : f.e = S.r
  d₁ : (Chart.Apart (M.point S.y) (f))
  d₂ : (Chart.Apart (a) ((Chart.join (M.point S.y) (f) (by exact d₁))))
  d : (A * (M.X * F)).End
  plays : ((Chart.join (a) (((Chart.join (M.point S.y) (f) (by exact d₁)))) (by exact (apart_join_r d₁).mpr ⟨((apart_join_r d₁).mp d₂).left, ((apart_join_r d₁).mp d₂).right⟩))).Plays d S.d
section
omit [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

omit [C.Rectangle] in
lemma Contest.point_set (M : Contest C t) (y) :
    (M.point y).word.set = {M.atom y} := set_single ..

omit [C.Rectangle] in
lemma Contest.point_colors (M : Contest C t) (y) :
    (M.point y).word.colors = {y} := by
  rw [colors, M.point_set, image_singleton]; rfl

omit [C.Rectangle] in
lemma Contest.point_move (M : Contest C t) (σ) (y) :
    (M.point y).move σ = M.point (σ y) :=
  Chart.ext _ rfl rfl rfl

lemma Contest.point_e (M : Contest C t) (y) : (M.point y).e = 1 := full_e _

lemma Contest.point_pair {y z} (h : y ≠ z) (f) :
    ((M.point y).join (M.point z) (M.apart h)).Plays f (M.op y z f) := by
  rw [M.op_eq h]
  have k := full_plays ((M.vertex y).join _ (M.apart h)) f
  erw [← join_full] at k
  exact k
end

lemma Template.exists_template (S : Solution W η) : Nonempty (Template M S) := by
  obtain ⟨u,cu,hu⟩ := S.star.locD
  have avoid : S.y ∉ S.A.zone := disjoint_right.mp S.star.apart S.star.has
  obtain ⟨A,a,rkA,ea,ca,_,ha⟩ :=
    scaled S.A u Subset.rfl ⟨_, S.nice.mem S.j⟩ (M.atom S.y) avoid M.pos
  obtain ⟨F,f,rkF,ef,cf,af,hf⟩ :=
    scaled S.B u sdiff_subset ⟨_, S.star.has⟩ (M.atom S.y)
      (fun h => h.2 rfl) (inv_pos.mpr M.pos)
  have d₁ : (Chart.Apart (M.point S.y) (f)) := by
    rw [Chart.Apart, M.point_set, disjoint_singleton_left]; exact af
  have d₂ : (Chart.Apart (a) ((Chart.join (M.point S.y) (f) (by exact d₁)))) := by
    rw [apart_join_r]; constructor
    · apply Word.disjoint_colors
      rw [M.point_colors]
      exact S.star.apart.mono ca (singleton_subset_iff.mpr S.star.has)
    · exact Word.disjoint_colors (S.star.apart.mono ca cf)
  let z := (Chart.join (a) (((Chart.join (M.point S.y) (f) (by exact d₁)))) (by exact (apart_join_r d₁).mpr ⟨((apart_join_r d₁).mp d₂).left, ((apart_join_r d₁).mp d₂).right⟩))
  have le : u ≤ z.word := by
    change u ≤ a.word.join ((M.point S.y).word.join f.word d₁) d₂
    erw [le_iff, set_join, set_join, M.point_set]
    intro l hl
    by_cases h : l = M.atom S.y
    · exact .inr (.inl h)
    · exact (cu ⟨l,hl,rfl⟩).elim (fun hc => .inl (ha l hl hc h))
        (fun hc => .inr (.inr (hf l hl hc h)))
  have k : z.cut.map S.d ≤ z.cut := by
    unfold z
    rw [join_cut, Chart.cut, Chart.cut, join_e, ea, M.point_e, one_mul, ef]
    exact S.star.preserve
  obtain ⟨d,plays⟩ := z.realize (has_mono le hu) k
  exact ⟨⟨A,F,rkA,rkF,a,f,ca,cf,ea,ef,d₁,d₂,d,plays⟩⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end
