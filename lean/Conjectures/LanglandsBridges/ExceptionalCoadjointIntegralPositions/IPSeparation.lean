import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPOperators
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPChevalley
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPInitialForms
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPDetection
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPExpansion
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPFirstOrder

/-! Extract one root factor while preserving the exact subsequence supported
away from the chosen coordinates. -/

noncomputable section
open scoped Classical
namespace IP.Collect

variable {k K : Type} [Field k] [Field K] {n : ℕ} {S : Finset N} {A : Finset D}

def supported (S : Finset N) (A : Finset D) (w : Word k) : Prop :=
  ∀ g ∈ w, cross S g.1 → g.1 ∈ A

theorem good_prepend {w : Word k} {a : D} {t : R k} (ha : pos n a)
    (ht : PowerSeries.X ∣ t) (hw : good n w) : good n ((a,t) :: w) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | h
  · exact ⟨ha,ht⟩
  · exact hw g h

omit [Field k] in
theorem supported_prepend {w : Word k} {a : D} {t : R k} (ha : cross S a → a ∈ A)
    (hw : supported S A w) : supported S A ((a,t) :: w) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | h
  · exact ha
  · exact hw g h

theorem cross_add {a b : D} (ha : pos n a) (hb : pos n b) (hc : cross S b) :
    cross S (a+b) := by
  obtain ⟨i, hi, hne⟩ := hc
  have h1 := ha.2.1 i
  have h2 := hb.2.1 i
  exact ⟨i,hi,by rw [Pi.add_apply]; omega⟩

omit [Field k] in
private theorem levi_drop {a : D} (hc : cross S a) (t : R k) (w : Word k) :
    leviPart S ((a,t) :: w) = leviPart S w := by
  simp [leviPart, hc]

omit [Field k] in
private theorem levi_prepend {v w : Word k} (hv : leviPart S v = leviPart S w)
    (g : D × R k) : leviPart S (g :: v) = leviPart S (g :: w) := by
  unfold leviPart at *
  rw [List.filter_cons, List.filter_cons, hv]

theorem extract [CharP K 2] (ι : R k →+* K) {b : D} (hb : pos n b) (hc : cross S b)
    (hadd : ∀ a, pos n a → IPMX8.root (a+b) → a+b ∈ A)
    (w : Word k) (hw : good n w) (hs : supported S A w) :
    ∃ (u : R k) (v : Word k), PowerSeries.X ∣ u ∧ good n v ∧
      supported S (A.erase b) v ∧ leviPart S v = leviPart S w ∧
      WOp ι w = IPAffO.T b (ι u) * WOp ι v := by
  have ids := IPAffO.ids K
  induction w with
  | nil =>
    refine ⟨0, [], dvd_zero _, hw, ?_, rfl, ?_⟩
    · intro g hg
      exact (List.not_mem_nil hg).elim
    · rw [map_zero, ids.zero, one_mul]
  | cons g w ih =>
    obtain ⟨a,t⟩ := g
    have ha : pos n a := (hw _ List.mem_cons_self).1
    have ht : PowerSeries.X ∣ t := (hw _ List.mem_cons_self).2
    obtain ⟨u,v,hu,hv,hr,hl,he⟩ := ih
      (fun g hg => hw g (List.mem_cons_of_mem _ hg))
      (fun g hg => hs g (List.mem_cons_of_mem _ hg))
    by_cases h : a = b
    · subst a
      refine ⟨t+u, v, dvd_add ht hu, hv, hr, hl.trans (levi_drop hc t w).symm, ?_⟩
      rw [WOp_cons, he, map_add, ← ids.add (pos_root hb), mul_assoc]
    have hs' : supported S (A.erase b) ((a,t) :: v) := supported_prepend
      (fun hx => Finset.mem_erase.mpr ⟨h, hs _ List.mem_cons_self hx⟩) hr
    have hv' := good_prepend ha ht hv
    have hl' := levi_prepend hl (a,t)
    by_cases hsum : IPMX8.root (a+b)
    · have hi := pos_sum ha hb hsum
      have hc' := cross_add ha hb hc
      have hne : a+b ≠ b := by
        have hp := pos_height ha
        intro e
        have heq := congrArg EIC.ht e
        rw [EIC.ht_add] at heq
        omega
      have hmem : a+b ∈ A.erase b := Finset.mem_erase.mpr ⟨hne,hadd a ha hsum⟩
      refine ⟨u, (a+b,t*u) :: (a,t) :: v, hu,
        good_prepend hi (dvd_mul_of_dvd_left ht u) hv', supported_prepend (fun _ => hmem) hs',
        (levi_drop hc' (t*u) _).trans hl', ?_⟩
      obtain ⟨z,hz,hbraid⟩ := ids.braid (pos_root ha) (pos_root hb) hsum (ι t) (ι u)
      have hz' : z = 1 := hz.elim id (fun e => e.trans CharTwo.neg_one_eq_one)
      rw [hz', one_mul] at hbraid
      simp only [WOp_cons, he, map_mul]
      rw [← mul_assoc, hbraid, mul_assoc, mul_assoc]
    · have hop : b ≠ -a := by
        have hp := pos_height ha
        have hq := pos_height hb
        intro e
        rw [e, EIC.ht_neg] at hq
        omega
      refine ⟨u, (a,t) :: v, hu, hv', hs', hl', ?_⟩
      simp only [WOp_cons, he]
      rw [← mul_assoc, ids.comm (pos_root ha) (pos_root hb) hop hsum, mul_assoc]

end IP.Collect
end

/-! Collect all crossing factors by successively extracting a root of
minimum height in the remaining set. -/

noncomputable section
open scoped Classical
namespace IP
namespace Collect

variable {k K : Type} [Field k] [Field K] [CharP K 2] {n : ℕ}

theorem collect (ι : R k →+* K) (S : Finset N) (A : Finset D)
    (hp : ∀ b ∈ A, pos n b ∧ cross S b)
    (hsum : ∀ b ∈ A, ∀ a, pos n a → IPMX8.root (a+b) → a+b ∈ A)
    (w : Word k) (hw : good n w) (hs : supported S A w) :
    ∃ v : Word k, good n v ∧ (v.map Prod.fst).Nodup ∧ (∀ g ∈ v, g.1 ∈ A) ∧
      WOp ι w = WOp ι v * WOp ι (leviPart S w) := by
  induction A using Finset.strongInductionOn generalizing w with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image A EIC.ht h
      obtain ⟨hbpos,hbc⟩ := hp b hb
      obtain ⟨z,v,hz,hv,hvs,hlevi,he⟩ := extract ι hbpos hbc (hsum b hb) w hw hs
      have hclose (c) (hc : c ∈ A.erase b) (a) (ha : pos n a) (hr : IPMX8.root (a+c)) :
          a+c ∈ A.erase b := by
        have hcA := (Finset.mem_erase.mp hc).2
        refine Finset.mem_erase.mpr ⟨?_, hsum c hcA a ha hr⟩
        intro heq
        have ht := congrArg EIC.ht heq
        rw [EIC.ht_add] at ht
        have := hmin c hcA
        have := pos_height ha
        omega
      obtain ⟨u,hu,hnd,hum,heu⟩ := ih (A.erase b) (Finset.erase_ssubset hb)
        (fun c hc => hp c (Finset.mem_erase.mp hc).2) hclose v hv hvs
      refine ⟨(b,z) :: u, good_prepend hbpos hz hu, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hmem
        obtain ⟨g,hg,heq⟩ := List.mem_map.mp hmem
        exact (Finset.mem_erase.mp (hum g hg)).1 heq
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hgu
        · exact hb
        · exact (Finset.mem_erase.mp (hum g hgu)).2
      · rw [he, heu, hlevi, WOp_cons, mul_assoc]
    · have he : leviPart S w = w := by
        apply List.filter_eq_self.mpr
        intro g hg
        exact decide_eq_true fun hc => h ⟨_, hs g hg hc⟩
      refine ⟨[], ?_, by simp, ?_, ?_⟩
      · intro g hg
        exact (List.not_mem_nil hg).elim
      · intro g hg
        exact (List.not_mem_nil hg).elim
      · rw [WOp_nil, one_mul, he]

end Collect

theorem collect_word {k K : Type} [Field k] [Field K] [CharP K 2] {n : ℕ}
    (ι : R k →+* K) (S : Finset N) (w : Word k) (hw : good n w) :
    ∃ u : Word k, good n u ∧ (u.map Prod.fst).Nodup ∧ (∀ g ∈ u, cross S g.1) ∧
      WOp ι w = WOp ι u * WOp ι (leviPart S w) := by
  let A := (pos_finite n).toFinset.filter (cross S)
  have hA (a : D) : a ∈ A ↔ pos n a ∧ cross S a := by simp [A]
  have hc (b) (hb : b ∈ A) (a) (ha : pos n a) (hr : IPMX8.root (a+b)) : a+b ∈ A := by
    obtain ⟨hp,hx⟩ := (hA b).mp hb
    exact (hA _).mpr ⟨pos_sum ha hp hr, Collect.cross_add ha hp hx⟩
  obtain ⟨u,hu,hnd,hm,he⟩ := Collect.collect ι S A (fun b hb => (hA b).mp hb)
    hc w hw (fun g hg hx => (hA _).mpr ⟨(hw g hg).1,hx⟩)
  exact ⟨u,hu,hnd,fun g hg => ((hA _).mp (hm g hg)).2,he⟩

end IP
end

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

/-! The valuation assertion for an ordered transversal of crossing roots. -/

variable [CharP k 2] {n p : ℕ} {I S : Finset N} {A : Rows k}
  {hp : p ≠ 0} {v u : Word k}

theorem filtered_word (h6 : 6 ≤ n) (h8 : n ≤ 8) (ha : Start n I A)
    (hv : Adapted n I A p hp v) (hu : good n u) (hnd : (u.map Prod.fst).Nodup)
    (hc : ∀ g ∈ u, cross S g.1)
    (hd : ∀ s, pos n s → cross S s → PowerSeries.X ^ (p*(H n+1)) ∣
      (u.foldl (act n) (v.foldl (act n) (spread p hp A))).1 s) :
    ∀ g ∈ u, PowerSeries.X ^ (p+1) ∣ g.2 := by
  intro g hg
  by_contra hbad
  obtain ⟨a,b,hap,hbp,hab,L,hL,r,hr,hnr⟩ := min_slope u hu ⟨g,hg,hbad⟩
  let U := u.map fun q => (q.1,L q)
  have hU (q) (hq : q ∈ U) : pos n q.1 ∧ cross S q.1 := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact ⟨(hu z hz).1,hc z hz⟩
  have hu' : ∀ q ∈ U, pos n q.1 := fun q hq => (hU q hq).1
  have hnd' : (U.map Prod.fst).Nodup := by
    simpa only [U,List.map_map,Function.comp_def] using hnd
  have hy : initialOp L u = Op U := by
    simp [Op,U,initialOp,Function.comp_def]
  have hrep := (adapted_basic ha hv hap hbp).run (gr_scale _ hbp) hu L hL
  rw [hy] at hrep
  have hvan := initial_vanish h6 h8 hp hbp hab U hu' hrep hd
  have hz := detect_field U hu' hnd' (fun z hz => hvan _ (hU z hz).1 (hU z hz).2)
  exact hnr (hz (r.1,L r) (List.mem_map.mpr ⟨r,hr,rfl⟩))

end IP
end

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

/-! Separate the crossing part, cancel the Levi part, and apply the
valuation estimate. This step works for any set of nodes. -/

variable [CharP k 2] {n p : ℕ} {I S : Finset N} {A : Rows k} {d : V}
  {hp : p ≠ 0} {v w : Word k}

theorem drops_high (h6 : 6 ≤ n) (h8 : n ≤ 8) (ha : Start n I A)
    (hv : Adapted n I A p hp v) (hw : good n w)
    (hdiv : ∀ s, pos n s → PowerSeries.X ^ grade d s ∣ (w.foldl (act n) A).1 s)
    (hd : ∀ i ∈ S, H n < d i) :
    Drops n p S (v.reverse ++ wide p hp w) := by
  let := ring_char k
  let W := wide p hp w
  let t := leviPart S (v.reverse ++ W)
  have hw' := wide_good hp hw
  have mixed : good n (v.reverse ++ W) := hv.ok.rev.append hw'
  obtain ⟨u,hu,hnd,hc,he⟩ := collect_word (emb k) S _ mixed
  have ht : good n t := mixed.levi S
  have heq : WOp (emb k) (v ++ u) = WOp (emb k) (W ++ t.reverse) := by
    change WOp (emb k) (v.reverse ++ W) = WOp (emb k) u * WOp (emb k) t at he
    rw [WOp_append] at he
    have hc' := congrArg (fun M => WOp (emb k) v * M * WOp (emb k) t.reverse) he
    rw [← mul_assoc, cancel_rev hv.ok, one_mul, mul_assoc (WOp (emb k) v),
      mul_assoc (WOp (emb k) u), cancel_rev ht,mul_one] at hc'
    rw [WOp_append,WOp_append]
    exact hc'.symm
  have hh (s) (hs : pos n s) (hc' : cross S s) :
      PowerSeries.X ^ (p*(H n+1)) ∣
        (W.foldl (act n) (spread p hp A)).1 s := by
    rw [show W = wide p hp w from rfl,wide_fold hp hw]
    exact spread_dvd hp ((pow_dvd_pow _ (grade_cross hd hs hc')).trans (hdiv s hs))
  have high (s) (hs : pos n s) (hcs : cross S s) :
      PowerSeries.X ^ (p*(H n+1)) ∣
        (u.foldl (act n) (v.foldl (act n) (spread p hp A))).1 s := by
    have hle : ∀ g ∈ t.reverse, ¬ cross S g.1 :=
      fun _ hg => non_cross _ _ _ (List.mem_reverse.mp hg)
    rw [← List.foldl_append,
      eq_run (hv.ok.append hu) (hw'.append ht.rev) heq _ (Or.inl hs),List.foldl_append]
    exact cross_dvd ht.rev hle hh s hs hcs
  have hm := filtered_word h6 h8 ha hv hu hnd hc high
  intro B s hs
  have eq : WOp (emb k) (v.reverse ++ W) = WOp (emb k) (u ++ t) :=
    he.trans (WOp_append _ u t).symm
  rw [eq_run mixed (hu.append ht) eq B (Or.inl hs)]
  exact prefix_dvd hm t B s

end IP
end

namespace IP

open PowerSeries

variable {k : Type} [Field k] [CharP k 2] {n p : ℕ} {I : Finset N} {A : Rows k}
  {v w : Word k} {d : V} {hp : p ≠ 0}

private theorem undo_run (hp : p ≠ 0) (hv : good n v) (hw : good n w) (A : Rows k)
    {s : D} (hs : pos n s) :
    ((v.reverse ++ wide p hp w).foldl (act n) (v.foldl (act n) (spread p hp A))).1 s =
      PowerSeries.expand p hp ((w.foldl (act n) A).1 s) := by
  have hw' := wide_good hp hw
  have he : WOp (emb k) (v ++ (v.reverse ++ wide p hp w)) = WOp (emb k) (wide p hp w) := by
    rw [WOp_append, WOp_append, ← mul_assoc, cancel_rev hv, one_mul]
  have h := eq_run (hv.append (hv.rev.append hw')) hw' he (spread p hp A)
    (show signed n s from Or.inl hs)
  rw [List.foldl_append, wide_fold hp hw] at h
  exact h

/-- Agreement to order p+1 identifies the first coefficients before expansion.
The Levi word preserves the nonzero coefficient at every internal highest root. -/
theorem small_of_drop (ha : Start n I A) (hv : Adapted n I A p hp v) (hw : good n w)
    (hdv : ∀ s, pos n s → X ^ grade d s ∣ (w.foldl (act n) A).1 s)
    (hd : Drops n p (J n I) (v.reverse ++ wide p hp w)) : small n I d := by
  intro s hs
  have hw' := hw.levi (J n I)
  have hi : ∀ g ∈ leviPart (J n I) w, inside n I g.1 :=
    fun g hg => in_levi.mp (non_cross (J n I) w g hg)
  have hc := hd (v.foldl (act n) (spread p hp A)) s hs.1
  rw [levi_append, word_restricted hv.levi, wide_levi, undo_run hp hv.ok hw A hs.1,
    undo_run hp hv.ok hw' A hs.1] at hc
  have he := X_pow_dvd_iff.mp hc p (Nat.lt_succ_self p)
  rw [map_sub, sub_eq_zero, spread_first hp, spread_first hp] at he
  exact le_of_not_gt fun h =>
    top_unchanged ha hw' hi hs (he.symm.trans (X_pow_dvd_iff.mp (hdv s hs.1) 1 h))

end IP
