import Mathlib
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.RootAction

/- Transport of tangency and explicit root words on both charts and their boundary. -/

namespace MovingContact

variable {k : Type} [Field k]

private lemma movingRoot (eight : Bool) : root (θe eight) := by
  cases eight <;> decide

private lemma movingGrade (eight : Bool) {s : D} (hs : eight = true ∨ s 7 = 0) :
    b s (θe eight) = s (l eight) := by
  cases eight
  · have hz := hs.resolve_left (by decide)
    norm_num [b, C, θe, θ7, l, Fin.sum_univ_succ,hz]
  · exact b_theta s

private lemma movingNeg {eight : Bool} {d : D} (hd : eRoot eight d) :
    eRoot eight (-d) := by
  exact ⟨(root_neg_iff d).mpr hd.1,hd.2.imp_right fun h => by rw [Pi.neg_apply,h,neg_zero]⟩

private lemma movingT {d : D} (hd : root d) (h7 : d 7 = 0) (z : k) (Y : M k)
    (hs : Y.1 7 = 0 ∧ ∀ s : D, root s → s 7 ≠ 0 → cf s Y = 0) :
    (T d z Y).1 7 = 0 ∧ ∀ s : D, root s → s 7 ≠ 0 → cf s (T d z Y) = 0 := by
  constructor
  · have h₀ : (E d : M k).1 = 0 := rfl
    simp [T_apply,fst_br_E d hd,H,h₀,h7,hs.1]
  intro s hr hn
  have hne : s ≠ d := fun h => hn ((congrFun h 7).trans h7)
  have hz : cf (s-d) Y = 0 := by
    by_cases h : root (s-d)
    · exact hs.2 _ h (by simpa [h7] using hn)
    exact cf_nonroot _ h Y
  rw [T_apply, map_add,map_add,map_smul,map_smul,cf_br_E _ _ hr hd,
    ite_eq_right hne,cf_E _ _ hr,ite_eq_right hne,hs.2 s hr hn,hz]
  simp

theorem movingSupport (eight : Bool) (w : W k) (hw : ok eight w) (Y : M k)
    (hs : eight = false → Y.1 7 = 0 ∧ ∀ s : D, root s → s 7 ≠ 0 → cf s Y = 0) :
    eight = false → (orbit w Y).1 7 = 0 ∧ ∀ s : D, root s → s 7 ≠ 0 → cf s (orbit w Y) = 0 := by
  induction w generalizing Y with
  | nil => exact hs
  | cons g w ih =>
    intro he
    obtain ⟨hg,hw⟩ := List.forall_mem_cons.mp hw
    have h7 : g.1 7 = 0 := hg.2.resolve_left (by simp [he])
    exact ih hw (T g.1 g.2 Y) (fun _ => movingT hg.1 h7 _ Y (hs he)) he

theorem movingFlagSupport (eight : Bool) (w : W k) (hw : ok eight w) :
    eight = false → (orbit w (E (-θe eight))).1 7 = 0 ∧
    ∀ s : D, root s → s 7 ≠ 0 → cf s (orbit w (E (-θe eight))) = 0 := by
  apply movingSupport eight w hw
  rintro rfl
  refine ⟨rfl,fun s hr hn => ?_⟩
  rw [cf_E _ _ hr,ite_eq_right (show s ≠ -θe false from
    fun h => hn ((congrFun h 7).trans (by decide)))]

private lemma movingF (eight : Bool) :
    eight = false → (f eight k).1 7 = 0 ∧ ∀ s : D, root s → s 7 ≠ 0 → cf s (f eight k) = 0 := by
  rintro rfl
  constructor
  · rw [f, Prod.fst_sum,Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by split <;> rfl
  intro s hr hn
  rw [f,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  · exact map_zero _
  · rename_i h
    have hi : i ≠ 7 := fun h' => h (Or.inr ⟨rfl,h'⟩)
    have hne : s ≠ -e i := by
      intro he
      apply hn
      rw [he,Pi.neg_apply,e,ite_eq_right (Ne.symm hi),neg_zero]
    rw [cf_E _ _ hr,ite_eq_right hne]

private lemma movingRead (eight : Bool) (w : W k) (hw : ∀ g ∈ w, root g.1) (s : D) :
    read eight (orbit w (E (-s))) = cf s (orbit w.reverse (f eight k)) ∧
    read eight (orbit w (H s)) = pair s (orbit w.reverse (f eight k)) := by
  constructor
  · rw [read,f,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rw [map_zero,map_zero]
    exact (orbit_cf_pair w hw _ (root_e i)).1 s
  · rw [read,f,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rw [map_zero,map_zero]
    exact (orbit_cf_pair w hw _ (root_e i)).2 s

variable [CharP k 2]

private lemma movingPair (s : D) (Y : M k) : pair (-s) Y = pair s Y := by
  have h (i : Fin 8) : C (-s) i = -(C s i) := by
    rw [← b_e_left,b_neg_right,b_e_left]
  simp only [pair_apply,h,Int.cast_neg,CharTwo.neg_eq]

private lemma movingComm (eight : Bool) (Y : M k)
    (hs : eight = false → ∀ s : D, root s → s 7 ≠ 0 → cf s Y = 0) :
    ((∀ d, eRoot eight d → d (l eight) = -1 → cf (-d) Y = 0) ∧ cf (θe eight) Y = 0 ∧
      pair (θe eight) Y = 0) ↔ br (E (-θe eight)) Y = 0 := by
  let t := θe eight
  have ht : root t := movingRoot eight
  have hn := (root_neg_iff t).mpr ht
  constructor
  · rintro ⟨hcf,hθ,hpair⟩
    apply M_ext
    · rw [fst_br_E _ hn, neg_neg, hθ, zero_smul]
      rfl
    intro d hd
    have hz : cf (d - -t) Y = 0 := by
      let s := d - -t
      by_cases hr : root s
      · by_cases allowed : eight = true ∨ s 7 = 0
        · have hst : root (s - t) := by simpa [s] using hd
          have hl := (root_sub_iff hr ht).mp hst
          rw [movingGrade eight allowed] at hl
          have h := hcf (-s) (movingNeg (show eRoot eight s from ⟨hr,allowed⟩))
            (by rw [Pi.neg_apply,hl])
          rwa [neg_neg] at h
        push Not at allowed
        exact hs (by simpa using allowed.1) s hr allowed.2
      exact cf_nonroot s hr Y
    rw [cf_br_E d _ hd hn,hz,movingPair,hpair,ite_self,zero_add,map_zero]
  intro h
  have h' := congrArg (cf (-t)) h
  rw [cf_br_E _ _ hn hn, sub_self, cf_nonroot _ not_root_zero, ite_eq_left rfl, zero_add,
    movingPair,map_zero] at h'
  refine ⟨?_,?_,h'⟩
  · intro d hd hdl
    have hs : root (-d - t) := by
      rw [root_sub_iff (movingNeg hd).1 ht, movingGrade eight (movingNeg hd).2,Pi.neg_apply,hdl]
      decide
    have hcf := congrArg (cf (-d - t)) h
    rw [cf_br_E _ _ hs hn, movingPair, h',ite_self,add_zero,map_zero,
      sub_neg_eq_add, sub_add_cancel] at hcf
    exact hcf
  · have hp := congrArg (pair (e (l eight))) h
    have hg : b t (e (l eight)) = 1 := by
      rw [b_symm,movingGrade eight (by cases eight <;> decide)]
      exact ite_eq_left rfl
    rw [pair_br_E _ _ hn, b_neg_left, hg, neg_neg, map_zero, Int.cast_neg, Int.cast_one,
      CharTwo.neg_eq,one_mul] at hp
    exact hp

theorem movingBridge (eight : Bool) (w : W k) (hw : ok eight w) :
    ((∀ d, eRoot eight d → d (l eight) = -1 → read eight (orbit w (E d)) = 0) ∧
      read eight (orbit w (E (-θe eight))) = 0 ∧ read eight (orbit w (H (θe eight))) = 0) ↔
      br (f eight k) (orbit w (E (-θe eight))) = 0 := by
  let Y := orbit w.reverse (f eight k)
  have hrev : ok eight w.reverse := by simpa [ok] using hw
  have hs (h : eight = false) : ∀ s : D, root s → s 7 ≠ 0 → cf s Y = 0 :=
    (movingSupport eight w.reverse hrev _ (movingF eight) h).2
  have hw' : ∀ g ∈ w, root g.1 := fun g hg => (hw g hg).1
  have hrev' : ∀ g ∈ w.reverse, root g.1 := by simpa using hw'
  have hy : orbit w Y = f eight k := by
    simpa only [List.reverse_reverse] using orbit_inv br_sq br_kill w.reverse hrev' (f eight k)
  have hbr := orbit_br br_comm (br_jac jac_roots) br_extremal br_sq w hw' (E (-θe eight)) Y
  rw [hy,br_comm] at hbr
  have hinj : Function.Injective (orbit w) :=
    Function.LeftInverse.injective (show Function.LeftInverse (orbit w.reverse) (orbit w) from
      orbit_inv br_sq br_kill w hw')
  have hcf (d : D) : read eight (orbit w (E d)) = cf (-d) Y := by
    simpa only [neg_neg] using (movingRead eight w hw' (-d)).1
  have he : orbit w (br (E (-θe eight)) Y) = 0 ↔ br (E (-θe eight)) Y = 0 :=
    ⟨fun h => hinj (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩
  rw [hbr,he,← movingComm eight Y hs, (movingRead eight w hw' (θe eight)).1,
    (movingRead eight w hw' (θe eight)).2]
  simp only [hcf,Y]

end MovingContact

noncomputable section
namespace MovingContact

variable {k : Type} [Field k] {d : Bool}

private def onCone (d : Bool) (y : M k) : Prop :=
  ∃ w : W k, ok d w ∧ orbit w (E (-θe d)) = y

private lemma cwStart (d : Bool) : onCone d (E (-θe d) : M k) :=
  ⟨[], by simp [ok], rfl⟩

private lemma cwStep {s : D} (hs : eRoot d s) (x : k) {y : M k} (hy : onCone d y) :
    onCone d (T s x y) := by
  obtain ⟨w,hw,rfl⟩ := hy
  refine ⟨w ++ [(s,x)], ?_, ?_⟩
  · exact List.forall_mem_append.mpr ⟨hw,by simpa using hs⟩
  · rw [orbit_append, orbit_cons, orbit_nil]

private lemma cwNeg {s : D} (hs : eRoot d s) : eRoot d (-s) :=
  ⟨(root_neg_iff _).mpr hs.1, hs.2.imp_right fun h => by simp [h]⟩

private lemma cwRaise {a s t : D} (ha : eRoot d a) (hs : eRoot d s) (ht : eRoot d t)
    (he : a+s=t) (x : k) : T a x (E s) = E s + x • E t := by
  have hne : s ≠ -a := by
    intro h
    exact root_ne_zero ht.1 (by rw [← he, h, add_neg_cancel])
  rw [T_apply, br_EE _ _ ha.1 hs.1, ite_eq_right hne, cf_E _ _ (cwNeg ha).1,
    ite_eq_right (Ne.symm hne), he, mul_zero, zero_smul, add_zero]

private lemma cwFixed {a s : D} (ha : eRoot d a) (hs : eRoot d s) (hb : -1 < b a s)
    (x : k) : T a x (E s) = E s := by
  have hne : s ≠ -a := by
    intro h
    rw [h, b_neg_right, show b a a = 2 from ha.1] at hb
    omega
  have hsum := mt (root_add_iff ha.1 hs.1).mp (ne_of_gt hb)
  rw [T_apply, br_EE _ _ ha.1 hs.1, ite_eq_right hne, E_nonroot _ hsum,
    cf_E _ _ (cwNeg ha).1, ite_eq_right (Ne.symm hne), mul_zero, zero_smul,
    smul_zero, add_zero, add_zero]

private lemma cwOpp {a : D} (ha : eRoot d a) (x : k) :
    T a x (E (-a)) = E (-a) + x • H a + x^2 • E a := by
  rw [T_apply, br_EE _ _ ha.1 (cwNeg ha).1, ite_eq_left rfl, cf_E _ _ (cwNeg ha).1,
    ite_eq_left rfl, mul_one]

private lemma cwAdd {a s t : D} (ha : eRoot d a) (hs : eRoot d s) (ht : eRoot d t)
    (he : a+s=t) {c : k} (hc : c ≠ 0) (x : k) (h : onCone d (c • E s : M k)) :
    onCone d (c • E s + x • E t : M k) := by
  have hw := cwStep ha (x/c) h
  rw [map_smul, cwRaise ha hs ht he, smul_add, smul_smul,
    show c * (x/c) = x by field_simp] at hw
  exact hw

-- The two affine charts differ by exchanging the roots θ and -θ.
private lemma cwChart {L S U V R a i j : D} (hL : eRoot d L) (hS : eRoot d S)
    (hU : eRoot d U) (hV : eRoot d V) (hR : eRoot d R) (ha : eRoot d a)
    (hi : eRoot d i) (hj : eRoot d j) (eS : a+L=S) (eU : i+L=U)
    (eV : j+L=V) (eR : j+U=R) (h₁ : -1 < b i S) (h₂ : -1 < b j S)
    {p : k} (hp : p ≠ 0) (x c : k) (h : onCone d (p^2 • E L : M k)) :
    onCone d (p^2 • E L + c • E S + (x*p) • (E U + E V) + x^2 • E R : M k) := by
  have hw := cwStep hj (x/p) (cwStep hi (x/p)
    (cwAdd ha hL hS eS (pow_ne_zero 2 hp) c h))
  have h₃ : p^2*(x/p) = x*p := by field_simp
  have h₄ : x*p*(x/p) = x^2 := by field_simp
  simp only [map_smul, map_add, cwRaise hi hL hU eU, cwRaise hj hL hV eV, cwRaise hj hU hR eR,
    cwFixed hi hS h₁, cwFixed hj hS h₂, smul_add, smul_smul, h₃, h₄] at hw
  rw [smul_add]
  convert! hw using 1
  abel

private lemma cwθ (d : Bool) : eRoot d (θe d) := by cases d <;> decide +kernel
private lemma cwA (d : Bool) : eRoot d (A d) := by cases d <;> decide +kernel
private lemma cwu (d : Bool) : eRoot d (u d) := by cases d <;> decide +kernel
private lemma cwv (d : Bool) : eRoot d (v d) := by cases d <;> decide +kernel
private lemma cwS (d : Bool) : eRoot d (A d - θe d) := by cases d <;> decide +kernel
private lemma cwU (d : Bool) : eRoot d (u d - θe d) := by cases d <;> decide +kernel
private lemma cwV (d : Bool) : eRoot d (v d - θe d) := by cases d <;> decide +kernel
private lemma cwR (d : Bool) : eRoot d (-η d) := by cases d <;> decide +kernel

variable [CharP k 2]

-- Two opposite moves send the initial root vector to exactly the desired multiple.
private lemma cwReflect {a s t : D} (ha : eRoot d a) (hs : eRoot d s) (ht : eRoot d t)
    (he : a+s=t) (h : onCone d (E s : M k)) {c : k} (hc : c ≠ 0) :
    onCone d (c • E t : M k) := by
  have hb : -1 < b (-a) s := by
    have hu := (root_add_iff ha.1 hs.1).mp (he.symm ▸ ht.1)
    rw [b_neg_left, hu]
    decide
  have hw := cwStep (cwNeg ha) c⁻¹ (cwStep ha c h)
  rw [cwRaise ha hs ht he, map_add, map_smul, cwFixed (cwNeg ha) hs hb,
    cwRaise (cwNeg ha) ht hs (by rw [← he, neg_add_cancel_left]), smul_add, smul_smul,
    mul_inv_cancel₀ hc, one_smul, add_comm (c • E t : M k), ← add_assoc, double0, zero_add] at hw
  exact hw

private lemma cwStartS (d : Bool) : onCone d (E (A d - θe d) : M k) := by
  have h := cwReflect (cwA d) (cwNeg (cwθ d)) (cwS d) (sub_eq_add_neg _ _).symm
    (cwStart d) (one_ne_zero (α := k))
  rwa [one_smul] at h

private lemma cwStartA (d : Bool) : onCone d (E (A d) : M k) := by
  have h := cwReflect (cwθ d) (cwS d) (cwA d) (by abel)
    (cwStartS d) (one_ne_zero (α := k))
  rwa [one_smul] at h

private lemma cwOpen (d : Bool) (p q x B a : k) (hp : p ≠ 0) (h : p*a+q*B=0) :
    onCone d (cone d p q x B a) := by
  have hL := cwReflect (cwNeg (cwA d)) (cwS d) (cwNeg (cwθ d)) (by abel)
    (cwStartS d) (pow_ne_zero 2 hp)
  have hc := cwChart (cwNeg (cwθ d)) (cwS d) (cwU d) (cwV d) (cwR d)
    (cwA d) (cwu d) (cwv d) (by abel) (by abel) (by abel)
    (by cases d <;> decide +kernel) (by cases d <;> decide +kernel)
    (by cases d <;> decide +kernel) hp x B hL
  have hw := cwStep (cwθ d) (q/p) hc
  have h₁ : p^2*(q/p) = p*q := by field_simp
  have h₂ : p^2*(q/p)^2 = q^2 := by field_simp
  have h₃ : x*p*(q/p) = x*q := by field_simp
  have h₄ : B*(q/p) = a := by
    rw [CharTwo.add_eq_zero] at h
    rw [← mul_div_assoc, div_eq_iff hp, mul_comm B, ← h, mul_comm]
  simp only [map_add, map_smul, cwOpp (cwθ d),
    cwRaise (cwθ d) (cwS d) (cwA d) (by abel),
    cwRaise (cwθ d) (cwU d) (cwu d) (by abel),
    cwRaise (cwθ d) (cwV d) (cwv d) (by abel),
    cwFixed (cwθ d) (cwR d) (by cases d <;> decide +kernel),
    smul_add, smul_smul, h₁, h₂, h₃, h₄] at hw
  simp only [cone, smul_add]
  convert! hw using 1
  abel

private lemma cwOther (d : Bool) (q x a : k) (hq : q ≠ 0) :
    onCone d (cone d 0 q x 0 a) := by
  have ht := cwReflect (cwNeg (cwS d)) (cwA d) (cwθ d) (by abel)
    (cwStartA d) (pow_ne_zero 2 hq)
  have hc := cwChart (cwθ d) (cwA d) (cwu d) (cwv d) (cwR d)
    (cwS d) (cwU d) (cwV d) (by abel) (by abel) (by abel)
    (by cases d <;> decide +kernel) (by cases d <;> decide +kernel)
    (by cases d <;> decide +kernel) hq x a ht
  simp only [cone, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, mul_zero,
    zero_smul, zero_add, add_zero]
  convert! hc using 1
  abel

private lemma cwBoundary (d : Bool) (x B a : k) (hn : cone d 0 0 x B a ≠ 0) :
    onCone d (cone d 0 0 x B a) := by
  have hr : eRoot d (-η d - (A d - θe d)) := by cases d <;> decide +kernel
  by_cases hb : B = 0
  · by_cases hx : x = 0
    · have ha : a ≠ 0 := by intro he; exact hn (by simp [cone,hb,hx,he])
      have hw := cwReflect (cwθ d) (cwS d) (cwA d) (by abel) (cwStartS d) ha
      simpa [cone,hb,hx] using hw
    · have ha : eRoot d (A d - -η d) := by cases d <;> decide +kernel
      have hR := cwReflect hr (cwS d) (cwR d) (by abel) (cwStartS d) (pow_ne_zero 2 hx)
      have hw := cwAdd ha (cwR d) (cwA d) (by abel) (pow_ne_zero 2 hx) a hR
      simpa [cone,hb] using hw
  · have hS := cwReflect (cwA d) (cwNeg (cwθ d)) (cwS d) (by abel) (cwStart d) hb
    have hR := cwAdd hr (cwS d) (cwR d) (by abel) hb (x^2) hS
    have hw := cwStep (cwθ d) (a/B) hR
    rw [map_add, map_smul, map_smul, cwRaise (cwθ d) (cwS d) (cwA d) (by abel),
      cwFixed (cwθ d) (cwR d) (by cases d <;> decide +kernel),
      smul_add, smul_smul, show B*(a/B) = a by field_simp, add_right_comm] at hw
    simpa [cone] using hw

theorem cone_reach (eight : Bool) (y : M k) (h : y ≠ 0 ∧
    ∃ p q x b a : k, p*a+q*b=0 ∧ y=cone eight p q x b a) :
    ∃ w : W k, ok eight w ∧ orbit w (E (-θe eight)) = y := by
  obtain ⟨hn,p,q,x,B,a,he,rfl⟩ := h
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · subst q
      exact cwBoundary eight x B a hn
    · rw [zero_mul, zero_add] at he
      obtain rfl := (mul_eq_zero.mp he).resolve_left hq
      exact cwOther eight q x a hq
  · exact cwOpen eight p q x B a hp he

end MovingContact
end

noncomputable section
namespace MovingContact
variable {k : Type} [Field k]

abbrev Raw (k : Type) := (Fin 8 → k) × (D → k)

def rawE (r : D) : Raw k := (0, fun s => if s = r then 1 else 0)

def rawAct (f : Raw k) (g : D × k) : Raw k :=
  let r := g.1
  let z := g.2
  (fun i => f.1 i + (r i : k) * z * f.2 (-r),
   fun s => if root s then f.2 s +
    (if root (s-r) then z * f.2 (s-r) else 0) +
    (if s = r then z * (∑ i, (C r i : k) * f.1 i) + z ^ 2 * f.2 (-r) else 0)
    else 0)

def emb : M k →ₗ[k] Raw k := LinearMap.prod (LinearMap.fst k _ _) (LinearMap.pi cf)

lemma emb_inj : Function.Injective (emb (k := k)) := by
  intro x y e
  have he := congrArg Prod.fst e
  have he' := congrArg Prod.snd e
  exact M_ext he (fun r _ => congrFun he' r)

lemma emb_E (r : D) (hr : root r) : emb (E r : M k) = rawE r := by
  refine Prod.ext rfl ?_
  funext s
  change cf s (E r : M k) = if s = r then 1 else 0
  by_cases hs : root s
  · exact cf_E _ _ hs
  · rw [cf_nonroot _ hs, ite_eq_right (show s ≠ r from fun h => hs (h.symm ▸ hr))]

lemma emb_T (r : D) (z : k) (hr : root r) (x : M k) :
    emb (T r z x) = rawAct (emb x) (r,z) := by
  apply Prod.ext
  · funext i
    change (T r z x).1 i = x.1 i + (r i : k) * z * cf (-r) x
    rw [T_apply]
    simp only [Prod.fst_add, Prod.smul_fst, fst_br_E _ hr, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    simp only [H, E, Pi.zero_apply]
    ring
  · funext s
    change cf s (T r z x) = if root s then cf s x +
      (if root (s-r) then z * cf (s-r) x else 0) +
      (if s = r then z * (∑ i, (C r i : k) * x.1 i) + z^2 * cf (-r) x else 0) else 0
    by_cases hs : root s
    · rw [ite_eq_left hs, T_apply, map_add, map_add, map_smul, map_smul, cf_br_E _ _ hs hr,
        cf_E _ _ hs, pair_apply]
      have hn : (if root (s-r) then z * cf (s-r) x else 0) = z * cf (s-r) x := by
        split
        · rfl
        · next h => rw [cf_nonroot _ h, mul_zero]
      rw [hn, smul_eq_mul, smul_eq_mul]
      split <;> ring
    · rw [ite_eq_right hs, cf_nonroot _ hs]


def gram (a b : D) : ℤ :=
  (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
    a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7

lemma gram_eq (a : D) : gram a a = 1 ↔ root a := by
  have h : b a a = 2 * gram a a := by
    simp [gram, b, C, sumEight]
    ring
  rw [root,h]
  omega

lemma gram_C (a : D) (i : Fin 8) : gram a (e i) + gram (e i) a = C a i := by
  fin_cases i <;> simp [gram,e,C] <;> ring

abbrev xRoot (eight : Bool) (a : D) := gram a a = 1 ∧ (eight = true ∨ a 7 = 0)

lemma xRoot_eq (eight : Bool) (a : D) : xRoot eight a ↔ eRoot eight a := by
  simp only [xRoot, gram_eq, eRoot]

def xOk (eight : Bool) (w : W k) : Prop := ∀ p ∈ w, xRoot eight p.1

omit [Field k] in
lemma xOk_eq (eight : Bool) (w : W k) : xOk eight w ↔ ok eight w := by
  simp only [xOk, ok, xRoot_eq]

def xStep (eight : Bool) (y : Raw k) (p : D × k) : Raw k :=
  let a := p.1
  let z := p.2
  let m := ∑ i : Fin 8, ((gram a (e i) + gram (e i) a : ℤ) : k) * y.1 i
  ((fun i : Fin 8 => y.1 i + z * y.2 (-a) * (a i : k)),
    fun b : D =>
      if xRoot eight b then y.2 b + (if b = a then z ^ 2 * y.2 (-a) + z * m else 0) +
        (if xRoot eight (b - a) then z * y.2 (b - a) else 0)
      else 0)

def xSupport (eight : Bool) (y : M k) : Prop :=
  ∀ b : D, ¬eRoot eight b → cf b y = 0

lemma emb_step (eight : Bool) (x : M k) (hx : xSupport eight x)
    (a : D) (ha : eRoot eight a) (z : k) :
    emb (T a z x) = xStep eight (emb x) (a,z) := by
  rw [emb_T a z ha.1]
  apply Prod.ext
  · funext i
    simp only [xStep, rawAct]
    ring
  · funext s
    have he (d : D) (hd : ¬eRoot eight d) : (emb x).2 d = 0 := hx d hd
    have hs : (if root (s-a) then z * (emb x).2 (s-a) else 0) =
        if eRoot eight (s-a) then z * (emb x).2 (s-a) else 0 := by
      by_cases h : eRoot eight (s-a)
      · rw [ite_eq_left h, ite_eq_left h.1]
      · simp [he _ h]
    simp only [rawAct, xStep, xRoot_eq, gram_C, hs]
    by_cases h : eRoot eight s
    · rw [ite_eq_left h, ite_eq_left h.1]
      split_ifs <;> ring
    · have hne : s ≠ a := by rintro rfl; exact h ha
      by_cases hr : root s
      · have hsa : ¬eRoot eight (s-a) := by
          intro h'
          apply h
          refine ⟨hr, ?_⟩
          rcases ha.2 with he | he
          · exact Or.inl he
          rcases h'.2 with ht | ht
          · exact Or.inl ht
          rw [Pi.sub_apply, he, sub_zero] at ht
          exact Or.inr ht
        simp [he _ h, hne, h, hsa]
      · simp [h, hr]

lemma emb_act (eight : Bool) (w : W k) (hw : ok eight w) (x : M k)
    (hx : xSupport eight x) :
    w.foldl (xStep eight) (emb x) = emb (orbit w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg,hw⟩ := List.forall_mem_cons.mp hw
    have hs : xSupport eight (T g.1 g.2 x) := by
      intro s hn
      change (emb (T g.1 g.2 x)).2 s = 0
      rw [emb_step _ _ hx _ hg]
      simp only [xStep, xRoot_eq, ite_eq_right hn]
    rw [List.foldl_cons, ← emb_step _ x hx g.1 hg g.2, orbit_cons]
    exact ih hw _ hs

def xRead (eight : Bool) (y : Raw k) :=
  ∑ h : Fin 8, if h = l eight ∨ (eight = false ∧ h = 7) then 0 else y.2 (e h)

def xJet (eight : Bool) (j r : k) (y : Raw k) :=
  j * y.2 (-γ eight) + (if eight then r * y.2 (-δ) else 0)

def xH (eight : Bool) : Raw k := (fun i => (θe eight i : k), 0)

def xCone (eight : Bool) (p q x b a : k) : Raw k :=
  p ^ 2 • rawE (-θe eight) + b • rawE (A eight - θe eight) +
  (x * p) • (rawE (u eight - θe eight) + rawE (v eight - θe eight)) +
  (p * q) • xH eight + x ^ 2 • rawE (-η eight) + a • rawE (A eight) +
  (x * q) • (rawE (u eight) + rawE (v eight)) + q ^ 2 • rawE (θe eight)

lemma xH_eq (eight : Bool) : (xH eight : Raw k) = emb (H (θe eight)) := by
  refine Prod.ext rfl ?_
  funext s
  exact (cf_H _ _).symm

set_option maxHeartbeats 1000000 in
lemma xCone_eq (eight : Bool) (p q x b a : k) :
    xCone eight p q x b a = emb (cone eight p q x b a) := by
  have ht : root (θe eight) := by cases eight <;> decide +kernel
  have he : root (-η eight) := by cases eight <;> decide +kernel
  have hu : root (u eight) := by cases eight <;> decide +kernel
  have hv : root (v eight) := by cases eight <;> decide +kernel
  have hua : root (u eight - θe eight) := by cases eight <;> decide +kernel
  have hva : root (v eight - θe eight) := by cases eight <;> decide +kernel
  have ha : root (A eight) := root_e _
  have haa : root (A eight - θe eight) := by cases eight <;> decide +kernel
  simp only [xCone,cone,map_add,map_smul,xH_eq,emb_E _ ht, emb_E _ he, emb_E _ hu,
    emb_E _ hv, emb_E _ hua, emb_E _ hva, emb_E _ haa, emb_E _ ha,
    emb_E _ ((root_neg_iff _).mpr ht)]

lemma xEnds (eight : Bool) (p q x b a : k) :
    (xCone eight p q x b a).2 (-θe eight) = p^2 ∧
    (xCone eight p q x b a).2 (θe eight) = q^2 := by
  cases eight <;> simp only [xCone, xH, rawE, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] <;> simp +decide

lemma xBoundary (eight : Bool) (y : Raw k) :
    ((y ≠ 0 ∧ ∃ p q x b a : k, p * a + q * b = 0 ∧ y = xCone eight p q x b a) ∧
      y.2 (-θe eight) = 0 ∧ y.2 (θe eight) = 0) →
    y ≠ 0 ∧ ∃ b z a : k, y = b • rawE (A eight - θe eight) +
      z • rawE (-η eight) + a • rawE (A eight) := by
  rintro ⟨⟨hn,p,q,x,b,a,_,rfl⟩,hp,hq⟩
  obtain ⟨hp',hq'⟩ := xEnds eight p q x b a
  obtain rfl : p = 0 := sq_eq_zero_iff.mp (hp'.symm.trans hp)
  obtain rfl : q = 0 := sq_eq_zero_iff.mp (hq'.symm.trans hq)
  exact ⟨hn,b,x^2,a,by simp [xCone]⟩

end MovingContact
end

noncomputable section
namespace MovingContact
variable {k : Type} [Field k]

private abbrev dropped (eight : Bool) (i : Fin 8) :=
  i = l eight ∨ (eight = false ∧ i = 7)

private lemma miss_action (eight : Bool) (a : D) (i : Fin 8)
    (ha : root a) (hm : dropped eight i ∨ (a ≠ e i ∧ ¬root (-e i + a))) :
    br (if dropped eight i then 0 else E (-e i) : M k) (E a) = 0 := by
  by_cases hi : dropped eight i
  · rw [ite_eq_left hi, map_zero, LinearMap.zero_apply]
  obtain ⟨he,hn⟩ := hm.resolve_left hi
  rw [ite_eq_right hi, br_EE _ _ ((root_neg_iff _).mpr (root_e i)) ha,
      neg_neg, ite_eq_right he, E_nonroot _ hn]

private lemma miss_f (eight : Bool) (a : D) (ha : root a)
    (hm : ∀ i, dropped eight i ∨ (a ≠ e i ∧ ¬root (-e i + a))) :
    br (f eight k) (E a) = 0 := by
  rw [f, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => miss_action _ _ _ ha (hm i)

private lemma hit_f (eight : Bool) (a : D) (j : Fin 8) (ha : root a)
    (hj : ¬dropped eight j ∧ a ≠ e j)
    (hm : ∀ i, i = j ∨ dropped eight i ∨ (a ≠ e i ∧ ¬root (-e i + a))) :
    br (f eight k) (E a) = E (-e j + a) := by
  rw [f, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · change br (if dropped eight j then 0 else E (-e j) : M k) (E a) = _
    rw [ite_eq_right hj.1, br_EE _ _ ((root_neg_iff _).mpr (root_e j)) ha,
      neg_neg, ite_eq_right hj.2]
  · exact fun i _ hne => miss_action _ _ _ ha ((hm i).resolve_left hne)
  · simp

private lemma fch (eight : Bool) : br (f eight k) (H (θe eight)) = 0 := by
  have hz : ∀ i, dropped eight i ∨ b (θe eight) (-e i) = 0 := by
    cases eight <;> decide +kernel
  rw [f, map_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  change br (if dropped eight i then 0 else E (-e i) : M k) (H (θe eight)) = _
  split
  · simp
  · next he =>
    rw [br_EH _ _ ((root_neg_iff _).mpr (root_e i)), (hz i).resolve_left he, Int.cast_zero,
      zero_smul]

variable [CharP k 2]

private def idx (eight : Bool) : Fin 8 := if eight then 2 else 4

private lemma hit_pair (eight : Bool) (a c : D)
    (ha : root a) (hc : root c)
    (hj : ¬dropped eight (idx eight) ∧ a ≠ e (idx eight))
    (hj' : ¬dropped eight 1 ∧ c ≠ e 1)
    (hm : ∀ i, i = idx eight ∨ dropped eight i ∨ (a ≠ e i ∧ ¬root (-e i + a)))
    (hm' : ∀ i, i = 1 ∨ dropped eight i ∨ (c ≠ e i ∧ ¬root (-e i + c)))
    (he : -e (idx eight) + a = -e 1 + c) :
    br (f eight k) (E a + E c) = 0 := by
  rw [map_add, hit_f _ _ _ ha hj hm, hit_f _ _ _ hc hj' hm', he, double0]

set_option maxHeartbeats 1800000 in
private lemma cone_f (eight : Bool) (p q x y z : k) :
    br (f eight k) (cone eight p q x y z) = 0 := by
  have ht : br (f eight k) (E (θe eight)) = 0 := by
    apply miss_f <;> cases eight <;> decide +kernel
  have ht' : br (f eight k) (E (-θe eight)) = 0 := by
    apply miss_f <;> cases eight <;> decide +kernel
  have hn : br (f eight k) (E (-η eight)) = 0 := by
    apply miss_f <;> cases eight <;> decide +kernel
  have ha : br (f eight k) (E (A eight)) = 0 := by
    apply miss_f <;> cases eight <;> decide +kernel
  have ha' : br (f eight k) (E (A eight - θe eight)) = 0 := by
    apply miss_f <;> cases eight <;> decide +kernel
  have hu : br (f eight k) (E (u eight) + E (v eight)) = 0 := by
    apply hit_pair <;> cases eight <;> decide +kernel
  have hu' : br (f eight k) (E (u eight - θe eight) + E (v eight - θe eight)) = 0 := by
    apply hit_pair <;> cases eight <;> decide +kernel
  simp only [cone, map_add, map_smul, ht, ht', hn, ha, ha', hu, hu', fch,
    smul_zero, add_zero]

omit [CharP k 2] in
private lemma jet_zero (eight : Bool) (j r p q x b a : k) :
    jet eight j r (cone eight p q x b a) = 0 := by
  change xJet eight j r (emb (cone eight p q x b a)) = _
  rw [← xCone_eq]
  cases eight <;> simp only [xJet, xCone, xH, rawE, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] <;> simp +decide

lemma cone_good (eight : Bool) (j r p q x b a : k) :
    br (f eight k) (cone eight p q x b a) = 0 ∧ jet eight j r (cone eight p q x b a) = 0 :=
  ⟨cone_f _ _ _ _ _ _, jet_zero _ _ _ _ _ _ _ _⟩

end MovingContact
end

noncomputable section
namespace MovingContact
variable {k : Type} [Field k]

def xFlag (eight : Bool) (w : W k) : Raw k := w.foldl (xStep eight) (rawE (-θe eight))
def xTang (eight : Bool) (w : W k) : Prop :=
  ∀ d, xRoot eight d → d (l eight) = -1 →
    xRead eight (w.foldl (xStep eight) (rawE d)) = 0
def xIntegral (eight : Bool) (j r : k) (w : W k) (c : k) : Prop :=
  xTang eight w ∧ xRead eight (xFlag eight w) = 0 ∧ xJet eight j r (xFlag eight w) +
    c * xRead eight (w.foldl (xStep eight) (xH eight)) = 0
def xMoving (eight : Bool) (j r : k) (w : W k) : Prop :=
  xRead eight (xFlag eight w) = 0 ∧ xTang eight w ∧
    xRead eight (w.foldl (xStep eight) (xH eight)) = 0 ∧ xJet eight j r (xFlag eight w) = 0

lemma xTheta (eight : Bool) : eRoot eight (-θe eight) := by cases eight <;> decide +kernel

lemma xAct_E (eight : Bool) (w : W k) (hw : ok eight w)
    (d : D) (hd : eRoot eight d) :
    w.foldl (xStep eight) (rawE d) = emb (orbit w (E d)) := by
  rw [← emb_E _ hd.1]
  apply emb_act _ _ hw
  intro s hs
  by_cases hr : root s
  · rw [cf_E _ _ hr, ite_eq_right (show s ≠ d by rintro rfl; exact hs hd)]
  · exact cf_nonroot _ hr _

lemma xAct_H (eight : Bool) (w : W k) (hw : ok eight w) :
    w.foldl (xStep eight) (xH eight) = emb (orbit w (H (θe eight))) := by
  rw [xH_eq]
  exact emb_act _ _ hw _ (fun _ _ => cf_H _ _)

lemma xFlag_eq (eight : Bool) (w : W k) (hw : ok eight w) :
    xFlag eight w = emb (orbit w (E (-θe eight))) :=
  xAct_E _ _ hw _ (xTheta eight)

lemma xIntegral_iff (eight : Bool) (j r : k) (w : W k) (_hw : xOk eight w) (c : k) :
    (xIntegral eight j r w c ∧ xRead eight (w.foldl (xStep eight) (xH eight)) = 0) ↔
      xMoving eight j r w := by
  constructor
  · rintro ⟨⟨ht,hr,hj⟩,hh⟩
    exact ⟨hr,ht,hh,by simpa [hh] using hj⟩
  · rintro ⟨hr,ht,hh,hj⟩
    exact ⟨⟨ht,hr,by rw [hh, hj, mul_zero, add_zero]⟩,hh⟩

variable [CharP k 2]

lemma xMoving_iff (eight : Bool) (j r : k) (w : W k) (hw : ok eight w) :
    xMoving eight j r w ↔ br (f eight k) (orbit w (E (-θe eight))) = 0 ∧
      jet eight j r (orbit w (E (-θe eight))) = 0 := by
  have ht : xTang eight w ↔ ∀ d, eRoot eight d → d (l eight) = -1 →
      read eight (orbit w (E d)) = 0 := by
    unfold xTang
    simp only [xRoot_eq]
    apply forall_congr'
    intro d
    apply forall_congr'
    intro hd
    rw [xAct_E _ _ hw _ hd]
    rfl
  rw [xMoving, xFlag_eq _ _ hw, xAct_H _ _ hw, ht, ← movingBridge _ _ hw]
  exact ⟨fun ⟨h₁,h₂,h₃,h₄⟩ => ⟨⟨h₂,h₁,h₃⟩,h₄⟩,
    fun ⟨⟨h₁,h₂,h₃⟩,h₄⟩ => ⟨h₂,h₁,h₃,h₄⟩⟩

lemma xFlagExt (eight : Bool) (w : W k) (hw : ok eight w) :
    let Y := orbit w (E (-θe eight))
    Y ≠ 0 ∧ ∃ L : M k →ₗ[k] k, (∀ s : D, root s → L (E s) = cf (-s) Y) ∧
      ∀ x y : M k, br (br Y x) (br Y y) =
        L x • br Y y + L y • br Y x + L (br x y) • Y := by
  have hw' : ∀ g ∈ w, root g.1 := fun g hg => (hw g hg).1
  have hn := (xTheta eight).1
  have ht := (root_neg_iff _).mp hn
  constructor
  · intro hz
    have hi := orbit_inv br_sq br_kill w hw' (E (-θe eight))
    change orbit w (E (-θe eight)) = 0 at hz
    rw [hz, map_zero] at hi
    have hh := cf_E (-θe eight) (-θe eight) hn (k := k)
    rw [← hi, map_zero, ite_eq_left rfl] at hh
    exact zero_ne_one hh
  refine ⟨(cf (θe eight)).comp (orbit w.reverse), ?_, ?_⟩
  · intro s _
    simpa only [neg_neg, List.reverse_reverse, LinearMap.comp_apply] using
      (orbit_cf_pair w.reverse (by simpa using hw') _ ht).1 (-s)
  · intro x y
    simpa only [neg_neg, LinearMap.comp_apply] using
      orbit_extremal br_comm (br_jac jac_roots) br_extremal br_sq br_kill w hw' _ hn x y

def xExtract (k : Type) [Field k] : Prop :=
  ∀ (eight : Bool) (j r : k), j ≠ 0 → ∀ Y : M k,
    (eight = false → Y.1 7 = 0 ∧ ∀ s : D, root s → s 7 ≠ 0 → cf s Y = 0) →
    br (f eight k) Y = 0 → jet eight j r Y = 0 →
    ∀ L : M k →ₗ[k] k,
      (∀ s, root s → L (E s) = cf (-s) Y) →
      (∀ x y : M k, br (br Y x) (br Y y) =
        L x • br Y y + L y • br Y x + L (br x y) • Y) →
      ∃ p q x b a : k, p * a + q * b = 0 ∧ Y = cone eight p q x b a

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
lemma xMain (he : xExtract k) (eight : Bool) (j r : k) (hj : j ≠ 0) (y : Raw k) :
    (∃ w, xOk eight w ∧ xMoving eight j r w ∧ xFlag eight w = y) ↔
      (y ≠ 0 ∧ ∃ p q x b a : k, p * a + q * b = 0 ∧ y = xCone eight p q x b a) := by
  constructor
  · rintro ⟨w,hok,hm,rfl⟩
    have hw := (xOk_eq _ _).mp hok
    obtain ⟨hb,hj'⟩ := (xMoving_iff _ _ _ w hw).mp hm
    obtain ⟨hn,L,hl,hx⟩ := xFlagExt eight w hw
    obtain ⟨p,q,x,b,a,hp,hh⟩ := he eight j r hj _ (movingFlagSupport eight w hw) hb hj' L hl hx
    rw [xFlag_eq _ _ hw]
    refine ⟨fun hz => hn (emb_inj (hz.trans (map_zero emb).symm)),p,q,x,b,a,hp,?_⟩
    rw [hh, xCone_eq]
  · rintro ⟨hn,p,q,x,b,a,hp,hv⟩
    rw [xCone_eq] at hv
    have hne : cone eight p q x b a ≠ 0 := by
      intro hz
      rw [hv, hz, map_zero] at hn
      exact hn rfl
    obtain ⟨w,hw,heq⟩ := cone_reach eight _ ⟨hne,p,q,x,b,a,hp,rfl⟩
    refine ⟨w,(xOk_eq _ _).mpr hw,(xMoving_iff _ _ _ w hw).mpr ?_,?_⟩
    · rw [heq]
      exact cone_good _ _ _ _ _ _ _ _
    · rw [xFlag_eq _ _ hw, heq, ← hv]

lemma xSmall (he : xExtract k) (eight : Bool) (j r : k) (hj : j ≠ 0) (y : Raw k) :
    (∃ w, xOk eight w ∧ xMoving eight j r w ∧ xFlag eight w = y ∧
      y.2 (-θe eight) = 0 ∧ y.2 (θe eight) = 0) ↔
    (y ≠ 0 ∧ ∃ b z a : k, y = b • rawE (A eight - θe eight) +
      z • rawE (-η eight) + a • rawE (A eight)) := by
  constructor
  · rintro ⟨w,hw,hm,hv,hb⟩
    exact xBoundary _ _ ⟨(xMain he eight j r hj y).mp ⟨w,hw,hm,hv⟩,hb⟩
  · rintro ⟨hn,b,z,a,hv⟩
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    have hh : y = xCone eight 0 0 x b a := by simp [xCone,hx,hv]
    obtain ⟨w,hw,hm,hy⟩ := (xMain he eight j r hj y).mpr ⟨hn,0,0,x,b,a,by ring,hh⟩
    refine ⟨w,hw,hm,hy,?_⟩
    rw [hh]
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      xEnds eight 0 0 x b a

end MovingContact
end
