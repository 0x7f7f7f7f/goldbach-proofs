import Mathlib
import Conjectures.LanglandsBridges.SymmetricConeConormal
import Conjectures.LanglandsBridges.SymmetricCriticalEtaleSplitting.Part001

section
namespace Cut62
open MvPolynomial

theorem strip {R L Z V B ι : Type} [CommRing R] [CommRing L] [CommRing Z] [CommRing V]
    [CommRing B] (r : R →+* L) (p : L →+* Z) (v : L →+* V) (w : V →+* B)
    (hp : Function.Surjective p) (hs : (p.comp r).Smooth) (hw : Function.Surjective w)
    (hk : ∀ a, p a = 0 → w (v a) = 0) (t : ι → V) (he : (eval₂Hom v t).Etale)
    (f : V) (hf : f ∈ (RingHom.ker p).map v)
    (hd : ∀ (S : Type) [CommRing S] (x : V →+* S) (d : V → S), Diff (v.comp r) x d →
      (∀ a b, w a = 0 → x a * d b = 0) → d f = 0) :
    f ∈ (RingHom.ker w)^2 := by
  let K := RingHom.ker w
  let q := Ideal.Quotient.mk (K^2)
  let π : (V ⧸ K^2) →+* B := Ideal.Quotient.lift _ w
    (fun a ha => show a ∈ K from Ideal.pow_le_self two_ne_zero ha)
  have hπ (a : V) : π (q a) = w a := rfl
  have hsurj : Function.Surjective π := by
    intro b
    obtain ⟨a,rfl⟩ := hw b
    exact ⟨q a,rfl⟩
  have h2 (x y : V ⧸ K^2) (hx : π x = 0) (hy : π y = 0) : x*y = 0 := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, sq]
    exact Ideal.mul_mem_mul (show a ∈ K from hx) (show b ∈ K from hy)
  let g := p.liftOfSurjective hp ⟨w.comp v, fun a ha => hk a ha⟩
  have hg (a : L) : g (p a) = w (v a) := p.liftOfSurjective_comp_apply hp _ a
  obtain ⟨G,hG,hGπ⟩ := lift_sm (p.comp r) hs π hsurj h2 (q.comp (v.comp r)) g
    (fun i => hg (r i))
  let u := eval₂Hom (G.comp p) (q ∘ t)
  have hc : w.comp (eval₂Hom v t) = π.comp u := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [u, RingHom.comp_apply, eval₂Hom_C, hGπ, hg]
    · intro i
      simp only [u, RingHom.comp_apply, eval₂Hom_X', Function.comp_apply, hπ]
  obtain ⟨F,hF,hFπ⟩ := lift_sm (eval₂Hom v t) (et_sm he) π hsurj h2 u w
    (RingHom.congr_fun hc)
  have hv (a : L) : F (v a) = G (p a) := by
    simpa only [u, eval₂Hom_C, RingHom.comp_apply] using hF (C a)
  have hvan : (RingHom.ker p).map v ≤ RingHom.ker F := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change F (v a) = 0
    rw [hv, show p a = 0 from ha, map_zero]
  let d (x : V) := q x - F x
  have hπd (x : V) : π (d x) = 0 := by simp only [d, map_sub, hπ, hFπ, sub_self]
  have hD : Diff (v.comp r) q d := by
    constructor
    · intro a b
      simp only [d,map_add]
      ring
    · intro a b
      have hm := h2 _ _ (hπd a) (hπd b)
      simp only [d,map_mul] at hm ⊢
      linear_combination -hm
    · intro i
      change q (v (r i)) - F (v (r i)) = 0
      rw [hv]
      exact sub_eq_zero.mpr (hG i).symm
  have hdf := hd _ q d hD (fun a b ha => h2 _ _ ha (hπd b))
  change q f - F f = 0 at hdf
  rw [show F f = 0 from hvan hf, sub_zero] at hdf
  exact Ideal.Quotient.eq_zero_iff_mem.mp hdf

end Cut62
end

section
namespace Cut62

variable {R U A W V B S : Type} [CommRing R] [CommRing U] [CommRing A]
    [CommRing V] [CommRing B] [CommRing S] [CommRing W]

def Quiet (r : R →+* V) (w : V →+* B) (f : V) : Prop :=
  ∀ (S : Type) [CommRing S] (x : V →+* S) (d : V → S), Diff r x d →
    (∀ a b, w a = 0 → x a * d b = 0) → d f = 0

theorem ambient [Algebra R A] [Algebra.Smooth R A]
    (p : A →+* W) (f : A) {n : ℕ} (a b : Fin n → A)
    (h : ∀ D : Derivation R A A, p (D f) = ∑ i, p (a i) * p (D (b i)))
    (x : A →+* S) (d : A → S) (hd : Diff (algebraMap R A) x d)
    (h0 : ∀ z y, p z = 0 → x z * d y = 0) :
    d f = ∑ i, x (a i) * d (b i) := by
  obtain ⟨m,D,hD⟩ := diff_frame R A
  obtain ⟨c,hc,hc0⟩ := hD S x d hd
  rw [hc]
  simp_rw [hc,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : p (D j f - ∑ i, a i * D j (b i)) = 0 := by simp [h]
  have e := hc0 _ (fun y => h0 _ y hp) j
  rw [map_sub,sub_mul,sub_eq_zero,map_sum,Finset.sum_mul] at e
  simpa only [map_mul,mul_assoc] using e

theorem ambient_diff [Algebra R A] [Algebra.Smooth R A]
    (p : A →+* W) (f : A) {n : ℕ} (a b : Fin n → A)
    (h : ∀ D : Derivation R A A, p (D f) = ∑ i, p (a i) * p (D (b i)))
    (w : V →+* B) (r : R →+* V) (α β : A →+* V)
    (hα : ∀ t, α (algebraMap R A t) = r t) (hβ : ∀ t, β (algebraMap R A t) = r t)
    (hαp : ∀ t, p t = 0 → w (α t) = 0) (hβp : ∀ t, p t = 0 → w (β t) = 0)
    (ha : ∀ i, w (α (a i)) = w (β (a i))) (hb : ∀ i, α (b i) = β (b i)) :
    Quiet r w (α f - β f) := by
  intro S _ x d hd h0
  have h₁ := ambient p f a b h _ _ (hd.pre _ α hα)
    (fun z y hz => h0 _ _ (hαp _ hz))
  have h₂ := ambient p f a b h _ _ (hd.pre _ β hβ)
    (fun z y hz => h0 _ _ (hβp _ hz))
  rw [hd.sub, sub_eq_zero]
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := h0 (α (a i) - β (a i)) (β (b i)) (by rw [map_sub,ha,sub_self])
  rw [map_sub,sub_mul,sub_eq_zero] at e
  simpa only [RingHom.comp_apply,hb] using e

theorem quiet_sub {r : R →+* V} {w : V →+* B} {f g : V}
    (hf : Quiet r w f) (hg : Quiet r w g) : Quiet r w (f-g) := by
  intro S _ x d hd h0
  rw [hd.sub, hf S x d hd h0, hg S x d hd h0,sub_zero]

theorem quiet_sq (r : R →+* V) (w : V →+* B) {f : V}
    (hf : f ∈ (RingHom.ker w)^2) : Quiet r w f := by
  rw [sq] at hf
  intro S _ x d hd h0
  refine Submodule.smul_induction_on hf ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul,hd.mul,mul_comm (d a),h0 a b ha,h0 b a hb,add_zero]
  · intro a b ha hb; rw [hd.add,ha,hb,add_zero]

theorem quiet_strip {L Z ι : Type} [CommRing L] [CommRing Z]
    (r : R →+* L) (p : L →+* Z) (v : L →+* V) (w : V →+* B)
    (hp : Function.Surjective p) (hs : (p.comp r).Smooth) (hw : Function.Surjective w)
    (hk : ∀ a, p a = 0 → w (v a) = 0) (t : ι → V) (he : (MvPolynomial.eval₂Hom v t).Etale)
    (f : V) (hf : f ∈ (RingHom.ker p).map v ⊔ (RingHom.ker w)^2)
    (hd : Quiet (v.comp r) w f) : f ∈ (RingHom.ker w)^2 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hf
  refine Ideal.add_mem _ (strip r p v w hp hs hw hk t he _ ha ?_) hb
  have q := quiet_sub hd (quiet_sq _ _ hb)
  rw [add_sub_cancel_right] at q
  exact q

end Cut62
end

section
namespace Cut62
open MvPolynomial

variable {L V Z B ι : Type} [CommRing L] [CommRing V] [CommRing Z] [CommRing B]
    [Finite ι]

omit [Finite ι] in
theorem mv_post (v : L →+* V) (p : L →+* Z) (m : V →+* B) (n : Z →+* B)
    (hc : ∀ l, m (v l) = n (p l)) (t : ι → V) :
    m.comp (eval₂Hom v t) = (eval₂Hom n (m ∘ t)).comp (MvPolynomial.map p) := by
  apply MvPolynomial.ringHom_ext <;> intro a <;> simp [hc]

theorem rem_mv {e : ℕ}
    (J : ∀ (S : Type) [CommRing S], Ideal (MvPolynomial ι S))
    (g : ∀ (S : Type) [CommRing S], Fin e → MvPolynomial ι S)
    (p : L →+* Z) (v : L →+* V) (w : V →+* B)
    (hmap : J Z = (J L).map (MvPolynomial.map p))
    (hp : Function.Surjective p)
    (hg : ∀ i, g Z i = MvPolynomial.map p (g L i))
    (t : ι → V) (he : (eval₂Hom v t).Etale)
    (hn : Near w ((J L).map (eval₂Hom v t) ⊔ (RingHom.ker p).map v))
    (f : V) (hf : w f = 0) (hd : grad v f ≤ RingHom.ker w)
    (hcone : ∀ (D : Type) [CommRing D] (u : MvPolynomial ι Z →+* D),
      u.Etale → ∀ a : D, a ∈ (J Z).map u →
      (∀ j : ι, ∃ d : D → D, (∀ x y, d (x+y) = d x + d y) ∧
        (∀ x y, d (x*y) = x*d y + d x*y) ∧ (∀ x, d (u x) = u (pderiv j x)) ∧
        d a ∈ (J Z).map u) →
      ∃ c : Fin e → D, a - ∑ i,c i*u (g Z i) ∈ (J Z).map u ^ 2) :
    ∃ c : Fin e → V, f - ∑ i,c i*eval₂Hom v t (g L i) ∈
      (RingHom.ker p).map v ⊔ (RingHom.ker w)^2 := by
  obtain ⟨D,hD,m,n,h⟩ := pushout v p
  obtain ⟨hm,hk⟩ := push_ker v p m n h hp
  let u := eval₂Hom n (m ∘ t)
  have hu : u.Etale := push_mv _ _ _ _ h _ he
  let I := (J L).map (eval₂Hom v t)
  have hI : (J Z).map u = I.map m := by
    unfold I
    rw [hmap,Ideal.map_map,Ideal.map_map,mv_post v p m n h.1 t]
  obtain ⟨s,hs,hann⟩ := hn.2
  have kill (a : V) (ha : w a = 0) : m (s*a) ∈ (J Z).map u := by
    rw [hI]
    apply (show (I.map m).comap m = I ⊔ (RingHom.ker p).map v from by
      rw [Ideal.comap_map_of_surjective' m hm,hk]).symm ▸ hann _ ha
  have hx : m (s^2*f) ∈ (J Z).map u := by
    rw [sq,mul_assoc]
    exact kill _ (by rw [map_mul,hf,mul_zero])
  have hv : v.Smooth := by
    have hh := (mv_sm L ι).comp (et_sm he)
    rw [show (eval₂Hom v t).comp C = v from RingHom.ext (eval₂Hom_C _ _)] at hh
    exact hh
  have hc (j : ι) : ∃ d : D → D, (∀ x y, d (x+y) = d x + d y) ∧
      (∀ x y, d (x*y) = x*d y + d x*y) ∧ (∀ x, d (u x) = u (pderiv j x)) ∧
      d (m (s^2*f)) ∈ (J Z).map u := by
    obtain ⟨d,⟨hd',hdu⟩,_⟩ := Diff.extend C u hu (RingHom.id D) _
      ((free_diff (pderiv j)).post u)
    have hd0 : Diff n (RingHom.id D) d := by
      rw [show u.comp C = n from RingHom.ext (eval₂Hom_C _ _)] at hd'
      exact hd'
    have hz : Diff v m (fun a => d (m a)) := by
      refine ⟨fun a b => by rw [map_add,hd0.add],fun a b => by rw [map_mul,hd0.mul]; rfl,?_⟩
      intro a; rw [h.1,hd0.base]
    refine ⟨d,hd0.add,hd0.mul,hdu,?_⟩
    have hf' : m s * m f ∈ (J Z).map u := by rw [← map_mul]; exact kill f hf
    have hd' := Ideal.map_mono hd (f := m) (grad_test hv m hz f)
    obtain ⟨b,hb,hbe⟩ := (Ideal.mem_map_iff_of_surjective m hm).mp hd'
    have hb' : m s * d (m f) ∈ (J Z).map u := by
      have hmb := kill b hb
      rw [map_mul,hbe] at hmb
      exact hmb
    have hid : d (m (s^2*f)) = (d (m s)+d (m s))*(m s*m f) + m s*(m s*d (m f)) := by
      simp only [sq,map_mul,hd0.mul,RingHom.id_apply]; ring
    rw [hid]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hf') (Ideal.mul_mem_left _ _ hb')
  obtain ⟨b,hb⟩ := hcone D u hu _ hx hc
  choose c hc using fun i => hm (b i)
  refine ⟨c,?_⟩
  have heq (i) : m (eval₂Hom v t (g L i)) = u (g Z i) := by
    rw [hg]; exact RingHom.congr_fun (mv_post v p m n h.1 t) _
  have hq : s^2*f - ∑ i,c i*eval₂Hom v t (g L i) ∈ ((I^2).map m).comap m := by
    rw [Ideal.mem_comap, map_sub, map_sum]
    simp only [map_mul,heq,hc]
    simpa only [hI, Ideal.map_pow,map_mul] using hb
  rw [Ideal.comap_map_of_surjective' m hm, hk, sup_comm] at hq
  have h1 : (1-s^2)*f ∈ (RingHom.ker w)^2 := by
    rw [sq (RingHom.ker w)]
    exact Ideal.mul_mem_mul (show 1-s^2 ∈ RingHom.ker w by
      rw [RingHom.mem_ker,map_sub,map_one,map_pow,hs,one_pow,sub_self]) hf
  rw [show f - ∑ i,c i*eval₂Hom v t (g L i) =
    (s^2*f - ∑ i,c i*eval₂Hom v t (g L i)) + (1-s^2)*f by ring]
  have hle : I ≤ RingHom.ker w := le_trans le_sup_left hn.1
  have hle' : (RingHom.ker p).map v ⊔ I^2 ≤ (RingHom.ker p).map v ⊔ (RingHom.ker w)^2 :=
    sup_le_sup_left (Ideal.pow_right_mono hle 2) _
  exact Ideal.add_mem _ (hle' hq) (Submodule.mem_sup_right h1)

end Cut62
end

section
namespace Cut62
open MvPolynomial
variable {R L V Z B S ι : Type} [CommRing R] [CommRing L] [CommRing V] [CommRing Z]
    [CommRing B] [CommRing S] {e : ℕ}

theorem Diff.sum {u : R →+* V} {x : V →+* S} {d : V → S} (h : Diff u x d)
    (f : ι → V) (s : Finset ι) : d (∑ i ∈ s, f i) = ∑ i ∈ s, d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,h.add,ih]

theorem symD_map (p : L →+* Z) (ι : Type) (e : ℕ) (i : Fin e) :
    symD Z ι e i = MvPolynomial.map p (symD L ι e i) := by
  rw [MvPolynomial.map_eq_eval₂Hom_C_comp,symD_eval]
  rfl

theorem cof_mem (t : Vars ι e → V) (i : Fin e) (j : Fin 6) :
    cof t i j ∈ coneI t := Ideal.subset_span ⟨(i,j),rfl⟩

theorem sqrem [Finite ι] (h2 : IsUnit (2:L))
    (r : R →+* L) (p : L →+* Z) (v : L →+* V) (w : V →+* B)
    (hp : Function.Surjective p) (hs : (p.comp r).Smooth) (hw : Function.Surjective w)
    (t : Vars ι e → V) (he : (eval₂Hom v t).Etale)
    (hn : Near w (coneI t ⊔ (RingHom.ker p).map v))
    (f : V) (hf : w f = 0) (hd : grad v f ≤ RingHom.ker w)
    (hquiet : Quiet (v.comp r) w f) :
    ∃ c : Fin e → V, f - ∑ i,c i*matD t i ∈ (RingHom.ker w)^2 := by
  have h2V : IsUnit (2:V) := by simpa [map_ofNat] using h2.map v
  have h2Z : IsUnit (2:Z) := by simpa [map_ofNat] using h2.map p
  have hle : coneI t ≤ RingHom.ker w := le_trans le_sup_left hn.1
  have hk (a : L) (ha : p a = 0) : w (v a) = 0 :=
    hn.1 (Submodule.mem_sup_right (Ideal.mem_map_of_mem v (show a ∈ RingHom.ker p from ha)))
  have h' := hn
  rw [← symJ_eval h2V v t] at h'
  obtain ⟨c,hc⟩ := rem_mv (fun M _ => symJ M ι e) (fun M _ => symD M ι e)
    p v w (symJ_map p ι e) hp (symD_map p ι e) t he h' f hf hd
    (fun D _ u hu => multiCone ι e h2Z u hu)
  simp only [symD_eval] at hc
  refine ⟨c,quiet_strip r p v w hp hs hw hk t he _ hc (quiet_sub hquiet ?_)⟩
  intro S _ x d hD h0
  rw [hD.sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hD.mul,matD_diff _ _ _ hD, mul_comm (d (c i)),h0 _ _ (hle (matD_mem _ _)), add_zero, Finset.sum_eq_zero (fun j _ => h0 _ _ (hle (cof_mem t i j))),mul_zero]

end Cut62
end

section
namespace Cut62
open MvPolynomial

variable {U A L V σ ι : Type} [CommRing U] [CommRing A] [CommRing L] [CommRing V]
  [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {e : ℕ}

omit [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
theorem coord_both {j : U →+* L} {s : σ → L} {v : L →+* V} {t : ι → V}
    (hj : (eval₂Hom j s).Etale) (hv : (eval₂Hom v t).Etale) :
    Coord (v.comp j) (Sum.elim (v ∘ s) t) := by
  let g := MvPolynomial.map (σ := ι) (eval₂Hom j s)
  have hg : g.Etale := push_et _ _ _ _ (mv_push (eval₂Hom j s) ι) hj
  let E := (sumAlgEquiv U ι σ).toRingEquiv.toRingHom
  have hE : E.Etale := RingHom.Etale.of_bijective (sumAlgEquiv U ι σ).bijective
  have h : Coord (v.comp j) (Sum.elim t (v ∘ s)) := by
    apply Coord.of_et
    have heq : eval₂Hom (v.comp j) (Sum.elim t (v ∘ s)) = (eval₂Hom v t).comp (g.comp E) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [g,E]
      · intro i; cases i <;> simp [g,E]
    rw [heq]
    exact et_comp (et_comp hE hg) hv
  have h' := h.reindex (Equiv.sumComm ι σ)
  rw [show (fun i => Sum.elim t (v ∘ s) ((Equiv.sumComm ι σ).symm i)) =
    Sum.elim (v ∘ s) t by funext i; cases i <;> rfl] at h'
  exact h'

theorem build_grid {j : U →+* L} {s : σ → L} {v : L →+* V} {t : Vars ι e → V}
    (hj : (eval₂Hom j s).Etale) (hv : (eval₂Hom v t).Etale) :
    ∃ D, Grid (v.comp j) (v ∘ s) t D := by
  have h := coord_both hj hv
  obtain ⟨D,hD⟩ := h.frame
  exact ⟨D,h,hD.1,hD.2.1,hD.2.2⟩

variable {j : U →+* L} {s : σ → L} {v : L →+* V} {t : Vars ι e → V}
  {D : Ax σ ι e → V → V}

theorem Grid.right (h : Grid (v.comp j) (v ∘ s) t D) (hj : (eval₂Hom j s).Etale)
    (i : Vars ι e) (a : L) : D (.inr i) (v a) = 0 := by
  have he := (h.diff (.inr i)).pre j v (fun _ => rfl)
  have hz := (Coord.of_et _ _ hj).uniq he (diff_zero _ _) (fun l => by
    exact (h.onvar _ (.inl l)).trans (by simp))
  exact congrFun hz a

theorem Grid.left (h : Grid (v.comp j) (v ∘ s) t D)
    (χ : V →+* L) (hχ : ∀ a, χ (v a) = a) (hχt : ∀ i, χ (t i) = 0)
    (i : σ) (a : V) : D (.inl i) (v (χ a)) = v (χ (D (.inl i) a)) := by
  let d := D (.inl i)
  let q := v.comp χ
  have he : ∀ r, q ((v.comp j) r) = (v.comp j) r := by simp [q,hχ]
  have h₁ := (h.diff (.inl i)).pre (v.comp j) q he
  have h₂ := (h.diff (.inl i)).post q
  have hx : ∀ a, d (q a) = q (d a) := by
    refine congrFun (h.coord.uniq (x := q) h₁ h₂ ?_)
    intro l
    cases l with
    | inl l =>
      have hl : q (v (s l)) = v (s l) := by simp [q,hχ]
      change d (q (v (s l))) = q (d (v (s l)))
      rw [hl, show d (v (s l)) = _ from h.onvar _ (.inl l)]
      simp [apply_ite q]
    | inr l =>
      have hl : q (t l) = 0 := by simp [q,hχt]
      change d (q (t l)) = q (d (t l))
      rw [hl, show d 0 = 0 from (h.diff _).zero, show d (t l) = _ from h.onvar _ (.inr l)]
      simp
  exact hx a

theorem Grid.grad (h : Grid (v.comp j) (v ∘ s) t D) (F : V) :
    Cut62.grad (v.comp j) F = Ideal.span (Set.range (fun i => D i F)) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨d,hd,rfl⟩
    rw [h.frame _ _ _ hd F]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _
      (Ideal.subset_span ⟨i,rfl⟩)
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨_,h.diff i,rfl⟩

end Cut62
end

section
namespace Cut62
open MvPolynomial
variable {U L Z V B ι : Type} [CommRing U] [CommRing L] [CommRing Z] [CommRing V]
    [CommRing B] {e : ℕ}

theorem fg_ker {p : L →+* Z} (hp : Function.Surjective p)
    (hfp : p.FinitePresentation) : (RingHom.ker p).FG := by
  let := p.toAlgebra
  have : Algebra.FinitePresentation L Z := hfp
  exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId L Z) hp

open scoped Pointwise in
theorem nak {I J : Ideal L} (hI : I.FG) (h : I ≤ J ⊔ I^2) :
    ∃ r : L, r-1 ∈ I ∧ ∀ a ∈ I, r*a ∈ J := by
  rw [sq] at h
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := I) (N := J) hI le_rfl h
  exact ⟨r,hr,fun a ha => hr' (Submodule.smul_mem_pointwise_smul a r I ha)⟩

theorem dker {u : U →+* V} {d : V → V} (hd : Diff u (RingHom.id V) d)
    (p : L →+* Z) (v : L →+* V) (χ : V →+* L) (w : V →+* B)
    (hχ : ∀ a, χ (v a) = a) (hk : ∀ a, w a = 0 → p (χ a) = 0)
    (t : Vars ι e → V) (ht : ∀ i, χ (t i) = 0)
    (hn : Near w (coneI t ⊔ (RingHom.ker p).map v)) (hdv : ∀ a, d (v a) = 0)
    (a : V) (ha : w a = 0) : p (χ (d a)) = 0 := by
  let g := p.comp χ
  have h' : Diff u g (fun b => g (d b)) := hd.post g
  have hc : coneI t ≤ RingHom.ker h'.jet := by
    rw [coneI,Ideal.span_le]
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply QuadraticAlgebra.ext
    · have ht0 : coneI t ≤ RingHom.ker w := le_trans le_sup_left hn.1
      exact hk _ (ht0 (cof_mem _ i j))
    · exact cof_diff_zero _ _ _ h' t (fun l => by simp [g,ht]) i j
  have hp : (RingHom.ker p).map v ≤ RingHom.ker h'.jet := by
    rw [Ideal.map_le_iff_le_comap]
    intro l hl
    apply QuadraticAlgebra.ext
    · change p (χ (v l)) = 0
      rw [hχ]; exact hl
    · change g (d (v l)) = 0
      rw [hdv,map_zero]
  obtain ⟨r,hr,hr'⟩ := hn.2
  have h1 : g r = 1 := sub_eq_zero.mp (by
    rw [← map_one g, ← map_sub]; exact hk _ (by rw [map_sub,hr,map_one,sub_self]))
  have h2 : h'.jet (r*a) = 0 := (sup_le hc hp : _ ≤ RingHom.ker h'.jet) (hr' a ha)
  have h3 : g (d (r*a)) = 0 := congrArg QuadraticAlgebra.im h2
  have h4 : g a = 0 := hk a ha
  simpa only [hd.mul,RingHom.id_apply,map_add,map_mul,h1,h4,one_mul,mul_zero,add_zero] using! h3

theorem d_square {u : U →+* V} {d : V → V} (hd : Diff u (RingHom.id V) d)
    (p : L →+* Z) (χ : V →+* L) (w : V →+* B)
    (hk : ∀ a, w a = 0 → p (χ a) = 0)
    (hd' : ∀ a, w a = 0 → p (χ (d a)) = 0)
    {a : V} (ha : a ∈ (RingHom.ker w)^2) :
    χ (d a) ∈ (RingHom.ker p)^2 := by
  rw [sq] at ha ⊢
  refine Submodule.smul_induction_on ha ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul,hd.mul,RingHom.id_apply,RingHom.id_apply,map_add,map_mul,map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (hk a ha) (hd' b hb))
      (Ideal.mul_mem_mul (hd' a ha) (hk b hb))
  · intro a b ha hb; rw [hd.add,map_add]; exact Ideal.add_mem _ ha hb

variable {σ : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

theorem transfer {j : U →+* L} {s : σ → L} {v : L →+* V} {t : Vars ι e → V}
    {D : Ax σ ι e → V → V} (h : Grid (v.comp j) (v ∘ s) t D) (hj : (eval₂Hom j s).Etale)
    (p : L →+* Z) (χ : V →+* L) (w : V →+* B)
    (hχ : ∀ a, χ (v a) = a) (hk : ∀ a, w a = 0 → p (χ a) = 0)
    (ht : ∀ i, χ (t i) = 0) (hn : Near w (coneI t ⊔ (RingHom.ker p).map v))
    (F : V) (hg : Near w (grad (v.comp j) F))
    (c : Fin e → V) (hc : F - v (χ F) - ∑ i,c i * matD t i ∈ (RingHom.ker w)^2)
    (hp : (RingHom.ker p).FG) :
    ∃ r : L, p r = 1 ∧ ∀ a ∈ RingHom.ker p, r*a ∈
      Ideal.span (Set.range (fun i => χ (D (.inl i) F))) := by
  let N := Ideal.span (Set.range (fun i => χ (D (.inl i) F)))
  let I := RingHom.ker p
  have hz : coneI t ≤ RingHom.ker χ := (coneI_sq _ _ (fun l => ht _)).trans
    (Ideal.pow_le_self two_ne_zero)
  have ht' (j : Fin e) : χ (matD t j) = 0 := hz (matD_mem t j)
  have ht'' (i : Ax σ ι e) (z : Fin e) : χ (D i (matD t z)) = 0 := by
    rw [matD_diff _ _ _ (h.diff i),map_sum]
    exact Finset.sum_eq_zero fun l _ => by
      rw [RingHom.id_apply,map_mul,show χ (cof t z l) = 0 from hz (cof_mem t z l),zero_mul]
  have hh : grad (v.comp j) F ≤ (N ⊔ I^2).comap χ := by
    rw [h.grad,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    cases i with
    | inl l => exact Submodule.mem_sup_left (Ideal.subset_span ⟨l,rfl⟩)
    | inr l =>
      have hD := h.diff (.inr l)
      have hD' := dker hD p v χ w hχ hk t ht hn (h.right hj l)
      have hm := d_square hD p χ w hk hD' hc
      have h0 : χ (D (.inr l) (∑ i,c i * matD t i)) = 0 := by
        rw [hD.sum,map_sum]; exact Finset.sum_eq_zero fun i _ => by
          simp only [hD.mul,RingHom.id_apply,map_add,map_mul,ht',ht'',mul_zero,add_zero]
      rw [hD.sub,hD.sub,h.right hj l,sub_zero,map_sub,h0,sub_zero] at hm
      exact Submodule.mem_sup_right hm
  obtain ⟨z,hz0,hz1⟩ := hg.2
  have h1 : p (χ z) = 1 := sub_eq_zero.mp (by
    rw [← map_one p,← map_sub,← map_one χ,← map_sub]
    exact hk _ (by rw [map_sub,hz0,map_one,sub_self]))
  have hle : I ≤ N ⊔ I^2 := by
    intro a ha
    have ha' : w (v a) = 0 := hn.1 (Submodule.mem_sup_right (Ideal.mem_map_of_mem v ha))
    have hm : χ (z * v a) ∈ N ⊔ I^2 := hh (hz1 _ ha')
    rw [map_mul,hχ] at hm
    have he : 1-χ z ∈ I := by rw [show I = RingHom.ker p from rfl,RingHom.mem_ker,map_sub,map_one,h1,sub_self]
    rw [show a = χ z * a + (1-χ z)*a by ring]
    exact Ideal.add_mem _ hm (Submodule.mem_sup_right (by rw [sq]; exact Ideal.mul_mem_mul he ha))
  obtain ⟨r,hr,hr'⟩ := nak hp hle
  change p (r-1) = 0 at hr
  rw [map_sub,map_one,sub_eq_zero] at hr
  exact ⟨r,hr,hr'⟩

end Cut62
end

section
namespace Cut62
variable {L V k ι σ : Type} [CommRing L] [CommRing V] [Field k]
  [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {e : ℕ}

def QForm (x : V →+* k) (t : Vars ι e → V) (l : σ → V) (a : V) : Prop :=
  ∃ b : Ax σ ι e → Ax σ ι e → V, a = quad t l b ∧
    (∀ i j,x (b (.inl i) j) = 0) ∧ (∀ i j,b (.inr (.inl i)) j = 0)

omit [DecidableEq ι] [DecidableEq σ] in
theorem QForm.add {x : V →+* k} {t : Vars ι e → V} {l : σ → V} {a b : V}
    (ha : QForm x t l a) (hb : QForm x t l b) : QForm x t l (a+b) := by
  obtain ⟨p,rfl,px,p0⟩ := ha
  obtain ⟨q,rfl,qx,q0⟩ := hb
  exact ⟨fun i j => p i j + q i j,by simp [quad,add_mul,Finset.sum_add_distrib],
    fun i j => by simp [px,qx], fun i j => by simp [p0,q0]⟩

omit [DecidableEq ι] [DecidableEq σ] in
theorem zero_form (x : V →+* k) (t : Vars ι e → V) (l : σ → V) : QForm x t l 0 :=
  ⟨fun _ _ => 0,by simp [quad],by simp,by simp⟩

theorem one_form (x : V →+* k) (t : Vars ι e → V) (l : σ → V) (a : V)
    (i j : Ax σ ι e) (hx : ∀ s, i = .inl s → x a = 0)
    (h0 : ∀ s, i ≠ .inr (.inl s)) :
    QForm x t l (a * entries t l i * entries t l j) := by
  refine ⟨fun u v => if u = i then if v = j then a else 0 else 0, ?_, ?_, ?_⟩
  · simp [quad,ite_mul]
  · intro s h
    by_cases hs : i = .inl s
    · subst i; by_cases hh : h = j <;> simp [hh,hx _ rfl]
    · simp [Ne.symm hs]
  · intro s h; simp [Ne.symm (h0 s)]

theorem eq_form (x : V →+* k) (t : Vars ι e → V) (l : σ → V) (π : V →+* V)
    (hx : ∀ a, x (π a) = x a) (ht : ∀ i, π (t i) = 0) (hl : ∀ i, π (l i) = l i)
    (a : V) (ha : a ∈ (Ideal.span (Set.range (entries t l)))^2) (hz : π a = 0) :
    QForm x t l a := by
  have he (i : Fin e × Fin 6) : π (entries t l (.inr (.inr i))) = 0 := by
    have h : coneI t ≤ RingHom.ker π :=
      (coneI_sq t _ (fun _ => ht _)).trans (Ideal.pow_le_self two_ne_zero)
    exact h (cof_mem _ _ _)
  have key (z : V) (hz : z ∈ (Ideal.span (Set.range (entries t l)))^2) (r : V) :
      QForm x t l (r*z - π (r*z)) := by
    rw [sq, Ideal.span_mul_span] at hz
    induction hz using Submodule.span_induction generalizing r with
    | zero => simpa using zero_form x t l
    | add a b _ _ h k =>
      rw [mul_add,map_add,add_sub_add_comm]
      exact (h r).add (k r)
    | smul c z _ h =>
      rw [smul_eq_mul, ← mul_assoc]
      exact h _
    | mem z h =>
      obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := h
      change QForm x t l (r * (entries t l i * entries t l j) - π (r * (entries t l i * entries t l j)))
      rw [map_mul,map_mul]
      rcases i with i | i | i
      · rcases j with j | j | j
        · change QForm x t l (r*(l i*l j) - π r * (π (l i) * π (l j)))
          rw [hl,hl,← sub_mul,← mul_assoc]
          exact one_form x t l _ (.inl i) (.inl j) (by simp [hx]) (by simp)
        · simpa [entries] using zero_form x t l
        · rw [he,mul_zero,mul_zero,sub_zero,mul_comm (entries t l (.inl i)),← mul_assoc]
          exact one_form x t l _ (.inr (.inr j)) _ (by simp) (by simp)
      · simpa [entries] using zero_form x t l
      · rw [he,zero_mul,mul_zero,sub_zero,← mul_assoc]
        exact one_form x t l _ (.inr (.inr i)) _ (by simp) (by simp)
  simpa [hz] using key a ha 1

omit [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
theorem entry_le (t : Vars ι e → V) (v : L →+* V) (l : σ → L) :
    coneI t ⊔ (Ideal.span (Set.range l)).map v ≤ Ideal.span (Set.range (entries t (v ∘ l))) := by
  rw [coneI,Ideal.map_span,← Set.range_comp]
  refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩; exact Ideal.subset_span ⟨.inr (.inr i),rfl⟩
  · rintro _ ⟨i,rfl⟩; exact Ideal.subset_span ⟨.inl i,rfl⟩

end Cut62
end

section
namespace Cut62
open MvPolynomial
variable {U L V Z B k σ ι : Type} [CommRing U] [CommRing L] [CommRing V] [CommRing Z]
  [CommRing B] [Field k] {e : ℕ}

theorem clear_map (v : L →+* V) (I J : Ideal L) (r : L)
    (hr : ∀ a ∈ I,r*a ∈ J) {x : V} (hx : x ∈ I.map v) :
    v r*x ∈ J.map v := by
  change x ∈ Submodule.span V (v '' (I : Set L)) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,hb,rfl⟩ := hy
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (hr b hb)
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Ideal.add_mem _ ha hb
  | smul a b _ hb => rw [smul_eq_mul,mul_left_comm]; exact Ideal.mul_mem_left _ _ hb

theorem clear_sq (I J : Ideal V) (r : V) (h : ∀ a ∈ I, r*a ∈ J)
    {x : V} (hx : x ∈ I^2) : r^2*x ∈ J^2 := by
  rw [sq] at hx
  rw [sq J]
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul, sq, mul_mul_mul_comm]
    exact Ideal.mul_mem_mul (h a ha) (h b hb)
  · intro a b ha hb; rw [mul_add]; exact Ideal.add_mem _ ha hb

theorem det_vanish (t : Vars ι e → V) (χ : V →+* L) (ht : ∀ i, χ (t i) = 0)
    (i : Fin e) : χ (matD t i) = 0 := by
  have h : coneI t ≤ RingHom.ker χ := (coneI_sq _ _ (fun _ => ht _)).trans
    (Ideal.pow_le_self two_ne_zero)
  exact h (matD_mem _ i)

variable [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

theorem clear_grid {j : U →+* L} {s : σ → L} {v : L →+* V} {t : Vars ι e → V}
    {D : Ax σ ι e → V → V} (h : Grid (v.comp j) (v ∘ s) t D) (hj : (eval₂Hom j s).Etale)
    (p : L →+* Z) (χ : V →+* L) (w : V →+* B) (y : B →+* k)
    (hχ : ∀ a, χ (v a) = a) (hk : ∀ a, w a = 0 → p (χ a) = 0)
    (ht : ∀ i, χ (t i) = 0) (hn : Near w (coneI t ⊔ (RingHom.ker p).map v))
    (hx : ∀a, y (w (v (χ a))) = y (w a))
    (F : V) (hg : Near w (grad (v.comp j) F))
    (c : Fin e → V) (hc : F - v (χ F) - ∑ i,c i * matD t i ∈ (RingHom.ker w)^2)
    (hp : (RingHom.ker p).FG) :
    ∃ (l : σ → V) (r : V) (a : Ax σ ι e → Ax σ ι e → V),
      y (w r) = 1 ∧ Shape (y.comp w) t D (v (χ F)) l a ∧
      r * (F - v (χ F) - ∑ i,c i * matD t i) = quad t l a := by
  let l := fun i => χ (D (.inl i) F)
  obtain ⟨r,hr,hr'⟩ := transfer h hj p χ w hχ hk ht hn F hg c hc hp
  obtain ⟨m,hm,hm'⟩ := hn.2
  have hvr : w (v r) = 1 := by
    have hr0 : r-1 ∈ RingHom.ker p := by simp [hr]
    have hz : w (v (r-1)) = 0 := hn.1 (Submodule.mem_sup_right (Ideal.mem_map_of_mem v hr0))
    simpa [sub_eq_zero] using hz
  let r' := v r * m
  have hm'' (a) (ha : a ∈ RingHom.ker w) :
      r'*a ∈ Ideal.span (Set.range (entries t (v ∘ l))) := by
    unfold r'
    rw [mul_assoc]
    obtain ⟨b,hb,d,hd,heq⟩ := Submodule.mem_sup.mp (hm' a ha)
    rw [← heq,mul_add]
    apply entry_le
    exact Submodule.mem_sup.mpr ⟨_,Ideal.mul_mem_left _ _ hb,_,
      clear_map v (RingHom.ker p) (Ideal.span (Set.range l)) r hr' hd,rfl⟩
  have hz : (v.comp χ) (r'^2 * (F - v (χ F) - ∑ i,c i * matD t i)) = 0 := by
    simp [hχ,det_vanish t χ ht]
  obtain ⟨a,ha,ha₀,ha₁⟩ := eq_form (y.comp w) t (v ∘ l) (v.comp χ) hx
    (fun i => by simp [ht]) (fun i => by simp [hχ]) _
    (clear_sq _ _ r' hm'' hc) hz
  refine ⟨v ∘ l,r'^2,a,by simp [r',hm,hvr],⟨?_,?_,?_,?_,?_,ha₀,ha₁⟩,ha⟩
  · intro i
    change y (w (t i)) = 0
    rw [← hx (t i),ht,map_zero,map_zero,map_zero]
  · intro i
    have h0 : w (D (.inl i) F) = 0 := hg.1 (Ideal.subset_span ⟨_,h.diff (.inl i),rfl⟩)
    change y (w (v (χ (D (.inl i) F)))) = 0
    rw [hx,h0,map_zero]
  · exact fun i j => h.right hj i (l j)
  · exact fun i => h.right hj i _
  · exact fun i => h.left χ hχ ht i _

end Cut62
end

section
namespace Cut62

variable {U A k σ ι : Type} [CommRing U] [CommRing A] [Field k] {e : ℕ}

private theorem dsum {u : U →+* A} {d : A → A} (hd : Diff u (RingHom.id A) d)
    {β : Type} [Fintype β] (f : β → A) : d (∑ i, f i) = ∑ i, d (f i) :=
  map_sum (show A →+ A from ⟨⟨d,hd.zero⟩,hd.add⟩) f _

/-- The two first derivatives vanish at the point, and the mixed derivative
differs from a correcting derivation by the prescribed scalar. The zero fibre
is an ideal, with scalar multiplication acting on the last value via x. -/
private structure Mixed (x : A →+* k) (p q : A → A) (H : A → k) (z : A) (b : k) : Prop where
  val0 : x z = 0
  fst : x (p z) = 0
  snd : x (q z) = 0
  top : x (p (q z)) = H z + b

section
variable {u : U →+* A} {x : A →+* k} {p q : A → A} {H : A → k}
    (hp : Diff u (RingHom.id A) p) (hq : Diff u (RingHom.id A) q) (hh : Diff u x H)
    {z w : A} {b c : k}

include hp hq hh

private theorem mix_zero : Mixed x p q H 0 0 := by
  constructor <;> simp [hp.zero,hq.zero,hh.zero]

private theorem mix_add (hz : Mixed x p q H z b) (hw : Mixed x p q H w c) :
    Mixed x p q H (z + w) (b + c) := by
  constructor <;> simp [hp.add,hq.add,hh.add,hz.val0,hw.val0,hz.fst,hz.snd,hw.fst,hw.snd,hz.top,hw.top]
  ring

private theorem mix_mul (a : A) (hz : Mixed x p q H z b) :
    Mixed x p q H (a * z) (x a * b) := by
  constructor <;> simp [hp.mul,hq.mul,hp.add,hh.mul,hz.val0,hz.fst,hz.snd,hz.top]
  ring

private theorem mix_sum {β : Type} [Fintype β] {f : β → A} {g : β → k}
    (h : ∀ i, Mixed x p q H (f i) (g i)) : Mixed x p q H (∑ i, f i) (∑ i, g i) := by
  classical
  induction (Finset.univ : Finset β) using Finset.induction_on with
  | empty => simpa using mix_zero hp hq hh
  | @insert i s hi ih => simpa [hi] using mix_add hp hq hh (h i) ih

private theorem mix_mul_zero (a : A) (ha : x a = 0) (hz : Mixed x p q H z b) :
    Mixed x p q H (a*z) 0 := by simpa only [ha,zero_mul] using mix_mul hp hq hh a hz

end

variable [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
variable {u : U →+* A} {s : σ → A} {t : Vars ι e → A} {D : Ax σ ι e → A → A}
    {x : A →+* k} {G : A} {l : σ → A} {a : Ax σ ι e → Ax σ ι e → A}
    (h : Grid u s t D) (hs : Shape x t D G l a)

include h in
private theorem dcomm (i j : Ax σ ι e) (w : A) : D i (D j w) = D j (D i w) := by
  let d := fun z => D i (D j z) - D j (D i z)
  have hd : Diff u (RingHom.id A) d := by
    constructor
    · intro a b
      simp only [d,(h.diff i).add,(h.diff j).add]
      ring
    · intro a b
      simp only [d,(h.diff i).mul,(h.diff j).mul,(h.diff i).add,(h.diff j).add,RingHom.id_apply]
      ring
    · intro b
      simp [d,(h.diff i).base,(h.diff j).base,(h.diff i).zero,(h.diff j).zero]
  have hz (m : Ax σ ι e) : d (Sum.elim s t m) = 0 := by
    simp only [d,h.onvar]
    split_ifs <;> simp [(h.diff i).one,(h.diff j).one,(h.diff i).zero,(h.diff j).zero]
  apply sub_eq_zero.mp
  exact (h.frame A (RingHom.id A) d hd w).trans (by simp [hz])

private abbrev varD (D : Ax σ ι e → A → A) (j : Fin e) (m : Fin 6) := D (.inr (.inr (j,m)))

private def adjust (x : A →+* k) (D : Ax σ ι e → A → A) (α : σ → k) (w : A) : k :=
  ∑ i, α i * x (D (.inl i) w)

include h in
private theorem adjust_diff (x : A →+* k) (α : σ → k) : Diff u x (adjust x D α) := by
  constructor
  · intro b c
    simp [adjust, (h.diff _).add, mul_add, Finset.sum_add_distrib]
  · intro b c
    simp only [adjust,(h.diff _).mul,RingHom.id_apply,map_add,map_mul,Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro b
    simp [adjust,(h.diff _).base]

private abbrev gamma (x : A →+* k) (D : Ax σ ι e → A → A) (r : Fin e) (w : A) :=
  x (varD D r 1 (varD D r 2 w))

include h hs

private theorem dx_cof (m : Ax σ ι e) (j : Fin e) (b : Fin 6) :
    x (D m (cof t j b)) = 0 := by
  fin_cases b <;> simp [cof,(h.diff m).mul,(h.diff m).sub,pow_two,hs.tx]

private theorem cof_mix (r : Fin e) (α : σ → k) (j : Fin e) (b : Fin 6) :
    Mixed x (varD D r 1) (varD D r 2) (adjust x D α) (cof t j b)
      (gamma x D r (cof t j b)) := by
  refine ⟨?_,dx_cof h hs _ _ _,dx_cof h hs _ _ _,?_⟩
  · fin_cases b <;> simp [cof,hs.tx]
  · simp only [adjust,dx_cof h hs,mul_zero,Finset.sum_const_zero,zero_add]

omit hs in
private theorem dvar (r : Fin e) (b : Fin 6) (j : Fin e) (z : Fin 6) :
    varD D r b (t (.inr (j,z))) = if (r,b) = (j,z) then 1 else 0 := by
  simpa only [Sum.elim_inr,Sum.inr.injEq] using h.onvar (.inr (.inr (r,b))) (.inr (.inr (j,z)))

omit hs in
private theorem gamma_diag (r : Fin e) : gamma x D r (cof t r 0) = 1 := by
  have hp := h.diff (.inr (.inr (r,1)))
  have hq := h.diff (.inr (.inr (r,2)))
  change Diff u (RingHom.id A) (varD D r 1) at hp
  change Diff u (RingHom.id A) (varD D r 2) at hq
  simp [gamma, cof, pow_two, hq.sub,hq.mul,dvar h]

omit hs in
private theorem gamma_other (r j : Fin e) (hn : j ≠ r) (b : Fin 6) :
    gamma x D r (cof t j b) = 0 := by
  have hp := h.diff (.inr (.inr (r,1)))
  have hq := h.diff (.inr (.inr (r,2)))
  change Diff u (RingHom.id A) (varD D r 1) at hp
  change Diff u (RingHom.id A) (varD D r 2) at hq
  have hz : varD D r 2 2 = 0 := by
    simpa only [map_ofNat] using hq.base 2
  fin_cases b <;>
    simp [gamma,cof,pow_two,hq.sub,hq.mul,dvar h,Ne.symm hn,hz,hp.zero]

private theorem det_mix (r j : Fin e) (α : σ → k) :
    Mixed x (varD D r 1) (varD D r 2) (adjust x D α) (matD t j) 0 := by
  have hp := h.diff (.inr (.inr (r,1)))
  have hq := h.diff (.inr (.inr (r,2)))
  have hh := adjust_diff h x α
  let v (b : Fin 6) := t (.inr (j,b))
  have he : matD t j = v 0 * cof t j 0 + v 1 * cof t j 1 -
      v 2 * cof t j 2 + v 3 * cof t j 3 := by
    simp [matD, cof, v, Matrix.det_fin_three]
    ring
  have hm (z : A) (hz : x z = 0) (b : Fin 6) :=
    mix_mul_zero hp hq hh z hz (cof_mix h hs r α j b)
  rw [he,sub_eq_add_neg,← neg_mul]
  simpa only [zero_add] using mix_add hp hq hh
    (mix_add hp hq hh (mix_add hp hq hh (hm (v 0) (hs.tx _) 0)
      (hm (v 1) (hs.tx _) 1)) (hm (-v 2) (by simp [v,hs.tx]) 2)) (hm (v 3) (hs.tx _) 3)

private theorem det_term_mix (r j : Fin e) (α : σ → k) (m : Ax σ ι e)
    (c : Fin e → A) (hc : x (c r) = 0) :
    Mixed x (varD D r 1) (varD D r 2) (adjust x D α) (D m (c j * matD t j)) 0 := by
  have hp := h.diff (.inr (.inr (r,1)))
  have hq := h.diff (.inr (.inr (r,2)))
  have hh := adjust_diff h x α
  have hm (b : Fin 6) : Mixed x (varD D r 1) (varD D r 2) (adjust x D α)
      (c j * (cof t j b * D m (t (.inr (j,b))))) 0 := by
    rw [mul_comm (cof _ _ _)]
    have hco := mix_mul hp hq hh (c j)
      (mix_mul hp hq hh (D m (t (.inr (j,b)))) (cof_mix h hs r α j b))
    by_cases hj : j = r
    · subst j
      simpa only [hc,zero_mul] using hco
    · simpa only [gamma_other (x := x) h r j hj b,mul_zero] using hco
  rw [(h.diff m).mul, matD_diff u _ _ (h.diff m), RingHom.id_apply, RingHom.id_apply,Finset.mul_sum]
  simpa only [Finset.sum_const_zero,mul_zero,zero_add,RingHom.id_apply] using
    mix_add hp hq hh (mix_sum hp hq hh hm) (mix_mul hp hq hh (D m (c j)) (det_mix h hs r j α))

private theorem entry_mix (r : Fin e) (α : σ → k) (i : Ax σ ι e) :
    ∃ b, Mixed x (varD D r 1) (varD D r 2) (adjust x D α) (entries t l i) b := by
  rcases i with i|i|⟨j,b⟩
  · refine ⟨-adjust x D α (l i), hs.lx i, ?_, ?_, ?_⟩ <;>
      simp [entries,varD,hs.dl,(h.diff _).zero]
  · exact ⟨0, mix_zero (h.diff _) (h.diff _) (adjust_diff h x α)⟩
  · exact ⟨_,cof_mix h hs r α j b⟩

private theorem left_x (m i j : Ax σ ι e) :
    x (D m (a i j * entries t l i)) = 0 := by
  rw [(h.diff m).mul]
  rcases i with i|i|⟨j,b⟩
  · simp [entries,hs.lx,hs.az]
  · simp [entries,(h.diff m).zero]
  · simp [entries,dx_cof h hs,(cof_mix h hs j (fun _ => 0) j b).val0]

private theorem left_mix (r : Fin e) (α : σ → k) (i j : Ax σ ι e) :
    Mixed x (varD D r 1) (varD D r 2) (adjust x D α)
      (a i j * entries t l i) (x (a i j) * gamma x D r (entries t l i)) := by
  have hp := h.diff (.inr (.inr (r,1)))
  have hq := h.diff (.inr (.inr (r,2)))
  have hh := adjust_diff h x α
  rcases i with i|i|⟨j,b⟩
  · obtain ⟨b,hb⟩ := entry_mix h hs r α (.inl i)
    simpa only [hs.az,zero_mul] using mix_mul hp hq hh (a (.inl i) j) hb
  · simpa only [hs.af,zero_mul,map_zero] using mix_zero hp hq hh
  · exact mix_mul hp hq hh _ (cof_mix h hs r α j b)

private theorem quad_piece (r : Fin e) (α : σ → k) (m i j : Ax σ ι e) :
    Mixed x (varD D r 1) (varD D r 2) (adjust x D α)
      (D m (a i j * entries t l i * entries t l j))
      (x (D m (entries t l j)) * (x (a i j) * gamma x D r (entries t l i))) := by
  have hp := h.diff (.inr (.inr (r,1)))
  have hq := h.diff (.inr (.inr (r,2)))
  have hh := adjust_diff h x α
  obtain ⟨b,hb⟩ := entry_mix h hs r α j
  rw [(h.diff m).mul,RingHom.id_apply,RingHom.id_apply,mul_comm _ (D m (entries t l j))]
  simpa only [add_zero] using mix_add hp hq hh
    (mix_mul hp hq hh (D m (entries t l j)) (left_mix h hs r α i j))
    (mix_mul_zero hp hq hh _ (left_x h hs m i j) hb)

/-- Coefficients of the correction along the smooth directions. The quadratic
remainder contributes exactly this correction evaluated on the gradient of G. -/
private noncomputable def correction (x : A →+* k) (D : Ax σ ι e → A → A) (t : Vars ι e → A)
    (l : σ → A) (a : Ax σ ι e → Ax σ ι e → A) (r : Fin e) (n : σ) :=
  ∑ i, x (a i (.inl n)) * gamma x D r (entries t l i)

private theorem quad_mix (r : Fin e) (m : Ax σ ι e) :
    let α := correction x D t l a r
    Mixed x (varD D r 1) (varD D r 2) (adjust x D α) (D m (quad t l a)) (adjust x D α (D m G)) := by
  intro α
  have hp := h.diff (.inr (.inr (r,1)))
  have hq := h.diff (.inr (.inr (r,2)))
  have hh := adjust_diff h x α
  have hh' := mix_sum hp hq hh (fun i => mix_sum hp hq hh (quad_piece h hs r α m i))
  simp only [quad, dsum (h.diff m)]
  convert hh' using 1
  rw [Finset.sum_comm, Fintype.sum_sum_type]
  have hz (j : Vars ι e) : x (D m (entries t l (.inr j))) = 0 := by
    rcases j with j|⟨j,b⟩
    · simp [entries,(h.diff m).zero]
    · exact dx_cof h hs _ _ _
  simp only [hz,zero_mul,Finset.sum_const_zero,add_zero,adjust]
  apply Finset.sum_congr rfl
  intro j _
  rw [dcomm h (.inl j) m, hs.ds]
  change (∑ i, x (a i (.inl j)) * gamma x D r (entries t l i)) * x (D m (l j)) = _
  rw [mul_comm,Finset.mul_sum]
  rfl

private theorem grid_mix (r : Fin e) (F : A) (c : Fin e → A)
    (hf : F = G + (∑ i, c i * matD t i) + quad t l a) (hc : x (c r) = 0) (m : Ax σ ι e) :
    Mixed x (varD D r 1) (varD D r 2) (adjust x D (correction x D t l a r)) (D m F) 0 := by
  let α := correction x D t l a r
  have hp := h.diff (.inr (.inr (r,1)))
  have hq := h.diff (.inr (.inr (r,2)))
  have hh := adjust_diff h x α
  have hg : Mixed x (varD D r 1) (varD D r 2) (adjust x D α) (D m G)
      (-adjust x D α (D m G)) := by
    constructor <;> cases m <;> simp [hs.dg,hs.ds,hs.lx,hs.dl,varD,(h.diff _).zero]
  have hdet := mix_sum hp hq hh (fun j => det_term_mix h hs r j α m c hc)
  rw [hf,(h.diff m).add,(h.diff m).add,dsum (h.diff m)]
  simpa only [Finset.sum_const_zero, add_zero, neg_add_cancel,α] using
    mix_add hp hq hh (mix_add hp hq hh hg hdet) (quad_mix h hs r m)

private theorem grad_mix (r : Fin e) (F : A) (c : Fin e → A)
    (hf : F = G + (∑ i, c i * matD t i) + quad t l a) (hc : x (c r) = 0)
    (w : A) (hw : w ∈ grad u F) :
    Mixed x (varD D r 1) (varD D r 2) (adjust x D (correction x D t l a r)) w 0 := by
  have hp := h.diff (.inr (.inr (r,1)))
  have hq := h.diff (.inr (.inr (r,2)))
  have hh := adjust_diff h x (correction x D t l a r)
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨d,hd,rfl⟩ := hw
    rw [h.frame _ _ d hd F]
    have hm := mix_sum hp hq hh (fun m => mix_mul hp hq hh (d (Sum.elim s t m))
      (grid_mix h hs r F c hf hc m))
    simp only [mul_zero,Finset.sum_const_zero] at hm
    simpa only [RingHom.id_apply,mul_comm] using hm
  | zero => exact mix_zero hp hq hh
  | add a b _ _ ha hb => simpa only [zero_add] using mix_add hp hq hh ha hb
  | smul z w _ hw => simpa only [mul_zero,smul_eq_mul] using mix_mul hp hq hh z hw

omit h hs in
theorem coeff_unit {U A k σ ι : Type} [CommRing U] [CommRing A] [Field k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {e : ℕ}
    (u : U →+* A) (s : σ → A) (t : Vars ι e → A) (D : Ax σ ι e → A → A)
    (x : A →+* k) (G : A) (l : σ → A) (a : Ax σ ι e → Ax σ ι e → A)
    (F : A) (c : Fin e → A) (h : Grid u s t D) (hs : Shape x t D G l a)
    (hf : F = G + (∑ i, c i * matD t i) + quad t l a)
    (hc : ∀ i, ∃ r : A, x r ≠ 0 ∧ r * cof t i 0 ∈ grad u F) :
    ∀ i, x (c i) ≠ 0 := by
  intro i hi
  obtain ⟨r,hr,hc'⟩ := hc i
  have hp := h.diff (.inr (.inr (i,1)))
  have hq := h.diff (.inr (.inr (i,2)))
  have hh := adjust_diff h x (correction x D t l a i)
  have he := (grad_mix h hs i F c hf hi _ hc').top.symm.trans
    (mix_mul hp hq hh r (cof_mix h hs i _ i 0)).top
  exact hr (by simpa only [gamma_diag (x := x) h,mul_one] using
    (add_left_cancel he).symm)

end Cut62
end

section
namespace Cut62

variable {U A B k σ ι : Type} [CommRing U] [CommRing A] [CommRing B] [Field k]
  [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {e : ℕ}

theorem Grid.extend {u : U →+* A} {s : σ → A} {t : Vars ι e → A}
    {D : Ax σ ι e → A → A} (h : Grid u s t D)
    (φ : A →+* B) (hφ : φ.Etale) :
    ∃ D', Grid (φ.comp u) (φ ∘ s) (φ ∘ t) D' ∧
      ∀ i a, D' i (φ a) = φ (D i a) := by
  have he := h.coord.extEt φ hφ
  have hs : (fun i => φ (Sum.elim s t i)) = Sum.elim (φ ∘ s) (φ ∘ t) := by
    funext i; cases i <;> rfl
  rw [hs] at he
  obtain ⟨D',hd,ht,hf⟩ := he.frame
  refine ⟨D',⟨he,hd,ht,hf⟩,fun i => ?_⟩
  refine congrFun (h.coord.uniq (x := φ) ((hd i).pre u φ (fun _ => rfl))
    ((h.diff i).post φ) ?_)
  intro j
  rw [h.onvar, congrFun hs j, ht]
  simp [apply_ite φ]

omit [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
theorem map_cof62 (φ : A →+* B) (t : Vars ι e → A) (i : Fin e) (j : Fin 6) :
    φ (cof t i j) = cof (φ ∘ t) i j := by
  fin_cases j <;> simp [cof,map_ofNat]

omit [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
theorem map_mD (φ : A →+* B) (t : Vars ι e → A) (i : Fin e) :
    φ (matD t i) = matD (φ ∘ t) i := by
  simp [matD, Matrix.det_fin_three]

omit [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
theorem map_entry (φ : A →+* B) (t : Vars ι e → A) (l : σ → A) (i : Ax σ ι e) :
    φ (entries t l i) = entries (φ ∘ t) (φ ∘ l) i := by
  rcases i with i | i | i <;> simp [entries,map_cof62]

theorem divide {u : U →+* A} {s : σ → A} {t : Vars ι e → A}
    {D : Ax σ ι e → A → A} (h : Grid u s t D) (hu : u.Smooth)
    (x : A →+* k) (G : A) (l : σ → A) (a : Ax σ ι e → Ax σ ι e → A)
    (F : A) (c : Fin e → A) (hs : Shape x t D G l a)
    (r : A) (hr : x r = 1)
    (hf : r * (F - G - ∑ i,c i * matD t i) = quad t l a)
    (hc : ∀ i, ∃ b : A, x b ≠ 0 ∧ b * cof t i 0 ∈ grad u F) :
    ∃ (B : Type) (_ : CommRing B) (φ : A →+* B) (y : B →+* k) (D' : Ax σ ι e → B → B)
      (b : Ax σ ι e → Ax σ ι e → B),
      φ.Etale ∧ (∀ z, y (φ z) = x z) ∧ Grid (φ.comp u) (φ ∘ s) (φ ∘ t) D' ∧
      Shape y (φ ∘ t) D' (φ G) (φ ∘ l) b ∧
      φ F = φ G + (∑ i, φ (c i) * matD (φ ∘ t) i) + quad (φ ∘ t) (φ ∘ l) b ∧
      (∀ i, y (φ (c i)) ≠ 0) := by
  obtain ⟨y,hy⟩ := loc_pt x r (by rw [hr]; exact one_ne_zero)
  let φ := algebraMap A (Localization.Away r)
  have hy' (z) : y (φ z) = x z := RingHom.congr_fun hy z
  obtain ⟨D',hD,hφD⟩ := h.extend φ (loc_et _)
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv'.mp
    (show IsUnit (φ r) from IsLocalization.Away.algebraMap_isUnit r)
  let b := fun i j => z * φ (a i j)
  have hb : Shape y (φ ∘ t) D' (φ G) (φ ∘ l) b := by
    refine ⟨fun i => (hy' _).trans (hs.tx i),fun i => (hy' _).trans (hs.lx i),
      ?_,?_,?_,?_,?_⟩
    · intro i j; simp only [Function.comp_apply,hφD,hs.dl,map_zero]
    · intro i; rw [hφD,hs.dg,map_zero]
    · intro i; rw [hφD,hs.ds]; rfl
    · intro i j; simp [b,hy',hs.az]
    · intro i j; simp [b,hs.af]
  have he : φ F = φ G + (∑ i, φ (c i) * matD (φ ∘ t) i) + quad (φ ∘ t) (φ ∘ l) b := by
    have heq : φ F - φ G - (∑ i, φ (c i) * matD (φ ∘ t) i) = quad (φ ∘ t) (φ ∘ l) b := by
      have he := congrArg (fun u => z * φ u) hf
      change z * φ (r*_) = z * φ (quad t l a) at he
      rw [map_mul,← mul_assoc,hz,one_mul,map_sub,map_sub,map_sum] at he
      simp only [map_mul,map_mD] at he
      rw [he]
      simp only [quad,map_sum,map_mul,map_entry,b,Finset.mul_sum,mul_assoc]
    rw [← heq]; ring
  refine ⟨_,_,φ,y,D',b,loc_et _,hy',hD,hb,he,
    coeff_unit _ _ _ _ _ _ _ _ _ (φ ∘ c) hD hb he ?_⟩
  intro i
  obtain ⟨b,hx,hb⟩ := hc i
  refine ⟨φ b, (hy' b).symm ▸ hx,?_⟩
  rw [grad_et hu (show φ.Etale from loc_et _),← map_cof62,← map_mul]
  exact Ideal.mem_map_of_mem φ hb

end Cut62
end

section
namespace Cut62
variable {A B σ ι : Type} [CommRing A] [CommRing B] {e : ℕ}

def weight (r : Fin e → B) : Vars ι e → B
  | .inl _ => 1
  | .inr (j,b) => ![r j ^ 2, 1, 1, r j, r j, 1] b

def tscale (u : A →+* B) (r : Fin e → B) (t : Vars ι e → A) (i : Vars ι e) :=
  weight r i * u (t i)

theorem weight_unit (ι : Type) (r : Fin e → B) (hr : ∀ i, IsUnit (r i)) (i : Vars ι e) :
    IsUnit (weight r i) := by
  rcases i with i|⟨j,b⟩
  · exact isUnit_one
  · fin_cases b <;> simp [weight,hr]

theorem scale_det (u : A →+* B) (r : Fin e → B) (t : Vars ι e → A) (i : Fin e) :
    matD (tscale u r t) i = r i ^ 2 * u (matD t i) := by
  simp [matD,tscale,weight,Matrix.det_fin_three]
  ring

private theorem entry_scale (u : A →+* B) (r : Fin e → B) (hr : ∀ i, IsUnit (r i))
    (t : Vars ι e → A) (l : σ → A) (i : Ax σ ι e) :
    ∃ d : B, d * entries (tscale u r t) (u ∘ l) i = u (entries t l i) := by
  rcases i with i|i|⟨j,b⟩
  · exact ⟨1,one_mul _⟩
  · exact ⟨1,by simp [entries]⟩
  · let z := ![1, r j ^ 2, r j ^ 2, r j, r j, r j ^ 2] b
    have hz : IsUnit z := by fin_cases b <;> simp [z,hr]
    have he : cof (tscale u r t) j b = z * u (cof t j b) := by
      fin_cases b <;> simp [z,cof,tscale,weight,map_ofNat] <;> ring
    obtain ⟨d,hd⟩ := isUnit_iff_exists_inv'.mp hz
    refine ⟨d,?_⟩
    change d * cof (tscale u r t) j b = u (cof t j b)
    rw [he, ← mul_assoc,hd,one_mul]

theorem scale_quad [Fintype σ] [Fintype ι]
    (u : A →+* B) (r : Fin e → B) (hr : ∀ i, IsUnit (r i)) (t : Vars ι e → A)
    (l : σ → A) (a : Ax σ ι e → Ax σ ι e → A) :
    ∃ b : Ax σ ι e → Ax σ ι e → B,
      u (quad t l a) = quad (tscale u r t) (u ∘ l) b ∧
      (∀ i j, a i j = 0 → b i j = 0) ∧
      ∀ (k : Type) [Field k] (y : B →+* k) i j, y (u (a i j)) = 0 → y (b i j) = 0 := by
  choose d hd using entry_scale u r hr t l
  refine ⟨fun i j => u (a i j) * d i * d j,?_,?_,?_⟩
  · simp only [quad,map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← hd i, ← hd j]
    ring
  · intro i j h
    simp [h]
  · intro k _ y i j h
    simp [h]

end Cut62
end

section
namespace Cut62
variable {U A B k σ ι : Type} [CommRing U] [CommRing A] [CommRing B] [Field k]
  [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {e : ℕ}

private theorem rescale_grid [IsAlgClosed k] (u : U →+* A) (s : σ → A)
    (t : Vars ι e → A) (x : A →+* k) (c : Fin e → A)
    (h : Coord u (Sum.elim s t)) (ht : ∀ i, x (t i) = 0)
    (hc : ∀ i, x (c i) ≠ 0) (h2 : IsUnit (2 : A)) :
    ∃ (B : Type) (_ : CommRing B) (φ : A →+* B) (y : B →+* k) (r : Fin e → B)
      (D' : Ax σ ι e → B → B), φ.Etale ∧ (∀ q, y (φ q) = x q) ∧
      (∀ i, IsUnit (r i) ∧ r i ^ 2 = φ (c i)) ∧ Grid (φ.comp u) (φ ∘ s) (tscale φ r t) D' := by
  obtain ⟨S,_,g,z,v,hg,hz,hv⟩ := roots x h2 c hc
  let T := Sum.elim (g ∘ s) (tscale g v t)
  have he := h.extEt g hg
  have hk : Kills (g.comp u) z T := by
    intro d hd hd0 b
    have hd' : d = fun _ => 0 := by
      apply he.uniq hd (diff_zero _ _)
      rintro (j|j)
      · exact hd0 (.inl j)
      · have ht' : d (weight v j * g (t j)) = 0 := hd0 (.inr j)
        rw [hd.mul,hz,ht,mul_zero,add_zero] at ht'
        exact (mul_eq_zero.mp ht').resolve_left
          (((weight_unit ι v (fun i => (hv i).1) j).map z).ne_zero)
    exact congrFun hd' b
  obtain ⟨w,hw,hgrid⟩ := he.change z T hk
  let L := Localization.Away w
  let ρ := algebraMap S L
  let φ := ρ.comp g
  let y : L →+* k := IsLocalization.Away.lift w (isUnit_iff_ne_zero.mpr hw)
  let r := ρ ∘ v
  have hy (b : S) : y (ρ b) = z b := IsLocalization.Away.lift_eq w (isUnit_iff_ne_zero.mpr hw) b
  have hw' (i : Vars ι e) : ρ (weight v i) = weight r i := by
    rcases i with i|⟨j,b⟩
    · exact map_one ρ
    · fin_cases b <;> simp [weight,r]
  have hT : (fun i => ρ (T i)) = Sum.elim (φ ∘ s) (tscale φ r t) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      change ρ (weight v i * g (t i)) = weight r i * ρ (g (t i))
      rw [map_mul,hw']
  change Coord (φ.comp u) (fun i => ρ (T i)) at hgrid
  rw [hT] at hgrid
  obtain ⟨D',hd,ho,hf⟩ := hgrid.frame
  refine ⟨L,_,φ,y,r,D',et_comp hg (loc_et w),fun q => (hy (g q)).trans (hz q),?_,
    hgrid,hd,ho,hf⟩
  intro i
  refine ⟨(hv i).1.map ρ,?_⟩
  exact (map_pow ρ (v i) 2).symm.trans (congrArg ρ (hv i).2)

private theorem smooth_dir (u : U →+* A) (s : σ → A)
    (t : Vars ι e → A) (D : Ax σ ι e → A → A)
    (φ : A →+* B) (t' : Vars ι e → B) (D' : Ax σ ι e → B → B)
    (h : Grid u s t D) (h' : Grid (φ.comp u) (φ ∘ s) t' D')
    (p : A) (hp : ∀ i, D (.inr i) p = 0) (m : Ax σ ι e) :
    D' m (φ p) = ∑ j : σ, φ (D (.inl j) p) * (if m = .inl j then 1 else 0) := by
  have hd : Diff u φ (fun w => D' m (φ w)) :=
    (h'.diff m).pre u φ (fun _ => rfl)
  have ho (j : σ) : D' m (φ (s j)) = if m = .inl j then 1 else 0 := h'.onvar m (.inl j)
  simpa [Fintype.sum_sum_type,hp,ho] using h.frame B φ _ hd p

theorem normalize (u : U →+* A) (s : σ → A) (t : Vars ι e → A)
    (D : Ax σ ι e → A → A) (x : A →+* k) (G : A) (l : σ → A)
    (a : Ax σ ι e → Ax σ ι e → A) (F : A) (c : Fin e → A)
    (h : Grid u s t D) (hs : Shape x t D G l a)
    (hf : F = G + (∑ i, c i * matD t i) + quad t l a)
    (hc : ∀ i, x (c i) ≠ 0) (_hu : u.Smooth) (h2 : IsUnit (2 : A)) [IsAlgClosed k] :
    ∃ (B : Type) (_ : CommRing B) (φ : A →+* B) (y : B →+* k)
      (r : Fin e → B) (D' : Ax σ ι e → B → B) (b : Ax σ ι e → Ax σ ι e → B),
      φ.Etale ∧ (∀ q, y (φ q) = x q) ∧
      Grid (φ.comp u) (φ ∘ s) (tscale φ r t) D' ∧
      Shape y (tscale φ r t) D' (φ G) (φ ∘ l) b ∧
      φ F = φ G + (∑ i, matD (tscale φ r t) i) + quad (tscale φ r t) (φ ∘ l) b ∧
      (∀ i, tscale φ r t (.inl i) = φ (t (.inl i))) := by
  obtain ⟨B,_,φ,y,r,D',he,hy,hr,h'⟩ := rescale_grid u s t x c h.coord hs.tx hc h2
  obtain ⟨b,hb,hbz,hby⟩ := scale_quad φ r (fun i => (hr i).1) t l a
  refine ⟨B,_,φ,y,r,D',b,he,hy,h',?_,?_,?_⟩
  · have hdir := smooth_dir u s t D φ _ D' h h'
    constructor
    · intro i
      simp [tscale,hy,hs.tx]
    · intro j
      simp [hy,hs.lx]
    · intro i j
      simpa using hdir (l j) (fun i => hs.dl i j) (.inr i)
    · intro i
      simpa using hdir G hs.dg (.inr i)
    · intro i
      simpa [mul_ite,hs.ds] using hdir G hs.dg (.inl i)
    · intro i j
      exact hby k y _ _ ((hy _).trans (hs.az i j))
    · intro i j
      exact hbz _ _ (hs.af i j)
  · rw [hf,map_add,map_add,map_sum,hb]
    simp only [scale_det,map_mul,(hr _).2]
  · intro i
    simp [tscale,weight]

end Cut62
end

section
namespace Cut62
open MvPolynomial
variable {U L Z V B k σ ι : Type} [CommRing U] [CommRing L] [CommRing Z] [CommRing V]
    [CommRing B] [Field k] [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {e : ℕ}

omit [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] in
theorem Coord.restrict {j : U →+* L} {s : σ → L} {v : L →+* B} {t : ι → B}
    (h : Coord (v.comp j) (Sum.elim (v ∘ s) t)) (hj : (eval₂Hom j s).Etale) :
    Coord v t := by
  intro S _ y l
  obtain ⟨d,⟨hd,hd'⟩,_⟩ := h S y (Sum.elim (fun _ => 0) l)
  have hz := (Coord.of_et j s hj).uniq (hd.pre j v (fun _ => rfl)) (diff_zero _ _)
    (fun i => hd' (.inl i))
  refine ⟨d,⟨⟨hd.add,hd.mul,congrFun hz⟩,fun i => hd' (.inr i)⟩,?_⟩
  rintro d' ⟨hD,ht⟩
  have hh : Diff (v.comp j) y d' := ⟨hD.add,hD.mul,fun r => hD.base _⟩
  exact h.uniq hh hd (fun i => by
    cases i with
    | inl i => exact (hD.base _).trans (congrFun hz _).symm
    | inr i => exact (ht i).trans (hd' (.inr i)).symm)

theorem reduce [IsAlgClosed k] {j : U →+* L} {s : σ → L} {v : L →+* V} {t : Vars ι e → V}
    (h2 : IsUnit (2:V)) (hu : (v.comp j).Smooth) (hj : (eval₂Hom j s).Etale)
    (hv : (eval₂Hom v t).Etale)
    (p : L →+* Z) (χ : V →+* L) (w : V →+* B) (y : B →+* k)
    (hχ : ∀ a, χ (v a) = a) (hk : ∀ a, w a = 0 → p (χ a) = 0)
    (ht : ∀ i, χ (t i) = 0) (hn : Near w (coneI t ⊔ (RingHom.ker p).map v))
    (hx : ∀a, y (w (v (χ a))) = y (w a))
    (F : V) (hg : Near w (grad (v.comp j) F))
    (c : Fin e → V) (hc : F - v (χ F) - ∑ i,c i * matD t i ∈ (RingHom.ker w)^2)
    (hp : (RingHom.ker p).FG) :
    ∃ (M : Type) (_ : CommRing M) (φ : V →+* M) (z : M →+* k)
      (t' : Vars ι e → M) (D' : Ax σ ι e → M → M)
      (l' : σ → M) (a' : Ax σ ι e → Ax σ ι e → M),
      φ.Etale ∧ (∀ q,z (φ q) = y (w q)) ∧
      Grid (φ.comp (v.comp j)) (φ ∘ v ∘ s) t' D' ∧
      Shape z t' D' (φ (v (χ F))) l' a' ∧
      φ F = φ (v (χ F)) + (∑ i, matD t' i) + quad t' l' a' ∧
      (∀ i, t' (.inl i) = φ (t (.inl i))) := by
  obtain ⟨D,hD⟩ := build_grid hj hv
  obtain ⟨l,r,a,hr,hs,hf⟩ := clear_grid hD hj p χ w y hχ hk ht hn hx F hg c hc hp
  obtain ⟨N,hN,β,z,D',b,hβ,hz,hD',hs',hf',hc'⟩ :=
    divide hD hu (y.comp w) _ l a F c hs r hr hf (fun i => by
      obtain ⟨s,hs,hk⟩ := hg.2
      exact ⟨s,by simp [hs],hk _ (hn.1 (Submodule.mem_sup_left (cof_mem _ i 0)))⟩)
  have h2N : IsUnit (2:N) := by simpa [map_ofNat] using h2.map β
  obtain ⟨M,hM,γ,z',r',D'',b',hγ,hz',hD'',hs'',hf'',ht''⟩ :=
    normalize _ _ _ _ _ _ _ _ _ (β ∘ c) hD' hs' hf' hc' (hu.comp (et_sm hβ)) h2N
  exact ⟨M,hM,γ.comp β,z',_,D'',_,b',et_comp hβ hγ,fun q =>
    (hz' _).trans (hz q),hD'',hs'',hf'',ht''⟩

end Cut62
end

section
namespace Cut62
open MvPolynomial

def Correction : Prop :=
  ∀ {U A k ι : Type} [CommRing U] [CommRing A] [Field k] [Fintype ι] [DecidableEq ι]
    (u : U →+* A) (t : ι → A), (eval₂Hom u t).Etale →
    ∀ (x : A →+* k), IsUnit (2:A) → ∀ (F : A) (D : ι → A → A),
    (∀ i, Diff u (RingHom.id A) (D i)) →
    (∀ i j, D i (t j) = if i=j then 1 else 0) →
    ∀ (a : ι → ι → A) (o : ι) (P : ι → Prop),
    (∀ j,a o j = 0) → (∀ i j, P i → x (a i j) = 0) →
    (∀ i j, ¬ P i ∨ ¬ P j → x (D i (D j F)) = 0) →
    (∀ i, x (D i F) = 0) → D o F = 0 →
    ∃ (Y : Type) (_ : CommRing Y) (α β : A →+* Y) (y : Y →+* k),
      α.Etale ∧ β.Etale ∧ (∀r,α (u r) = β (u r)) ∧ (∀b,y (α b) = x b) ∧
      (∀b,y (β b) = x b) ∧ α (t o) = β (t o) ∧
      α (F + ∑ i, ∑ j,a i j * D i F * D j F) = β F

variable {U A k σ ι : Type} [CommRing U] [CommRing A] [Field k]
    [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] {e : ℕ}
    {u : U →+* A} {s : σ → A} {t : Vars ι e → A} {D : Ax σ ι e → A → A}
    {x : A →+* k} {G : A} {l : σ → A} {a : Ax σ ι e → Ax σ ι e → A}

theorem d_main (h : Grid u s t D) (hs : Shape x t D G l a) (i : Ax σ ι e) :
    D i (G + ∑ j, matD t j) = entries t l i := by
  have he (j : Fin e) (b : Fin 6) : D i (t (.inr (j,b))) =
      if i = .inr (.inr (j,b)) then 1 else 0 := h.onvar i (.inr (.inr (j,b)))
  rw [(h.diff i).add,(h.diff i).sum]
  simp only [matD_diff _ _ _ (h.diff i),he,RingHom.id_apply]
  rcases i with i|i|⟨j,b⟩
  · simp [hs.ds,entries]
  · simp [hs.dg,entries]
  · simp [hs.dg,entries,mul_ite,ite_and]

theorem finish_quad (cor : Correction) (h : Grid u s t D) (hs : Shape x t D G l a)
    (hu : u.Smooth) (h2 : IsUnit (2:A)) (o : ι) :
    ∃ (Y : Type) (_ : CommRing Y) (α β : A →+* Y) (y : Y →+* k),
      α.Etale ∧ β.Etale ∧ (∀r,α (u r) = β (u r)) ∧
      (∀b,y (α b) = x b) ∧ (∀b,y (β b) = x b) ∧
      α (t (.inl o)) = β (t (.inl o)) ∧
      α (G + (∑ i, matD t i) + quad t l a) = β (G + ∑ i, matD t i) := by
  let P := fun i : Ax σ ι e => ∃ j : σ, i = Sum.inl j
  let F := G + ∑ i, matD t i
  have he (i) : D i F = entries t l i := d_main h hs i
  have h₁ (i j) (hi : P i) : x (a i j) = 0 := by
    obtain ⟨z,rfl⟩ := hi
    exact hs.az z j
  have h₂ (i j) (hi : ¬ P i ∨ ¬ P j) : x (D i (D j F)) = 0 := by
    rw [he]
    rcases j with j | j | ⟨j,b⟩
    · cases i with
      | inl i => exact (hi.elim (fun h => h ⟨i,rfl⟩) (fun h => h ⟨j,rfl⟩)).elim
      | inr i => rw [entries,hs.dl,map_zero]
    · rw [entries,(h.diff i).zero,map_zero]
    · exact cof_diff_zero _ _ _ ((h.diff i).post x) t (fun _ => hs.tx _) j b
  have h₃ (i) : x (D i F) = 0 := by
    rw [he]
    rcases i with i | i | ⟨j,b⟩
    · exact hs.lx i
    · exact map_zero x
    · have ht : coneI t ≤ RingHom.ker x :=
        (coneI_sq _ _ (fun _ => hs.tx _)).trans (Ideal.pow_le_self two_ne_zero)
      exact ht (cof_mem _ j b)
  have h₄ : D (.inr (.inl o)) F = 0 := he _
  have hc := cor u (Sum.elim s t) (h.coord.et hu) x h2 F D h.diff h.onvar
    a (.inr (.inl o)) P (hs.af o) h₁ h₂ h₃ h₄
  simp only [he] at hc
  exact hc

end Cut62
end

section
namespace Cut62
open MvPolynomial
variable {U A L Z V B k σ ι : Type} [CommRing U] [CommRing L] [CommRing Z] [CommRing V]
    [CommRing B] [CommRing A] [Field k] [Fintype σ] [Fintype ι]
    [DecidableEq σ] [DecidableEq ι] {e : ℕ}

def Target (u : U →+* A) (x : A →+* k) (F H : A) (o : ι) (e : ℕ) : Prop :=
  ∃ (L Y : Type) (_ : CommRing L) (_ : CommRing Y)
    (j : U →+* L) (α : A →+* Y) (β : MvPolynomial (Vars ι e) L →+* Y)
    (y : Y →+* k) (g : L),
    j.Smooth ∧ α.Etale ∧ β.Etale ∧
    (∀ a, α (u a) = β (C (j a))) ∧
    (∀ a, y (α a) = x a) ∧
    (∀ i, y (β (X i)) = 0) ∧
    α H = β (X (.inl o)) ∧
    α F = β (C g + ∑ i, symD L ι e i)

omit [Fintype ι] [DecidableEq ι] in
theorem Target.pull (u : U →+* A) (x : A →+* k) (F H : A) (o : ι) (e : ℕ)
    (j : U →+* V) (y : V →+* k) (φ : A →+* V) (hφ : φ.Etale)
    (hj : ∀ a, φ (u a) = j a) (hy : ∀ a, y (φ a) = x a)
    (h : Target j y (φ F) (φ H) o e) : Target u x F H o e := by
  obtain ⟨L,Y,hL,hY,i,α,β,z,g,hi,hα,hβ,hc,ha,hb,hH,hF⟩ := h
  exact ⟨L,Y,hL,hY,i,α.comp φ,β,z,g,hi,et_comp hφ hα,hβ,
    fun a => (congrArg α (hj a)).trans (hc a),fun a => (ha _).trans (hy a),hb,hH,hF⟩

omit [DecidableEq ι] in
theorem base_smooth {u : U →+* A} {t : ι → A} (h : (eval₂Hom u t).Etale) :
    u.Smooth := by
  have hs := (mv_sm U ι).comp (et_sm h)
  rw [show (eval₂Hom u t).comp C = u from RingHom.ext (eval₂Hom_C _ _)] at hs
  exact hs

theorem close_normal (cor : Correction)
    {j : U →+* L} {s : σ → L} {v : L →+* A} {t : Vars ι e → A}
    (hj : (eval₂Hom j s).Etale) (hv : v.Smooth)
    (h2 : IsUnit (2:A)) (x : A →+* k) (F : A) (g : L) (o : ι)
    {D : Ax σ ι e → A → A} {l : σ → A} {a : Ax σ ι e → Ax σ ι e → A}
    (h : Grid (v.comp j) (v ∘ s) t D) (hs : Shape x t D (v g) l a)
    (hf : F = v g + (∑ i,matD t i) + quad t l a) :
    Target (v.comp j) x F (t (.inl o)) o e := by
  have hu := (base_smooth hj).comp hv
  obtain ⟨Y,hY,α,β,y,hα,hβ,hc,hx,hy,hH,hF⟩ := finish_quad cor h hs hu h2 o
  have hβ' := et_comp ((h.coord.restrict hj).et hv) hβ
  refine ⟨L,Y,inferInstance,hY,j,α,β.comp (eval₂Hom v t),y,g,base_smooth hj,hα,hβ',
    ?_,hx,?_,?_,?_⟩
  · intro r
    rw [RingHom.comp_apply β,eval₂Hom_C]; exact hc r
  · intro i; rw [RingHom.comp_apply,eval₂Hom_X',hy,hs.tx]
  · rw [RingHom.comp_apply,eval₂Hom_X']; exact hH
  · rw [hf,hF,RingHom.comp_apply,map_add (eval₂Hom v t),eval₂Hom_C,map_sum]
    simp only [symD_eval]

theorem close_reduced [IsAlgClosed k] (cor : Correction)
    {j : U →+* L} {s : σ → L} {v : L →+* V} {t : Vars ι e → V}
    (h2 : IsUnit (2:V)) (hj : (eval₂Hom j s).Etale) (hv : (eval₂Hom v t).Etale)
    (p : L →+* Z) (χ : V →+* L) (w : V →+* B) (y : B →+* k)
    (hχ : ∀ a, χ (v a) = a) (hk : ∀ a, w a = 0 → p (χ a) = 0)
    (ht : ∀ i, χ (t i) = 0) (hn : Near w (coneI t ⊔ (RingHom.ker p).map v))
    (hx : ∀a, y (w (v (χ a))) = y (w a))
    (F : V) (hg : Near w (grad (v.comp j) F))
    (c : Fin e → V) (hc : F - v (χ F) - ∑ i,c i * matD t i ∈ (RingHom.ker w)^2)
    (hp : (RingHom.ker p).FG) (o : ι) :
    Target (v.comp j) (y.comp w) F (t (.inl o)) o e := by
  have hu := (base_smooth hj).comp (base_smooth hv)
  obtain ⟨M,hM,φ,z,t',D',l',a',hφ,hz,hD',hs',hf',ht'⟩ :=
    reduce h2 hu hj hv p χ w y hχ hk ht hn hx F hg c hc hp
  refine Target.pull _ _ _ _ _ _ (φ.comp (v.comp j)) z φ hφ (fun _ => rfl) hz ?_
  rw [← ht' o]
  have h2' : IsUnit (2:M) := by simpa [map_ofNat] using h2.map φ
  exact close_normal (v := φ.comp v) (t := t') cor hj ((base_smooth hv).comp (et_sm hφ))
    h2' z _ (χ F) o hD' hs' hf'

end Cut62
end

section
namespace Cut62
open MvPolynomial

theorem symJ_sq {C₀ T ι : Type} [CommRing C₀] [CommRing T] {e : ℕ}
    (h2 : IsUnit (2:C₀)) (f : MvPolynomial (Vars ι e) C₀ →+* T)
    (h : ∀ i, f (X i) = 0) : symJ C₀ ι e ≤ (RingHom.ker f)^2 := by
  let P := MvPolynomial (Vars ι e) C₀
  have h2P : IsUnit (2:P) := by simpa [map_ofNat] using h2.map (C : C₀ →+* P)
  have he := symJ_eval h2P (C : C₀ →+* P) (X : Vars ι e → P)
  rw [show eval₂Hom (C : C₀ →+* P) (X : Vars ι e → P) = RingHom.id P from
    MvPolynomial.ringHom_ext (eval₂Hom_C _ _) (eval₂Hom_X' _ _),Ideal.map_id] at he
  rw [he]
  exact coneI_sq _ _ (fun _ => h _)

set_option maxHeartbeats 1500000 in
theorem finish (cor : Correction) (R U A C₀ W k : Type)
    [CommRing R] [CommRing U] [CommRing A] [CommRing C₀] [CommRing W]
    [Field k] [IsAlgClosed k] [Algebra R U] [Algebra U A]
    [Algebra R A] [IsScalarTower R U A] [Algebra R C₀]
    [Algebra.Smooth R U] [Algebra.Smooth U A] [Algebra.Smooth R C₀]
    (f H : A) (r e : ℕ) (h2 : IsUnit (2:R))
    (p : A →+* W) (h : U →ₐ[R] C₀)
    (q : (MvPolynomial (Vars (Fin (r+1)) e) C₀ ⧸ symJ C₀ (Fin (r+1)) e) →+* W)
    (x : W →+* k)
    (hp : Function.Surjective p)
    (hcrit : RingHom.ker p = Ideal.span (Set.range (fun D : Derivation U A A => D f)))
    (hq : q.Etale) :
    let z := q.comp (Ideal.Quotient.mk _)
    (∀ u,p (algebraMap U A u) = z (C (h u))) → p f = 0 → p H = z (X (.inl 0)) →
    (∀ i,x (z (X i)) = 0) →
    (∃ (n : ℕ) (a : Fin n → C₀) (b : Fin n → U),∀ D : Derivation R A A,
      p (D f) = ∑ i,z (C (a i))*p (D (algebraMap U A (b i)))) →
    Target (algebraMap U A) (x.comp p) f H (0 : Fin (r+1)) e := by
  classical
  intro z hc hf hH hx hD
  let u := algebraMap U A
  have hu : u.Smooth := RingHom.smooth_algebraMap.mpr inferInstance
  have h2C : IsUnit (2:C₀) := by simpa [map_ofNat] using h2.map (algebraMap R C₀)
  have h0 : symJ C₀ (Fin (r+1)) e ≤ RingHom.ker constantCoeff :=
    (symJ_sq h2C constantCoeff (fun i => by simp)).trans (Ideal.pow_le_self two_ne_zero)
  choose t₀ ht₀ using fun i : Vars (Fin (r+1)) e => hp (z (X i))
  let t : Vars (Fin (r+1)) e → A := Function.update t₀ (.inl 0) H
  have ht : ∀ i, p (t i) = z (X i) := by
    intro i
    by_cases hi : i = Sum.inl (0 : Fin (r+1))
    · subst i; simpa [t] using hH
    · simpa [t,hi] using ht₀ i
  have hth : t (.inl 0) = H := Function.update_self ..
  obtain ⟨σ,hσ,L,V,Z,B,hL,hV,hZ,hB,j,s,v,α,χ,d,p₀,w,y,hj,hv,hα,hd,hp₀,hw,hχ,hχt,
      hk,hxy,hαu,hpj,hyα,hconst,hnear,hn⟩ :=
    cover u hu p hp (fun T _ => symJ T (Fin (r+1)) e)
      (fun _ _ _ _ m => symJ_map m _ _) h0 q hq x t h.toRingHom ht hx hc
      (symJ_sq h2C (x.comp z) hx)
  have h2L : IsUnit (2:L) := by simpa [map_ofNat] using h2.map (j.comp (algebraMap R U))
  have h2V : IsUnit (2:V) := by simpa [map_ofNat] using h2L.map v
  rw [symJ_eval h2V v (α ∘ t)] at hn
  let rL := j.comp (algebraMap R U)
  have hsL : rL.Smooth :=
    (RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth R U)).comp (base_smooth hj)
  have hrZ : (p₀.comp rL).Smooth := by
    rw [show p₀.comp rL = d.comp (algebraMap R C₀) from
      RingHom.ext (fun a => (hpj _).trans (congrArg d (h.commutes a)))]
    exact (RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth R C₀)).comp (et_sm hd)
  have hkfg := fg_ker hp₀ (RingHom.FinitePresentation.of_comp_finiteType rL
    hrZ.finitePresentation (.of_finitePresentation hsL.finitePresentation))
  have hgu : α.comp u = v.comp j := RingHom.ext hαu
  have hg : Near w (grad (v.comp j) (α f)) := by
    rw [← hgu,grad_et hu hα]
    unfold u
    rw [grad_eq,← hcrit]
    exact hnear
  have hzα (a) (ha : p a = 0) : w (α a) = 0 :=
    hnear.1 (Ideal.mem_map_of_mem α (show a ∈ RingHom.ker p from ha))
  let β := (v.comp χ).comp α
  have hβ (a) (ha : p a = 0) : w (β a) = 0 :=
    (hconst a 0 (by rw [ha,map_zero,map_zero])).trans (hzα a ha)
  have hβu (a) : β (u a) = v (j a) := by
    change v (χ (α (u a))) = _
    rw [hαu,hχ]
  have hG : grad v (α f - β f) ≤ RingHom.ker w := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨d',D,rfl⟩
    have hD' : Diff (v.comp j) (RingHom.id V) d' := ⟨D.add,D.mul,fun a => D.base _⟩
    rw [D.sub,show d' (β f) = 0 from D.base _,sub_zero]
    exact hg.1 (Ideal.subset_span ⟨_,hD',rfl⟩)
  obtain ⟨n,a,b,hD⟩ := hD
  choose a' ha using fun i => hp (z (C (a i)))
  have : Algebra.Smooth R A := Algebra.Smooth.comp R U A
  have hquiet : Quiet (v.comp rL) w (α f - β f) := by
    refine ambient_diff p f a' (fun i => u (b i)) ?_ w (v.comp rL) α β ?_ ?_ hzα hβ ?_ ?_
    · intro D; simp only [ha]; exact hD D
    · intro a; rw [IsScalarTower.algebraMap_apply R U A]; exact hαu _
    · intro a; rw [IsScalarTower.algebraMap_apply R U A]; exact hβu _
    · intro i; exact (hconst _ _ (ha i)).symm
    · intro i; exact (hαu _).trans (hβu _).symm
  obtain ⟨c,hc'⟩ := sqrem h2L rL p₀ v w hp₀ hrZ hw (α ∘ t) hv hn (α f-β f)
    (by rw [map_sub,hzα _ hf,hβ _ hf,sub_self]) hG hquiet
  refine Target.pull u (x.comp p) f H _ e (v.comp j) (y.comp w) α hα hαu hyα ?_
  rw [← hth]
  exact close_reduced cor h2V hj hv p₀ χ w y hχ hk hχt hn hxy (α f) hg c hc' hkfg (0:Fin (r+1))

end Cut62
end

section
namespace Cut62.Taylor
open MvPolynomial

variable {U A B ι : Type} [CommRing U] [CommRing A] [CommRing B] [Fintype ι]

theorem cut (w : A →+* B) (s : ι → B) (p : B →+* A)
    (he : (eval₂Hom w s).Etale) (hp : ∀ a, p (w a) = a) (hz : ∀ i, p (s i) = 0) :
    ∃ d : B, p d = 1 ∧ ∀ b, p b = 0 → d*b ∈ sliceIdeal s := by
  obtain ⟨v,hv⟩ := sl_lift s p hz
  have hv' (a : A) : v (((sl s).comp w) a) = a := (hv _).trans (hp a)
  obtain ⟨z,hz',hk⟩ := etker_one ((sl s).comp w) v (RingHom.id A) (sl_et_free w s he)
    (RingHom.Etale.of_bijective Function.bijective_id) hv'
    (fun a => ⟨_,hv' a⟩)
  obtain ⟨d,hd⟩ := Ideal.Quotient.mk_surjective z
  change sl s d = z at hd
  refine ⟨d, (hv d).symm.trans ((congrArg v hd).trans hz'), ?_⟩
  intro b hb
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change sl s (d*b) = 0
  rw [map_mul,hd]
  exact hk _ ((hv b).trans hb)

theorem localize (w : A →+* B) (s : ι → B) (p : B →+* A)
    (he : (eval₂Hom w s).Etale) (hp : ∀ a, p (w a) = a) (hz : ∀ i, p (s i) = 0) :
    ∃ (W : Type) (_ : CommRing W) (g : B →+* W) (r : W →+* A),
      (eval₂Hom (g.comp w) (fun i => g (s i))).Etale ∧ (∀ b, r (g b) = p b) ∧
      ∀ z, r z = 0 → ∃ c : ι → W, ∑ i, c i * g (s i) = z := by
  obtain ⟨d,hd,hk⟩ := cut w s p he hp hz
  let W := Localization.Away d
  let g := algebraMap B W
  have hd' : IsUnit (p d) := by rw [hd]; exact isUnit_one
  let r : W →+* A := IsLocalization.Away.lift d hd'
  have hr (b : B) : r (g b) = p b := IsLocalization.Away.lift_eq d hd' b
  have hg : g.Etale := RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway d)
  have he' : g.comp (eval₂Hom w s) = eval₂Hom (g.comp w) (fun i => g (s i)) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  refine ⟨W, inferInstance, g, r, he' ▸ et_comp he hg, hr, ?_⟩
  let q := sl (fun i => g (s i))
  have hq : q.comp ((g.comp w).comp r) = q := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro b
    change q (g (w (r (g b)))) = q (g b)
    rw [hr]
    have hm := hk (w (p b) - b) (by rw [map_sub, hp, sub_self])
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    have hdg : IsUnit (q (g d)) := (IsLocalization.Away.algebraMap_isUnit d (S := W)).map q
    apply sub_eq_zero.mp
    apply hdg.mul_left_cancel
    rw [mul_zero, ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← hc, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul, map_mul, show q (g (s i)) = 0 from sl_kill (fun i => g (s i)) i, mul_zero]
  intro z hzr
  apply Ideal.mem_span_range_iff_exists_fun.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q z = 0
  exact (RingHom.congr_fun hq z).symm.trans (by simp [hzr])

theorem chart (u : U →+* A) (t : ι → A) (hu : (eval₂Hom u t).Etale) :
    ∃ (W : Type) (_ : CommRing W) (w w' : A →+* W) (s : ι → W) (p : W →+* A),
      (eval₂Hom w s).Etale ∧ (∀ a, p (w a) = a) ∧ (∀ a, p (w' a) = a) ∧
      (∀ i, p (s i) = 0) ∧ (∀ r, w' (u r) = w (u r)) ∧
      (∀ i, w' (t i) = w (t i) + s i) ∧ ∀ z, p z = 0 → ∃ c : ι → W, ∑ i, c i * s i = z := by
  let f : MvPolynomial ι U →+* MvPolynomial ι A :=
    eval₂Hom (C.comp u) (fun i => C (t i) + X i)
  let z : MvPolynomial ι A →+* A := constantCoeff
  have hzf : z.comp f = eval₂Hom u t := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [z,f]
  obtain ⟨B,hB,l,v,h⟩ := pushout f (eval₂Hom u t)
  obtain ⟨p,⟨hp,hv⟩,_⟩ := h.2 A z (RingHom.id A) (RingHom.congr_fun hzf)
  let w : A →+* B := l.comp C
  let s := fun i => l (X i)
  have he : (eval₂Hom w s).Etale := by
    rw [show eval₂Hom w s = l by
      apply MvPolynomial.ringHom_ext <;> intro i <;> simp [w,s]]
    exact push_et _ _ _ _ h hu
  have hpw (a : A) : p (w a) = a := (hp (C a)).trans (by simp [z])
  have hps (i : ι) : p (s i) = 0 := (hp (X i)).trans (by simp [z])
  obtain ⟨W,hW,g,r,he',hr,hk⟩ := localize w s p he hpw hps
  refine ⟨W, hW, g.comp w, g.comp v, fun i => g (s i), r, he',
    fun a => (hr _).trans (hpw a), fun a => (hr _).trans (hv a),
    fun i => (hr _).trans (hps i), ?_, ?_, hk⟩
  · intro a
    apply congrArg g
    simpa [f,w] using (h.1 (C a)).symm
  · intro i
    change g (v (t i)) = g (w (t i)) + g (s i)
    rw [← map_add]
    apply congrArg g
    simpa [f,w,s] using (h.1 (X i)).symm

end Cut62.Taylor
end

section
namespace Cut62

open MvPolynomial

namespace Taylor

variable {U A W ι : Type} [CommRing U] [CommRing A] [CommRing W] [Fintype ι] [DecidableEq ι]
variable {w w' : A →+* W} {p : W →+* A} {s : ι → W} {d : ι → W → W}

omit [Fintype ι] in
theorem derivShift {u : U →+* A} {t : ι → A} (hu : (eval₂Hom u t).Etale)
    (hu' : ∀ r, w' (u r) = w (u r)) (ht' : ∀ i, w' (t i) = w (t i) + s i)
    (D : ι → A → A) (hd : ∀ i, Diff u (RingHom.id A) (D i))
    (ht : ∀ i j, D i (t j) = if i = j then 1 else 0)
    (h : ∀ i, Diff w (RingHom.id W) (d i)) (hs : ∀ i j, d i (s j) = if i = j then 1 else 0)
    (i : ι) (a : A) : d i (w' a) = w' (D i a) := by
  have h1 : Diff u w' (fun a => d i (w' a)) := by
    refine ⟨fun a b => by rw [map_add, (h i).add], fun a b => ?_, fun r => ?_⟩
    · rw [map_mul, (h i).mul]; rfl
    · rw [hu']; exact (h i).base _
  have h2 : Diff u w' (fun a => w' (D i a)) := (hd i).post w'
  refine congrFun ((Coord.of_et u t hu).uniq h1 h2 ?_) a
  intro j
  simp [ht', (h i).add, (h i).base, hs, ht, apply_ite w']

theorem derivLin (h : ∀ i, Diff w (RingHom.id W) (d i))
    (hs : ∀ i j, d i (s j) = if i = j then 1 else 0) (i : ι) (c : ι → W) :
    d i (∑ j, c j * s j) = c i + ∑ j, d i (c j) * s j := by
  have hsum (S : Finset ι) : d i (∑ j ∈ S, c j * s j) = ∑ j ∈ S, d i (c j * s j) := by
    induction S using Finset.induction_on with
    | empty => simp [(h i).zero]
    | @insert j S hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, (h i).add, ih]
  rw [hsum]
  simp [(h i).mul, hs, mul_ite, Finset.sum_add_distrib]

theorem atZero (h : ∀ i, Diff w (RingHom.id W) (d i))
    (hs : ∀ i j, d i (s j) = if i = j then 1 else 0)
    (hp : ∀ i, p (s i) = 0) (i : ι) (c : ι → W) :
    p (d i (∑ j, c j * s j)) = p (c i) := by
  rw [derivLin h hs]
  simp [map_sum, hp]

theorem expand {u : U →+* A} {t : ι → A} (hu : (eval₂Hom u t).Etale)
    (hu' : ∀ r, w' (u r) = w (u r)) (ht' : ∀ i, w' (t i) = w (t i) + s i)
    (D : ι → A → A) (hd : ∀ i, Diff u (RingHom.id A) (D i))
    (ht : ∀ i j, D i (t j) = if i = j then 1 else 0)
    (h : ∀ i, Diff w (RingHom.id W) (d i)) (hs : ∀ i j, d i (s j) = if i = j then 1 else 0)
    (hp : ∀ i, p (s i) = 0) (hpw : ∀ a, p (w a) = a) (hpw' : ∀ a, p (w' a) = a)
    (hk : ∀ z, p z = 0 → ∃ c : ι → W, ∑ i, c i * s i = z)
    (F : A) : ∃ H : ι → ι → W,
      w' F = w F + (∑ i, w (D i F)*s i) + ∑ i, (∑ j, H i j*s j)*s i ∧
      ∀ i j, p (H i j) + p (H j i) = D i (D j F) := by
  have hD := derivShift hu hu' ht' D hd ht h hs
  obtain ⟨c, hc⟩ := hk (w' F - w F) (by rw [map_sub, hpw', hpw, sub_self])
  have hc' (i : ι) : p (c i - w (D i F)) = 0 := by
    rw [map_sub, hpw, ← atZero h hs hp i c, hc, (h i).sub, (h i).base, sub_zero, hD, hpw', sub_self]
  choose H hH using fun i => hk _ (hc' i)
  have he : w' F = w F + (∑ i, w (D i F)*s i) + ∑ i, (∑ j, H i j*s j)*s i := by
    rw [add_assoc, ← Finset.sum_add_distrib, add_comm (w F), ← sub_eq_iff_eq_add, ← hc]
    apply Finset.sum_congr rfl
    intro i _
    rw [hH, ← add_mul, add_sub_cancel]
  refine ⟨H, he, ?_⟩
  intro i j
  have he' := congrArg (fun z => p (d i (d j z))) he
  rw [hD, hD, hpw', (h j).add, (h j).add, (h j).base, zero_add, derivLin h hs,
    derivLin h hs, (h i).add, (h i).add, (h i).add, (h i).base, zero_add, map_add,
    map_add, atZero h hs hp, (h j).base, map_zero, zero_add, atZero h hs hp,
    atZero h hs hp, atZero h hs hp] at he'
  exact (add_comm _ _).trans he'.symm




omit [DecidableEq ι] in
theorem symm (s : ι → W) (H : ι → ι → W) (e : W) (he : 2*e = 1) :
    (∑ i, (∑ j, H i j*s j)*s i) = ∑ i, ∑ j, (e*(H i j+H j i))*s i*s j := by
  let R := ∑ i, (∑ j, H i j*s j)*s i
  have hr : (∑ i, ∑ j, H i j * s i * s j) = R := by
    unfold R
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => mul_right_comm _ _ _)
  have hr' : (∑ i, ∑ j, H j i * s i * s j) = R := by
    rw [Finset.sum_comm]
    simp only [R, Finset.sum_mul]
  calc
    _ = e * (R + R) := by rw [← two_mul, ← mul_assoc, mul_comm e, he, one_mul]
    _ = _ := by
      rw [← congrArg₂ (· + ·) hr hr']
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end Taylor

theorem taylor2 {U A k ι : Type} [CommRing U] [CommRing A] [Field k]
    [Fintype ι] [DecidableEq ι] (u : U →+* A) (t : ι → A) (hu : (eval₂Hom u t).Etale)
    (x : A →+* k) (h2 : IsUnit (2:A)) (F : A) (D : ι → A → A)
    (hd : ∀ i, Diff u (RingHom.id A) (D i))
    (ht : ∀ i j, D i (t j) = if i = j then 1 else 0) :
    ∃ (W : Type) (_ : CommRing W) (w w' : A →+* W) (s : ι → W) (y : W →+* k)
      (h : ι → ι → W), (eval₂Hom w s).Etale ∧ (∀ a, y (w a) = x a) ∧
      (∀ a, y (w' a) = x a) ∧ (∀ i, y (s i) = 0) ∧ (∀ r, w' (u r) = w (u r)) ∧
      (∀ i, w' (t i) = w (t i) + s i) ∧
      w' F = w F + (∑ i, w (D i F)*s i) + ∑ i, ∑ j, h i j*s i*s j ∧
      ∀ i j, 2*y (h i j) = x (D i (D j F)) := by
  obtain ⟨W,hW,w,w',s,p,he,hpw,hpw',hp,hu',ht',hk⟩ := Taylor.chart u t hu
  obtain ⟨d,h,hs,_⟩ := (Coord.of_et w s he).frame
  obtain ⟨H,hH,hH'⟩ := Taylor.expand hu hu' ht' D hd ht h hs hp hpw hpw' hk F
  have hu2 : IsUnit (2:W) := by simpa only [map_ofNat] using h2.map w
  obtain ⟨e, he2⟩ := isUnit_iff_exists_inv.mp hu2
  refine ⟨W,hW,w,w',s,x.comp p,fun i j => e*(H i j + H j i),he,
    fun a => congrArg x (hpw a),fun a => congrArg x (hpw' a),
    fun i => (congrArg x (hp i)).trans (map_zero x),hu',ht',?_,?_⟩
  · rw [hH, Taylor.symm s H e he2]
  · intro i j
    have hhalf : 2 * (x.comp p) e = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg (x.comp p) he2
    rw [map_mul, ← mul_assoc, hhalf, one_mul, RingHom.comp_apply, map_add p, hH']

end Cut62
end

section
namespace Cut62.Correction
open MvPolynomial

variable {U A V W k ι τ : Type} [CommRing U] [CommRing A] [CommRing V] [CommRing W] [Field k]

lemma sm {u : U →+* A} {t : ι → A} [Finite ι] (hu : (eval₂Hom u t).Etale) : u.Smooth := by
  have h := (mv_sm U ι).comp (et_sm hu)
  rwa [show (eval₂Hom u t).comp C = u from RingHom.ext (eval₂Hom_C _ _)] at h

lemma cancel (f : U →+* A) (g : A →+* V) (hf : f.Etale) (hfg : (g.comp f).Etale) :
    g.Etale := by
  let : Algebra U A := f.toAlgebra
  let : Algebra U V := (g.comp f).toAlgebra
  let : Algebra A V := g.toAlgebra
  have : IsScalarTower U A V := .of_algebraMap_eq' rfl
  have : Algebra.Etale U A := hf
  have : Algebra.Etale U V := hfg
  exact Algebra.Etale.of_restrictScalars U A V

lemma two_open {u : U →+* V} {a : ι → V} [Fintype ι]
    (h : Coord u a) (x : V →+* k) (r r' : ι → V)
    (h1 : Kills u x r) (h2 : Kills u x r') :
    ∃ (W : Type) (_ : CommRing W) (q : V →+* W) (y : W →+* k),
      q.Etale ∧ (∀ b, y (q b) = x b) ∧ Coord (q.comp u) (q ∘ r) ∧
        Coord (q.comp u) (q ∘ r') := by
  obtain ⟨l,hl,hlc⟩ := h.change x r h1
  obtain ⟨n,hn,hnc⟩ := h.change x r' h2
  obtain ⟨y,hy⟩ := loc_pt x l hl
  obtain ⟨z,hz⟩ := loc_pt x n hn
  let i := algebraMap V (Localization.Away l)
  let j := algebraMap V (Localization.Away n)
  obtain ⟨W,iW,f,g,hP⟩ := pushout i j
  have hf := push_et _ _ _ _ hP (loc_et n)
  have hg := push_et _ _ _ _ hP.symm (loc_et l)
  obtain ⟨t, ⟨ht,_⟩,_⟩ := hP.2 k y z (RingHom.congr_fun (hy.trans hz.symm))
  refine ⟨W,iW,f.comp i,t,et_comp (loc_et l) hf,
    fun a => (ht _).trans (RingHom.congr_fun hy a), hlc.extEt _ hf, ?_⟩
  rw [show f.comp i = g.comp j from RingHom.ext hP.1]
  exact hnc.extEt _ hg

lemma slice [Finite ι] [Finite τ] (u : U →+* A) (t : ι → A)
    (hu : (eval₂Hom u t).Etale) (v : A →+* V) (r : τ → V)
    (hv : (v.comp u).Smooth)
    (hc : Coord (v.comp u) (Sum.elim (v ∘ t) r)) : ((sl r).comp v).Etale := by
  have he := sl_et_free _ _ (nest hv _ _ hc)
  apply cancel (eval₂Hom u t) _ hu
  have hv' : eval₂Hom (v.comp u) (v ∘ t) = v.comp (eval₂Hom u t) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  rw [hv'] at he
  exact he

lemma double_slice [Fintype ι] [Fintype τ] (u : U →+* A) (t : ι → A)
    (hu : (eval₂Hom u t).Etale) (v v' : A →+* V) (x : V →+* k) (r : τ → V)
    (hv : (v.comp u).Smooth) (hv' : v'.comp u = v.comp u)
    (a : ι ⊕ τ → V) (hc : Coord (v.comp u) a) (hr : ∀ i, x (r i) = 0)
    (h1 : Kills (v.comp u) x (Sum.elim (v ∘ t) r))
    (h2 : Kills (v.comp u) x (Sum.elim (v' ∘ t) r)) :
    ∃ (Y : Type) (_ : CommRing Y) (q : V →+* Y) (y : Y →+* k),
      (q.comp v).Etale ∧ (q.comp v').Etale ∧ (∀ b, y (q b) = x b) ∧ ∀ i, q (r i) = 0 := by
  obtain ⟨W,hW,g,z,hg,hz,hc1,hc2⟩ :=
    two_open hc x (Sum.elim (v ∘ t) r) (Sum.elim (v' ∘ t) r) h1 h2
  obtain ⟨y,hy⟩ := sl_lift (g ∘ r) z (fun i => (hz _).trans (hr i))
  refine ⟨_,inferInstance,(sl (g ∘ r)).comp g,y,?_,?_,
    fun b => (hy _).trans (hz b),fun i => sl_kill (g ∘ r) i⟩
  · apply slice u t hu (g.comp v) _ (hv.comp (et_sm hg))
    rw [show Sum.elim (g.comp v ∘ t) (g ∘ r) = g ∘ Sum.elim (v ∘ t) r by
      funext i; cases i <;> rfl]
    exact hc1
  · apply slice u t hu (g.comp v')
    · rw [RingHom.comp_assoc,hv']
      exact hv.comp (et_sm hg)
    · rw [RingHom.comp_assoc,hv',show Sum.elim (g.comp v' ∘ t) (g ∘ r) =
          g ∘ Sum.elim (v' ∘ t) r by funext i; cases i <;> rfl]
      exact hc2

end Cut62.Correction
end

section
namespace Cut62.Correction
open MvPolynomial

variable {U A V k ι : Type} [CommRing U] [CommRing A] [CommRing V] [Field k]
  [Fintype ι] [DecidableEq ι]

def equations (g s : ι → V) (b h : ι → ι → V) (T : ι × ι → V) :
    ι ⊕ (ι × ι) → V :=
  Sum.elim (fun i => s i - ∑ j, b i j * g j)
    (fun ij => T ij + ∑ r, ∑ l, h r l * b r ij.1 * b l ij.2)

omit [DecidableEq ι] in
lemma at_pt (z : V →+* k) (g s : ι → V) (b h : ι → ι → V) (T : ι × ι → V)
    (P : ι → Prop)
    (hg : ∀ i, z (g i) = 0) (hs : ∀ i, z (s i) = 0) (hT : ∀ i, z (T i) = 0)
    (hb : ∀ i j, P i → z (b i j) = 0)
    (hh : ∀ i j, ¬P i ∨ ¬P j → z (h i j) = 0) :
    ∀ i, z (equations g s b h T i) = 0 := by
  rintro (i | ⟨i,j⟩)
  · simp [equations,hg,hs]
  · simp only [equations,Sum.elim_inr,map_add,map_sum,hT,zero_add]
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro l _
    rw [map_mul,map_mul]
    by_cases hr : P r
    · rw [hb _ _ hr,mul_zero,zero_mul]
    rw [hh _ _ (.inl hr), zero_mul,zero_mul]

theorem jac {u : U →+* A} {t : ι → A} (hu : (eval₂Hom u t).Etale)
    (v : A →+* V) (z : V →+* k) (s : ι → V)
    (b h : ι → ι → V) (T : ι × ι → V)
    (P : ι → Prop) (F : A) (D : ι → A → A)
    (hD : ∀ i, Diff u (RingHom.id A) (D i)) (ht : ∀ i j, D i (t j) = if i = j then 1 else 0)
    (hg : ∀ i, z (v (D i F)) = 0) (hb : ∀ i j, P i → z (b i j) = 0)
    (hh : ∀ i j, ¬P i ∨ ¬P j → z (h i j) = 0)
    (hH : ∀ i j, ¬P i → z (v (D i (D j F))) = 0)
    (hcoord : Coord (v.comp u) (Sum.elim (v ∘ t) (Sum.elim s T)))
    (hdep : ∀ d : V → k, Diff (v.comp u) z d → (∀ i, d (v (t i)) = 0) →
      (∀ i, d (s i) = 0) → ∀ i j, d (h i j) = 0)
    (t' : ι → V) (ht' : ∀ d : V → k, Diff (v.comp u) z d → (∀ i, d (t' i) = 0) →
      ∀ i, d (s i) = 0 → d (v (t i)) = 0) :
    Kills (v.comp u) z (Sum.elim t' (equations (fun i => v (D i F)) s b h T)) := by
  intro d hd h0
  have hdS (i) : d (s i) = ∑ j, z (b i j) * d (v (D j F)) := by
    have h1 : d (s i - ∑ j, b i j * v (D j F)) = 0 := h0 (.inr (.inl i))
    rw [hd.sub, hd.sum, sub_eq_zero] at h1
    simpa only [hd.mul,hg,mul_zero,add_zero] using h1
  have hts := ht' d hd (fun i => h0 (.inl i))
  have htp (i) (hi : P i) : d (v (t i)) = 0 :=
    hts i (by rw [hdS]; exact Finset.sum_eq_zero fun j _ => by rw [hb _ _ hi,zero_mul])
  have hdv (a : A) : d (v a) = ∑ i, z (v (D i a)) * d (v (t i)) := by
    have h1 := hd.pre u v (fun _ => rfl)
    have h2 := Diff.combo (x := z.comp v) hD (fun i => d (v (t i)))
    refine congrFun ((Coord.of_et _ _ hu).uniq h1 h2 ?_) a
    intro j
    simp [ht,ite_mul]
  have hdg (j) : d (v (D j F)) = 0 := by
    rw [hdv]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : P i
    · rw [htp _ hi, mul_zero]
    · rw [hH _ _ hi, zero_mul]
  have hds (i) : d (s i) = 0 := by simp [hdS,hdg]
  have hdt (i) : d (v (t i)) = 0 := hts i (hds i)
  have hdh := hdep d hd hdt hds
  have hdT (i j) : d (T (i,j)) = 0 := by
    have h1 : d (T (i,j) + ∑ r, ∑ l, h r l * b r i * b l j) = 0 := h0 (.inr (.inr (i,j)))
    rw [hd.add, hd.sum] at h1
    suffices hz : ∀ r l, d (h r l * b r i * b l j) = 0 by
      simpa only [hd.sum,hz,Finset.sum_const_zero, add_zero] using h1
    intro r l
    rw [hd.mul, hd.mul, hdh, map_mul]
    by_cases hr : P r
    · by_cases hl : P l
      · simp [hb _ _ hr,hb _ _ hl]
      · simp [hh _ _ (.inr hl)]
    · simp [hh _ _ (.inl hr)]
  apply congrFun (hcoord.uniq hd (diff_zero _ _) ?_)
  rintro (i | i | ⟨i,j⟩)
  · exact hdt i
  · exact hds i
  · exact hdT i j

end Cut62.Correction
end

section
namespace Cut62

theorem corr_alg {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (g s : ι → R) (a b T h : ι → ι → R) (o : ι) (ho : g o = 0)
    (hb : ∀ i j, b i j = if i = o then 0 else a i j + T i j)
    (hs : ∀ i, s i = ∑ j, b i j * g j)
    (hT : ∀ i j, T i j + (∑ k, ∑ l, h k l * b k i * b l j) = 0) :
    (∑ i, ∑ j, a i j * g i * g j) =
      (∑ i, g i * s i) + ∑ i, ∑ j, h i j * s i * s j := by
  let H (i j k l : ι) := h k l * b k i * b l j * g i * g j
  have hswap : (∑ i, ∑ j, ∑ k, ∑ l, H i j k l) =
      ∑ k, ∑ l, ∑ i, ∑ j, H i j k l := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (p q : ι × ι) => H p.1 p.2 q.1 q.2))
  have hquad : (∑ i, ∑ j, h i j * s i * s j) =
      ∑ i, ∑ j, ∑ k, ∑ l, H i j k l := by
    rw [hswap]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [hs k, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs l, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold H
    ring
  rw [hquad, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [H, ← Finset.sum_mul]
  rw [hb]
  by_cases hi : i = o
  · simp [hi,ho]
  · rw [ite_eq_right hi, eq_neg_of_add_eq_zero_left (hT i j)]
    ring

end Cut62
end

section
namespace Cut62

open MvPolynomial Correction

theorem correct {U A k ι : Type} [CommRing U] [CommRing A] [Field k]
    [Fintype ι] [DecidableEq ι] (u : U →+* A) (t : ι → A)
    (hu : (eval₂Hom u t).Etale) (x : A →+* k) (h2 : IsUnit (2:A))
    (F : A) (D : ι → A → A) (hd : ∀ i, Diff u (RingHom.id A) (D i))
    (ht : ∀ i j, D i (t j) = if i=j then 1 else 0)
    (a : ι → ι → A) (o : ι) (P : ι → Prop) (ha : ∀ j, a o j = 0)
    (hc : ∀ i j, P i → x (a i j) = 0)
    (hh : ∀ i j, ¬ P i ∨ ¬ P j → x (D i (D j F)) = 0)
    (hf : ∀ i, x (D i F) = 0) (ho : D o F = 0) :
    ∃ (Y : Type) (_ : CommRing Y) (α β : A →+* Y) (y : Y →+* k),
      α.Etale ∧ β.Etale ∧ (∀ r, α (u r) = β (u r)) ∧
      (∀ b, y (α b) = x b) ∧ (∀ b, y (β b) = x b) ∧ α (t o) = β (t o) ∧
      α (F + ∑ i, ∑ j, a i j * D i F * D j F) = β F := by
  obtain ⟨W,hW,w,w',s,y,h,he,hyw,hyw',hys,hw,ht',hF,hH⟩ := taylor2 u t hu x h2 F D hd ht
  let V := MvPolynomial (ι × ι) W
  let l : W →+* V := C
  let T : ι × ι → V := X
  let z : V →+* k := y.comp constantCoeff
  have hz (r : W) : z (l r) = y r := by simp [z,l,V]
  have hT (i) : z (T i) = 0 := by simp [z,T,V]
  let v := l.comp w
  let v' := l.comp w'
  let S := l ∘ s
  let H (i j) := l (h i j)
  let b (i j) := v (a i j) + if i = o then 0 else T (i,j)
  let G (i) := v (D i F)
  have hV (r) : z (v r) = x r := (hz _).trans (hyw r)
  have hV' (r) : z (v' r) = x r := (hz _).trans (hyw' r)
  have hv' : v'.comp u = v.comp u := RingHom.ext fun r => congrArg l (hw r)
  have hst (i) : v' (t i) = v (t i) + S i :=
    (congrArg l (ht' i)).trans (map_add l _ _)
  have hss (i) : z (S i) = 0 := (hz _).trans (hys i)
  have hg (i) : z (G i) = 0 := (hV _).trans (hf i)
  have hb (i j) (hi : P i) : z (b i j) = 0 := by
    by_cases hio : i = o <;> simp [b,hio,hV,hT,ha,hc _ _ hi]
  have hhh (i j) (hij : ¬ P i ∨ ¬ P j) : z (H i j) = 0 := by
    have hk : IsUnit (2:k) := by simpa only [map_ofNat] using h2.map x
    rw [show z (H i j) = y (h i j) from hz _]
    exact (mul_eq_zero.mp ((hH i j).trans (hh i j hij))).resolve_left hk.ne_zero
  have hl : (eval₂Hom l T).Etale := by
    rw [show eval₂Hom l T = RingHom.id V by
      apply MvPolynomial.ringHom_ext <;> intro i <;> simp [l,T,V]]
    exact RingHom.Etale.of_bijective Function.bijective_id
  have hv : (eval₂Hom v (Sum.elim S T)).Etale :=
    (coord_both he hl).et ((sm he).comp (sm hl))
  have hcoord := coord_both hu hv
  have hdep (d : V → k) (hD : Diff (v.comp u) z d) (hdt : ∀ i, d (v (t i)) = 0)
      (hds : ∀ i, d (S i) = 0) (i j : ι) : d (H i j) = 0 := by
    have hv0 := (Coord.of_et _ _ hu).uniq (hD.pre u v (fun _ => rfl)) (diff_zero _ _) hdt
    have hdw : Diff w (z.comp l) (fun r => d (l r)) := by
      refine ⟨fun r s => by rw [map_add,hD.add],fun r s => ?_,congrFun hv0⟩
      rw [map_mul,hD.mul]; rfl
    exact congrFun ((Coord.of_et _ _ he).uniq hdw (diff_zero _ _) hds) (h i j)
  let r := equations G S b H T
  have hr := at_pt z G S b H T P hg hss hT hb hhh
  have hj := jac hu v z S b H T P F D hd ht hg hb hhh
    (fun i j hi => (hV _).trans (hh i j (.inl hi))) hcoord hdep
  have h1 : Kills (v.comp u) z (Sum.elim (v ∘ t) r) :=
    hj _ (fun _ _ hdt i _ => hdt i)
  have h2' : Kills (v.comp u) z (Sum.elim (v' ∘ t) r) := by
    apply hj
    intro d hD hdt i hds
    have h1' : d (v' (t i)) = 0 := hdt i
    rwa [hst,hD.add,hds,add_zero] at h1'
  obtain ⟨Y,hY,q,Z,hq,hq',hZ,hqr⟩ :=
    double_slice u t hu v v' z r ((sm hu).comp (sm hv)) hv' _ hcoord hr h1 h2'
  have hs (i) : q (S i) = ∑ j, q (b i j) * q (G j) := by
    have hh' : q (S i - ∑ j, b i j * G j) = 0 := hqr (.inl i)
    simpa only [map_sub,map_sum,map_mul,sub_eq_zero] using hh'
  have hqT (i j) : q (T (i,j)) + (∑ k, ∑ l, q (H k l) * q (b k i) * q (b l j)) = 0 := by
    have hh' : q (T (i,j) + ∑ k, ∑ l, H k l * b k i * b l j) = 0 := hqr (.inr (i,j))
    simpa only [map_add,map_sum,map_mul] using hh'
  have hbo (j) : b o j = 0 := by simp [b,ha]
  have hqb (i j) : q (b i j) = if i = o then 0 else q (v (a i j)) + q (T (i,j)) := by
    by_cases hi : i = o
    · subst i; simp [hbo]
    · simp [b,hi]
  have hc' := corr_alg (fun i => q (G i)) (fun i => q (S i))
    (fun i j => q (v (a i j))) (fun i j => q (b i j)) (fun i j => q (T (i,j)))
    (fun i j => q (H i j)) o (by simp [G,ho]) hqb hs hqT
  refine ⟨Y,hY,q.comp v,q.comp v',Z,hq,hq',fun r => congrArg q (RingHom.congr_fun hv' r).symm,
    fun r => (hZ _).trans (hV r),fun r => (hZ _).trans (hV' r),?_,?_⟩
  · change q (v (t o)) = q (v' (t o))
    rw [hst,map_add,hs]
    simp [hbo]
  · have hF' : v' F = v F + (∑ i, G i * S i) + ∑ i, ∑ j, H i j * S i * S j := by
      simpa only [v',v,G,S,H,RingHom.comp_apply,Function.comp_apply,map_add,map_sum,map_mul] using congrArg l hF
    change q (v (F + ∑ i, ∑ j, a i j * D i F * D j F)) = q (v' F)
    rw [hF']
    simp only [map_add,map_sum,map_mul]
    rw [add_assoc (q (v F))]
    exact congrArg (q (v F) + ·) hc'

end Cut62
end
