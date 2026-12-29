import Mathlib

noncomputable section
open Classical Finset
namespace TripleCover

section
variable {R : Type} [CommRing R] {t d : R}

lemma nearby {x : R} (ht : IsNilpotent t) (hd : IsUnit d)
    (hx : t ∣ x - d) : IsUnit x := by
  have hn : IsNilpotent (x-d) := by
    obtain ⟨c,e⟩ := hx
    obtain ⟨n,h⟩ := ht
    exact ⟨n,by rw [e,mul_pow,h,zero_mul]⟩
  simpa using hn.isUnit_add_left_of_commute hd (Commute.all _ _)

lemma step (ht : IsNilpotent t) (hd : IsUnit d) (n : ℕ) :
    ∃ x, t ∣ x-d ∧ t^n ∣ x*(x-d)-t := by
  induction n with
  | zero => exact ⟨d,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih
    have hu := nearby ht hd hx
    obtain ⟨v,hv⟩ := hu.exists_left_inv
    let y := d+t*v
    have yt : y-d = t*v := by unfold y; ring
    have h : (y-d)*x = t := by rw [yt,mul_assoc,hv,mul_one]
    have div : t^n ∣ y-x := by
      rw [← hu.dvd_mul_right]
      convert dvd_neg.mpr he using 1
      linear_combination h
    refine ⟨y,⟨v,yt⟩,?_⟩
    rw [pow_succ]
    convert mul_dvd_mul div (show t ∣ y-d from ⟨v,yt⟩) using 1
    linear_combination h

lemma lift_root (ht : IsNilpotent t) (hd : IsUnit d) :
    ∃! x, t ∣ x-d ∧ x*(x-d)=t := by
  obtain ⟨n,hn⟩ := ht
  obtain ⟨x,hx,he⟩ := step (show IsNilpotent t from ⟨n,hn⟩) hd n
  rw [hn,zero_dvd_iff,sub_eq_zero] at he
  refine ⟨x,⟨hx,he⟩,?_⟩
  rintro y ⟨hy,ey⟩
  have u : IsUnit (x+y-d) := by
    apply nearby (show IsNilpotent t from ⟨n,hn⟩) hd
    convert dvd_add hx hy using 1
    ring
  apply u.mul_right_cancel
  linear_combination ey - he
end

section
variable {R : Type} [CommRing R] {t d : R}

open QuadraticAlgebra

abbrev D (t d : R) := QuadraticAlgebra R t d
abbrev root (t d : R) := (omega : D t d)

theorem root_eq : root t d * (root t d - algebraMap R _ d) = algebraMap R _ t := by
  unfold root
  rw [mul_sub,omega_mul_omega_eq_algebraMap,mul_comm omega,add_sub_cancel_right]

lemma normal (w : D t d) :
    ∃! r : R × R, w = algebraMap R _ r.1 + algebraMap R _ r.2 * root t d := by
  rcases w with ⟨x,y⟩
  refine ⟨(x,y),?_,?_⟩
  · exact (mk_eq_add_smul_omega x y).trans (by rw [Algebra.smul_def])
  rintro ⟨a,b⟩ e
  dsimp only [root] at e
  rw [← Algebra.smul_def, ← mk_eq_add_smul_omega] at e
  exact Prod.ext (congrArg re e.symm) (congrArg im e.symm)

theorem universal {S : Type} [CommRing S] [Algebra R S] {v : S}
    (h : v * (v - algebraMap R S d) = algebraMap R S t) :
    ∃! f : D t d →ₐ[R] S, f (root t d) = v := by
  have e : v*v = t • (1:S) + d • v := by
    rw [mul_sub,mul_comm v (algebraMap _ _ _),sub_eq_iff_eq_add] at h
    rw [Algebra.smul_def,Algebra.smul_def,mul_one,h]
  let f := QuadraticAlgebra.lift (A := S) (a := t) (b := d) ⟨v,e⟩
  have eq : f (root t d) = v :=
    congrArg Subtype.val (QuadraticAlgebra.lift.symm_apply_apply (⟨v,e⟩ : {u : S // u*u=t • 1+d • u}))
  exact ⟨f,eq,fun g hg => algHom_ext (hg.trans eq.symm)⟩

lemma evaluate {x y : R} (f : D t d →ₐ[R] (R × R)) (hf : f (root t d) = (x,y))
    (a b : R) : f (⟨a,b⟩ : D t d) = (a+b*x,a+b*y) := by
  rw [mk_eq_add_smul_omega,map_add,map_smul,f.commutes]
  unfold root at hf
  rw [hf]
  rfl

lemma faithful {x y : R} (f : D t d →ₐ[R] (R × R)) (hf : f (root t d) = (x,y))
    (hn : Function.Injective (fun r => (x-y)*r)) : Function.Injective f := by
  rintro ⟨a,b⟩ ⟨c,e⟩ he
  rw [evaluate f hf,evaluate f hf,Prod.mk.injEq] at he
  have h : b = e := hn (by dsimp; linear_combination he.1 - he.2)
  apply QuadraticAlgebra.ext
  · exact add_right_cancel (b := b*x) (he.1.trans (by rw [h]))
  · exact h
end

section
variable {R : Type} [CommRing R] {t d : R}

lemma special (hn : Function.Injective (fun z : R => d*z)) :
    ∃ f : D 0 d →ₐ[R] (R × R), f (root 0 d) = (d,0) ∧ Function.Injective f ∧
      ∀ x y, (x,y) ∈ Set.range f ↔ d ∣ x-y := by
  obtain ⟨f,hf,_⟩ := universal (t := (0:R)) (d := d) (v := (d,(0:R)))
    (by ext <;> simp [Prod.algebraMap_apply])
  refine ⟨f,hf,faithful f hf (by simpa using hn),fun x y => ?_⟩
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    rw [evaluate f hf,Prod.mk.injEq] at e
    rw [← e.1,← e.2]
    exact ⟨b,by ring⟩
  · rintro ⟨b,hb⟩
    refine ⟨⟨y,b⟩,?_⟩
    rw [evaluate f hf,Prod.mk.injEq]
    exact ⟨by linear_combination -hb,by ring⟩

theorem split_etale (ht : IsNilpotent t) (hd : IsUnit d) :
    ∃! f : D t d ≃ₐ[R] (R × R),
      t ∣ (f (root t d)).1 - d ∧ t ∣ (f (root t d)).2 := by
  obtain ⟨x,⟨hx,he⟩,unique⟩ := lift_root ht hd
  let y := d-x
  have hy : t ∣ y := by simpa [y] using dvd_neg.mpr hx
  have ey : y*(y-d) = t := by unfold y; linear_combination he
  have unit : IsUnit (x-y) := by
    apply nearby ht hd
    rw [sub_right_comm]
    exact dvd_sub hx hy
  obtain ⟨f,hf,_⟩ := universal (t := t) (d := d) (v := (x,y))
    (by exact Prod.ext he ey)
  have inj := faithful f hf (fun _ _ h => unit.mul_left_cancel h)
  have onto : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨v,hv⟩ := unit.exists_left_inv
    let z := (a-b)*v
    have eq : z*(x-y) = a-b := by unfold z; rw [mul_assoc,hv,mul_one]
    refine ⟨⟨b-z*y,z⟩,?_⟩
    rw [evaluate f hf,Prod.mk.injEq]
    exact ⟨by linear_combination eq,by ring⟩
  refine ⟨AlgEquiv.ofBijective f ⟨inj,onto⟩,?_,?_⟩
  · change t ∣ (f _).1 - d ∧ t ∣ (f _).2
    rw [hf]
    exact ⟨hx,hy⟩
  intro g hg
  have eval : g (root t d) * (g (root t d) - algebraMap R _ d) = algebraMap R _ t := by
    rw [← g.commutes,← g.commutes,← map_sub,← map_mul,root_eq]
  have a : (g (root t d)).1 = x := unique _ ⟨hg.1,congrArg Prod.fst eval⟩
  have b : (g (root t d)).2 = y := by
    let v := (g (root t d)).2
    have hv : v*(v-d)=t := congrArg Prod.snd eval
    have e : d-v = x := unique _ ⟨by simpa [v] using dvd_neg.mpr hg.2,
      by linear_combination hv⟩
    change v = d-x
    rw [← e,sub_sub_cancel]
  have h : g.toAlgHom = f := QuadraticAlgebra.algHom_ext
    ((Prod.ext a b).trans hf.symm)
  exact AlgEquiv.ext fun w => DFunLike.congr_fun h w
end

section
variable {R : Type} [CommRing R] {t d : R}

def glue (d e : R) (x : Fin 3 → R) := d ∣ x 0-x 1 ∧ e ∣ x 1-x 2
def sections (d e : R) := Algebra.adjoin R {x | glue d e x}

lemma prod_congr {a b c e : R} (h : d ∣ a-b) (i : d ∣ c-e) : d ∣ a*c-b*e := by
  convert dvd_add (dvd_mul_of_dvd_left h c) (dvd_mul_of_dvd_right i b) using 1
  ring

lemma add_congr {a b c e : R} (h : d ∣ a-b) (i : d ∣ c-e) : d ∣ a+c-(b+e) := by
  convert dvd_add h i using 1
  ring

theorem mem {d e : R} (x) : x ∈ sections d e ↔ glue d e x := by
  refine ⟨fun hx => ?_,fun hx => Algebra.subset_adjoin hx⟩
  unfold sections at hx
  induction hx using Algebra.adjoin_induction with
  | mem _ h => exact h
  | algebraMap r => exact ⟨by change d ∣ r-r; simp, by change e ∣ r-r; simp⟩
  | add x y _ _ hx hy => exact ⟨add_congr hx.1 hy.1,add_congr hx.2 hy.2⟩
  | mul x y _ _ hx hy => exact ⟨prod_congr hx.1 hy.1,prod_congr hx.2 hy.2⟩

theorem coordinates {e : R} (hd : Function.Injective (fun z => d*z))
    (he : Function.Injective (fun z => e*z)) (x : sections d e) :
    ∃! r : R × R × R, x.val = ![r.1+d*r.2.1,r.1,r.1+e*r.2.2] := by
  obtain ⟨⟨a,ha⟩,b,hb⟩ := (mem x.val).mp x.property
  have ex : x.val = ![x.val 1+d*a,x.val 1,x.val 1+e*(-b)] := by
    funext i
    fin_cases i
    · change x.val 0 = _
      simp
      linear_combination ha
    · rfl
    · change x.val 2 = _
      simp
      linear_combination -hb
  refine ⟨(x.val 1,a,-b),ex,?_⟩
  rintro ⟨r,s,t⟩ h
  have e1 : x.val 1 = r := congrFun h 1
  subst r
  exact Prod.ext rfl (Prod.ext (hd (add_left_cancel (congrFun (h.symm.trans ex) 0)))
    (he (add_left_cancel (congrFun (h.symm.trans ex) 2))))

theorem property {d e : R} (T : Type) [CommRing T] (f : Fin 3 → T →+* R)
    (h : ∀ t, glue d e (fun i => f i t)) :
    ∃! g : T →+* sections d e, ∀ t i, (g t).val i = f i t := by
  refine ⟨(RingHom.pi f).codRestrict (sections d e) (fun t => (mem _).mpr (h t)),
    fun _ _ => rfl, ?_⟩
  exact fun g hg => RingHom.ext fun t => Subtype.ext (funext (hg t))
end

section
variable {R : Type} [CommRing R] {t d : R}

variable {e : R} {G : Type} [Group G]

def untwist (a : G) : (G → sections d e) →ₐ[R] (Fin 3 → G → R) :=
  AlgHom.pi fun i => AlgHom.pi fun h =>
    ((Pi.evalAlgHom R (fun _ : Fin 3 => R) i).comp (sections d e).val).comp
      (Pi.evalAlgHom R (fun _ : G => ↥(sections d e)) (if i = 2 then a⁻¹*h else h))

def read (a : G) (z : Fin 3 → G → R) (h : G) := ![z 0 h,z 1 h,z 2 (a*h)]

lemma read_eval (a : G) (f : G → sections d e) (h : G) :
    read a (untwist a f) h = (f h).val := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change (f (a⁻¹*(a*h))).val 2 = (f h).val 2
    rw [inv_mul_cancel_left]

theorem code_inj (a : G) : Function.Injective (untwist (d := d) (e := e) a) :=
  fun _ _ h => funext fun v => Subtype.ext
    ((read_eval _ _ _).symm.trans ((congrArg (fun z => read a z v) h).trans (read_eval _ _ _)))

theorem mem_iff (a : G) (z : Fin 3 → G → R) :
    z ∈ (untwist (d := d) (e := e) a).range ↔
      ∀ h, d ∣ z 0 h-z 1 h ∧ e ∣ z 1 h-z 2 (a*h) := by
  constructor
  · rintro ⟨f,rfl⟩ h
    change glue d e (read a (untwist a f) h)
    rw [read_eval]
    exact (mem _).mp (f h).property
  intro hz
  let f : G → sections d e := fun h => ⟨read a z h,(mem _).mpr (hz h)⟩
  refine ⟨f,?_⟩
  funext i h
  fin_cases i
  · rfl
  · rfl
  · change z 2 (a*(a⁻¹*h)) = z 2 h
    rw [mul_inv_cancel_left]

def frame (a : G) : ↥((untwist (d := d) (e := e) a).range) ≃ₐ[R] (G → ↥(sections d e)) :=
  (AlgEquiv.ofInjective _ (code_inj a)).symm

theorem frame_val (a : G) (z : (untwist (d := d) (e := e) a).range) (h) :
    (frame a z h).val = read a z.val h := by
  have eq : untwist a (frame a z) = z.val :=
    congrArg Subtype.val ((AlgEquiv.ofInjective _ (code_inj a)).apply_symm_apply z)
  exact (read_eval _ _ _).symm.trans (congrArg (fun v => read a v h) eq)
end

end TripleCover
end

open TripleCover

theorem Conjectures.LanglandsBridges.TripleCurvePushoutAndTorsorGluing : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (d e : R),
      let J := Fin 3
      let triples := fun x : J → R => d ∣ x 0 - x 1 ∧ e ∣ x 1 - x 2
      let nz := fun a : R => Function.Injective (fun z : R => a*z)
      (nz d → nz e → IsCoprime d e →
        ∃ A : Subalgebra R (J → R),
          (∀ x, (x ∈ A ↔ triples x)) ∧
          (∀ x : ↥A, ∃! r : R × R × R,
            x.val = ![r.1 + d*r.2.1, r.1, r.1 + e*r.2.2]) ∧
          (∀ (T : Type) [CommRing T] (f : J → (T →+* R)),
            ((∀ t, triples (fun i => f i t)) →
              ∃! g : T →+* ↥A, ∀ t i, (g t).val i = f i t)) ∧
          (∀ (G : Type) [Group G] [Fintype G] (a : G),
            let Y := fun z : J → G → R =>
              ∀ h : G, d ∣ z 0 h - z 1 h ∧ e ∣ z 1 h - z 2 (a*h)
            ∃ B : Subalgebra R (J → G → R),
              (∀ z, (z ∈ B ↔ Y z)) ∧
              (∀ (x : ↥A), (fun i (_ : G) => x.val i) ∈ B) ∧
              ∃ u : ↥B ≃ₐ[R] (G → ↥A),
                (∀ (z : ↥B) (h : G),
                  (u z h).val = ![z.val 0 h, z.val 1 h, z.val 2 (a*h)]) ∧
                (∀ (g : G) (z : ↥B), ∃ w : ↥B,
                  (∀ i h, w.val i h = z.val i (h*g)) ∧
                  (∀ h, u w h = u z (h*g))) ∧
                (∀ (H : Type) [Group H] (b : H) (π : H →* G),
                  (π b = a → ∀ (z : ↥B) (h : H),
                    (u z (π h)).val = ![z.val 0 (π h), z.val 1 (π h),
                      z.val 2 (π (b*h))])))) ∧
      (∀ t : R, (IsNilpotent t →
        ∃ (D : Type) (_ : CommRing D) (_ : Algebra R D) (u : D),
          let i := algebraMap R D
          u*(u-i d) = i t ∧
          (∀ z : D, ∃! r : R × R, z = i r.1 + i r.2 * u) ∧
          (∀ (S : Type) [CommRing S] [Algebra R S] (v : S),
            (v*(v-algebraMap R S d) = algebraMap R S t →
              ∃! f : D →ₐ[R] S, f u = v)) ∧
          (t = 0 → nz d →
            ∃ f : D →ₐ[R] (R × R),
              f u = (d,0) ∧ Function.Injective f ∧
              ∀ x y, ((x,y) ∈ Set.range f ↔ d ∣ x - y)) ∧
          (IsUnit d →
            ∃! f : D ≃ₐ[R] (R × R),
              t ∣ (f u).1 - d ∧ t ∣ (f u).2)))) := by
  intro R _ d e J triples nz
  constructor
  · intro hd he _
    refine ⟨sections d e, fun x => TripleCover.mem x,
      coordinates hd he, fun T _ f hf => property T f hf, ?_⟩
    intro G _ _ a Y
    refine ⟨(untwist (d := d) (e := e) a).range, mem_iff a, ?_, frame a, frame_val a, ?_, ?_⟩
    · intro x
      exact (mem_iff a _).mpr fun _ => (TripleCover.mem _).mp x.property
    · intro g z
      have h := (mem_iff a _).mp z.property
      let v := fun i l => z.val i (l*g)
      have hv : v ∈ (untwist (d := d) (e := e) a).range := by
        apply (mem_iff _ _).mpr
        intro l
        unfold v
        rw [mul_assoc a l g]
        exact h (l*g)
      refine ⟨⟨v,hv⟩,fun _ _ => rfl,?_⟩
      intro l
      apply Subtype.ext
      rw [frame_val,frame_val]
      simp only [TripleCover.read,v,mul_assoc]
    · intro H _ b π hb z l
      rw [frame_val,map_mul,hb]
      rfl
  · intro t ht
    refine ⟨D t d,inferInstance,inferInstance,root t d,root_eq,normal,?_,?_,split_etale ht⟩
    · intro S _ _ v hv
      exact universal hv
    · rintro rfl hd
      exact special hd