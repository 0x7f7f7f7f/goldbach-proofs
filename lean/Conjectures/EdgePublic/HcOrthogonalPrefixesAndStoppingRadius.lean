import Mathlib
open Finset
namespace EH48
noncomputable def p (D : ℕ) (t : ℝ) :=
  let k : ℤ := ⌊(D:ℝ)*t⌋
  ((k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*t-k))/(D:ℝ)^2

variable {D : ℕ}
lemma lower (hd : 0 < D) (t : ℝ) : t^2 ≤ p D t := by
  unfold p
  dsimp only
  apply (le_div_iff₀ (by positivity : 0 < (D:ℝ)^2)).2
  have h := Int.floor_le ((D:ℝ)*t)
  have g := Int.lt_floor_add_one ((D:ℝ)*t)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g.le)]

lemma support (hd : 0 < D) (t : ℝ) (i : ℤ) :
    (i:ℝ)^2+(2*(i:ℝ)+1)*((D:ℝ)*t-i) ≤ p D t * (D:ℝ)^2 := by
  unfold p
  dsimp only
  rw [div_mul_cancel₀ _ (by positivity)]
  let k := ⌊(D:ℝ)*t⌋
  have h : (k:ℝ) ≤ D*t := Int.floor_le _
  have g : (D:ℝ)*t < k+1 := Int.lt_floor_add_one _
  change _ ≤ (k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*t-k)
  rcases lt_trichotomy i k with hi|hi|hi
  · have e : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-i by linarith)
      (show 0 ≤ 2*(D*t)-(k:ℝ)-i-1 by linarith)]
  · rw [hi]
  · have e : (k:ℝ)+1 ≤ i := by exact_mod_cast (show k+1 ≤ i by omega)
    nlinarith [mul_nonneg (show 0 ≤ (i:ℝ)-k by linarith)
      (show 0 ≤ (i:ℝ)+k+1-2*(D*t) by linarith)]

lemma inc (hd : 0 < D) {x y : ℝ} (h : |x| < |y|) : p D x < p D y := by
  let k := ⌊(D:ℝ)*x⌋
  have eq : p D x * (D:ℝ)^2 = (k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*x-k) :=
    div_mul_cancel₀ _ (by positivity)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (D:ℝ))
  rw [eq]
  have a := support hd y k
  have b := support hd y (-k-1)
  push_cast at b
  have d : 0 < (D:ℝ) := by exact_mod_cast hd
  rcases lt_or_ge k 0 with l|l
  · have m : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rcases lt_abs.mp (lt_of_le_of_lt (neg_le_abs x) h) with t|t
    · nlinarith [mul_pos (show 0 < -(2*(k:ℝ)+1) by linarith) (mul_pos d (show 0 < x+y by linarith))]
    · nlinarith [mul_pos (show 0 < -(2*(k:ℝ)+1) by linarith) (mul_pos d (show 0 < x-y by linarith))]
  · have m : 0 ≤ (k:ℝ) := by exact_mod_cast l
    rcases lt_abs.mp (lt_of_le_of_lt (le_abs_self x) h) with t|t
    · nlinarith [mul_pos (show 0 < 2*(k:ℝ)+1 by linarith) (mul_pos d (show 0 < y-x by linarith))]
    · nlinarith [mul_pos (show 0 < 2*(k:ℝ)+1 by linarith) (mul_pos d (show 0 < -y-x by linarith))]

lemma pick {Z : Type} (S : Finset Z) (c h : Z → ℝ) (R : ℝ)
    (hc : ∀ z ∈ S, 0 ≤ c z) (hs : S.sum c = 1)
    (hl : S.sum (fun z => c z*h z) < R) : ∃ z ∈ S, h z < R := by
  by_contra! hn
  apply hl.not_ge
  calc
    R = S.sum (fun z => c z*R) := by rw [← sum_mul, hs, one_mul]
    _ ≤ _ := sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hn z hz) (hc z hz)

lemma descent {r : ℕ} (c f : Fin r → ℝ) (i : Fin r) (t : ℝ)
    (hc : ∀ j, 0 ≤ c j) (ht : 0 < t) (hi : t ≤ c i)
    (hs : (∀ j, 0 ≤ f j) ∨ (∀ j, f j ≤ 0)) :
    let x := ∑ j, c j*f j
    |x-t*f i| ≤ |x| ∧ (f i ≠ 0 → |x-t*f i| < |x|) ∧
    (f i ≤ -1 → x-t*f i ≤ -(c i-t)) := by
  dsimp only
  rcases hs with h|h
  · have a := single_le_sum (f := fun j => c j*f j)
      (fun j _ => mul_nonneg (hc j) (h j)) (mem_univ i)
    have b := mul_le_mul_of_nonneg_right hi (h i)
    have u := mul_nonneg ht.le (h i)
    rw [abs_of_nonneg (sub_nonneg.mpr (b.trans a)), abs_of_nonneg (u.trans (b.trans a))]
    exact ⟨by linarith, fun ne => by linarith [mul_pos ht ((h i).lt_of_ne (Ne.symm ne))],
      fun _ => by linarith [h i]⟩
  · have a := single_le_sum (f := fun j => -(c j*f j))
      (fun j _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hc j) (h j))) (mem_univ i)
    rw [sum_neg_distrib] at a
    have b := mul_le_mul_of_nonpos_right hi (h i)
    have u := mul_nonpos_of_nonneg_of_nonpos ht.le (h i)
    rw [abs_of_nonpos (by linarith : (∑ j, c j*f j)-t*f i ≤ 0),
      abs_of_nonpos (by linarith : (∑ j, c j*f j) ≤ 0)]
    exact ⟨by linarith, fun ne => by linarith [mul_neg_of_pos_of_neg ht ((h i).lt_of_ne ne)],
      fun hh => by linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hi)]⟩

lemma dip (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 1) f)
    (he : f 1 ≤ f 0) (hn : ¬∀ t ∈ Set.Icc (0:ℝ) 1, f t=(1-t)*f 0+t*f 1)
    (d : ℝ) (hd : 0 < d) (hu : d ≤ 1) :
    ∃ t ∈ Set.Icc (0:ℝ) d, f t < f 0 := by
  push Not at hn
  obtain ⟨x,hx,ne⟩ := hn
  have conv : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      f (a*y) ≤ (1-a)*f 0 + a*f y := by
    intro y hy a ha hb
    simpa [smul_eq_mul] using hf.2 (show (0:ℝ) ∈ Set.Icc 0 1 by simp) hy
      (sub_nonneg.mpr hb) ha (by ring)
  have h := conv 1 (by simp) x hx.1 hx.2
  rw [mul_one] at h
  have l : f x < f 0 := by
    linarith [h.lt_of_ne ne, mul_le_mul_of_nonneg_left he hx.1]
  refine ⟨d*x, ⟨mul_nonneg hd.le hx.1, mul_le_of_le_one_right hd.le hx.2⟩, ?_⟩
  linarith [conv x hx d hd.le hu, mul_lt_mul_of_pos_left l hd]

section
variable {H : Type} [Ring H] [StarRing H] (E : ℕ → H)
def pref : ℕ → H
  | 0 => 0
  | n+1 => pref n + (E n - E n * pref n)

omit [StarRing H] in
lemma kill (T : H) (j : ℕ) (h : ∀ i < j, T * E i = 0) : T * pref E j = 0 := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    rw [pref, mul_add, mul_sub, ← mul_assoc, h j (by omega),
      ih (fun i hi => h i (by omega))]
    simp

set_option maxHeartbeats 3000000 in
lemma prefFacts (he : ∀ j, E j*E j=E j ∧ star (E j)=E j)
    (ha : ∀ i j, i < j → E j*E i=E i*E j ∨
      ∃ l < j, E l*E j=E j*E l ∧ E j*E l*E i=E j*E i) :
    let P := pref E
    ∀ j, P j*P j=P j ∧ star (P j)=P j ∧
      (∀ i < j, P j*E i=E i ∧ E i*P j=E i) ∧ P j*E j=E j*P j := by
  intro P j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have base : P j*P j=P j ∧ star (P j)=P j ∧
        (∀ i < j, P j*E i=E i ∧ E i*P j=E i) := by
      cases j with
      | zero => simp [P,pref]
      | succ k =>
        obtain ⟨idp,sp,absorb,comm⟩ := ih k (by omega)
        obtain ⟨ide,se⟩ := he k
        have step : P (k+1) = P k + (E k - E k * P k) := by rw [show P = pref E from rfl, pref]
        rw [step]
        have reg : E k * P k * E k = E k * P k := by
          rw [mul_assoc,comm,← mul_assoc,ide]
        have left : ∀ i < k+1, (P k + (E k - E k * P k))*E i=E i := by
          intro i hi
          rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|l
          · rw [add_mul,sub_mul,ide,reg,comm]; abel
          · rw [add_mul,sub_mul,mul_assoc,(absorb i l).1]; abel
        have st : star (P k + (E k - E k * P k)) = P k + (E k - E k * P k) := by
          rw [star_add,star_sub,star_mul,sp,se,comm]
        refine ⟨?_,st,fun i hi => ⟨left i hi, ?_⟩⟩
        · have pp : (P k + (E k - E k * P k))*P k=P k := by
            rw [add_mul,sub_mul,mul_assoc,idp]; abel
          rw [mul_add,pp,mul_sub,← mul_assoc,left k (by omega)]
        · simpa only [star_mul,st,(he i).2] using congrArg star (left i hi)
    obtain ⟨idp,sp,absorb⟩ := base
    refine ⟨idp,sp,absorb,?_⟩
    have z : (E j-P j*E j)*P j=0 := by
      apply kill E
      intro i hi
      rw [sub_mul,mul_assoc,sub_eq_zero]
      rcases ha i j hi with c|⟨l,hl,c,h⟩
      · rw [c,← mul_assoc,(absorb i hi).1]
      · rw [← h,← c,← mul_assoc,← mul_assoc,(absorb l hl).1]
    rw [sub_mul,sub_eq_zero] at z
    have u := congrArg star z
    rw [star_mul,star_mul,star_mul,sp,(he j).2,← mul_assoc] at u
    exact u.trans z.symm
end

set_option maxHeartbeats 6000000 in
theorem limitPart : ∀ (H R A W Z B G : Type) [Ring H] [Ring R] [CommRing A]
      [AddCommGroup W] [Module A W] [Group G] [MulAction G Z]
      (f : H →+* R) (act : R →+* Module.End A W)
      (u : G →* (Module.End A W)ˣ) (e : Z → H) (ab : B → H)
      (en : ℕ → Z) (P : ℕ → H),
    Function.Surjective en → P 0=0 →
    (∀ n, P (n+1)=P n+e (en n)-e (en n)*P n) →
    (∀ i j, P i*P j=P (min i j)) →
    (∀ i j, i<j → P j*e (en i)=e (en i) ∧ e (en i)*P j=e (en i)) →
    (∀ b, ∃ N : ℕ, ∀ n, N≤n → P n*ab b=P N*ab b) →
    (∀ w : W, ∃ b : B, act (f (ab b)) w=w) →
    (∀ g z, act (f (e (g • z)))=
      (u g:Module.End A W)*act (f (e z))*(↑(u g)⁻¹:Module.End A W)) →
    ∃ Q : Module.End A W,
      Q*Q=Q ∧ (∀ w, ∃ N : ℕ, ∀ n, N≤n → act (f (P n)) w=Q w) ∧
      LinearMap.range Q=⨆ z, LinearMap.range (act (f (e z))) ∧
      LinearMap.ker Q=⨅ z, LinearMap.ker (act (f (e z))) ∧
      (∀ g, Q*(u g:Module.End A W)=(u g:Module.End A W)*Q) ∧
      (∀ T : Module.End A W,
        (∀ z, T*act (f (e z))=act (f (e z))*T) → T*Q=Q*T) ∧
      IsCompl (LinearMap.range Q) (LinearMap.ker Q) := by
  classical
  intro H R A W Z B G _ _ _ _ _ _ _ f act u e ab en P onto p0 step meet absor stable loc cov
  let L := act.comp f
  let M := fun n => L (P n)
  let E := fun z => L (e z)
  have ev : ∀ w : W, ∃ y : W, ∃ N : ℕ, ∀ n ≥ N, M n w = y := by
    intro w
    obtain ⟨b,hb⟩ := loc w
    obtain ⟨N,hN⟩ := stable b
    refine ⟨M N w,N,fun n hn => ?_⟩
    change L (ab b) w = w at hb
    have h := congrArg (fun x => L x w) (hN n hn)
    simpa only [map_mul,mul_apply_eq_comp,hb] using h
  choose q N hn using ev
  let Q : Module.End A W :=
    { toFun := q
      map_add' := by
        intro x y
        let n := max (N (x+y)) (max (N x) (N y))
        rw [← hn (x+y) n (by unfold n; omega), ← hn x n (by unfold n; omega),
          ← hn y n (by unfold n; omega), map_add]
      map_smul' := by
        intro c x
        let n := max (N (c • x)) (N x)
        rw [← hn (c • x) n (le_max_left _ _), ← hn x n (le_max_right _ _),map_smul]
        rfl }
  have eq : ∀ w n, N w ≤ n → M n w = Q w := hn
  have recM (n : ℕ) : M (n+1)=M n+E (en n)-E (en n)*M n := by
    simp only [M,E,step,map_add,map_sub,map_mul]
  have zero : M 0 = 0 := by simp [M,p0]
  have fix (z : Z) (w : W) : Q (E z w)=E z w ∧ E z (Q w)=E z w := by
    obtain ⟨i,rfl⟩ := onto z
    let n := max (i+1) (max (N w) (N (E (en i) w)))
    obtain ⟨a,b⟩ := absor i n (by unfold n; omega)
    rw [← eq _ n (by unfold n; omega),← eq w n (by unfold n; omega)]
    exact ⟨by change (L (P n) * L (e (en i))) w = _; rw [← map_mul,a],
      by change (L (e (en i)) * L (P n)) w = _; rw [← map_mul,b]⟩
  have killQ (x : W) (h : ∀ z, E z x = 0) : Q x = 0 := by
    have aux (n : ℕ) : M n x = 0 := by
      induction n with
      | zero => rw [zero]; rfl
      | succ n ih => simp [recM,ih,h]
    rw [← eq x (N x) le_rfl,aux]
  have idem : Q*Q=Q := by
    ext x
    have h := killQ (Q x-x) (fun z => by rw [map_sub,(fix z x).2,sub_self])
    rw [map_sub,sub_eq_zero] at h
    exact h
  have ran : LinearMap.range Q=⨆ z, LinearMap.range (E z) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      let S := ⨆ z, LinearMap.range (E z)
      have incE (z : Z) (y : W) : E z y ∈ S :=
        (le_iSup (fun t => LinearMap.range (E t)) z : LinearMap.range (E z) ≤ S) ⟨y,rfl⟩
      have aux (n : ℕ) : M n x ∈ S := by
        induction n with
        | zero => rw [zero]; exact S.zero_mem
        | succ n ih =>
          rw [recM,LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp]
          exact S.sub_mem (S.add_mem ih (incE _ _)) (incE _ _)
      rw [← eq x (N x) le_rfl]
      exact aux _
    · refine iSup_le fun z => ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨_,(fix z x).1⟩
  have ker : LinearMap.ker Q=⨅ z, LinearMap.ker (E z) := by
    ext x
    simp only [LinearMap.mem_ker,Submodule.mem_iInf]
    exact ⟨fun h z => by rw [← (fix z x).2,h,map_zero],killQ x⟩
  have equiv (g : G) : Q*(u g:Module.End A W)=(u g:Module.End A W)*Q := by
    let T : Module.End A W := u g
    have tr (z : Z) (x : W) : E (g • z) (T x) = T (E z x) := by
      have h : E (g • z)*T=T*E z := by
        change act (f (e (g • z))) * (u g : Module.End A W) = _
        rw [cov,mul_assoc,Units.inv_mul,mul_one]
        rfl
      exact DFunLike.congr_fun h x
    ext x
    have h := killQ (T x - T (Q x)) (by
      intro z
      obtain ⟨y,rfl⟩ : ∃ y : Z, g • y = z := ⟨g⁻¹ • z,smul_inv_smul g z⟩
      rw [map_sub,tr,tr,(fix y x).2,sub_self])
    rw [map_sub,sub_eq_zero] at h
    have aux (n : ℕ) : Q (T (M n x)) = T (M n x) := by
      induction n with
      | zero => simp [zero]
      | succ n ih =>
        rw [recM,LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp,
          map_sub,map_add,← tr,← tr,map_sub,map_add,ih,(fix _ _).1,(fix _ _).1]
    have a := aux (N x)
    rw [eq _ _ le_rfl] at a
    exact h.trans a
  refine ⟨Q,idem,fun w => ⟨N w,eq w⟩,ran,ker,equiv,?_,?_⟩
  · intro T ht
    have comm (n : ℕ) : T*M n=M n*T := by
      induction n with
      | zero => simp [zero]
      | succ n ih =>
        have c : T*E (en n)=E (en n)*T := ht _
        rw [recM,mul_sub,sub_mul,mul_add,add_mul,ih,c,← mul_assoc,c,mul_assoc,ih,mul_assoc]
    ext x
    let n := max (N x) (N (T x))
    change T (Q x) = Q (T x)
    rw [← eq x n (le_max_left _ _),← eq (T x) n (le_max_right _ _)]
    exact DFunLike.congr_fun (comm n) x
  · exact LinearMap.IsIdempotentElem.isCompl (show IsIdempotentElem Q from idem)

lemma evenP (hd : 0 < D) (x : ℝ) : p D (-x) = p D x := by
  have aux (t : ℝ) : p D t ≤ p D (-t) := by
    let k := ⌊(D:ℝ)*t⌋
    have h := support hd (-t) (-k-1)
    push_cast at h
    unfold p at *
    dsimp only at *
    apply (div_le_iff₀ (by positivity : 0 < (D:ℝ)^2)).2
    unfold k at h
    linarith
  exact le_antisymm (by simpa using aux (-x)) (aux x)

lemma cut (m b : ℝ) (a : WithTop ℝ) :
    (m : WithTop ℝ) < a + ↑b ↔ ((m-b : ℝ) : WithTop ℝ) < a := by
  rw [← WithTop.add_lt_add_iff_right (WithTop.coe_ne_top (a := b)) (x := (↑(m-b) : WithTop ℝ)) (y := a),
    ← WithTop.coe_add, sub_add_cancel]

end EH48
open EH48
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
theorem Conjectures.EdgePublic.HcOrthogonalPrefixesAndStoppingRadius : (by
  classical
  exact (∀ D : ℕ, 0<D →
    let ph := fun t : ℝ => let k : ℤ := ⌊(D:ℝ)*t⌋
      ((k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*t-k))/(D:ℝ)^2
    (∀ (I Z : Type) [Group I] [TopologicalSpace I] [CompactSpace I]
      [TopologicalSpace Z] [DiscreteTopology Z] [MulAction I Z] [ContinuousSMul I Z]
      (d n : ℕ) (b : Fin n → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (V : Set (Fin d → ℝ)) (a : V → Z) (h : Z → ℝ),
      (∀ x, (∀ i, b i x=0) → x=0) →
      (∀ L : ℝ, Set.Finite {x : V | ∀ j, |x.val j|≤L}) →
      (∀ z, ∃ i : I, ∃ x : V, z=i • a x) →
      (∀ (i : I) (x : V), h (i • a x)=∑ j, ph (b j x.val)) →
      (∀ R : ℝ, ∃ L : ℝ, ∀ x : Fin d → ℝ,
        (∑ j, ph (b j x))≤R → ∀ j, |x j|≤L) ∧
      ∀ R : ℝ, Set.Finite {z | h z≤R}) ∧
    (∀ (F G H Z B : Type) [Field F] [Group G] [Ring H] [StarRing H]
      (v : AddValuation F (WithTop ℝ)) (n d r s : ℕ)
      (mu : Fin n → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin n → ℝ)
      (om : Fin n → ℕ) (m : ℕ)
      (rays : Fin s → Fin r → Fin d → ℚ)
      (V : Set (Fin d → ℝ)) (ap : ℕ → V → Z) (y : ℕ → V)
      (rho : ℕ → G →* (Matrix (Fin n) (Fin n) F)ˣ)
      (J : ℕ → (Fin d → ℝ) → Subgroup G) (K : Z → Subgroup G)
      (U : B → Subgroup G) (ell : B → ℕ) (av : Subgroup G → H)
      (good : Set (Subgroup G)) (en : ℕ → Z) (ht : Z → ℝ),
      let X := Fin d → ℝ
      let be := fun i j (x : X) => mu i x-mu j x
      let hx := fun x => ∑ ij : Fin n × Fin n,
        if om ij.1=om ij.2 then ph (be ij.1 ij.2 x) else 0
      let dir := fun (a : Fin s) (i : Fin r) => fun j => (rays a i j:ℝ)
      let mat := fun k g => (↑(rho k g):Matrix (Fin n) (Fin n) F)
      let w := fun x (M : Matrix (Fin n) (Fin n) F) => Finset.univ.inf
        (fun ij : Fin n × Fin n => if om ij.1=om ij.2 then
          v (M ij.1 ij.2)+((b ij.1-b ij.2+be ij.1 ij.2 x:ℝ):WithTop ℝ) else ⊤)
      let e := fun z => av (K z)
      let ab := fun t => av (U t)
      let HU := fun t => (Finset.univ.sup (fun ac : Fin s × (Fin r → Bool) =>
        ((hx (∑ i, (if ac.2 i then ((ell t:ℝ)-m+1) else 0) • dir ac.1 i):ℝ):WithBot ℝ))).unbotD 0
      0<s → 0< m →
      (∀ t, m<ell t ∧ U t ∈ good ∧ star (ab t)=ab t) →
      (∀ x : X, (∀ i j, om i=om j → be i j x=0) → x=0) →
      (∀ a i, ∃ j k, om j=om k ∧ be j k (dir a i)≠0) →
      (∀ a i j k, om j=om k → ∃ z : ℤ, be j k (dir a i)=z) →
      (∀ a j k, om j=om k → (∀ i, 0≤be j k (dir a i)) ∨ (∀ i, be j k (dir a i)≤0)) →
      (∀ x : X, ∃ a, ∃ c : Fin r → ℝ, (∀ i, 0≤c i) ∧ x=∑ i, c i • dir a i) →
      Function.Surjective en → Monotone (ht ∘ en) →
      (∀ R : ℝ, Set.Finite {z | ht z≤R}) →
      (∀ k z, K (ap k z)=J k z.val ∧ ht (ap k z)=hx z.val) →
      (∀ k, ap k (y k)=en k) →
      (∀ k g i j, om i≠om j → mat k g i j=0) →
      (∀ k x g, g ∈ J k x ↔ (m:WithTop ℝ)<w x (mat k g-1)) →
      (∀ k x, J k x ∈ good) →
      (∀ z, e z*e z=e z ∧ star (e z)=e z) →
      (∀ A ∈ good, ∀ B ∈ good, ∀ C ∈ good,
        (∀ g ∈ A, ∃ b ∈ B, ∃ c ∈ C, g=b*c) → av B*av C=av B*av A*av C) →
      (∀ k t g, ((ell t:ℕ):WithTop ℝ)<w 0 (mat k g-1) → g ∈ U t) →
      (∀ k (q : Fin d → ℚ) x g, g ∈ J k x →
        ∃ u ∈ J k x, ∃ l ∈ J k x, ∃ z ∈ J k x, g=u*l*z ∧
        (∀ i j, mu i (fun t => (q t:ℝ))≤ mu j (fun t => (q t:ℝ)) →
          mat k u i j=if i=j then 1 else 0) ∧
        (∀ i j, mu i (fun t => (q t:ℝ))≠mu j (fun t => (q t:ℝ)) → mat k l i j=0) ∧
        (∀ i j, mu j (fun t => (q t:ℝ))≤ mu i (fun t => (q t:ℝ)) →
          mat k z i j=if i=j then 1 else 0)) →
      (∀ k a i, ∃ del : ℝ, 0<del ∧ del≤1 ∧ ∀ t : ℝ, 0<t → t<del →
        ∃ (S : Finset V) (c : V → ℝ), (∀ z ∈ S, 0≤c z) ∧ S.sum c=1 ∧
          hx ((y k).val-t • dir a i)=S.sum (fun z => c z*hx z.val) ∧
          ∀ z ∈ S, J k z.val ≤ J k ((y k).val-t • dir a i) ∧
            av (J k z.val)*e (en k)=e (en k)*av (J k z.val)) →
      (∀ i j : ℕ, i≤j → e (en j)*e (en i)=e (en i)*e (en j) ∨
        ∃ f : ℝ → ℝ, ConvexOn ℝ (Set.Icc 0 1) f ∧ f 0=ht (en j) ∧ f 1=ht (en i) ∧
          (¬∀ t ∈ Set.Icc (0:ℝ) 1, f t=(1-t)*f 0+t*f 1) ∧
          ∃ (del : ℝ) (S : Finset Z), 0<del ∧ del≤1 ∧
            (∀ z ∈ S, e z*e (en j)=e (en j)*e z ∧
              e (en j)*e z*e (en i)=e (en j)*e (en i)) ∧
            ∀ t ∈ Set.Icc (0:ℝ) del, ∃ c : Z → ℝ,
              (∀ z ∈ S, 0≤c z) ∧ S.sum c=1 ∧ f t=S.sum (fun z => c z*ht z)) →
      (∀ t a (c : Fin r → ℝ), (∀ i, 0≤c i ∧ c i≤(ell t:ℝ)-m+1) →
        hx (∑ i, c i • dir a i)≤HU t) ∧
      ∃ P q : ℕ → H, P 0=0 ∧
        (∀ j, q j=e (en j)-e (en j)*P j ∧ P (j+1)=P j+q j ∧
          P j*P j=P j ∧ star (P j)=P j ∧ q j*q j=q j ∧ star (q j)=q j ∧
          q j*e (en j)=q j ∧ e (en j)*q j=q j) ∧
        (∀ i j, i≠j → q i*q j=0) ∧
        (∀ i j, i<j → P j*e (en i)=e (en i) ∧ e (en i)*P j=e (en i) ∧ q j*e (en i)=0) ∧
        (∀ i j, P i*P j=P (min i j)) ∧
        (∀ t k, HU t<ht (en k) →
          (∃ z : V, ht (ap k z)<ht (en k) ∧
            ∀ g ∈ J k z.val, ∃ u ∈ J k (y k).val, ∃ v ∈ U t, g=u*v) ∧
          q k*ab t=0 ∧ ab t*q k=0) ∧
        ∀ t, ∃ N : ℕ, ∀ j, N≤j →
          q j*ab t=0 ∧ ab t*q j=0 ∧ P j*ab t=P N*ab t ∧ ab t*P j=ab t*P N) ∧
    ∀ (H R A W Z B G : Type) [Ring H] [Ring R] [CommRing A]
      [AddCommGroup W] [Module A W] [Group G] [MulAction G Z]
      (f : H →+* R) (act : R →+* Module.End A W)
      (u : G →* (Module.End A W)ˣ) (e : Z → H) (ab : B → H)
      (en : ℕ → Z) (P : ℕ → H),
    Function.Surjective en → P 0=0 →
    (∀ n, P (n+1)=P n+e (en n)-e (en n)*P n) →
    (∀ i j, P i*P j=P (min i j)) →
    (∀ i j, i<j → P j*e (en i)=e (en i) ∧ e (en i)*P j=e (en i)) →
    (∀ b, ∃ N : ℕ, ∀ n, N≤n → P n*ab b=P N*ab b) →
    (∀ w : W, ∃ b : B, act (f (ab b)) w=w) →
    (∀ g z, act (f (e (g • z)))=
      (u g:Module.End A W)*act (f (e z))*(↑(u g)⁻¹:Module.End A W)) →
    ∃ Q : Module.End A W,
      Q*Q=Q ∧ (∀ w, ∃ N : ℕ, ∀ n, N≤n → act (f (P n)) w=Q w) ∧
      LinearMap.range Q=⨆ z, LinearMap.range (act (f (e z))) ∧
      LinearMap.ker Q=⨅ z, LinearMap.ker (act (f (e z))) ∧
      (∀ g, Q*(u g:Module.End A W)=(u g:Module.End A W)*Q) ∧
      (∀ T : Module.End A W,
        (∀ z, T*act (f (e z))=act (f (e z))*T) → T*Q=Q*T) ∧
      IsCompl (LinearMap.range Q) (LinearMap.ker Q))) := by
  classical
  intro D hd ph
  have hp : ph = p D := rfl
  refine ⟨?_,?_,limitPart⟩
  · intro I Z _ _ _ _ _ _ _ d n b V a h sep fin cover height
    let L : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi b
    have inj : Function.Injective L := by
      intro x y xy
      apply sub_eq_zero.mp
      exact sep _ (fun i => by rw [map_sub,sub_eq_zero]; exact congrFun xy i)
    obtain ⟨T,ht⟩ := LinearMap.exists_leftInverse_of_injective L (LinearMap.ker_eq_bot.mpr inj)
    let C := T.toContinuousLinearMap
    have bound (R : ℝ) : ∃ B : ℝ, ∀ x : Fin d → ℝ,
        (∑ j, ph (b j x)) ≤ R → ∀ j, |x j| ≤ B := by
      refine ⟨‖C‖ * (|R|+1), ?_⟩
      intro x hx j
      have u : ‖L x‖ ≤ |R|+1 := by
        apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ |R|+1)).2
        intro i
        change ‖b i x‖ ≤ _
        rw [Real.norm_eq_abs]
        have a : (b i x)^2 ≤ R := (lower hd _).trans
          ((single_le_sum (f := fun j => ph (b j x))
            (fun j _ => (sq_nonneg _).trans (lower hd _)) (mem_univ i)).trans hx)
        nlinarith [le_abs_self R,sq_abs (b i x),sq_nonneg (|b i x|-1),abs_nonneg R]
      have g := (C.le_opNorm (L x)).trans (mul_le_mul_of_nonneg_left u (norm_nonneg _))
      have tx : C (L x) = x := by
        change (T.comp L) x = x
        rw [ht]; rfl
      rw [tx] at g
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x j).trans g
    refine ⟨bound,fun R => ?_⟩
    obtain ⟨B,hB⟩ := bound R
    have orbit (x : V) : (Set.range fun i : I => i • a x).Finite :=
      (isCompact_range (continuous_id.smul (continuous_const (y := a x)))).finite_of_discrete
    apply ((fin B).biUnion (fun x _ => orbit x)).subset
    intro z hz
    obtain ⟨i,x,rfl⟩ := cover z
    change h (i • a x) ≤ R at hz
    rw [height] at hz
    exact Set.mem_iUnion₂.mpr ⟨x,hB _ hz,i,rfl⟩
  · intro F G H Z B _ _ _ _ v n d r s mu b om m rays V ap y rho J K U ell av good en ht
    intro X be hx dir mat w e ab HU hs hm hu sep vis integral signs cones onto mono finite chart center
    intro block member gj idem haar deep tri face pair
    have cent (k : ℕ) : K (en k)=J k (y k).val ∧ ht (en k)=hx (y k).val := by
      simpa only [center] using chart k (y k)
    have evalBe (a : Fin s) (c : Fin r → ℝ) (i j : Fin n) :
        be i j (∑ l, c l • dir a l) = ∑ l, c l * be i j (dir a l) := by
      simp [be,map_sum,map_smul,smul_eq_mul,mul_sub,sum_sub_distrib]
    have box (t : B) (a : Fin s) (c : Fin r → ℝ)
        (hc : ∀ i, 0 ≤ c i ∧ c i ≤ (ell t:ℝ)-m+1) :
        hx (∑ i, c i • dir a i) ≤ HU t := by
      let L : ℝ := (ell t:ℝ)-m+1
      have up : hx (∑ i, c i • dir a i) ≤ hx (∑ i : Fin r, L • dir a i) := by
        apply sum_le_sum
        intro ij _
        split
        · rename_i eq
          rw [evalBe,evalBe]
          have aux : |∑ l, c l * be ij.1 ij.2 (dir a l)| ≤
              |∑ l, L * be ij.1 ij.2 (dir a l)| := by
            rcases signs a _ _ eq with h|h
            · rw [abs_of_nonneg (sum_nonneg fun i _ => mul_nonneg (hc i).1 (h i))]
              exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i).2 (h i))).trans
                (le_abs_self _)
            · rw [abs_of_nonpos (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc i).1 (h i))]
              exact (neg_le_neg (sum_le_sum (fun i _ =>
                mul_le_mul_of_nonpos_right (hc i).2 (h i)))).trans (neg_le_abs _)
          rcases aux.eq_or_lt with he|hl
          · rcases abs_eq_abs.mp he with h|h
            · rw [h]
            · rw [h, hp, evenP hd]
          · exact (inc hd hl).le
        · exact le_rfl
      apply up.trans
      let val := fun ac : Fin s × (Fin r → Bool) =>
        ((hx (∑ i, (if ac.2 i then L else 0) • dir ac.1 i):ℝ):WithBot ℝ)
      have le : (↑(hx (∑ i : Fin r, L • dir a i)) : WithBot ℝ) ≤ univ.sup val := by
        simpa only [val,ite_true] using (le_sup (f := val) (mem_univ (a,fun _ => true)))
      change _ ≤ (univ.sup val).unbotD 0
      generalize univ.sup val = u at le ⊢
      cases u with
      | bot => simp at le
      | coe x => exact WithBot.coe_le_coe.mp le
    refine ⟨box,?_⟩
    have prec (x : X) (M : Matrix (Fin n) (Fin n) F) (l : ℕ) :
        (l:WithTop ℝ) < w x M ↔ ∀ i j, om i = om j →
        ((l-(b i-b j+be i j x):ℝ):WithTop ℝ) < v (M i j) := by
      change ((l:ℝ):WithTop ℝ) < w x M ↔ _
      unfold w
      rw [Finset.lt_inf_iff (WithTop.coe_lt_top _)]
      simp only [mem_univ,forall_const,Prod.forall]
      constructor
      · intro h i j eq
        have a := h i j
        rw [if_pos eq] at a
        exact (cut _ _ _).mp a
      · intro h i j
        split
        · exact (cut _ _ _).mpr (h i j (by assumption))
        · exact WithTop.coe_lt_top _
    have low (t : B) (k : ℕ) (high : HU t < ht (en k)) :
        ∃ z : V, ht (ap k z)<ht (en k) ∧
          ∀ g ∈ J k z.val, ∃ u ∈ J k (y k).val, ∃ v ∈ U t, g=u*v := by
      rw [(cent k).2] at high ⊢
      obtain ⟨a,c,hc,repr⟩ := cones (y k).val
      obtain ⟨i,hi⟩ : ∃ i, (ell t:ℝ)-m+1 < c i := by
        by_contra! h
        exact high.not_ge (repr.symm ▸ box t a c (fun i => ⟨hc i,h i⟩))
      obtain ⟨δ,hδ,h1,fac⟩ := face k a i
      let τ := δ/2
      have pos : 0 < τ := by unfold τ; linarith
      have small : τ < δ := by unfold τ; linarith
      have em : (m:ℝ) < ell t := by exact_mod_cast (hu t).1
      let x := (y k).val - τ • dir a i
      have diff (j l : Fin n) :
          be j l x = be j l (y k).val - τ * be j l (dir a i) := by
        simp [x,be,map_sub,map_smul,smul_eq_mul]; ring
      have desc (j l : Fin n) (eq : om j = om l) :
          |be j l x| ≤ |be j l (y k).val| ∧
          (be j l (dir a i) ≠ 0 → |be j l x| < |be j l (y k).val|) ∧
          (be j l (dir a i) ≤ -1 → be j l x ≤ -(c i-τ)) := by
        rw [diff,repr,evalBe]
        exact descent c (fun u => be j l (dir a u)) i τ hc pos (by linarith) (signs a j l eq)
      have drop : hx x < hx (y k).val := by
        apply sum_lt_sum
        · intro jl _
          split
          · rename_i eq
            rcases (desc _ _ eq).1.eq_or_lt with he|hl
            · rcases abs_eq_abs.mp he with h|h
              · rw [h]
              · rw [h,hp,evenP hd]
            · exact (inc hd hl).le
          · exact le_rfl
        · obtain ⟨j,l,eq,ne⟩ := vis a i
          refine ⟨(j,l),mem_univ _,?_⟩
          simp only [if_pos eq]
          exact inc hd ((desc j l eq).2.1 ne)
      obtain ⟨S,C,nn,one,avg,sub⟩ := fac τ pos small
      obtain ⟨z,hz,lt⟩ := pick S C (fun z => hx z.val) _ nn one (avg.symm.trans_lt drop)
      refine ⟨z, (chart k z).2.trans_lt lt, ?_⟩
      intro g hg
      obtain ⟨u,uh,l,lh,z',zh,mul,up,mid,down⟩ := tri k (rays a i) x g ((sub z hz).1 hg)
      have move (g : G) (hg : g ∈ J k x)
          (support : ∀ j l, be j l (dir a i) < 0 → mat k g j l = if j=l then 1 else 0) :
          g ∈ J k (y k).val := by
        rw [member,prec] at hg ⊢
        intro j l eq
        rcases lt_or_ge (be j l (dir a i)) 0 with h|h
        · rw [Matrix.sub_apply,support j l h,Matrix.one_apply,sub_self,v.map_zero]
          exact WithTop.coe_lt_top _
        · apply lt_of_le_of_lt _ (hg j l eq)
          rw [WithTop.coe_le_coe,diff]
          linarith [mul_nonneg pos.le h]
      have u0 := move u uh (by
        intro j l h
        exact up j l (sub_nonpos.mp h.le))
      have l0 := move l lh (by
        intro j l h
        have ne := (sub_neg.mp h).ne
        rw [mid j l ne,if_neg (show j ≠ l from fun e => ne (by rw [e]))])
      refine ⟨u*l,(J k _).mul_mem u0 l0,z',deep k t z' ?_,mul⟩
      rw [member,prec] at zh
      rw [prec]
      intro j l eq
      rcases le_or_gt 0 (be j l (dir a i)) with h|h
      · rw [Matrix.sub_apply,down j l (sub_nonneg.mp h),Matrix.one_apply,sub_self,v.map_zero]
        exact WithTop.coe_lt_top _
      · obtain ⟨q,hq⟩ := integral a i j l eq
        have nz : q < 0 := by exact_mod_cast (hq ▸ h : (q:ℝ) < 0)
        have neg : be j l (dir a i) ≤ -1 := by
          rw [hq]; exact_mod_cast (show q ≤ -1 by omega)
        apply lt_of_le_of_lt _ (zh j l eq)
        rw [WithTop.coe_le_coe,show be j l 0 = 0 by simp [be]]
        linarith [(desc j l eq).2.2 neg]
    let E := fun j => e (en j)
    let P := pref E
    let q := fun j => E j-E j*P j
    have earlier (z : Z) (j : ℕ) (hz : ht z < ht (en j)) : ∃ i < j, en i=z := by
      obtain ⟨i,rfl⟩ := onto z
      exact ⟨i,lt_of_not_ge fun h => hz.not_ge (mono h),rfl⟩
    have facts := prefFacts E (fun j => idem (en j)) (by
      intro i j hij
      rcases pair i j hij.le with c|⟨f,hf,h0,h1,ne,δ,S,hd',hu',all,avg⟩
      · exact Or.inl c
      right
      obtain ⟨t,ht',lt⟩ := dip f hf (by rw [h0,h1]; exact mono hij.le) ne δ hd' hu'
      obtain ⟨C,nn,one,h⟩ := avg t ht'
      obtain ⟨z,hz,l⟩ := pick S C ht (ht (en j)) nn one (h.symm.trans_lt (lt.trans_eq h0))
      obtain ⟨k,hk,rfl⟩ := earlier z j l
      exact ⟨k,hk,all _ hz⟩)
    have step (j : ℕ) : P (j+1)=P j+q j := by simp only [P,q,pref]
    have props (j : ℕ) : q j*q j=q j ∧ star (q j)=q j ∧ q j*E j=q j ∧ E j*q j=q j := by
      obtain ⟨ip,sp,_,comm⟩ := facts j
      change P j * E j = E j * P j at comm
      change P j * P j = P j at ip
      change star (P j) = P j at sp
      have ie : E j*E j=E j := (idem _).1
      have se : star (E j)=E j := (idem _).2
      have a : q j*E j=q j := by
        unfold q
        rw [sub_mul,mul_assoc,comm,← mul_assoc,ie]
      have b : q j*P j=0 := by unfold q; rw [sub_mul,mul_assoc,ip,sub_self]
      refine ⟨?_,?_,a,?_⟩
      · conv_lhs => rhs; unfold q
        rw [mul_sub,← mul_assoc,a,b,sub_zero]
      · unfold q; rw [star_sub,star_mul,sp,se,comm]
      · unfold q; rw [mul_sub,← mul_assoc,ie]
    have killE (i j : ℕ) (lt : i < j) : q j*E i=0 := by
      have h : P j*E i=E i := ((facts j).2.2.1 i lt).1
      unfold q; rw [sub_mul,mul_assoc,h,sub_self]
    have orth (i j : ℕ) (lt : i < j) : q j*q i=0 := by
      conv_lhs => rhs; unfold q
      rw [mul_sub,← mul_assoc,killE i j lt,zero_mul,sub_zero]
    have meet (i j : ℕ) (le : i ≤ j) : P j*P i=P i := by
      have k : (1-P j)*P i=0 := by
        apply kill E
        intro l hl
        have a : P j*E l=E l := ((facts j).2.2.1 l (hl.trans_le le)).1
        rw [sub_mul,one_mul,a,sub_self]
      rwa [sub_mul,one_mul,sub_eq_zero,eq_comm] at k
    have stop (t : B) (k : ℕ) (high : HU t < ht (en k)) :
        q k*ab t=0 ∧ ab t*q k=0 := by
      obtain ⟨z,hz,incz⟩ := low t k high
      obtain ⟨i,hi,ei⟩ := earlier _ _ hz
      have avh : E k*ab t=E k*e (ap k z)*ab t := by
        unfold E e ab
        rw [(cent k).1,(chart k z).1]
        exact haar _ (gj _ _) _ (gj _ _) _ (hu t).2.1 incz
      have a : q k*ab t=0 := by
        rw [← ei] at avh
        calc
          _ = q k*(E k*ab t) := by rw [← mul_assoc,(props k).2.2.1]
          _ = q k*(E k*E i*ab t) := congrArg (q k * ·) avh
          _ = 0 := by rw [← mul_assoc,← mul_assoc,(props k).2.2.1,killE i k hi,zero_mul]
      exact ⟨a,by simpa only [star_mul,(props k).2.1,(hu t).2.2,star_zero] using congrArg star a⟩
    refine ⟨P,q,by simp [P,pref],?_,?_,?_,?_,fun t k h => ⟨low t k h,stop t k h⟩,?_⟩
    · exact fun j => ⟨rfl,step j,(facts j).1,(facts j).2.1,props j⟩
    · intro i j ne
      rcases lt_or_gt_of_ne ne with l|l
      · simpa only [star_mul,(props i).2.1,(props j).2.1,star_zero] using congrArg star (orth i j l)
      · exact orth j i l
    · intro i j l
      exact ⟨((facts j).2.2.1 i l).1,((facts j).2.2.1 i l).2,killE i j l⟩
    · intro i j
      rcases le_total i j with h|h
      · rw [min_eq_left h]
        have sp (k : ℕ) : star (P k)=P k := (facts k).2.1
        simpa only [star_mul,sp] using congrArg star (meet i j h)
      · rw [min_eq_right h]; exact meet j i h
    · intro t
      choose idx hidx using onto
      obtain ⟨N,hN⟩ := ((finite (HU t)).image idx).bddAbove
      have van (j : ℕ) (hj : N+1 ≤ j) : q j*ab t=0 ∧ ab t*q j=0 := by
        by_cases high : HU t < ht (en j)
        · exact stop t j high
        have a : idx (en j) ≤ N := hN ⟨en j,le_of_not_gt high,rfl⟩
        have g := killE (idx (en j)) j (by omega)
        have b : E (idx (en j))=E j := by unfold E; rw [hidx]
        rw [b,(props j).2.2.1] at g
        simp [g]
      refine ⟨N+1,fun j hj => ⟨(van j hj).1,(van j hj).2,?_⟩⟩
      induction j, hj using Nat.le_induction with
      | base => exact ⟨rfl,rfl⟩
      | succ j hj ih =>
        rw [step,add_mul,mul_add,(van j hj).1,(van j hj).2,add_zero,add_zero]
        exact ih

