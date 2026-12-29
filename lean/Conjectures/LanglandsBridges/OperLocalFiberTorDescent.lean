import Mathlib

namespace OperResolution

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
  {N : Type*} [AddCommGroup N] [Module A N]

def block (J : Ideal A) (P : Type*) [AddCommGroup P] [Module A P] : Submodule A P :=
  Submodule.span A {x : P | ∃ (a : A) (v : P), a ∈ J ∧ x = a • v}

lemma sm {J : Ideal A} {a : A} (h : a ∈ J) (x : M) : a • x ∈ block J M :=
  Submodule.subset_span ⟨a,x,h,rfl⟩

lemma inc {J K : Ideal A} (h : J ≤ K) : block J M ≤ block K M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,v,ha,rfl⟩
  exact sm (h ha) v

lemma whole (x : M) : x ∈ block (⊤ : Ideal A) M := by
  simpa using sm (show (1 : A) ∈ (⊤ : Ideal A) by trivial) x

lemma mapped {J : Ideal A} (f : M →ₗ[A] N) {x : M} (h : x ∈ block J M) : f x ∈ block J N := by
  change x ∈ (block J N).comap f
  refine (Submodule.span_le.mpr ?_ : block J M ≤ _) h
  rintro _ ⟨a,v,ha,rfl⟩
  change f (a • v) ∈ block J N
  rw [map_smul]
  exact sm ha _

lemma coef {J : Ideal A} (f : M →ₗ[A] A) {x : M} (h : x ∈ block J M) : f x ∈ J := by
  change x ∈ Submodule.comap f J
  refine (Submodule.span_le.mpr ?_ : block J M ≤ _) h
  rintro _ ⟨a,v,ha,rfl⟩
  change f (a • v) ∈ J
  rw [map_smul, smul_eq_mul, mul_comm]
  exact J.mul_mem_left _ ha

lemma ofCoef [Module.Free A M] {J : Ideal A} {x : M} (h : ∀ f : M →ₗ[A] A, f x ∈ J) :
    x ∈ block J M := by
  let b := Module.Free.chooseBasis A M
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro i _
  exact sm (h (b.coord i)) _

lemma cancel [Module.Free A M] {J K : Ideal A} {u : A}
    (cut : ∀ a : A, u * a ∈ J → a ∈ K) {x : M} (h : u • x ∈ block J M) :
    x ∈ block K M := by
  apply ofCoef
  intro f
  apply cut
  simpa using coef f h

lemma mult [Module.Free A M] {J K : Ideal A} {u : A}
    (cut : ∀ a : A, a ∈ K → u * a ∈ J) {x : M} (h : x ∈ block K M) :
    u • x ∈ block J M := by
  apply ofCoef
  intro f
  rw [map_smul]
  exact cut _ (coef f h)

lemma decomp {J : Ideal A} {u : A} {x : M} (h : x ∈ block (J ⊔ Ideal.span {u}) M) :
    ∃ y : M, x - u • y ∈ block J M := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,v,ha,rfl⟩ := hz
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hc
    refine ⟨w • v, ?_⟩
    rw [add_smul,mul_smul,add_sub_cancel_right]
    exact sm hb v
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z,hz⟩ := hx
    obtain ⟨w,hw⟩ := hy
    refine ⟨z + w, ?_⟩
    rw [smul_add,add_sub_add_comm]
    exact (block J M).add_mem hz hw
  | smul a x _ hx =>
    obtain ⟨z,hz⟩ := hx
    refine ⟨a • z, ?_⟩
    rw [smul_comm u a, ← smul_sub]
    exact (block J M).smul_mem _ hz

variable {F : ℕ → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]
    [∀ i, Module.Free A (F i)] (d : ∀ i, F (i + 1) →ₗ[A] F i)

def good (J : Ideal A) (i : ℕ) : Prop :=
  ∀ x : F (i+1), d i x ∈ block J (F i) → ∃ y, x - d (i+1) y ∈ block J (F (i+1))

lemma factor {J K : Ideal A} {i : ℕ}
    (h : J ≤ K ∧ ∃ e : A, 1 - e ∈ K ∧ ∀ a : A, a ∈ K → e * a ∈ J)
    (hj : good d J i) : good d K i := by
  intro x hx
  obtain ⟨le,e,he,cut⟩ := h
  obtain ⟨y,hy⟩ := hj (e • x) (by rw [map_smul]; exact mult cut hx)
  refine ⟨y,?_⟩
  have h' := (block K _).add_mem (sm he x) (inc le hy)
  rwa [sub_smul,one_smul, ← add_sub_assoc,sub_add_cancel] at h'

variable (dd : ∀ i x, d i (d (i+1) x) = 0)

include dd in
lemma quotient {J : Ideal A} {i : ℕ} {u : A}
    (cut : ∀ a : A, u * a ∈ J → a ∈ J) (hj : good d J (i+1)) (hi : good d J i) :
    good d (J ⊔ Ideal.span {u}) (i+1) := by
  intro x hx
  obtain ⟨z,hz⟩ := decomp hx
  have dz : d i z ∈ block J _ := by
    apply cancel cut
    have h := mapped (d i) hz
    rwa [map_sub,dd,map_smul,zero_sub,Submodule.neg_mem_iff] at h
  obtain ⟨w,hw⟩ := hi z dz
  have hcy : d (i+1) (x - u • w) ∈ block J _ := by
    have h := (block J _).add_mem hz ((block J _).smul_mem u hw)
    rw [map_sub,map_smul]
    rwa [smul_sub,sub_add_sub_cancel] at h
  obtain ⟨y,hy⟩ := hj _ hcy
  refine ⟨y,?_⟩
  have hu : u ∈ J ⊔ Ideal.span {u} :=
    (show Ideal.span {u} ≤ J ⊔ Ideal.span {u} from le_sup_right) (Ideal.subset_span rfl)
  have h := (block (J ⊔ Ideal.span {u}) _).add_mem (inc le_sup_left hy) (sm hu w)
  rwa [sub_right_comm,sub_add_cancel] at h

include dd in
lemma extend {J m : Ideal A} {i : ℕ} {u : A}
    (cut : ∀ a : A, u * a ∈ J ↔ a ∈ m) (hk : good d (J ⊔ Ideal.span {u}) i)
    (hm : good d m i) : good d J i := by
  intro x hx
  obtain ⟨y,hy⟩ := hk x (inc le_sup_left hx)
  obtain ⟨z,hz⟩ := decomp hy
  have dz : d i z ∈ block m _ := by
    apply cancel (fun a => (cut a).mp)
    have h := mapped (d i) hz
    rw [map_sub,map_sub,dd,sub_zero,map_smul] at h
    simpa using (block J _).sub_mem hx h
  obtain ⟨w,hw⟩ := hm _ dz
  refine ⟨y + u • w,?_⟩
  have h := (block J _).add_mem hz (mult (fun a => (cut a).mpr) hw)
  rw [map_add,map_smul,← sub_sub]
  rwa [smul_sub,sub_add_sub_cancel] at h

include dd in
lemma layer {J m : Ideal A} {i : ℕ} {u : A}
    (cut : ∀ a : A, u * a ∈ J ↔ a ∈ m) (hk : good d (J ⊔ Ideal.span {u}) (i+1))
    (hj : good d J i) : good d m i := by
  intro x hx
  obtain ⟨y,hy⟩ := hj (u • x) (by rw [map_smul]; exact mult (fun a => (cut a).mpr) hx)
  have hu : u ∈ J ⊔ Ideal.span {u} :=
    (show Ideal.span {u} ≤ J ⊔ Ideal.span {u} from le_sup_right) (Ideal.subset_span rfl)
  have dy : d (i+1) y ∈ block (J ⊔ Ideal.span {u}) _ := by
    simpa using (block (J ⊔ Ideal.span {u}) _).sub_mem (sm hu x) (inc le_sup_left hy)
  obtain ⟨z,hz⟩ := hk y dy
  obtain ⟨w,hw⟩ := decomp hz
  refine ⟨w, cancel (fun a => (cut a).mp) ?_⟩
  have h := mapped (d (i+1)) hw
  rw [map_sub,map_sub,dd,sub_zero,map_smul] at h
  rw [smul_sub]
  simpa only [sub_add_sub_cancel] using (block J _).add_mem hy h

end OperResolution

theorem Conjectures.LanglandsBridges.OperLocalFiberTorDescent : (by
  classical
  exact
    ∀ (A : Type*) [CommRing A] (m : Ideal A) [m.IsMaximal]
      (r : ℕ) (t : Fin r → A) (L : (Fin r → ℕ) → Ideal A)
      (F : ℕ → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]
      [∀ i, Module.Free A (F i)] (d : ∀ i, F (i + 1) →ₗ[A] F i),
      let span := fun (J : Ideal A) i =>
        Submodule.span A {x : F i | ∃ (a : A) (v : F i), a ∈ J ∧ x = a • v}
      let ac := fun (J : Ideal A) (i : ℕ) =>
        ∀ x : F (i + 1), (d i x ∈ span J i →
          ∃ y : F (i + 2), x - d (i + 1) y ∈ span J (i + 1))
      let powers := fun p : Fin r → ℕ =>
        Ideal.span (Set.range fun j => (t j) ^ (p j + 1))
      let factor := fun J K : Ideal A =>
        J ≤ K ∧ ∃ e : A, 1 - e ∈ K ∧ ∀ a : A, (a ∈ K → e * a ∈ J)
      let smooth := ∃ (n : ℕ) (B : ℕ → Ideal A) (u : ℕ → A),
        B 0 = ⊥ ∧ factor (B n) m ∧
        ∀ i, (i < n →
          B (i + 1) = B i ⊔ Ideal.span {u i} ∧
          ∀ a : A, (u i * a ∈ B i → a ∈ B i))
      (∀ i x, d i (d (i + 1) x) = 0) →
      (∀ i, ac ⊥ i) →
      (∀ p i, ac (powers p) i) →
      (∀ p, factor (powers p) (L p) ∧ L p ≤ m) →
      (∃ (n : ℕ) (B : ℕ → Ideal A) (u : ℕ → A),
        0 < n ∧ B 0 = L 0 ∧ B n = ⊤ ∧
        ∀ i, (i < n →
          B (i + 1) = B i ⊔ Ideal.span {u i} ∧
          ∀ a : A, (u i * a ∈ B i ↔ a ∈ m))) →
      (∀ p, L p ≠ ⊤ ∧ ∀ i, ac (L p) i) ∧
      ((smooth ∨ (∃ N : ℕ, ∀ i, (N ≤ i → ac m i))) →
        ∀ i, ac m i)) := by
  classical
  intro A _ m hm r t L F _ _ _ d span ac powers factor smooth dd hb hp hl chain
  have goodL (p : Fin r → ℕ) (i : ℕ) : OperResolution.good d (L p) i :=
    OperResolution.factor d (hl p).1 (hp p i)
  constructor
  · intro p
    exact ⟨fun he => hm.ne_top (top_unique (he ▸ (hl p).2)),goodL p⟩
  · intro hs
    have high : ∃ N : ℕ, ∀ i, N ≤ i → OperResolution.good d m i := by
      rcases hs with hs | hs
      · obtain ⟨n,B,u,h0,hn,step⟩ := hs
        have aux (j : ℕ) (hj : j ≤ n) : ∀ i, j ≤ i → OperResolution.good d (B j) i := by
          induction j with
          | zero =>
            intro i _
            rw [h0]
            exact hb i
          | succ j ih =>
            intro i hi
            obtain ⟨e,cut⟩ := step j hj
            rw [e]
            cases i with
            | zero => omega
            | succ i =>
              exact OperResolution.quotient d dd cut (ih (by omega) _ (by omega))
                (ih (by omega) _ (by omega))
        exact ⟨n,fun i hi => OperResolution.factor d hn (aux n le_rfl i hi)⟩
      · exact hs
    obtain ⟨N,hN⟩ := high
    obtain ⟨n,B,u,pos,h0,hn,step⟩ := chain
    have descend (i : ℕ) (hi : OperResolution.good d m (i+1)) : OperResolution.good d m i := by
      have aux (j : ℕ) (hj : j ≤ n) : OperResolution.good d (B j) (i+1) := by
        induction hj using Nat.decreasingInduction with
        | self =>
          rw [hn]
          exact fun x _ => ⟨0, OperResolution.whole _⟩
        | of_succ j hj ih =>
          obtain ⟨e,cut⟩ := step j hj
          rw [e] at ih
          exact OperResolution.extend d dd cut ih hi
      obtain ⟨e,cut⟩ := step 0 pos
      have hk := aux 1 pos
      rw [e] at hk
      exact OperResolution.layer d dd cut hk (by rw [h0]; exact goodL 0 i)
    intro i
    by_cases hi : N ≤ i
    · exact hN i hi
    · have hi' : i ≤ N := by omega
      clear hi
      change OperResolution.good d m i
      induction hi' using Nat.decreasingInduction with
      | self => exact hN N le_rfl
      | of_succ j _ ih => exact descend j ih
