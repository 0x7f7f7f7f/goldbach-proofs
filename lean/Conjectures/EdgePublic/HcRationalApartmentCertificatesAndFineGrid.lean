import Mathlib

section
section
namespace HC36
noncomputable section
open scoped Classical
variable {E B : Type}

def Tests (U : Submodule ℚ (E → ℝ)) (P : E → Prop) : Prop :=
  ∃ s : Finset (E → ℝ), (∀ f ∈ s, f ∈ U) ∧
    ∀ x y, (∀ f ∈ s, (f x ≤ 0 ↔ f y ≤ 0)) → (P x ↔ P y)

def extend (U : Submodule ℚ (E → ℝ)) : Submodule ℚ ((E × ℝ) → ℝ) :=
 {carrier := {f | ∃ g ∈ U, ∃ q : ℚ, ∀ x t, f (x,t) = g x + (q:ℝ)*t}
  zero_mem' := ⟨0,U.zero_mem,0,by simp⟩, add_mem' := by
    rintro f g ⟨a,ha,q,hq⟩ ⟨b,hb,r,hr⟩
    refine ⟨a+b,U.add_mem ha hb,q+r,?_⟩
    intro x t
    simp only [Pi.add_apply,hq,hr,Rat.cast_add]
    ring
  smul_mem' := by
    rintro r f ⟨a,ha,q,hq⟩
    refine ⟨r • a,U.smul_mem r ha,r*q,?_⟩
    intro x t
    simp only [Pi.smul_apply,hq,Rat.cast_mul,Rat.smul_def]
    ring }

variable {U : Submodule ℚ (E → ℝ)} {P Q : E → Prop} {a b : E → ℝ}
theorem Tests.const (U : Submodule ℚ (E → ℝ)) (p : Prop) : Tests U (fun _ => p) :=
  ⟨∅,by simp,fun _ _ _ => Iff.rfl⟩
theorem Tests.iff (h : Tests U P) (hh : ∀ x, P x ↔ Q x) : Tests U Q := by
  rwa [show Q = P from funext fun x => propext (hh x).symm]
theorem Tests.not (h : Tests U P) : Tests U (fun x => ¬ P x) := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs,fun x y he' => not_congr (he x y he')⟩
theorem Tests.and (h : Tests U P) (k : Tests U Q) : Tests U (fun x => P x ∧ Q x) := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨t,ht,hf⟩ := k
  exact ⟨s ∪ t,fun f h => (Finset.mem_union.mp h).elim (hs f) (ht f),fun x y h =>
    and_congr (he x y fun f u => h f (Finset.mem_union_left _ u))
      (hf x y fun f u => h f (Finset.mem_union_right _ u))⟩
theorem Tests.imp (h : Tests U P) (k : Tests U Q) : Tests U (fun x => P x → Q x) :=
  (h.and k.not).not.iff fun _ => by tauto
theorem Tests.le (ha : a ∈ U) (hb : b ∈ U) : Tests U (fun x => a x ≤ b x) := by
  refine ⟨{a-b},by simpa using U.sub_mem ha hb,?_⟩
  intro x y h
  simpa only [Pi.sub_apply,sub_nonpos] using h (a-b) (Finset.mem_singleton_self _)
theorem Tests.lt (ha : a ∈ U) (hb : b ∈ U) : Tests U (fun x => a x < b x) :=
  (Tests.le hb ha).not.iff fun _ => not_le
theorem Tests.eq (ha : a ∈ U) (hb : b ∈ U) : Tests U (fun x => a x = b x) :=
  ((Tests.le ha hb).and (Tests.le hb ha)).iff fun _ => le_antisymm_iff.symm
theorem Tests.all {I : Type} [Fintype I] {P : E → I → Prop}
    (h : ∀ i, Tests U (fun x => P x i)) : Tests U (fun x => ∀ i, P x i) := by
  unfold Tests at *
  choose s hs he using h
  refine ⟨Finset.univ.biUnion s,?_,?_⟩
  · intro f hf
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hf
    exact hs i f hi
  intro x y h
  exact forall_congr' fun i => he i x y fun f hf =>
    h f (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hf⟩)
theorem Tests.ex {I : Type} [Fintype I] {P : E → I → Prop}
    (h : ∀ i, Tests U (fun x => P x i)) : Tests U (fun x => ∃ i, P x i) :=
  (Tests.all (P := fun x i => ¬ P x i) fun i => (h i).not).not.iff fun _ => by simp
theorem Tests.comp {V : Submodule ℚ (B → ℝ)} (h : Tests U P) (p : B → E)
    (hp : ∀ f ∈ U, (fun z => f (p z)) ∈ V) : Tests V (fun z => P (p z)) := by
  obtain ⟨s,hs,he⟩ := h
  refine ⟨s.image (fun f z => f (p z)),?_,fun x y hh =>
    he _ _ fun f hf => hh _ (Finset.mem_image_of_mem _ hf)⟩
  intro g hg
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
  exact hp f (hs f hf)

end
end HC36
end

section

namespace HC36

private theorem linpos : ∀ S : Finset ℝ, ∃ L : ℝ →ₗ[ℚ] ℚ, L 1 = 1 ∧ ∀ t ∈ S, 0 < t → 0 < L t := by
  classical
  intro S
  let ι := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Module.Basis ι ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let T := insert 1 (S.filter fun t => 0 < t)
  let U := ⋂ t ∈ T, {f : ι → ℝ | 0 < b.constr ℚ f t}
  have hc (t : ℝ) : Continuous (fun f : ι → ℝ => b.constr ℚ f t) := by
    simp only [Module.Basis.constr_apply,Finsupp.sum,Algebra.smul_def]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have ho : IsOpen U := isOpen_biInter_finset fun t _ => isOpen_lt continuous_const (hc t)
  have hn : U.Nonempty := by
    refine ⟨b,Set.mem_iInter₂.mpr fun t ht => ?_⟩
    have hi : b.constr ℚ (fun i => b i) = LinearMap.id := b.constr_self ℚ LinearMap.id
    change 0 < b.constr ℚ (fun i => b i) t
    rw [hi,LinearMap.id_apply]
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact one_pos
    exact (Finset.mem_filter.mp h).2
  have hd : DenseRange (fun u : ι → ℚ => fun i => (u i : ℝ)) :=
    DenseRange.piMap (X := fun _ : ι => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨u,hu⟩ := hd.exists_mem_open ho hn
  let L := b.constr ℚ u
  have he : b.constr ℚ (fun i => (u i : ℝ)) = (Algebra.linearMap ℚ ℝ).comp L := by
    apply b.ext
    intro i
    simp [L]
  have hp (t : ℝ) (ht : t ∈ T) : 0 < L t := by
    have h : 0 < b.constr ℚ (fun i => (u i : ℝ)) t := Set.mem_iInter₂.mp hu t ht
    rw [he, LinearMap.comp_apply, Algebra.linearMap_apply,eq_ratCast] at h
    exact_mod_cast h
  have h1 := hp 1 (Finset.mem_insert_self _ _)
  refine ⟨(L 1)⁻¹ • L,?_,fun t ht ht' => ?_⟩
  · exact inv_mul_cancel₀ h1.ne'
  exact mul_pos (inv_pos.mpr h1)
    (hp t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht,ht'⟩)))

theorem rat (S : Finset ℝ) :
    ∃ T : ℝ →ₗ[ℚ] ℝ, T 1 = 1 ∧ (∀ x, ∃ q : ℚ, T x = (q : ℝ)) ∧
      ∀ x ∈ S, (T x ≤ 0 ↔ x ≤ 0) := by
  classical
  obtain ⟨L,h1,hp⟩ := linpos (S.image abs)
  let T := (Algebra.linearMap ℚ ℝ).comp L
  have he (x : ℝ) : T x = (L x : ℝ) := by
    rw [show T x = algebraMap ℚ ℝ (L x) from rfl, eq_ratCast]
  refine ⟨T, by rw [he,h1,Rat.cast_one],fun x => ⟨L x,he x⟩,?_⟩
  intro x hx
  rcases eq_or_ne x 0 with rfl|hn
  · simp
  have h : 0 < T |x| := by
    rw [he]
    exact_mod_cast hp |x| (Finset.mem_image_of_mem abs hx) (abs_pos.mpr hn)
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · rw [abs_of_neg hneg,map_neg,neg_pos] at h
    exact iff_of_true h.le hneg.le
  · rw [abs_of_pos hpos] at h
    exact iff_of_false h.not_ge hpos.not_ge
end HC36
end

section

namespace HC36

abbrev Trans := {T : ℝ →ₗ[ℚ] ℝ // T 1 = 1}

noncomputable def evalSpace : Submodule ℚ (Trans → ℝ) :=
  { carrier := {f | ∃ x, ∀ T : Trans, f T = T.val x}, add_mem' := by
      rintro f g ⟨x,hx⟩ ⟨y,hy⟩
      refine ⟨x+y,fun T => ?_⟩
      rw [Pi.add_apply,hx,hy,map_add]
    zero_mem' := ⟨0,fun T => (map_zero T.val).symm⟩
    smul_mem' := by
      rintro a f ⟨x,hx⟩
      refine ⟨a • x,fun T => ?_⟩
      rw [Pi.smul_apply,hx,map_smul] }

theorem eval_mem (x : ℝ) : (fun T : Trans => T.val x) ∈ evalSpace :=
  ⟨x,fun _ => rfl⟩

theorem const_mem (q : ℚ) : (fun _ : Trans => (q : ℝ)) ∈ evalSpace := by
  refine ⟨q • (1:ℝ), fun T => ?_⟩
  rw [map_smul,T.property,Rat.smul_def,mul_one]

theorem realize {P : Trans → Prop} (h : Tests evalSpace P) (h0 : P ⟨LinearMap.id, rfl⟩) :
    ∃ T : Trans, P T ∧ ∀ x, ∃ q : ℚ, T.val x = (q : ℝ) := by
  classical
  let e : Trans := ⟨LinearMap.id,rfl⟩
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨T,h1,hT,hsign⟩ := rat (s.image (fun f => f e))
  let t : Trans := ⟨T,h1⟩
  refine ⟨t,(he t e ?_).mpr h0,hT⟩
  intro f hf
  obtain ⟨x,hx⟩ := hs f hf
  have hx' : f t = T (f e) := by
    rw [hx,hx]
    rfl
  rw [hx']
  exact hsign (f e) (Finset.mem_image_of_mem _ hf)

end HC36
end

section

namespace HC36
theorem orderExt {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, (f i ≤ f j ↔ g i ≤ g j)) (t : ℝ) :
    ∃ u : ℝ, ∀ i ∈ s, (t ≤ f i ↔ u ≤ g i) ∧ (f i ≤ t ↔ g i ≤ u) := by
  classical
  by_cases he : ∃ i ∈ s, f i = t
  · obtain ⟨i,hi,rfl⟩ := he
    exact ⟨g i, fun j hj => ⟨h i hi j hj,h j hj i hi⟩⟩
  let L := s.filter (fun i => f i < t)
  let R := s.filter (fun i => t < f i)
  have sep : ∃ u : ℝ, (∀ i ∈ L, g i < u) ∧ (∀ j ∈ R, u < g j) := by
    by_cases hl : L.Nonempty
    · obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image L g hl
      by_cases hr : R.Nonempty
      · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image R g hr
        obtain ⟨his,hil⟩ := Finset.mem_filter.mp hi
        obtain ⟨hjs,hjr⟩ := Finset.mem_filter.mp hj
        have hlt : g i < g j := lt_of_not_ge fun hji =>
          (not_le_of_gt (hil.trans hjr)) ((h j hjs i his).mpr hji)
        obtain ⟨u,hu,hv⟩ := exists_between hlt
        exact ⟨u,fun k hk => (hmax k hk).trans_lt hu, fun k hk => hv.trans_le (hmin k hk)⟩
      exact ⟨g i + 1, fun k hk => (hmax k hk).trans_lt (by linarith),
        fun k hk => (hr ⟨k,hk⟩).elim⟩
    by_cases hr : R.Nonempty
    · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image R g hr
      exact ⟨g j - 1, fun k hk => (hl ⟨k,hk⟩).elim,
        fun k hk => lt_of_lt_of_le (by linarith) (hmin k hk)⟩
    exact ⟨0, fun k hk => (hl ⟨k,hk⟩).elim, fun k hk => (hr ⟨k,hk⟩).elim⟩
  obtain ⟨u,hl,hr⟩ := sep
  refine ⟨u,fun i hi => ?_⟩
  rcases lt_or_gt_of_ne (show f i ≠ t from fun e => he ⟨i,hi,e⟩) with hlt|hgt
  · have hu := hl i (Finset.mem_filter.mpr ⟨hi,hlt⟩)
    simp [hlt.not_ge,hu.not_ge,hlt.le,hu.le]
  have hu := hr i (Finset.mem_filter.mpr ⟨hi,hgt⟩)
  simp [hgt.not_ge,hu.not_ge,hgt.le,hu.le]
end HC36
end

section

namespace HC36
theorem Tests.realEx {E : Type} {U : Submodule ℚ (E → ℝ)} {P : E → ℝ → Prop}
    (h : Tests (extend U) (fun z => P z.1 z.2)) : Tests U (fun x => ∃ t, P x t) := by
  classical
  obtain ⟨s,hs,he⟩ := h
  have hrep : ∀ i : s, ∃ g ∈ U, ∃ q : ℚ, ∀ x t, i.val (x,t) = g x + (q:ℝ)*t :=
    fun i => hs i.val i.property
  choose g hg q hq using hrep
  let k (i : s) : E → ℝ := (-(q i)⁻¹) • g i
  have hk (i : s) : k i ∈ U := U.smul_mem _ (hg i)
  let d (p : s × s) := k p.1 - k p.2
  let S := Finset.univ.image g ∪ Finset.univ.image d
  have hS : ∀ f ∈ S, f ∈ U := by
    intro f hf
    rcases Finset.mem_union.mp hf with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hg i
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact U.sub_mem (hk _) (hk _)
  have step (x y : E) (hh : ∀ f ∈ S, f x ≤ 0 ↔ f y ≤ 0) (t : ℝ) (ht : P x t) :
      ∃ u, P y u := by
    have ho : ∀ i ∈ (Finset.univ : Finset s), ∀ j ∈ (Finset.univ : Finset s),
        (k i x ≤ k j x ↔ k i y ≤ k j y) := by
      intro i _ j _
      simpa only [d, Pi.sub_apply,sub_nonpos] using hh (d (i,j))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_univ (i,j))))
    obtain ⟨u,hu⟩ := orderExt Finset.univ (fun i => k i x) (fun i => k i y) ho t
    refine ⟨u,(he (x,t) (y,u) ?_).mp ht⟩
    intro f hf
    let i : s := ⟨f,hf⟩
    change i.val (x,t) ≤ 0 ↔ i.val (y,u) ≤ 0
    by_cases h0 : q i = 0
    · rw [hq,hq,h0]
      simpa only [Rat.cast_zero, zero_mul, add_zero] using hh (g i)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem g (Finset.mem_univ i)))
    have hn : (q i:ℝ) ≠ 0 := by exact_mod_cast h0
    have hfac (z : E) (v : ℝ) : i.val (z,v) = (q i:ℝ) * (v - k i z) := by
      rw [hq]
      simp only [k, Pi.smul_apply,Rat.smul_def, Rat.cast_neg,Rat.cast_inv]
      field_simp
      ring
    obtain ⟨hl,hr⟩ := hu i (Finset.mem_univ i)
    rw [hfac,hfac,mul_nonpos_iff,mul_nonpos_iff,sub_nonpos,sub_nonneg,hl,hr,
      sub_nonpos,sub_nonneg]
  exact ⟨S,hS,fun x y hh =>
    ⟨fun ⟨t,ht⟩ => step x y hh t ht,fun ⟨u,hu⟩ => step y x (fun f hf => (hh f hf).symm) u hu⟩⟩
end HC36
end

section
namespace HC36
variable {E B : Type} {U : Submodule ℚ (E → ℝ)} {V : Submodule ℚ (B → ℝ)}

theorem above {f : E → ℝ} (h : f ∈ U) : (fun z : E × ℝ => f z.1) ∈ extend U :=
  ⟨f,h,0,by simp⟩
theorem last (U : Submodule ℚ (E → ℝ)) : (fun z : E × ℝ => z.2) ∈ extend U :=
  ⟨0,U.zero_mem,1,by simp⟩

theorem Tests.vecEx (elim : ∀ {A : Type} {W : Submodule ℚ (A → ℝ)} {R : A → ℝ → Prop},
    Tests (extend W) (fun z => R z.1 z.2) → Tests W (fun x => ∃ t, R x t))
    {n : ℕ} {P : E → (Fin n → ℝ) → Prop}
    (h : ∀ (B : Type) (V : Submodule ℚ (B → ℝ)) (p : B → E),
      (∀ f ∈ U, (fun z => f (p z)) ∈ V) →
      ∀ y : B → Fin n → ℝ, (∀ i, (fun z => y z i) ∈ V) → Tests V (fun z => P (p z) (y z))) :
    Tests U (fun x => ∃ t, P x t) := by
  induction n generalizing E with
  | zero =>
    refine (h E U id (fun _ h => h) (fun _ => 0) (fun _ => U.zero_mem)).iff ?_
    intro x
    exact ⟨fun h => ⟨0,h⟩,by rintro ⟨v,hv⟩; exact (Subsingleton.elim v (0 : Fin 0 → ℝ)) ▸ hv⟩
  | succ n ih =>
    let Q := fun (z : E × ℝ) (y : Fin n → ℝ) => P z.1 (Fin.cons z.2 y)
    have hQ : Tests (extend U) (fun z => ∃ t, Q z t) := by
      apply ih
      intro B V p hp y hy
      refine h B V (fun z => (p z).1) (fun f hf => hp _ (above hf))
        (fun z => Fin.cons (p z).2 (y z)) ?_
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hp _ (last U)
      | succ i => simpa only [Fin.cons_succ] using hy i
    refine (elim (R := fun x r => ∃ y, Q (x,r) y) hQ).iff ?_
    intro x
    constructor
    · rintro ⟨r,y,h⟩
      exact ⟨Fin.cons r y,h⟩
    · rintro ⟨v,hv⟩
      exact ⟨v 0,Fin.tail v,by simpa only [Q,Fin.cons_self_tail] using hv⟩

theorem Tests.vecAll (elim : ∀ {A : Type} {W : Submodule ℚ (A → ℝ)} {R : A → ℝ → Prop},
    Tests (extend W) (fun z => R z.1 z.2) → Tests W (fun x => ∃ t, R x t))
    {n : ℕ} {P : E → (Fin n → ℝ) → Prop}
    (h : ∀ (B : Type) (V : Submodule ℚ (B → ℝ)) (p : B → E),
      (∀ f ∈ U, (fun z => f (p z)) ∈ V) →
      ∀ y : B → Fin n → ℝ, (∀ i, (fun z => y z i) ∈ V) → Tests V (fun z => P (p z) (y z))) :
    Tests U (fun x => ∀ t, P x t) :=
  (Tests.vecEx elim (P := fun x y => ¬ P x y)
    (fun B V p hp y hy => (h B V p hp y hy).not)).not.iff fun _ => by simp

theorem scale {f : E → ℝ} (q : ℚ) (h : f ∈ U) : (fun z => (q:ℝ)*f z) ∈ U := by
  simpa only [Rat.smul_def, Pi.smul_def, smul_eq_mul] using U.smul_mem q h

theorem sum {ι : Type} [Fintype ι] {f : E → ι → ℝ} (h : ∀ i, (fun z => f z i) ∈ U) :
    (fun z => ∑ i, f z i) ∈ U := by
  rw [show (fun z => ∑ i, f z i) = ∑ i, fun z => f z i by ext; simp]
  exact U.sum_mem (fun i _ => h i)

theorem plus {f g : E → ℝ} (hf : f ∈ U) (hg : g ∈ U) : (fun x => f x + g x) ∈ U :=
  U.add_mem hf hg
theorem minus {f g : E → ℝ} (hf : f ∈ U) (hg : g ∈ U) : (fun x => f x - g x) ∈ U :=
  U.sub_mem hf hg
end HC36
end

section
open HC36
set_option maxHeartbeats 1400000 in
open scoped Classical in
private theorem hcb36p0 : ((∀ (s d n h g v f : ℕ) (src dst : Fin n → Fin s) (β : Fin h → Fin d → ℚ)
      (lam : Fin n → Fin d → ℚ) (A : Fin g → Matrix (Fin d) (Fin d) ℚ)
      (pick : Fin f → Fin g) (shift : Fin f → Fin d → ℤ)
      (face : Fin v → Fin h → Bool)
      (nzI : Fin n → Fin n → Bool) (nzP nzM : Fin g → Fin n → Fin n → Bool)
      (qI : Fin n → Fin n → ℚ) (qP qM : Fin g → Fin n → Fin n → ℚ),
      let dot := fun (a : Fin d → ℚ) (x : Fin d → ℝ) => ∑ j, (a j:ℝ)*x j
      let C := fun (c : Fin h → ℝ) => {x : Fin d → ℝ | ∀ a, dot (β a) x ≤ c a}
      let aff := fun (u : Fin g → Fin d → ℝ) a (x : Fin d → ℝ) =>
        fun j => ∑ k, (A a j k:ℝ)*x k + u a j
      let off := fun (b : Fin s → ℝ) i => b (src i)-b (dst i)
      let valid := fun (b : Fin s → ℝ) (u : Fin g → Fin d → ℝ)
        (c : Fin h → ℝ) (z : Fin v → Fin d → ℝ) (L : ℝ) =>
        0 ≤ L ∧ (∀ a, 0 ≤ c a) ∧
        (∀ x ∈ C c, ∀ j, |x j| ≤ L) ∧
        (∀ t a, if face t a then dot (β a) (z t)=c a else dot (β a) (z t)<c a) ∧
        (∀ t, ∃ a : Fin d → Fin h,
          Function.Injective (fun y : Fin d → ℝ => fun j => dot (β (a j)) y) ∧
          ∀ j, face t (a j)=true) ∧
        (∀ x ∈ C c, (∃ a : Fin d → Fin h,
          Function.Injective (fun y : Fin d → ℝ => fun j => dot (β (a j)) y) ∧
          ∀ j, dot (β (a j)) x=c (a j)) → ∃ t, x=z t) ∧
        (∀ i j, nzI i j=true → ∀ x ∈ C c,
          0 ≤ (qI i j:ℝ)+off b i-off b j+dot (lam i) x-dot (lam j) x) ∧
        (∀ a i j, nzP a i j=true →
          0 ≤ (qP a i j:ℝ)+off b i-off b j+dot (lam i) (u a)) ∧
        (∀ a i j, nzM a i j=true →
          0 ≤ (qM a i j:ℝ)+off b i-off b j-dot (lam j) (u a)) ∧
        ∀ x : Fin d → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
          ∃ t : Fin f, ∃ y ∈ C c, ∀ j, x j=aff u (pick t) y j+(shift t j:ℝ)
      (∀ a i j, nzP a i j=true → ∀ t, ∑ k, lam i k*A a k t=lam j t) →
      (∀ a i j, nzM a i j=true → ∀ t, lam i t=∑ k, lam j k*A a k t) →
      (∃ b u c z L, valid b u c z L) →
      ∃ (b : Fin s → ℚ) (u : Fin g → Fin d → ℚ) (c : Fin h → ℚ)
        (z : Fin v → Fin d → ℚ) (L : ℚ),
        valid (fun i => (b i:ℝ)) (fun a j => (u a j:ℝ))
          (fun a => (c a:ℝ)) (fun t j => (z t j:ℝ)) (L:ℝ))) := by
  classical
  intro s d n h g v f src dst β lam A pick shift face nzI nzP nzM qI qP qM dot C aff off valid _ _
  rintro ⟨b,u,c,z,L,hval⟩
  let V := fun T : Trans =>
    valid (fun i => T.val (b i)) (fun a j => T.val (u a j))
      (fun a => T.val (c a)) (fun t j => T.val (z t j)) (T.val L)
  have hdot {E : Type} {U : Submodule ℚ (E → ℝ)} (a : Fin d → ℚ)
      {y : E → Fin d → ℝ} (hy : ∀ j, (fun t => y t j) ∈ U) :
      (fun t => dot a (y t)) ∈ U := by
    exact HC36.sum (f := fun t j => (a j:ℝ)*y t j) fun j => HC36.scale (a j) (hy j)
  have hC {E : Type} (U : Submodule ℚ (E → ℝ)) (p : E → Trans)
      (hp : ∀ a ∈ evalSpace, (fun t => a (p t)) ∈ U) (y : E → Fin d → ℝ)
      (hy : ∀ j, (fun t => y t j) ∈ U) :
      Tests U (fun t => y t ∈ C (fun i => (p t).val (c i))) := by
    change Tests U (fun t => ∀ a, dot (β a) (y t) ≤ (p t).val (c a))
    exact Tests.all fun i => Tests.le (hdot (β i) hy) (hp _ (eval_mem _))
  have ho (i : Fin n) : (fun T : Trans => off (fun j => T.val (b j)) i) ∈ evalSpace :=
    minus (eval_mem _) (eval_mem _)
  have h0 : (fun _ : Trans => (1:ℝ)) ∈ evalSpace := by simpa using const_mem 1
  have ht : Tests evalSpace V := by
    unfold V valid
    refine Tests.and (Tests.le evalSpace.zero_mem (eval_mem L)) ?_
    refine Tests.and (Tests.all fun a => Tests.le evalSpace.zero_mem (eval_mem (c a))) ?_
    refine Tests.and (Tests.vecAll (@Tests.realEx) ?_) ?_
    · intro E U p hp y hy
      refine (hC U p hp y hy).imp <| Tests.all fun j => ?_
      exact ((Tests.le (U.neg_mem (hp _ (eval_mem L))) (hy j)).and
        (Tests.le (hy j) (hp _ (eval_mem L)))).iff fun _ => abs_le.symm
    refine Tests.and (Tests.all fun t => Tests.all fun a => ?_) ?_
    · have hz := hdot (β a) (y := fun T : Trans => fun j => T.val (z t j)) (fun j => eval_mem _)
      by_cases he : face t a = true
      · simp only [ite_eq_left he];exact Tests.eq hz (eval_mem _)
      · simp only [ite_eq_right he];exact Tests.lt hz (eval_mem _)
    refine Tests.and (Tests.const _ _) ?_
    refine Tests.and (Tests.vecAll (@Tests.realEx) ?_) ?_
    · intro E U p hp y hy
      refine (hC U p hp y hy).imp (Tests.imp (Tests.ex fun a => ?_) (Tests.ex fun t => ?_))
      · exact (Tests.const _ _).and (Tests.all fun j =>
          Tests.eq (hdot (β (a j)) hy) (hp _ (eval_mem _)))
      · exact (Tests.all (P := fun e j => y e j = (p e).val (z t j)) fun j =>
          Tests.eq (hy j) (hp _ (eval_mem _))).iff fun _ => funext_iff.symm
    refine Tests.and (Tests.all fun i => Tests.all fun j => (Tests.const _ _).imp
      (Tests.vecAll (@Tests.realEx) ?_)) ?_
    · intro E U p hp y hy
      exact (hC U p hp y hy).imp <| Tests.le U.zero_mem
        (minus (plus (hp _ (minus (plus (const_mem (qI i j)) (ho i)) (ho j)))
          (hdot (lam i) hy)) (hdot (lam j) hy))
    refine Tests.and (Tests.all fun a => Tests.all fun i => Tests.all fun j =>
      (Tests.const _ _).imp (Tests.le evalSpace.zero_mem ?_)) ?_
    · exact plus (minus (plus (const_mem (qP a i j)) (ho i)) (ho j))
        (hdot (lam i) (y := fun T : Trans => fun k => T.val (u a k)) (fun _ => eval_mem _))
    refine Tests.and (Tests.all fun a => Tests.all fun i => Tests.all fun j =>
      (Tests.const _ _).imp (Tests.le evalSpace.zero_mem ?_)) ?_
    · exact minus (minus (plus (const_mem (qM a i j)) (ho i)) (ho j))
        (hdot (lam j) (y := fun T : Trans => fun k => T.val (u a k)) (fun _ => eval_mem _))
    refine Tests.vecAll (@Tests.realEx) ?_
    intro E U p hp x hx
    refine Tests.imp (Tests.all fun j =>
      (Tests.le U.zero_mem (hx j)).and (Tests.le (hx j) (hp _ h0)))
      (Tests.ex fun t => Tests.vecEx (@Tests.realEx) ?_)
    intro B W r hr y hy
    refine Tests.and (hC W (p ∘ r) (fun _ ha => hr _ (hp _ ha)) y hy)
      (Tests.all fun j => Tests.eq (hr _ (hx j)) ?_)
    have hsh : (fun _ : Trans => (shift t j:ℝ)) ∈ evalSpace := by
      simpa using const_mem (shift t j)
    exact plus (plus (hdot (A (pick t) j) hy) (hr _ (hp _ (eval_mem _)))) (hr _ (hp _ hsh))
  obtain ⟨T,hT,hq⟩ := realize (P := V) ht hval
  choose q hq using hq
  refine ⟨fun i => q (b i),fun a j => q (u a j),fun a => q (c a),fun t j => q (z t j),q L,?_⟩
  simpa only [V,hq] using hT
end
end

section
open scoped Classical in
private theorem hcb36p1 : ((∀ (F : Type) [Field F] (v : AddValuation F (WithTop ℝ)) (n d : ℕ)
      (b : Fin n → ℝ) (lam : Fin n → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (U : (Matrix (Fin n) (Fin n) F)ˣ) (x y : Fin d → ℝ),
      let norm := fun x (z : Fin n → F) => Finset.univ.inf
        (fun i => v (z i)+((b i+lam i x:ℝ):WithTop ℝ))
      let good := fun x y (M : Matrix (Fin n) (Fin n) F) => ∀ i j,
        ((b j+lam j y-b i-lam i x:ℝ):WithTop ℝ) ≤ v (M i j)
      (∀ z, norm y z=norm x (Matrix.mulVec (↑U⁻¹) z)) ↔
        good x y (↑U⁻¹) ∧ good y x (↑U))) := by
  classical
  intro F _ v n d b lam U x y norm good
  have shift (a b : WithTop ℝ) (u : ℝ) : a ≤ b + ↑u ↔ a + ↑(-u) ≤ b := by
    constructor
    · intro h
      simpa only [add_assoc, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero, add_zero]
        using add_le_add_left h (↑(-u) : WithTop ℝ)
    · intro h
      simpa only [add_assoc, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero, add_zero]
        using add_le_add_left h (↑u : WithTop ℝ)
  have crit (x y : Fin d → ℝ) (M : Matrix (Fin n) (Fin n) F) :
      (∀ z, norm y z ≤ norm x (M.mulVec z)) ↔ good x y M := by
    constructor
    · intro h i j
      have hz : ((b j + lam j y : ℝ) : WithTop ℝ) ≤ norm y (Pi.single j 1) := by
        refine Finset.le_inf fun k _ => ?_
        by_cases e : k = j
        · subst k
          simp [v.map_one]
        simp [Pi.single_eq_of_ne e, v.map_zero]
      have hb := hz.trans ((h _).trans (Finset.inf_le (Finset.mem_univ i)))
      rw [Matrix.mulVec_single_one, shift, ← WithTop.coe_add] at hb
      rw [show b j + lam j y - b i - lam i x = b j + lam j y + -(b i + lam i x) by ring]
      exact hb
    intro hm z
    refine Finset.le_inf fun i _ => ?_
    rw [shift,Matrix.mulVec,dotProduct]
    refine v.map_le_sum fun j _ => ?_
    have hu : norm y z ≤ v (z j) + ↑(b j + lam j y) := Finset.inf_le (Finset.mem_univ j)
    refine (add_le_add_left hu _).trans ?_
    rw [add_assoc,← WithTop.coe_add, v.map_mul,add_comm (v (M i j))]
    rw [show b j + lam j y + -(b i + lam i x) = b j + lam j y - b i - lam i x by ring]
    exact add_le_add_right (hm i j) _
  rw [← crit, ← crit]
  constructor
  · intro h
    refine ⟨fun z => (h z).le, fun z => ?_⟩
    rw [h, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rintro ⟨h, k⟩ z
  refine le_antisymm (h z) ?_
  simpa only [Matrix.mulVec_mulVec,← Units.val_mul,mul_inv_cancel, Units.val_one, Matrix.one_mulVec] using k ((↑U⁻¹ :
    Matrix (Fin n) (Fin n) F).mulVec z)
end

section
section
namespace HC36

variable {d h D:ℕ}
abbrev V (d:ℕ) := Fin d → ℝ

def Box (β:Fin h → V d →ₗ[ℝ] ℝ) (D:ℕ) (k:Fin h → ℤ) :=
  {x : V d | ∀ a, (k a:ℝ)/D ≤ β a x ∧ β a x ≤ ((k a:ℝ)+1)/D}

def Nodes (β:Fin h → V d →ₗ[ℝ] ℝ) (D:ℕ) :=
  {x : V d | ∃ t : Fin d → Fin h, Function.Injective t ∧
    Function.Injective (fun y : V d => fun j => β (t j) y) ∧
    ∀ j, ∃ z : ℤ, β (t j) x=(z:ℝ)/D}

theorem compact (β:Fin h → V d →ₗ[ℝ] ℝ)
    (hin:∀ x:V d, (∀ a,β a x=0) → x=0) (D:ℕ) (k:Fin h → ℤ) :
    IsCompact (Box β D k) := by
  let L := LinearMap.pi β
  have hk : LinearMap.ker L = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hin x (fun i => congrFun (LinearMap.mem_ker.mp hx) i)
  have he := LinearMap.isClosedEmbedding_of_injective hk
  have hm : Box β D k = L ⁻¹' (Set.Icc (fun i => (k i:ℝ)/D)
      (fun i => ((k i:ℝ)+1)/D)) := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
  rw [hm]
  exact he.isCompact_preimage isCompact_Icc

theorem coord (β:Fin h → V d →ₗ[ℝ] ℝ) (D:ℕ) {B:Set (V d)} (hb:IsCompact B) :
    ∃ m:ℤ, ∀ x ∈ B, ∀ i, |(D:ℝ)*β i x| ≤ m := by
  let f : V d → Fin h → ℝ := fun x i => (D:ℝ)*β i x
  have hc : Continuous f := continuous_pi fun i =>
    continuous_const.mul (β i).continuous_of_finiteDimensional
  obtain ⟨M,hM⟩ := hb.bddAbove_image hc.norm.continuousOn
  obtain ⟨m,hm⟩ := exists_int_gt M
  refine ⟨m,fun x hx i => ?_⟩
  have h : ‖f x‖ ≤ M := hM ⟨x,hx,rfl⟩
  exact (norm_le_pi_norm (f x) i).trans (h.trans hm.le)

theorem localFinite (β:Fin h → V d →ₗ[ℝ] ℝ) (hD:0<D)
    (B:Set (V d)) (hb:Bornology.IsBounded B) :
    Set.Finite {k | (Box β D k ∩ B).Nonempty} := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  obtain ⟨m,hm⟩ := coord β D hb.isCompact_closure
  apply (Set.finite_Icc (fun _ : Fin h => -m-1) (fun _ => m)).subset
  rintro k ⟨x,hx,hb'⟩
  have h (i:Fin h) : -m-1 ≤ k i ∧ k i ≤ m := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hm x (subset_closure hb') i)
    have h1 := (div_le_iff₀ hd).mp (hx i).1
    have h2 := (le_div_iff₀ hd).mp (hx i).2
    exact_mod_cast (show -(m:ℝ)-1 ≤ (k i:ℝ) ∧ (k i:ℝ) ≤ (m:ℝ) by constructor <;> linarith)
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem nodesFinite (β:Fin h → V d →ₗ[ℝ] ℝ) (hD:0<D)
    {B:Set (V d)} (hb:IsCompact B) : (Nodes β D ∩ B).Finite := by
  obtain ⟨m,hm⟩ := coord β D hb
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  let I := Set.Icc (fun _:Fin d => -m) (fun _ => m)
  have hI : I.Finite := Set.finite_Icc _ _
  let K (t:Fin d → Fin h) (z:Fin d → ℤ) := {x:V d |
    Function.Injective (fun y:V d => fun j => β (t j) y) ∧
    ∀ j, β (t j) x = (z j:ℝ)/D}
  have hf (t:Fin d → Fin h) (z:Fin d → ℤ) : (K t z).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact hx.1 (funext fun j => (hx.2 j).trans (hy.2 j).symm)
  apply (Set.finite_iUnion (fun t => hI.biUnion (fun z _ => hf t z))).subset
  rintro x ⟨⟨t,_,ht,hx⟩,hb'⟩
  choose z hz using hx
  have he (j:Fin d) : -m ≤ z j ∧ z j ≤ m := by
    have h := hm x hb' (t j)
    rw [hz,mul_div_cancel₀ _ hd.ne'] at h
    exact_mod_cast abs_le.mp h
  have hz' : z∈I := ⟨fun i => (he i).1,fun i => (he i).2⟩
  exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz',ht,hz⟩⟩⟩

end HC36
end

section

namespace HC36
variable {d h g n s D : ℕ}

private theorem expansion (f : V d →ₗ[ℝ] ℝ) (x:V d) :
    f x = ∑ j,x j*f (Pi.single j 1) := by
  have hx : ∑ j,x j • Pi.single j (1:ℝ) = x := by
    simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using Finset.univ_sum_single x
  conv_lhs => rw [← hx,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem denominator (β : Fin h → V d →ₗ[ℝ] ℝ)
    (u : Fin g → Fin d → ℚ) (c : Fin h → ℚ) (b : Fin n → ℚ)
    (valstep : ℚ) (extra : Fin s → ℚ)
    (hr:∀ a j,∃ q:ℚ, β a (Pi.single j 1)=(q:ℝ)) :
    ∃ D:ℕ, 0<D ∧
        (∀ q ∈ Set.range b ∪ Set.range c ∪ Set.range extra ∪ {valstep},
          ∃ z : ℤ, (D:ℚ)*q=z) ∧
        (∀ a j, ∃ z : ℤ, (D:ℝ)*β a (Pi.single j 1)=z) ∧
        (∀ a t, ∃ z : ℤ, (D:ℝ)*β t (fun j => (u a j:ℝ))=z) := by
  classical
  choose r hr' using hr
  let m : Fin g × Fin h → ℚ := fun p => ∑ j,u p.1 j*r p.2 j
  have hm (a:Fin g) (t:Fin h) : β t (fun j => (u a j:ℝ)) = (m (a,t):ℝ) := by
    rw [expansion]
    simp [m,hr']
  let I := Set.range b ∪ Set.range c ∪ Set.range extra ∪ {valstep}
  let E := I ∪ (Set.range (Function.uncurry r) ∪ Set.range m)
  have hi : I.Finite := (((Set.finite_range b).union (Set.finite_range c)).union
    (Set.finite_range extra)).union (Set.finite_singleton _)
  have hf : E.Finite := hi.union ((Set.finite_range _).union (Set.finite_range _))
  let N := ∏ x∈hf.toFinset, x.den
  have hn : 0<N := Finset.prod_pos (fun x _ => x.den_pos)
  have hc (q:ℚ) (hq:q∈E) : ∃ z:ℤ,(N:ℚ)*q=z := by
    have h : q.den ∣ N := Finset.dvd_prod_of_mem Rat.den (hf.mem_toFinset.mpr hq)
    obtain ⟨k,hk⟩ := h
    refine ⟨q.num * (k:ℤ),?_⟩
    rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_right_comm,Rat.den_mul_eq_num]
  refine ⟨N,hn,fun q hq => hc q (.inl hq),?_,?_⟩
  · intro a j
    obtain ⟨z,hz⟩ := hc (r a j) (.inr (.inl ⟨(a,j),rfl⟩))
    refine ⟨z,?_⟩
    rw [hr']
    exact_mod_cast hz
  · intro a t
    obtain ⟨z,hz⟩ := hc (m (a,t)) (.inr (.inr ⟨(a,t),rfl⟩))
    refine ⟨z,?_⟩
    rw [hm]
    exact_mod_cast hz

theorem integral (β:Fin h → V d →ₗ[ℝ] ℝ) (D:ℕ)
    (hb:∀ a j, ∃ z : ℤ, (D:ℝ)*β a (Pi.single j 1)=z)
    (z : Fin d → ℤ) (t : Fin h) :
    ∃ w : ℤ, (D:ℝ)*β t (fun j => (z j:ℝ))=w := by
  choose w hw using hb t
  refine ⟨∑ j,z j*w j,?_⟩
  rw [expansion,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm,hw,Int.cast_mul]

theorem walls (β:Fin h → V d →ₗ[ℝ] ℝ) (hD:0<D)
    (f:V d → V d) (hf:Function.Surjective f)
    (e:Equiv.Perm (Fin h)) (δ:Fin h → ℝ)
    (hs:∀ t x,β t (f x) = β (e t) x + δ t)
    (hr:∀ t,∃ m:ℤ,(D:ℝ)*δ t=m) :
    let wall := fun a (z:ℤ) => {x:V d | β a x=(z:ℝ)/D}
    {f '' wall t z | (t:Fin h) (z:ℤ)} = {wall t z | (t:Fin h) (z:ℤ)} := by
  intro wall
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  choose m hm using hr
  have he (t:Fin h) (k:ℤ) : f '' wall (e t) k = wall t (k+m t) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change β (e t) x = (k:ℝ)/D at hx
      change β t (f x) = _
      rw [hs,hx,Int.cast_add,← hm,add_div,mul_div_assoc,mul_div_cancel₀ _ hd.ne']
    · intro hy
      obtain ⟨x,rfl⟩ := hf y
      change β t (f x) = ((k+m t:ℤ):ℝ)/D at hy
      rw [hs,Int.cast_add,← hm,add_div,mul_div_assoc,mul_div_cancel₀ _ hd.ne'] at hy
      exact ⟨x,add_right_cancel hy,rfl⟩
  ext y
  constructor
  · rintro ⟨t,k,rfl⟩
    obtain ⟨s,rfl⟩ := e.surjective t
    exact ⟨s,k+m s,(he s k).symm⟩
  · rintro ⟨t,k,rfl⟩
    exact ⟨e t,k-m t,by rw [he,sub_add_cancel]⟩

open Filter
open scoped Topology

theorem halfspace (β:Fin h → V d →ₗ[ℝ] ℝ) (hD:0<D)
    {k:Fin h → ℤ} {x y:V d} (hx:x∈interior (Box β D k)) (hy:y∈Box β D k)
    (t:Fin h) (b:ℝ) (hb:∃ m:ℤ,(D:ℝ)*b=m) (he:β t x≤b) : β t y≤b := by
  obtain ⟨m,hm⟩ := hb
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  by_contra! hg
  have hm' : m < k t+1 := by
    have hl := (lt_div_iff₀ hd).mp (hg.trans_le (hy t).2)
    rw [mul_comm,hm] at hl
    exact_mod_cast hl
  have hle : b ≤ (k t:ℝ)/D := by
    rw [le_div_iff₀ hd,mul_comm,hm]
    exact_mod_cast (show m ≤ k t by omega)
  have hcont : Continuous (fun r:ℝ => x+r • (x-y)) := by fun_prop
  have hmemb : ∀ᶠ r in 𝓝[>] (0:ℝ), x+r • (x-y) ∈ Box β D k :=
    hcont.continuousWithinAt.tendsto.eventually (by
      simp only [zero_smul,add_zero]; exact mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨r,hr,hr0⟩ := (hmemb.and self_mem_nhdsWithin).exists
  change 0<r at hr0
  have hr' := (hr t).1
  rw [map_add,map_smul,map_sub,smul_eq_mul] at hr'
  nlinarith [mul_neg_of_pos_of_neg hr0 (sub_neg.mpr (he.trans_lt hg))]

end HC36
end

section

namespace HC36
open Set Filter
open scoped Topology

private theorem choose_constraints {d h : ℕ} (β : Fin h → (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (S : Set (Fin h)) (hin : ∀ v : Fin d → ℝ, (∀ a ∈ S, β a v = 0) → v = 0) :
    ∃ t : Fin d → Fin h, Function.Injective t ∧
      Function.Injective (fun y : Fin d → ℝ => fun j => β (t j) y) ∧ ∀ j, t j ∈ S := by
  classical
  let L : S → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun i => β i.val
  obtain ⟨κ, a, hi, hs, hl⟩ := exists_linearIndependent' ℝ L
  let : Finite κ := Finite.of_injective a hi
  let : Fintype κ := Fintype.ofFinite κ
  let T := LinearMap.pi (L ∘ a)
  have ht : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    refine hin v fun i hsi => ?_
    have h : Submodule.span ℝ (range L) ≤
        LinearMap.ker (Module.Dual.eval ℝ (Fin d → ℝ) v) := by
      rw [← hs, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      exact congrFun hv j
    exact h (Submodule.subset_span (show L ⟨i,hsi⟩ ∈ range L from ⟨⟨i,hsi⟩,rfl⟩))
  have eq : Fintype.card κ = d := by
    apply le_antisymm
    · simpa [Module.finrank_linearMap, Module.finrank_pi] using hl.fintype_card_le_finrank
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective ht
  let e := (Fintype.equivFinOfCardEq eq).symm
  refine ⟨fun i => (a (e i)).val, Subtype.val_injective.comp (hi.comp e.injective), ?_,
    fun i => (a (e i)).property⟩
  intro x y he
  apply ht
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun he j

theorem hull {d h D : ℕ} (β : Fin h → (Fin d → ℝ) →ₗ[ℝ] ℝ) (k : Fin h → ℤ)
    (_hD : 0 < D) :
    let X := Fin d → ℝ
    let cell := fun k : Fin h → ℤ =>
      {x : X | ∀ a, (k a:ℝ)/D ≤ β a x ∧ β a x ≤ ((k a:ℝ)+1)/D}
    let verts := {x : X | ∃ t : Fin d → Fin h,
      Function.Injective t ∧
      Function.Injective (fun y : X => fun j => β (t j) y) ∧
      ∀ j, ∃ z : ℤ, β (t j) x=(z:ℝ)/D}
    IsCompact (cell k) → Set.Finite (verts ∩ cell k) → cell k=convexHull ℝ (verts ∩ cell k) := by
  classical
  intro X cell verts hc hf
  have hcv : Convex ℝ (cell k) := by
    intro x hx y hy p q hp hq hpq a
    exact ((convex_halfSpace_ge (β a).isLinear ((k a:ℝ)/D)).inter
      (convex_halfSpace_le (β a).isLinear (((k a:ℝ)+1)/D))) (hx a) (hy a) hp hq hpq
  refine Set.Subset.antisymm ?_ (convexHull_min inter_subset_right hcv)
  calc
    cell k = closure (convexHull ℝ ((cell k).extremePoints ℝ)) :=
      (closure_convexHull_extremePoints hc hcv).symm
    _ ⊆ convexHull ℝ (verts ∩ cell k) := by
      refine closure_minimal (convexHull_mono ?_) (hf.isCompact_convexHull ℝ).isClosed
      intro x hx
      have hm : x ∈ cell k := hx.1
      refine ⟨?_,hm⟩
      let S := {a | β a x = (k a:ℝ)/D ∨ β a x = ((k a:ℝ)+1)/D}
      have hin : ∀ v : Fin d → ℝ, (∀ a ∈ S, β a v = 0) → v = 0 := by
        intro v hv
        have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ cell k := by
          apply eventually_all.mpr
          intro a
          by_cases ha : a ∈ S
          · exact Eventually.of_forall fun t => by
              rw [map_add, map_smul, hv a ha, smul_zero, add_zero]
              exact hm a
          have hl : (k a:ℝ)/D < β a x :=
            lt_of_le_of_ne (hm a).1 fun e => ha (.inl e.symm)
          have hr : β a x < ((k a:ℝ)+1)/D :=
            lt_of_le_of_ne (hm a).2 fun e => ha (.inr e)
          have hh : Tendsto (fun t : ℝ => β a x + t * β a v) (𝓝 0) (𝓝 (β a x)) := by
            have hct : Continuous (fun t : ℝ => β a x + t * β a v) := by fun_prop
            simpa only [ContinuousAt,zero_mul,add_zero] using hct.continuousAt (x := (0:ℝ))
          filter_upwards [hh.eventually (Ioo_mem_nhds hl hr)] with t ht
          rw [map_add, map_smul, smul_eq_mul]
          exact ⟨ht.1.le,ht.2.le⟩
        have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
          simpa only [ContinuousAt,neg_zero] using (continuous_neg.continuousAt (x := (0:ℝ)))
        obtain ⟨t, ht0, h1, h2⟩ := (eventually_mem_nhdsWithin.and
          ((he.and (ht.eventually he)).filter_mono
            (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))).exists
        have hz := hx.2 h1 h2 (by
          refine ⟨1/2,1/2,by norm_num, by norm_num,by norm_num,?_⟩
          module)
        exact (smul_eq_zero.mp (add_eq_left.mp hz)).resolve_left ht0
      obtain ⟨t,h1,h2,h3⟩ := choose_constraints β S hin
      refine ⟨t,h1,h2,fun j => ?_⟩
      rcases h3 j with h|h
      · exact ⟨k (t j),h⟩
      exact ⟨k (t j)+1, by simpa using h⟩
end HC36
end

section

open scoped Classical in
private theorem hcb36p2 : ((∀ (d h g n s : ℕ) (β : Fin h → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (A : Fin g → ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)))
      (perm : Fin g → Equiv.Perm (Fin h))
      (u : Fin g → Fin d → ℚ) (c : Fin h → ℚ) (b : Fin n → ℚ)
      (valstep : ℚ) (extra : Fin s → ℚ),
      let X := Fin d → ℝ
      let C := {x : X | ∀ a, β a x ≤ (c a:ℝ)}
      let aff := fun a (x : X) => A a x+(fun j => (u a j:ℝ))
      (∀ a, β a≠0) → (∀ a j, ∃ q : ℚ, β a (Pi.single j 1)=(q:ℝ)) →
      (∀ x : X, (∀ a, β a x=0) → x=0) →
      (∀ a t, (β t).comp (A a).toLinearMap = β (perm a t)) →
      IsCompact C →
      (∀ x : X, ∃ a, ∃ z : Fin d → ℤ, ∃ y ∈ C,
        x=aff a y+(fun j => (z j:ℝ))) →
      ∃ D : ℕ, 0 < D ∧
        (∀ q ∈ Set.range b ∪ Set.range c ∪ Set.range extra ∪ {valstep},
          ∃ z : ℤ, (D:ℚ)*q=z) ∧
        (∀ a j, ∃ z : ℤ, (D:ℝ)*β a (Pi.single j 1)=z) ∧
        (∀ a t, ∃ z : ℤ, (D:ℝ)*β t (fun j => (u a j:ℝ))=z) ∧
        let wall := fun a (z : ℤ) => {x : X | β a x=(z:ℝ)/D}
        let cell := fun k : Fin h → ℤ =>
          {x : X | ∀ a, (k a:ℝ)/D ≤ β a x ∧ β a x ≤ ((k a:ℝ)+1)/D}
        let verts := {x : X | ∃ t : Fin d → Fin h,
          Function.Injective t ∧
          Function.Injective (fun y : X => fun j => β (t j) y) ∧
          ∀ j, ∃ z : ℤ, β (t j) x=(z:ℝ)/D}
        (∀ B : Set X, Bornology.IsBounded B → Set.Finite {k | (cell k ∩ B).Nonempty}) ∧
        (∀ k, IsCompact (cell k)) ∧
        (∀ a, {aff a '' wall t z | (t : Fin h) (z : ℤ)} =
          {wall t z | (t : Fin h) (z : ℤ)}) ∧
        (∀ z : Fin d → ℤ,
          {((fun x : X => x+(fun j => (z j:ℝ))) '' wall t k) | (t : Fin h) (k : ℤ)} =
          {wall t k | (t : Fin h) (k : ℤ)}) ∧
        (∀ k, (interior (cell k)).Nonempty → ∃ a, ∃ z : Fin d → ℤ,
          ∀ x ∈ cell k, (A a).symm (x-(fun j => (z j:ℝ))-(fun j => (u a j:ℝ))) ∈ C) ∧
        Set.Finite (verts ∩ C) ∧
        ∀ k, cell k=convexHull ℝ (verts ∩ cell k))) := by
  classical
  intro d h g n s β A perm u c b valstep extra X C aff _hn hr hin hp hc hcov
  obtain ⟨D,hD,hq,hb,hu⟩ := HC36.denominator β u c b valstep extra hr
  refine ⟨D,hD,hq,hb,hu,?_⟩
  intro wall cell verts
  let Z := fun (z:Fin d → ℤ) (j:Fin d) => (z j:ℝ)
  let U := fun (a:Fin g) (j:Fin d) => (u a j:ℝ)
  have hperm (a:Fin g) (i:Fin h) (y:X) : β i (A a y) = β (perm a i) y :=
    LinearMap.congr_fun (hp a i) y
  have hcompact : ∀ k, IsCompact (cell k) := HC36.compact β hin D
  refine ⟨HC36.localFinite β hD,hcompact,?_,?_,?_,HC36.nodesFinite β hD hc,?_⟩
  · intro a
    have hf : Function.Surjective (aff a) := by
      intro y
      refine ⟨(A a).symm (y-U a),?_⟩
      change A a ((A a).symm (y-U a)) + U a = y
      rw [LinearEquiv.apply_symm_apply,sub_add_cancel]
    apply HC36.walls β hD (aff a) hf (perm a) (fun t => β t (U a)) _ (hu a)
    intro t x
    rw [← hperm]
    exact map_add _ _ _
  · intro z
    have hf : Function.Surjective (fun x:X => x+Z z) := fun y => ⟨y-Z z,sub_add_cancel _ _⟩
    exact HC36.walls β hD _ hf (Equiv.refl _) (fun t => β t (Z z))
      (fun t x => map_add _ _ _) (HC36.integral β D hb z)
  · rintro k ⟨x,hx⟩
    obtain ⟨a,z,w,hw,he⟩ := hcov x
    refine ⟨a,z,?_⟩
    intro y hy t
    obtain ⟨i,hi⟩ := (perm a).surjective t
    have hE (r:X) : β i (A a r) = β t r := by rw [hperm,hi]
    change β t ((A a).symm (y-Z z-U a)) ≤ (c t:ℝ)
    rw [← hE,LinearEquiv.apply_symm_apply,map_sub,map_sub]
    have he' : x = A a w + U a + Z z := he
    have hxe : β i x ≤ (c t:ℝ) + β i (U a) + β i (Z z) := by
      rw [he',map_add,map_add,hE]
      exact add_le_add_left (add_le_add_left (hw t) _) _
    have hint : ∃ m:ℤ,(D:ℝ)*((c t:ℝ) + β i (U a) + β i (Z z))=m := by
      obtain ⟨m,hm⟩ := hq (c t) (.inl (.inl (.inr ⟨t,rfl⟩)))
      obtain ⟨l,hl⟩ := hu a i
      obtain ⟨r,hr'⟩ := HC36.integral β D hb z i
      change (D:ℝ)*β i (U a) = (l:ℝ) at hl
      change (D:ℝ)*β i (Z z) = (r:ℝ) at hr'
      have hm' : (D:ℝ)*(c t:ℝ)=(m:ℝ) := by exact_mod_cast hm
      exact ⟨m+l+r,by rw [mul_add,mul_add,hm',hl,hr',Int.cast_add,Int.cast_add]⟩
    have hy' := HC36.halfspace β hD (k:=k) (x:=x) (y:=y) hx hy i _ hint hxe
    linarith
  · intro k
    exact HC36.hull β k hD (hcompact k) (HC36.nodesFinite β hD (hcompact k))
end
end

section
open scoped Classical in
private theorem hcb36p3 : (∀ (X E G : Type) [Group G] [MulAction G X]
      (r : G →* Equiv.Perm E) (w : X → E → WithTop ℝ),
      (∀ (g : G) (x : X) (M : E), w (g • x) (r g M)=w x M) →
      Equivalence (fun x y => ∀ M, w x M=w y M) ∧
      ∀ (g : G) (x y : X), (∀ M, w x M=w y M) → ∀ M, w (g • x) M=w (g • y) M) := by
  classical
  intro X E G _ _ r w hw
  refine ⟨⟨fun x M => rfl, fun h M => (h M).symm, fun h h' M => (h M).trans (h' M)⟩, ?_⟩
  intro g x y h M
  obtain ⟨N, rfl⟩ := (r g).surjective M
  rw [hw, hw, h]
end

theorem Conjectures.EdgePublic.HcRationalApartmentCertificatesAndFineGrid : (by
  classical
  exact ((∀ (s d n h g v f : ℕ) (src dst : Fin n → Fin s) (β : Fin h → Fin d → ℚ)
      (lam : Fin n → Fin d → ℚ) (A : Fin g → Matrix (Fin d) (Fin d) ℚ)
      (pick : Fin f → Fin g) (shift : Fin f → Fin d → ℤ)
      (face : Fin v → Fin h → Bool)
      (nzI : Fin n → Fin n → Bool) (nzP nzM : Fin g → Fin n → Fin n → Bool)
      (qI : Fin n → Fin n → ℚ) (qP qM : Fin g → Fin n → Fin n → ℚ),
      let dot := fun (a : Fin d → ℚ) (x : Fin d → ℝ) => ∑ j, (a j:ℝ)*x j
      let C := fun (c : Fin h → ℝ) => {x : Fin d → ℝ | ∀ a, dot (β a) x ≤ c a}
      let aff := fun (u : Fin g → Fin d → ℝ) a (x : Fin d → ℝ) =>
        fun j => ∑ k, (A a j k:ℝ)*x k + u a j
      let off := fun (b : Fin s → ℝ) i => b (src i)-b (dst i)
      let valid := fun (b : Fin s → ℝ) (u : Fin g → Fin d → ℝ)
        (c : Fin h → ℝ) (z : Fin v → Fin d → ℝ) (L : ℝ) =>
        0 ≤ L ∧ (∀ a, 0 ≤ c a) ∧
        (∀ x ∈ C c, ∀ j, |x j| ≤ L) ∧
        (∀ t a, if face t a then dot (β a) (z t)=c a else dot (β a) (z t)<c a) ∧
        (∀ t, ∃ a : Fin d → Fin h,
          Function.Injective (fun y : Fin d → ℝ => fun j => dot (β (a j)) y) ∧
          ∀ j, face t (a j)=true) ∧
        (∀ x ∈ C c, (∃ a : Fin d → Fin h,
          Function.Injective (fun y : Fin d → ℝ => fun j => dot (β (a j)) y) ∧
          ∀ j, dot (β (a j)) x=c (a j)) → ∃ t, x=z t) ∧
        (∀ i j, nzI i j=true → ∀ x ∈ C c,
          0 ≤ (qI i j:ℝ)+off b i-off b j+dot (lam i) x-dot (lam j) x) ∧
        (∀ a i j, nzP a i j=true →
          0 ≤ (qP a i j:ℝ)+off b i-off b j+dot (lam i) (u a)) ∧
        (∀ a i j, nzM a i j=true →
          0 ≤ (qM a i j:ℝ)+off b i-off b j-dot (lam j) (u a)) ∧
        ∀ x : Fin d → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
          ∃ t : Fin f, ∃ y ∈ C c, ∀ j, x j=aff u (pick t) y j+(shift t j:ℝ)
      (∀ a i j, nzP a i j=true → ∀ t, ∑ k, lam i k*A a k t=lam j t) →
      (∀ a i j, nzM a i j=true → ∀ t, lam i t=∑ k, lam j k*A a k t) →
      (∃ b u c z L, valid b u c z L) →
      ∃ (b : Fin s → ℚ) (u : Fin g → Fin d → ℚ) (c : Fin h → ℚ)
        (z : Fin v → Fin d → ℚ) (L : ℚ),
        valid (fun i => (b i:ℝ)) (fun a j => (u a j:ℝ))
          (fun a => (c a:ℝ)) (fun t j => (z t j:ℝ)) (L:ℝ)) ∧
    (∀ (F : Type) [Field F] (v : AddValuation F (WithTop ℝ)) (n d : ℕ)
      (b : Fin n → ℝ) (lam : Fin n → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (U : (Matrix (Fin n) (Fin n) F)ˣ) (x y : Fin d → ℝ),
      let norm := fun x (z : Fin n → F) => Finset.univ.inf
        (fun i => v (z i)+((b i+lam i x:ℝ):WithTop ℝ))
      let good := fun x y (M : Matrix (Fin n) (Fin n) F) => ∀ i j,
        ((b j+lam j y-b i-lam i x:ℝ):WithTop ℝ) ≤ v (M i j)
      (∀ z, norm y z=norm x (Matrix.mulVec (↑U⁻¹) z)) ↔
        good x y (↑U⁻¹) ∧ good y x (↑U)) ∧
    (∀ (d h g n s : ℕ) (β : Fin h → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (A : Fin g → ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)))
      (perm : Fin g → Equiv.Perm (Fin h))
      (u : Fin g → Fin d → ℚ) (c : Fin h → ℚ) (b : Fin n → ℚ)
      (valstep : ℚ) (extra : Fin s → ℚ),
      let X := Fin d → ℝ
      let C := {x : X | ∀ a, β a x ≤ (c a:ℝ)}
      let aff := fun a (x : X) => A a x+(fun j => (u a j:ℝ))
      (∀ a, β a≠0) → (∀ a j, ∃ q : ℚ, β a (Pi.single j 1)=(q:ℝ)) →
      (∀ x : X, (∀ a, β a x=0) → x=0) →
      (∀ a t, (β t).comp (A a).toLinearMap = β (perm a t)) →
      IsCompact C →
      (∀ x : X, ∃ a, ∃ z : Fin d → ℤ, ∃ y ∈ C,
        x=aff a y+(fun j => (z j:ℝ))) →
      ∃ D : ℕ, 0 < D ∧
        (∀ q ∈ Set.range b ∪ Set.range c ∪ Set.range extra ∪ {valstep},
          ∃ z : ℤ, (D:ℚ)*q=z) ∧
        (∀ a j, ∃ z : ℤ, (D:ℝ)*β a (Pi.single j 1)=z) ∧
        (∀ a t, ∃ z : ℤ, (D:ℝ)*β t (fun j => (u a j:ℝ))=z) ∧
        let wall := fun a (z : ℤ) => {x : X | β a x=(z:ℝ)/D}
        let cell := fun k : Fin h → ℤ =>
          {x : X | ∀ a, (k a:ℝ)/D ≤ β a x ∧ β a x ≤ ((k a:ℝ)+1)/D}
        let verts := {x : X | ∃ t : Fin d → Fin h,
          Function.Injective t ∧
          Function.Injective (fun y : X => fun j => β (t j) y) ∧
          ∀ j, ∃ z : ℤ, β (t j) x=(z:ℝ)/D}
        (∀ B : Set X, Bornology.IsBounded B → Set.Finite {k | (cell k ∩ B).Nonempty}) ∧
        (∀ k, IsCompact (cell k)) ∧
        (∀ a, {aff a '' wall t z | (t : Fin h) (z : ℤ)} =
          {wall t z | (t : Fin h) (z : ℤ)}) ∧
        (∀ z : Fin d → ℤ,
          {((fun x : X => x+(fun j => (z j:ℝ))) '' wall t k) | (t : Fin h) (k : ℤ)} =
          {wall t k | (t : Fin h) (k : ℤ)}) ∧
        (∀ k, (interior (cell k)).Nonempty → ∃ a, ∃ z : Fin d → ℤ,
          ∀ x ∈ cell k, (A a).symm (x-(fun j => (z j:ℝ))-(fun j => (u a j:ℝ))) ∈ C) ∧
        Set.Finite (verts ∩ C) ∧
        ∀ k, cell k=convexHull ℝ (verts ∩ cell k)) ∧
    ∀ (X E G : Type) [Group G] [MulAction G X]
      (r : G →* Equiv.Perm E) (w : X → E → WithTop ℝ),
      (∀ (g : G) (x : X) (M : E), w (g • x) (r g M)=w x M) →
      Equivalence (fun x y => ∀ M, w x M=w y M) ∧
      ∀ (g : G) (x y : X), (∀ M, w x M=w y M) → ∀ M, w (g • x) M=w (g • y) M)) := by
  exact ⟨hcb36p0, hcb36p1, hcb36p2, hcb36p3⟩
