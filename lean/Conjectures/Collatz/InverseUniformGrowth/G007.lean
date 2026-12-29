import Conjectures.Collatz.InverseUniformGrowth.G095
section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

abbrev Ring3 (D : ℕ) := ZMod (3^D)
abbrev Coupling (D : ℕ) := Ring3 D × Ring3 D → ℝ

variable {k n m D : ℕ}

theorem prime_transfer {u a : ℕ} (hu : ¬3^k ∣ u) (hd : 3^(n+k) ∣ a*u) :
    3^n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have ha : 3 ∣ a := by
      by_contra hg
      have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hg).pow_left k
      exact hu (hc.dvd_of_dvd_mul_left
        (dvd_trans (pow_dvd_pow 3 (show k ≤ n+1+k by omega)) hd))
    obtain ⟨a,rfl⟩ := ha
    rw [show n+1+k=n+k+1 by omega,pow_succ',mul_assoc] at hd
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih (Nat.dvd_of_mul_dvd_mul_left (by decide) hd))

theorem low_distinct {u v : Ring3 D} (hk : k ≤ D) (hd : low k u ≠ low k v) :
    ¬3^k ∣ (u-v).val := by
  intro hc
  have he : low k (u-v) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hc
  have hh := low_add hk (u-v) v
  rw [he,zero_add,sub_add_cancel] at hh
  exact hd hh

theorem many_translates {u : Ring3 D} (hk : k ≤ D) (hd : ¬ 3^k ∣ u.val) (x : Ring3 D) :
    Set.InjOn (fun j : ℕ => x + j • u) ↑(range (3^(D-k))) := by
  have hl {i j : ℕ} (hi : i ∈ range (3^(D-k))) (he : i • u = j • u) : i ≤ j := by
    by_contra! hn
    have h₁ : (i-j) • u = 0 := by
      apply add_right_cancel (b := j • u)
      rw [← add_nsmul, Nat.sub_add_cancel hn.le,he,zero_add]
    have h₂ : 3^(D-k+k) ∣ (i-j)*u.val := by
      rw [Nat.sub_add_cancel hk,← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
        ← nsmul_eq_mul]
      exact h₁
    have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt hn) (prime_transfer hd h₂)
    have := mem_range.mp hi
    omega
  intro i hi j hj he
  have h := add_left_cancel he
  exact le_antisymm (hl hi h) (hl hj h.symm)

theorem period_atoms {a : Ring3 D → ℝ} (ha : Law a) {u : Ring3 D}
    (hk : k ≤ D) (hd : ¬ 3^k ∣ u.val) (hp : ∀ x, a (x+u) = a x) (x : Ring3 D) :
    (3:ℝ)^(D-k) * a x ≤ 1 := by
  have hh (j : ℕ) : a (x+j • u) = a x := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul,← add_assoc,hp,ih]
  have hs := sum_le_univ_sum_of_nonneg (s := (range (3^(D-k))).image
    (fun j : ℕ => x + j • u)) ha.nonneg
  rw [sum_image (many_translates hk hd x),ha.total] at hs
  simp only [hh] at hs
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hs

theorem period_entropy {a : Ring3 D → ℝ} (ha : Law a) {u : Ring3 D}
    (hk : k ≤ D) (hd : ¬ 3^k ∣ u.val) (hp : ∀ x, a (x+u) = a x) :
    (D:ℝ)*log 3 - k*log 3 ≤ ent a := by
  have hc (x : Ring3 D) : a x ≤ exp (-((D:ℝ)*log 3 - k*log 3)) := by
    rw [← sub_mul,← Nat.cast_sub hk,← log_pow,exp_neg,exp_log (by positivity)]
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact period_atoms ha hk hd hp x
  have hs : Dominated a a := fun _ h => h
  have ht := cross_ent_lower ha hs hc
  rwa [(kl_bounds ha ha hs).2.mpr rfl,add_zero] at ht

theorem rigid_many {J : Coupling D} (hJ : Law J) (hk : k ≤ D)
    (he : 0 < ent (push (low k) (right J))) (hz : mi J + mi (shear J) = 0) :
    (D:ℝ)*log 3 - k*log 3 ≤ ent (left J) := by
  obtain ⟨u,v,hu,hv,he'⟩ := exists_distinct_of_ent_pos hJ.right he
  exact period_entropy hJ.left hk (low_distinct hk he') (mi_rigid_translation hJ hz hu hv)

theorem compact_rigid (hk : k ≤ D) {α : ℝ} (hα : 0 < α) :
    ∃ T : ℝ, 0 < T ∧ ∀ J : Coupling D, Law J →
      α ≤ ent (push (low k) (right J)) →
      T * (mi J + mi (shear J)) ≤ 1 →
      (D:ℝ)*log 3 - k*log 3 - 1 ≤ ent (left J) := by
  let bad : Set (Coupling D) :=
    ({J | Law J} ∩ {J | α ≤ ent (push (low k) (right J))}) ∩
      {J | ent (left J) ≤ (D:ℝ)*log 3 - k*log 3 - 1}
  have hc : IsCompact bad := by
    refine ((law_compact _).inter_right ?_).inter_right ?_
    · exact isClosed_le continuous_const
        (continuous_ent.comp ((continuous_push _).comp continuous_right))
    · exact isClosed_le (continuous_ent.comp continuous_left) continuous_const
  by_cases hb : bad.Nonempty
  · let F := fun J : Coupling D => miExt J + miExt (shear J)
    have hf : Continuous F := continuous_miExt.add (continuous_miExt.comp continuous_shear)
    have he (J : Coupling D) (hj : Law J) : F J = mi J + mi (shear J) := by
      rw [mi_ent hj,mi_ent hj.shear]; rfl
    obtain ⟨J,hJ,hmin⟩ := hc.exists_isMinOn hb hf.continuousOn
    have hj : Law J := hJ.1.1
    have hpos : 0 < F J := by
      rw [he J hj]
      refine lt_of_le_of_ne (add_nonneg (mi_nonneg hj) (mi_nonneg hj.shear)) ?_
      intro hn
      have hh := rigid_many hj hk (hα.trans_le hJ.1.2) hn.symm
      linarith only [hh,show ent (left J) ≤ (D:ℝ)*log 3 - k*log 3 - 1 from hJ.2]
    refine ⟨2/F J,by positivity,?_⟩
    intro P hP heP hs
    by_contra! hlt
    have hv := isMinOn_iff.mp hmin P ⟨⟨hP,heP⟩,hlt.le⟩
    rw [he P hP] at hv
    have ht := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2 / F J)
    rw [div_mul_cancel₀ _ hpos.ne'] at ht
    linarith only [ht,hs]
  · exact ⟨1,one_pos,fun P hP heP _ =>
      le_of_not_gt (fun hlt => hb ⟨P,⟨hP,heP⟩,hlt.le⟩)⟩

end MathFind.Collision
end
end

section
 
noncomputable section
namespace MathFind.Collision
open Ternary Ternary.ModBlock Real Finset

def Rigid (K : ℕ) (α T : ℝ) : Prop :=
  ∀ D ≤ K, ∀ k ≤ D, ∀ J : Coupling D, Law J →
    α ≤ ent (push (low k) (right J)) →
    T * (mi J + mi (shear J)) ≤ 1 →
    (D:ℝ)*log 3 - k*log 3 - 1 ≤ ent (left J)

theorem uniform_rigid (K : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ T, 0 < T ∧ Rigid K α T := by
  have hp (D k : ℕ) : ∃ T : ℝ, 0 < T ∧ (k ≤ D →
      ∀ J : Coupling D, Law J → α ≤ ent (push (low k) (right J)) →
      T * (mi J + mi (shear J)) ≤ 1 →
      (D:ℝ)*log 3 - k*log 3 - 1 ≤ ent (left J)) := by
    by_cases h : k ≤ D
    · obtain ⟨T,hT,ht⟩ := compact_rigid h hα
      exact ⟨T,hT,fun _ => ht⟩
    exact ⟨1,one_pos,fun he => (h he).elim⟩
  choose t ht hr using fun D k => hp D k
  let S := ∑ D ∈ range (K+1), ∑ k ∈ range (K+1), t D k
  have hs (D : ℕ) : 0 ≤ ∑ k ∈ range (K+1), t D k :=
    sum_nonneg (fun _ _ => (ht _ _).le)
  have hn : 0 ≤ S := sum_nonneg (fun D _ => hs D)
  refine ⟨1+S,by positivity,?_⟩
  intro D hD k hk J hJ he hmi
  refine hr D k hk J hJ he (le_trans ?_ hmi)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (mi_nonneg hJ) (mi_nonneg hJ.shear))
  have ht₀ : t D k ≤ ∑ j ∈ range (K+1), t D j :=
    single_le_sum (fun _ _ => (ht _ _).le) (mem_range.mpr (by omega))
  have ht₁ : (∑ j ∈ range (K+1), t D j) ≤ S :=
    single_le_sum (fun i _ => hs i) (mem_range.mpr (by omega))
  linarith only [ht₀,ht₁]

variable {D k K : ℕ} {α T M γ P : ℝ}


 
theorem score_point (hα : 0 < α) (hT : 0 < T) (hM : 0 < M) (hγ : 0 ≤ γ)
    (hr : Rigid K α T) (hD : D ≤ K) (hk : k ≤ D) (hm : (k:ℝ)*log 3 + 1 ≤ M)
    (hP : M + γ*M ≤ P) {J : Coupling D} (hJ : Law J) {a : Ring3 D → ℝ}
    (ha : Law a) (hs : Dominated (left J) a)
    (hc : (D:ℝ)*log 3 + log (moment 2 a) ≤ P) :
    (D:ℝ)*log 3 + (ent (left J) + 2*(∑ x, left J x * log (a x))) ≤
      P + γ*α - γ * ent (push (low k) (right J)) + γ*M*T * (mi J + mi (shear J)) := by
  let H := ent (push (low k) (right J))
  let I := mi J + mi (shear J)
  have h₁ := score_le ha hJ.left hs 2
  have h₂ := score_le_ent ha hJ.left hs (by norm_num : (0:ℝ) ≤ 2)
  have hh : H ≤ M := by
    have hv := ent_le_card (hJ.right.push (low k))
    rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat,log_pow] at hv
    exact hv.trans (by linarith only [hm])
  have hi : 0 ≤ I := add_nonneg (mi_nonneg hJ) (mi_nonneg hJ.shear)
  have ht := mul_nonneg hT.le hi
  have hpen := mul_nonneg (mul_nonneg hγ hM.le) ht
  by_cases he : H ≤ α
  · linarith only [h₁,hc,hpen,mul_le_mul_of_nonneg_left he hγ]
  have hu := mul_le_mul_of_nonneg_left hh hγ
  by_cases hf : T*I ≤ 1
  · have h₃ := hr D hD k hk J hJ (le_of_not_ge he) hf
    linarith only [h₂,h₃,hpen,hu,hP,hm,mul_nonneg hγ hα.le]
  · have h₃ := mul_le_mul_of_nonneg_left (le_of_not_ge hf) (mul_nonneg hγ hM.le)
    linarith only [h₁,hc,h₃,hu,mul_nonneg hγ hα.le]

variable {Ω : Type*} [Fintype Ω] {m : ℕ} {Q : Ω → ℝ} {a : Ring3 m → ℝ}
    (X Y : Ω → Ring3 m)

def headH (Q : Ω → ℝ) (j D k : ℕ) (s : Ring3 j × Ring3 j) : ℝ :=
  ent (push (low k) (cond Q (past j X Y) (block j D ∘ Y) s))

theorem head_step (hQ : Law Q) (j : ℕ) (hk : k ≤ D) :
    prefixH Y X Q (j+k) - prefixH Y X Q j ≤
      ∑ s, push (past j X Y) Q s * headH X Y Q j D k s := by
  refine (prefixH_step_rev X Y hQ j k).trans_eq ?_
  have he : low k ∘ block j D ∘ Y = block j k ∘ Y := by
    funext v
    simp only [Function.comp_apply,low,block,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hk)
  simp only [headH,push_cond,he]
  rfl

end MathFind.Collision
end
end
