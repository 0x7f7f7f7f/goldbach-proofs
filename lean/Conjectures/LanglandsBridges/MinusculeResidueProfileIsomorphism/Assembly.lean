import Conjectures.LanglandsBridges.MinusculeResidueProfileIsomorphism.Forks

/- Construction by stages, initial data from one profile and the final isomorphism. -/

noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K] [CharZero K] {T : Type}

/-- The central entries of a family of full matrices determine the other entries
by linear operations, so any common submodule constraint extends to every entry. -/
theorem raw_family_mem (L : Submodule K (T → K)) (F : T → M K)
    (hr : ∀ t, raw (fun _ _ => True) (F t))
    (hm : ∀ a b, mid a → mid b → (fun t => F t a b) ∈ L) (x y : W) :
    (fun t => F t x y) ∈ L := by
  choose v l A δ hδ he using fun t => raw_iff_pack.mp (hr t)
  have hv (a : U) : (fun t => v t a) ∈ L := by
    have h := hm (w₂ (recL a)) (w₂ (recR a)) (mid_w₂ _) (mid_w₂ _)
    simp only [he,pack_22,b_rec] at h
    exact h
  have hl (a : U) : (fun t => l t a) ∈ L := by
    have h := hm (w₁ (recL a)) (w₁ (recR a)) (mid_w₁ _) (mid_w₁ _)
    simp only [he,pack_11,b_rec] at h
    have hh : (fun t => l t a) = (10 : K) • (fun t => l t a / 10) := by
      funext t
      simp only [Pi.smul_apply,smul_eq_mul]
      field_simp
    rw [hh]
    exact L.smul_mem _ h
  have hA (a b : U) : (fun t => A t a b) ∈ L := by
    have h := hm (w₁ b) (w₂ a) (mid_w₁ _) (mid_w₂ _)
    simp only [he,pack_12] at h
    exact h
  have hdiv (f : T → K) (hf : f ∈ L) (q : K) : (fun t => f t / q) ∈ L := by
    have hh : (fun t => f t / q) = q⁻¹ • f := by
      funext t
      simp [div_eq_mul_inv,mul_comm]
    rw [hh]
    exact L.smul_mem _ hf
  have hsum (z : U → T → K) (hz : ∀ a, z a ∈ L) : (fun t => ∑ a, z a t) ∈ L := by
    have hh : (fun t => ∑ a, z a t) = ∑ a, z a := by funext t; rw [Finset.sum_apply]
    rw [hh]
    exact L.sum_mem (fun a _ => hz a)
  have hb (z : T → V K) (hz : ∀ a, (fun t => z t a) ∈ L) (a b' : U) :
      (fun t => b (z t) a b') ∈ L := by
    refine hsum (fun i t => z t i * C i a b') ?_
    intro i
    have hh : (fun t => z t i * C i a b') = (C i a b' : K) • (fun t => z t i) := by
      funext t
      exact mul_comm _ _
    rw [hh]
    exact L.smul_mem _ (hz i)
  have hB (a b' : W) : (fun t => B (v t) (l t) (A t) a b') ∈ L := by
    unfold B
    dsimp only
    split_ifs
    · exact hdiv _ (L.neg_mem (hl _)) _
    · exact hdiv _ (L.neg_mem (hsum (fun i t => A t i i) (fun i => hA i i))) _
    · exact hdiv _ (hb l hl _ _) _
    · exact hA _ _
    · exact hdiv _ (L.smul_mem (-3 : K) (hv _)) _
    · exact hb v hv _ _
    · exact L.zero_mem
  simp only [he,pack]
  split_ifs
  · exact hB _ _
  · exact hB _ _

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K] {r m : ℕ} {X : Y K r}

theorem edge_recolor_perm (c : I r → W) (p : G r) (σ : Equiv.Perm (I r)) (i j : W) :
    recolor c p i j ∘ σ.symm =
      recolor (c ∘ σ.symm) (Prod.map σ σ p) i j := by
  funext a
  simp [recolor,Function.update_apply,Equiv.symm_apply_eq]

theorem edge_recolor_twice (c : I r → W) (p : G r) (u v i j : W) :
    recolor (recolor c p u v) p i j = recolor c p i j := by
  funext a
  simp only [recolor,Function.update_apply]
  split_ifs <;> rfl

theorem edge_perm_pairs [CharZero K] (hx : Stage m X) (c : I r → W) (hc : cost c ≤ m+1)
    (p : G r) (hu : ¬ mid (c p.1)) (σ : Equiv.Perm (I r)) (H : List (G r))
    (he : Paired X c p H)
    (he' : Paired X (c ∘ σ.symm) (Prod.map σ σ p) (H.map (Prod.map σ σ))) :
    X (c ∘ σ.symm) ((p :: H).map (Prod.map σ σ)) = X c (p :: H) := by
  obtain ⟨F,hF,hm,hc'⟩ := paired_iff.mp he
  have hf (i j : W) (hi : mid i) (hj : mid j) :
      F i j = residue X (c ∘ σ.symm) (Prod.map σ σ p) (H.map (Prod.map σ σ)) i j := by
    have ht := cost_recolor_lt c p hi hj (fun h => hu h.1)
    have eq := hx.perm _ (show cost (recolor c p i j) ≤ m by omega) σ (p::H)
    rw [edge_recolor_perm,List.map_cons] at eq
    exact (hm i j hi hj).trans eq.symm
  have eq := he'.determined hF hf
  simp only [Prod.map_fst,Prod.map_snd,Function.comp_apply,Equiv.symm_apply_apply] at eq
  rw [List.map_cons]
  exact eq.symm.trans hc'

theorem stage_upgrade [CharZero K] (hr : 2 ≤ r) (hx : Next m X)
    (hp : ∀ c, cost c ≤ m+1 → ∀ p : G r, p.1 ≠ p.2 → ∀ H, Paired X c p H) :
    Stage (m+1) X := by
  refine ⟨hx.old.mem,?_,hp⟩
  intro c hc σ
  by_cases h : cost c ≤ m
  · exact hx.old.perm c h σ
  obtain ⟨u,hu,_⟩ := hx.stars c (by omega)
  have hσ : cost (c ∘ σ.symm) ≤ m+1 := by rw [cost_perm]; exact hc
  have hg := edge_perm (hx.old.mem (c ∘ σ.symm)) σ
  have eq : (fun H => X (c ∘ σ.symm) (H.map (Prod.map σ σ))) = X c := by
    apply sub_eq_zero.mp
    refine edge_first_zero hr (Submodule.sub_mem _ hg (hx.old.mem c)) u ?_
    intro v hv H
    apply sub_eq_zero.mpr
    exact edge_perm_pairs hx.old c hc (u,v) hu σ H (hp c hc _ hv.symm H)
      (hp _ hσ _ (σ.injective.ne hv.symm) _)
  exact congrFun eq

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K] {r m : ℕ} {X : Y K r}

/-- The position used for extension depends only on which positions are central. -/
def edgePivot (hr : 2 ≤ r) (s : I r → Prop) : I r :=
  if h : ∃ u, ¬ s u then Classical.choose h else ⟨0,by omega⟩

theorem edgePivot_spec (hr : 2 ≤ r) (c : I r → W) (hc : cost c = m+1) :
    ¬ mid (c (edgePivot hr (fun u => mid (c u)))) := by
  have h : ∃ u, ¬ mid (c u) := by
    by_contra! hn
    have hh := (cost_zero_iff c).mpr hn
    omega
  unfold edgePivot
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem stage_mid_data (hx : Stage m X) (c : I r → W) (hc : cost c = m+1)
    (p : G r) (hp : p.1 ≠ p.2) (hu : ¬ mid (c p.2)) (H : List (G r)) :
    ∃ F : M K, raw (fun _ _ => True) F ∧
      (∀ i j, mid i → mid j → F i j = residue X c p H i j) := by
  have hlt := cost_recolor_lt c p (mid_w₁ 0) (mid_w₁ 0) (fun h => hu h.2)
  have he := hx.pairs (recolor c p (w₁ 0) (w₁ 0)) (by omega) p hp H
  obtain ⟨F,hF,hm,_⟩ := paired_iff.mp he
  refine ⟨F,hF,?_⟩
  intro i j hi hj
  simpa only [residue,edge_recolor_twice] using hm i j hi hj

def edgePairData (X : Y K r) (c : I r → W) (p : G r) (H : List (G r)) (z : K) : Prop :=
  ∃ F : M K, raw (fun _ _ => True) F ∧
    (∀ i j, mid i → mid j → F i j = residue X c p H i j) ∧ F (c p.1) (c p.2) = z

variable [CharZero K]

theorem stage_star_data (hx : Stage m X) (c : I r → W) (hc : cost c = m+1)
    (u : I r) (hu : ¬ mid (c u)) (v : I r) :
    ∃ g ∈ edgeOn (Finset.univ.erase u) (r-1-1),
      v ≠ u → ∀ H, edgePairData X c (v,u) H (g H) := by
  by_cases hv : v = u
  · exact ⟨0,Submodule.zero_mem _,fun h => False.elim (h hv)⟩
  choose F hF hm using stage_mid_data hx c hc (v,u) hv hu
  refine ⟨fun H => F H (c v) (c u),raw_family_mem _ F hF ?_ _ _,?_⟩
  · intro a b ha hb
    have hh : (fun H => F H a b) = (fun H => X (recolor c (v,u) a b) ((v,u)::H)) :=
      funext fun H => hm H a b ha hb
    rw [hh]
    exact edgeOn_cons (by rw [edgeOn_univ]; exact hx.mem _) (v,u)
  · exact fun _ H => ⟨F H,hF H,hm H,rfl⟩

theorem stage_extend_at (hr : 2 ≤ r) (hx : Stage m X) (c : I r → W) :
    ∃ g ∈ edge (r-1), (cost c ≤ m → g = X c) ∧
      ∀ _ : cost c = m+1, ∀ v, v ≠ edgePivot hr (fun u => mid (c u)) → ∀ H,
        edgePairData X c (v,edgePivot hr (fun u => mid (c u))) H
          (g ((v,edgePivot hr (fun u => mid (c u)))::H)) := by
  by_cases hc : cost c = m+1
  · let u := edgePivot hr (fun a => mid (c a))
    have hu := edgePivot_spec hr c hc
    choose F hF he using stage_star_data hx c hc u hu
    obtain ⟨g,hg,hg'⟩ := edge_lift u F (fun v _ => hF v)
    rw [show r-1-1+1 = r-1 by omega] at hg
    refine ⟨g,hg,fun h => False.elim (by omega),?_⟩
    intro _ v hv H
    change edgePairData X c (v,u) H (g ((v,u)::H))
    rw [hg' v hv H]
    exact he v hv H
  · exact ⟨X c,hx.mem c,fun _ => rfl,fun h => False.elim (hc h)⟩

theorem make_next (hr : 2 ≤ r) (hx : Stage m X) :
    ∃ D, Next m D ∧ ∀ c, cost c ≤ m → D c = X c := by
  choose D hd he hs using stage_extend_at hr hx
  refine ⟨D,⟨⟨hd,?_,?_⟩,?_⟩,he⟩
  · intro c hc σ H
    rw [he c hc,he _ (by rw [cost_perm]; exact hc)]
    exact hx.perm c hc σ H
  · intro c hc p hp H
    obtain ⟨F,hF,hm,hc'⟩ := paired_iff.mp (hx.pairs c hc p hp H)
    refine paired_iff.mpr ⟨F,hF,?_,by rw [he c hc]; exact hc'⟩
    intro a b ha hb
    unfold residue
    rw [he _ ((cost_recolor_le c p ha hb).trans hc)]
    exact hm a b ha hb
  · intro c hc
    refine ⟨_,edgePivot_spec hr c hc,?_⟩
    intro c' h
    have hpred : (fun u => mid (c' u)) = (fun u => mid (c u)) :=
      funext fun a => propext (h a)
    have hc' : cost c' = m+1 := by
      refine Eq.trans ?_ hc
      apply Finset.sum_congr rfl
      intro a _
      simp only [h a]
    rw [← hpred]
    intro v hv H
    obtain ⟨F,hF,hm,hc''⟩ := hs c' hc' v hv H
    refine paired_iff.mpr ⟨F,hF,?_,hc''⟩
    intro a b ha hb
    have hlt := cost_recolor_lt c' (v,edgePivot hr (fun u => mid (c' u))) ha hb
      (fun hh => edgePivot_spec hr c' hc' hh.2)
    unfold residue
    rw [he _ (by omega)]
    exact hm a b ha hb

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes
variable {K : Type} [Field K] [CharZero K] {r n : ℕ} {X : Y K r} {d : I r → ℕ}

theorem stage_global (hx : Stage r X) : base (r-1) (fun _ => True) X ∧ test X full := by
  refine ⟨⟨hx.mem,fun σ _ c H => hx.perm c (cost_le c) σ H⟩,?_⟩
  intro p hp c H
  change raw (fun _ _ => True) (residue X c p H)
  obtain ⟨F,hF,hm,_⟩ := paired_iff.mp (hx.pairs c (cost_le _) p hp H)
  have eq : residue X c p H = F := by
    funext i j
    have hf (a b : W) (ha : mid a) (hb : mid b) :
        F a b = residue X (recolor c p i j) p H a b := by
      simpa only [residue,edge_recolor_twice] using hm a b ha hb
    have he := (hx.pairs (recolor c p i j) (cost_le _) p hp H).determined hF hf
    rw [recolor_left c hp,recolor_right] at he
    exact he.symm
  rw [eq]
  exact hF

theorem stage_iterate (hr : 2 ≤ r)
    (hstep : ∀ {m : ℕ} {D : Y K r}, Next m D →
      ∀ c, cost c ≤ m+1 → ∀ p : G r, p.1 ≠ p.2 → ∀ H, Paired D c p H)
    (hx : Stage 0 X) (m : ℕ) :
    ∃ D, Stage m D ∧ ∀ c, cost c = 0 → D c = X c := by
  induction m with
  | zero => exact ⟨X,hx,fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨Y',hy,he⟩ := ih
    obtain ⟨D,hd,h'⟩ := make_next hr hy
    exact ⟨D,stage_upgrade hr hd (hstep hd),fun c hc =>
      (h' c (by omega)).trans (he c hc)⟩

theorem stage_finish (hr : 2 ≤ r)
    (hstep : ∀ {m : ℕ} {D : Y K r}, Next m D →
      ∀ c, cost c ≤ m+1 → ∀ p : G r, p.1 ≠ p.2 → ∀ H, Paired D c p H)
    (hx : Stage 0 X) (hd : central d) (hn : ∑ i, d i = n) :
    ∃ D, top n D ∧ cut d D = cut d X := by
  obtain ⟨Y',hy,he⟩ := stage_iterate hr hstep hx r
  obtain ⟨hb,ht⟩ := stage_global hy
  refine ⟨_,weight_top n hb ht,?_⟩
  rw [cut_weight hn]
  funext c
  by_cases h : g ∘ c = d
  · rw [cut_applies _ _ _ h,cut_applies _ _ _ h]
    apply he
    rw [cost_zero_iff]
    exact (show central (g ∘ c) by rw [h]; exact hd)
  · rw [cut_vanishes _ _ _ h,cut_vanishes _ _ _ h]

end MinRes
end

/- Extend one profile equivariantly along its orbit, with zero on other
   orbits. Two choices differ by a permutation fixing the given profile. -/
noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K] {r : ℕ} {d : I r → ℕ} {Z : Y K r}

def aligns (d : I r → ℕ) (c : I r → W) (σ : Equiv.Perm (I r)) : Prop :=
  ∀ i, g (c i) = d (σ i)

def spread (d : I r → ℕ) (Z : Y K r) (c : I r → W) : List (G r) → K :=
  if h : ∃ σ, aligns d c σ then
    fun H => Z (c ∘ h.choose.symm) (H.map (Prod.map h.choose h.choose))
  else 0

theorem spread_absent {c : I r → W} (hn : ¬ ∃ σ, aligns d c σ) : spread d Z c = 0 :=
  dite_eq_right hn

theorem spread_at (hz : mixed d Z) {c : I r → W} {τ : Equiv.Perm (I r)}
    (ht : aligns d c τ) (H : List (G r)) :
    spread d Z c H = Z (c ∘ τ.symm) (H.map (Prod.map τ τ)) := by
  have hex : ∃ σ, aligns d c σ := ⟨τ, ht⟩
  let σ := hex.choose
  have hs : aligns d c σ := hex.choose_spec
  let ρ : Equiv.Perm (I r) := σ.symm.trans τ
  have hρ : d ∘ ρ = d := by
    funext i
    change d (τ (σ.symm i)) = d i
    rw [← ht, hs, Equiv.apply_symm_apply]
  have hc : (c ∘ σ.symm) ∘ ρ.symm = c ∘ τ.symm := by
    funext i
    change c (σ.symm (σ (τ.symm i))) = c (τ.symm i)
    rw [Equiv.symm_apply_apply]
  have hp : ρ ∘ σ = τ := by
    funext i
    change τ (σ.symm (σ i)) = τ i
    rw [Equiv.symm_apply_apply]
  have he := hz.2.1.2 ρ hρ (c ∘ σ.symm) (H.map (Prod.map σ σ))
  rw [hc, List.map_map, Prod.map_comp_map, hp] at he
  rw [spread, dite_eq_left hex]
  exact he.symm

theorem spread_base (hz : mixed d Z) : base (r-1) (fun _ => True) (spread d Z) := by
  constructor
  · intro c
    by_cases ha : ∃ σ, aligns d c σ
    · rw [spread, dite_eq_left ha]
      exact edge_perm (hz.2.1.1 _) _
    · rw [spread_absent ha]
      exact Submodule.zero_mem _
  intro σ _ c H
  by_cases ha : ∃ τ, aligns d c τ
  · obtain ⟨τ,ht⟩ := ha
    let ρ : Equiv.Perm (I r) := σ.symm.trans τ
    have hr : aligns d (c ∘ σ.symm) ρ := fun i => ht (σ.symm i)
    have hp : ρ ∘ σ = τ := by
      funext i
      change τ (σ.symm (σ i)) = τ i
      rw [Equiv.symm_apply_apply]
    have hc : (c ∘ σ.symm) ∘ ρ.symm = c ∘ τ.symm := by
      funext i
      change c (σ.symm (σ (τ.symm i))) = c (τ.symm i)
      rw [Equiv.symm_apply_apply]
    rw [spread_at hz hr, spread_at hz ht, hc, List.map_map, Prod.map_comp_map, hp]
  · have hn : ¬ ∃ ρ, aligns d (c ∘ σ.symm) ρ := by
      rintro ⟨ρ,hr⟩
      apply ha
      refine ⟨σ.trans ρ, fun i => ?_⟩
      have h := hr (σ i)
      rw [Function.comp_apply, Equiv.symm_apply_apply] at h
      exact h
    rw [spread_absent hn, spread_absent ha]
    rfl

theorem spread_cut (hz : mixed d Z) : cut d (spread d Z) = Z := by
  funext c
  by_cases hc : g ∘ c = d
  · rw [cut_applies _ _ _ hc]
    have h : aligns d c (Equiv.refl _) := fun i => congrFun hc i
    funext H
    rw [spread_at hz h]
    have he : Prod.map (Equiv.refl (I r)) (Equiv.refl (I r)) = id :=
      funext fun _ => rfl
    rw [he, List.map_id]
    rfl
  · rw [cut_vanishes _ _ _ hc]
    have h := congrFun hz.1 c
    rw [cut_vanishes _ _ _ hc] at h
    exact h

end MinRes
end

/- A single profile permutation works for a whole bidegree. The 11, 12
   and 22 blocks determine three independent pieces of the raw matrices. -/
noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K] {r : ℕ} {d : I r → ℕ} {Z : Y K r}

theorem aligns_recolor (c : I r → W) (p : G r) (σ : Equiv.Perm (I r))
    {i j a b : W} (hi : g i = g a) (hj : g j = g b) :
    aligns d (recolor c p i j) σ ↔ aligns d (recolor c p a b) σ := by
  simp only [aligns, recolor, Function.update_apply, apply_ite g, hi, hj]

theorem spread_block (hz : mixed d Z) (c : I r → W) {p : G r} (hp : p.1 ≠ p.2)
    (H : List (G r)) (a b : W) :
    raw (fun i j => g i = g a ∧ g j = g b) (residue (spread d Z) c p H) := by
  by_cases h : ∃ σ, aligns d (recolor c p a b) σ
  · obtain ⟨σ,hσ⟩ := h
    have ha := hσ p.1
    have hb := hσ p.2
    rw [recolor_left c hp] at ha
    rw [recolor_right] at hb
    have hg := hz.2.2 (Prod.map σ σ p) (σ.injective.ne hp) (c ∘ σ.symm)
      (H.map (Prod.map σ σ))
    refine raw_restrict hg (fun i j hij => ⟨hij.1.trans ha, hij.2.trans hb⟩) ?_
    rintro i j ⟨hi,hj⟩
    have h' := (aligns_recolor c p σ hi hj).mpr hσ
    unfold residue
    rw [spread_at hz h', edge_recolor_perm, List.map_cons]
    rfl
  · refine raw_restrict (raw_zero (K := K) (fun _ _ => True)) (fun _ _ _ => trivial) ?_
    rintro i j ⟨hi,hj⟩
    have hn : ¬ ∃ σ, aligns d (recolor c p i j) σ := by
      rintro ⟨σ,hσ⟩
      exact h ⟨σ, (aligns_recolor c p σ hi hj).mp hσ⟩
    rw [residue, spread_absent hn]
    rfl

theorem join_blocks (F : M K) (hs : ∀ i j, F i j = F j i)
    (hb : ∀ a b, raw (fun i j => g i = g a ∧ g j = g b) F) :
    raw (fun i j => mid i ∧ mid j) F := by
  obtain ⟨_,l,_,_,_,h₁₁⟩ := hb (w₁ 0) (w₁ 0)
  obtain ⟨_,_,A,δ,hA,h₁₂⟩ := hb (w₁ 0) (w₂ 0)
  obtain ⟨v,_,_,_,_,h₂₂⟩ := hb (w₂ 0) (w₂ 0)
  simp only [g_w₁, g_w₂] at h₁₁ h₁₂ h₂₂
  have he (i j : W) (hi : g i = 1) (hj : g j = 2) : F i j = pack v l A i j := by
    rw [h₁₂ i j ⟨hi,hj⟩]
    norm_num [pack, B, hi, hj]
  refine ⟨v,l,A,δ,hA,?_⟩
  rintro i j ⟨hi,hj⟩
  change F i j = pack v l A i j
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · rw [h₁₁ i j ⟨hi,hj⟩]
    norm_num [pack, B, hi, hj]
  · exact he i j hi hj
  · rw [hs i j, pack_comm v l A i j]
    exact he j i hj hi
  · rw [h₂₂ i j ⟨hi,hj⟩]
    norm_num [pack, B, hi, hj]

theorem spread_stage (hz : mixed d Z) : Stage 0 (spread d Z) := by
  have hb := spread_base hz
  refine ⟨hb.1, fun c _ σ H => hb.2 σ trivial c H, ?_⟩
  intro c hc p hp H
  have hm := (cost_zero_iff c).mp (Nat.eq_zero_of_le_zero hc)
  have hg := join_blocks _ (residue_symm hb c hp H) (spread_block hz c hp H)
  refine raw_restrict hg ?_ (fun _ _ _ => rfl)
  rintro i j (h | ⟨rfl,rfl⟩)
  · exact h
  · exact ⟨hm _, hm _⟩

/-- The seed construction in fact needs no restriction on d. For a
    noncentral profile the middle-colour portion is identically zero. -/
theorem seed (hz : mixed d Z) (_hd : central d) :
    ∃ X, Stage 0 X ∧ cut d X = Z :=
  ⟨spread d Z, spread_stage hz, spread_cut hz⟩

end MinRes
end

/- At each stage the constructed star determines all other pairs, by probing
   the second contraction at its centre. This covers even the smallest arity. -/
noncomputable section
open scoped Classical
namespace MinRes
variable {K : Type} [Field K] [CharZero K] {r n m : ℕ} {X : Y K r} {d : I r → ℕ}

theorem all_pairs (hx : Next m X) (c : I r → W) (h : cost c ≤ m+1)
    (p : G r) (hp : p.1 ≠ p.2) (H : List (G r)) : Paired X c p H := by
  by_cases old : cost c ≤ m
  · exact hx.old.pairs c old p hp H
  have hc : cost c = m+1 := by omega
  obtain ⟨u,hu,hs⟩ := hx.stars c hc
  obtain ⟨a,b⟩ := p
  change a ≠ b at hp
  have star : GoodAt X c u := hs c fun _ => Iff.rfl
  by_cases hbu : b = u
  · subst b
    exact star a hp H
  by_cases hau : a = u
  · subst a
    exact paired_flip hx.old.mem c u b hp (star b hp.symm) H
  refine second_test hx.old.mem c (a,b) u hp hau hbu ?_ H
  intro v hvu t
  by_cases hbv : b = v
  · subst v
    have he : residue X c (a,b) ((b,u)::t) = 0 := by
      funext i j
      exact edge_gone (hx.old.mem _) hp u t
    unfold Paired
    rw [he]
    exact raw_zero _
  by_cases hav : a = v
  · subst v
    exact next_fork ⟨h_h,tr_stab,stab_iff⟩ hx c hc u hu hs hp hau hbu t
  exact next_sep hx c hc u hu hs hp hau hbu hvu hav hbv t

theorem lift_seed (hr : 2 ≤ r) (hx : Stage 0 X) (hd : central d) (hn : ∑ i, d i = n) :
    ∃ D, top n D ∧ cut d D = cut d X :=
  stage_finish hr (fun h => all_pairs h) hx hd hn

end MinRes
end

noncomputable section
open scoped Classical
namespace MinRes

theorem profile_theorem {K : Type} [Field K] [CharZero K] {r : ℕ} (hr : 2 ≤ r)
    (init : ∀ {d : I r → ℕ} {Z : Y K r}, mixed d Z → central d →
      ∃ X, Stage 0 X ∧ cut d X = Z) :
    (∀ (j : ℕ) (X : Y K r), base j (fun _ => True) X →
      (test X full ↔ test X (fun _ => cart))) ∧
    ∀ n : ℕ,
      ((n < r ∨ 2*r < n) → ∀ X : Y K r, top n X → X = 0) ∧
      (r ≤ n → n ≤ 2*r → ∀ d : I r → ℕ, (∀ i, d i = 1 ∨ d i = 2) →
        (∑ i, d i) = n →
        (∀ X : Y K r, top n X → mixed d (cut d X)) ∧
        ∀ Z : Y K r, mixed d Z → ∃! X, top n X ∧ cut d X = Z) := by
  have detect : FirstTest K r := fun {_} hf i h => edge_first_zero hr hf i h
  refine ⟨fun _ _ hb => test_equiv (fun _ hs => raw_iff_cart hs) hb, ?_⟩
  intro n
  refine ⟨fun hs _ hX => top_outside detect hs hX, ?_⟩
  intro _ _ d hd hn
  refine ⟨fun _ hX => cut_mixed d hX, ?_⟩
  intro Z hz
  obtain ⟨X,hX,hcut⟩ := init hz hd
  obtain ⟨D,hD,eq⟩ := lift_seed hr hX hd hn
  have h : cut d D = Z := eq.trans hcut
  exact ⟨D,⟨hD,h⟩,fun _ he => top_unique detect he.1 hD hd hn (he.2.trans h.symm)⟩

end MinRes
end
