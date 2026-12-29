import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylJet

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K} {a b : L}

abbrev DerOp (K : Type) [Field K] := Module.End K (Alg K)

structure Acts (hf : Model K f) (P : DerOp K) (A : Op K) : Prop where
  one : P 1 = 0
  mul : ∀ z w, P (z * w) = P z * w + z * P w
  gen : ∀ v, P (emb hf v) = emb hf (A v)

variable {P Q : DerOp K} {A B : Op K} {hf : Model K f}

theorem Acts.unique (hp : Acts hf P A) (hq : Acts hf Q A) : P = Q := by
  apply LinearMap.ext
  intro z
  induction z using emb_induction hf with
  | ho => rw [hp.one,hq.one]
  | ha z w hz hw => rw [map_add,map_add,hz,hw]
  | hs c z hz => rw [map_smul,map_smul,hz]
  | hm v z hz => rw [hp.mul,hq.mul,hp.gen,hq.gen,hz]

theorem Acts.smul (hp : Acts hf P A) (c : K) : Acts hf (c • P) (c • A) where
  one := by rw [LinearMap.smul_apply, hp.one, smul_zero]
  mul := by
    intro z w
    rw [LinearMap.smul_apply, hp.mul, smul_add, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_mul_assoc, mul_smul_comm]
  gen := by
    intro v
    rw [LinearMap.smul_apply, hp.gen, LinearMap.smul_apply, map_smul]

theorem Acts.comm (hp : Acts hf P A) (hq : Acts hf Q B) :
    Acts hf (P * Q - Q * P) (A * B - B * A) where
  one := by simp only [LinearMap.sub_apply, mul_apply_eq_comp, hp.one, hq.one, map_zero, sub_self]
  mul := by
    intro z w
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hp.mul, hq.mul, map_add, sub_mul, mul_sub]
    abel
  gen := by
    intro v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hp.gen, hq.gen, map_sub]

theorem diff_mul (hf : Model K f) (ha : Rt a) (z w : Alg K) :
    diff hf ha (z * w) = diff hf ha z * w + z * diff hf ha w := by
  induction z using emb_induction hf with
  | ho => rw [one_mul,diff_one,zero_mul,one_mul,zero_add]
  | ha z y hz hy => rw [add_mul,map_add,hz,hy,map_add,add_mul,add_mul]; abel
  | hs c z hz =>
    rw [smul_mul_assoc,map_smul,hz,map_smul,smul_add,smul_mul_assoc,smul_mul_assoc]
  | hm v z hz =>
    rw [mul_assoc, diff_cons, diff_cons, hz, mul_add, add_mul, mul_assoc, mul_assoc, mul_assoc]
    abel

def rootD (hf : Model K f) (a : L) : DerOp K := if ha : Rt a then diff hf ha else 0

theorem rootD_rt (hf : Model K f) (ha : Rt a) : rootD hf a = diff hf ha := by
  rw [rootD, dite_eq_left ha]

theorem rootD_not (hf : Model K f) (hn : ¬Rt a) : rootD hf a = 0 := by
  rw [rootD, dite_eq_right hn]

theorem acts_root (hf : Model K f) (a : L) : Acts hf (rootD hf a) (ad (rv K a)) := by
  by_cases ha : Rt a
  · rw [rootD_rt hf ha, ad_rv K ha]
    exact ⟨diff_one hf ha, diff_mul hf ha, diff_emb hf ha⟩
  have hv : rv K a = 0 := by
    apply space_ext
    · intro i
      rfl
    · intro b hb
      rw [coord_rv K _ hb, ite_eq_right (fun h : b = a => ha (h ▸ hb)), coord_zero]
  rw [rootD_not hf ha, hv, ad_zero]
  exact ⟨rfl,fun z w => by simp,fun v => by simp⟩

theorem acts_bracket (hf : Model K f) (a b : L) :
    Acts hf (rootD hf a * rootD hf b - rootD hf b * rootD hf a)
      (ad (ad (rv K a) (rv K b))) := by
  rw [ad_bracket_ring]
  exact (acts_root hf a).comm (acts_root hf b)

def corD (hf : Model K f) (a : L) : DerOp K :=
  rootD hf (-a) * rootD hf a - rootD hf a * rootD hf (-a)

theorem acts_cor (hf : Model K f) (ha : Rt a) :
    Acts hf (corD hf a) (ad (cor K a)) := by
  have h := acts_bracket hf (-a) a
  rw [ad_skew (rv K (-a)), rv_cor K ha, neg_neg] at h
  exact h

theorem rootD_bracket (hf : Model K f) (ha : Rt a) (hb : Rt b) (hne : b ≠ -a) :
    rootD hf a * rootD hf b - rootD hf b * rootD hf a =
      sign K a b • rootD hf (a + b) := by
  have h := acts_bracket hf a b
  have hs : ad (rv K a) (rv K b) = sign K a b • rv K (a + b) := by
    rw [ad_rv K ha, rootOp_rv K ha hb, ite_eq_right hne]
    split
    · rfl
    · rename_i hn
      have hv : rv K (a + b) = 0 := by
        apply space_ext
        · intro i
          rfl
        intro c hc
        rw [coord_rv K _ hc, ite_eq_right (fun h : c = a + b => hn (h ▸ hc)), coord_zero]
      rw [hv, smul_zero]
  rw [hs, ad_smul] at h
  exact h.unique ((acts_root hf _).smul _)

theorem corD_gen (hf : Model K f) (ha : Rt a) (i : Letter) :
    corD hf a (letter K (rootVec hf i)) =
      (ip a (wtL i) : K) • letter K (rootVec hf i) := by
  rw [← emb_basis, (acts_cor hf ha).gen]
  cases i with
  | inl b =>
    change emb hf (ad (cor K a) (rv K b.val)) = (ip a b.val : K) • emb hf (rv K b.val)
    rw [cor_rv, ip_comm, map_smul]
  | inr j =>
    change emb hf (ad (cor K a) (cor K (e j))) = (ip a 0 : K) • emb hf (cor K (e j))
    rw [ip_zero_right, Int.cast_zero, zero_smul, cor, ad_cart, cor, torOp_cart, map_zero]

theorem corD_word (hf : Model K f) (ha : Rt a) (w : List Letter) :
    corD hf a (valWord hf w) = (ip a (weight w) : K) • valWord hf w := by
  induction w with
  | nil =>
    rw [valWord_nil, weight_nil, ip_zero_right, Int.cast_zero, zero_smul, (acts_cor hf ha).one]
  | cons i w ih =>
    rw [valWord_cons, weight_cons, (acts_cor hf ha).mul, corD_gen hf ha, ih,
      ip_add_right, Int.cast_add, add_smul, smul_mul_assoc, mul_smul_comm]

theorem corD_part (hf : Model K f) (ha : Rt a) {n : ℕ} {z : Alg K}
    (hz : z ∈ part hf n b) : corD hf a z = (ip a b : K) • z := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨w,_,rfl,rfl⟩ := h
    exact corD_word hf ha w
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add,hx,hy,smul_add]
  | smul c x _ hx => rw [map_smul,hx,smul_comm]

theorem corD_rootD (hf : Model K f) (ha : Rt a) (_hb : Rt b) :
    corD hf a * rootD hf b - rootD hf b * corD hf a =
      (ip a b : K) • rootD hf b := by
  have h := (acts_cor hf ha).comm (acts_root hf b)
  rw [← ad_bracket_ring, cor_rv, ip_comm, ad_smul] at h
  exact h.unique ((acts_root hf _).smul _)

theorem Acts.on_letter (hp : Acts hf P A) (v : V8 K) :
    P (letter K v) = letter K ((modelIso hf).symm (A (modelIso hf v))) := by
  rw [← emb_model hf v, hp.gen]
  rfl

theorem Acts.on_layers (hp : Acts hf P A) {j : ℕ} {z : Alg K} (hz : z ∈ layers K j) :
    P z ∈ layers K j := by
  induction j generalizing z with
  | zero =>
    change z ∈ LinearMap.range (letter K) at hz
    obtain ⟨v,rfl⟩ := hz
    exact ⟨_,(hp.on_letter v).symm⟩
  | succ j ih =>
    let c := (-1 : K) ^ (j+1)
    let S := {w : Alg K | ∃ v b, b ∈ layers K j ∧ w = letter K v * b - c • (b * letter K v)}
    change z ∈ Submodule.span K S at hz
    change P z ∈ Submodule.span K S
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v,b,hb,rfl⟩ := hz
      have h :
          P (letter K v * b - c • (b * letter K v)) =
            (P (letter K v) * b - c • (b * P (letter K v))) +
            (letter K v * P b - c • (P b * letter K v)) := by
        rw [map_sub,map_smul,hp.mul,hp.mul,smul_add]
        abel
      rw [h,hp.on_letter]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨_,b,hb,rfl⟩)
        (Submodule.subset_span ⟨v,_,ih hb,rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end AQ.Weyl
