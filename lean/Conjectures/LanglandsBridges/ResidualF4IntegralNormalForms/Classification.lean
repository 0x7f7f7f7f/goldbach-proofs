import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Decomposition
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.CoordinateTests
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Bounds
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Radical

noncomputable section
namespace Residual
open QME RankOne

variable {K : Type} [Field K]

lemma tri_step (s t : D) (hs : root s) (ht : root t)
    (hn : t ≠ -s) (z : K) (X : M K) :
    cf t (T (-s) z X) = cf t X + z * cf (t+s) X := by
  rw [cf_step_other ((root_neg_iff _).mpr hs) ht hn,sub_neg_eq_add]

lemma tri_stay (s t : D)
    (h : root s ∧ root t ∧ flip s ≠ s ∧ t ≠ -s ∧ t ≠ -flip s ∧
      ¬root (t+s) ∧ ¬root (t+flip s)) (z : K) (X : M K) :
    cf t (folded (-s) z X) = cf t X := by
  obtain ⟨hs,ht,hf,h1,h2,h3,h4⟩ := h
  rw [folded,pFlipNeg,ite_eq_right (show -flip s ≠ -s from fun he => hf (neg_injective he)),
    tri_step _ _ ((pFlipRoot _).mpr hs) ht h2,cf_nonroot _ h4,
    tri_step _ _ hs ht h1,cf_nonroot _ h3,mul_zero,add_zero,add_zero]

lemma tri_hit (s t u : D)
    (h : root s ∧ root t ∧ flip s ≠ s ∧ t ≠ -s ∧ t ≠ -flip s ∧
      ¬root (t+flip s) ∧ (t+s = u ∨ t+s = flip u)) (z : K) (X : M K) (hm : Mirror X X) :
    cf t (folded (-s) z X) = cf t X + z * cf u X := by
  obtain ⟨hs,ht,hf,h1,h2,h3,h4⟩ := h
  rw [folded,pFlipNeg,ite_eq_right (show -flip s ≠ -s from fun he => hf (neg_injective he)),
    tri_step _ _ ((pFlipRoot _).mpr hs) ht h2,cf_nonroot _ h3,
    tri_step _ _ hs ht h1,mul_zero,add_zero]
  rcases h4 with h4|h4
  · rw [h4]
  · rw [h4,hm.2.2.2.2.2.2 u]

variable [CharP K 2]

lemma tri_hit' (s t u : D)
    (h : root s ∧ root t ∧ flip s ≠ s ∧ t ≠ -s ∧ t ≠ -flip s ∧
      ¬root (t+s) ∧ (t+flip s = u ∨ t+flip s = flip u)) (z : K) (X : M K)
    (hm : Mirror X X) :
    cf t (folded (-s) z X) = cf t X + z * cf u X := by
  rw [← folded_flip ((root_neg_iff _).mpr h.1),pFlipNeg]
  refine tri_hit (flip s) t u ?_ z X hm
  obtain ⟨hs,ht,hf,h1,h2,h3,h4⟩ := h
  rw [pFlipInv]
  exact ⟨(pFlipRoot _).mpr hs,ht,Ne.symm hf,h2,h1,h3,h4⟩

lemma tri_sq (s t u : D)
    (h : root s ∧ root t ∧ flip s ≠ s ∧ t ≠ -s ∧ t ≠ -flip s ∧
      root (t+flip s) ∧ t+flip s ≠ -s ∧ t+flip s = flip (t+s) ∧ t+flip s+s = u)
    (z : K) (X : M K) (hm : Mirror X X) :
    cf t (folded (-s) z X) = cf t X + z^2 * cf u X := by
  obtain ⟨hs,ht,hf,h1,h2,h3,h4,h5,h6⟩ := h
  rw [folded,pFlipNeg,ite_eq_right (show -flip s ≠ -s from fun he => hf (neg_injective he)),
    tri_step _ _ ((pFlipRoot _).mpr hs) ht h2,
    tri_step _ _ hs ht h1,tri_step _ _ hs h3 h4,h6,h5,hm.2.2.2.2.2.2,
    mul_add,← add_assoc,add_assoc (cf t X),CharTwo.add_self_eq_zero,add_zero,
    ← mul_assoc,sq]

set_option maxHeartbeats 2000000 in
lemma tri_effect (x y z : K) (X : M K) (hm : Mirror X X)
    (hβ : cf βL X = 0) (hγ : cf γL X = 0) (hb : cf rb X = 0)
    (hc : cf rc X = 0) (hρ : cf ρ X = 0) :
    let V := act (triL x y z) X
    cf (e 3) V = cf (e 3) X + y * cf αL X ∧
    cf (e 2) V = cf (e 2) X + x * cf αL X ∧
    cf (e 0) V = cf (e 0) X ∧
    cf (-ρ) V = cf (-ρ) X + x^2 * cf (-rb) X + z^2 * cf (-e 0) X ∧
    cf βL V = 0 ∧ cf γL V = 0 ∧ cf rb V = 0 ∧ cf rc V = 0 ∧ cf ρ V = 0 := by
  let X1 := folded (-e 3) x X
  have hm1 : Mirror X1 X1 := by
    have h := act_mirror (w := [(-e 3,x)]) (by simp [valid,root_neg_iff,root_e]) hm
    rwa [act_cons,act_nil] at h
  have hxc : cf (e 3) X1 = cf (e 3) X := by
    dsimp only [X1]
    rw [tri_stay (e 3) (e 3) (by decide +kernel) x X]
  have hxd : cf αL X1 = cf αL X := by
    dsimp only [X1]
    rw [tri_stay (e 3) αL (by decide +kernel) x X]
  have hxb : cf (e 2) X1 = cf (e 2) X + x * cf αL X := by
    dsimp only [X1]
    rw [tri_hit (e 3) (e 2) αL (by decide +kernel) x X hm]
  have hxa : cf (e 0) X1 = cf (e 0) X := by
    dsimp only [X1]
    rw [tri_stay (e 3) (e 0) (by decide +kernel) x X]
  have hxh : cf rb X1 = 0 := by
    dsimp only [X1]
    rw [tri_sq (e 3) rb ρ (by decide +kernel) x X hm, hb, hρ, mul_zero, add_zero]
  have hxi : cf ρ X1 = 0 := by
    dsimp only [X1]
    rw [tri_stay (e 3) ρ (by decide +kernel) x X, hρ]
  have hxe : cf βL X1 = 0 := by
    dsimp only [X1]
    rw [tri_hit (e 3) βL rc (by decide +kernel) x X hm, hβ, hc, mul_zero, add_zero]
  have hxg : cf γL X1 = 0 := by
    dsimp only [X1]
    rw [tri_hit' (e 3) γL ρ (by decide +kernel) x X hm, hγ, hρ, mul_zero, add_zero]
  have hxf : cf rc X1 = 0 := by
    dsimp only [X1]
    rw [tri_stay (e 3) rc (by decide +kernel) x X, hc]
  have hxj : cf (-ρ) X1 = cf (-ρ) X + x^2 * cf (-rb) X := by
    dsimp only [X1]
    rw [tri_sq (e 3) (-ρ) (-rb) (by decide +kernel) x X hm]
  have hxk : cf (-e 0) X1 = cf (-e 0) X := by
    dsimp only [X1]
    rw [tri_stay (e 3) (-e 0) (by decide +kernel) x X]
  let X2 := folded (-e 2) y X1
  have hm2 : Mirror X2 X2 := by
    have h := act_mirror (w := [(-e 2,y)]) (by simp [valid,root_neg_iff,root_e]) hm1
    rwa [act_cons,act_nil] at h
  have hyc : cf (e 3) X2 = cf (e 3) X + y * cf αL X := by
    dsimp only [X2]
    rw [tri_hit (e 2) (e 3) αL (by decide +kernel) y X1 hm1, hxc, hxd]
  have hyb : cf (e 2) X2 = cf (e 2) X + x * cf αL X := by
    dsimp only [X2]
    rw [tri_stay (e 2) (e 2) (by decide +kernel) y X1, hxb]
  have hya : cf (e 0) X2 = cf (e 0) X := by
    dsimp only [X2]
    rw [tri_sq (e 2) (e 0) rb (by decide +kernel) y X1 hm1, hxa, hxh, mul_zero, add_zero]
  have hyi : cf ρ X2 = 0 := by
    dsimp only [X2]
    rw [tri_stay (e 2) ρ (by decide +kernel) y X1, hxi]
  have hye : cf βL X2 = 0 := by
    dsimp only [X2]
    rw [tri_hit' (e 2) βL rb (by decide +kernel) y X1 hm1, hxe, hxh, mul_zero, add_zero]
  have hyg : cf γL X2 = 0 := by
    dsimp only [X2]
    rw [tri_stay (e 2) γL (by decide +kernel) y X1, hxg]
  have hyf : cf rc X2 = 0 := by
    dsimp only [X2]
    rw [tri_hit' (e 2) rc γL (by decide +kernel) y X1 hm1, hxf, hxg, mul_zero, add_zero]
  have hyh : cf rb X2 = 0 := by
    dsimp only [X2]
    rw [tri_stay (e 2) rb (by decide +kernel) y X1, hxh]
  have hyj : cf (-ρ) X2 = cf (-ρ) X + x^2 * cf (-rb) X := by
    dsimp only [X2]
    rw [tri_stay (e 2) (-ρ) (by decide +kernel) y X1, hxj]
  have hyk : cf (-e 0) X2 = cf (-e 0) X := by
    dsimp only [X2]
    rw [tri_stay (e 2) (-e 0) (by decide +kernel) y X1, hxk]
  let Y := folded (-αL) z X2
  have hzc : cf (e 3) Y = cf (e 3) X + y * cf αL X := by
    dsimp only [Y]
    rw [tri_stay αL (e 3) (by decide +kernel) z X2, hyc]
  have hzb : cf (e 2) Y = cf (e 2) X + x * cf αL X := by
    dsimp only [Y]
    rw [tri_stay αL (e 2) (by decide +kernel) z X2, hyb]
  have hza : cf (e 0) Y = cf (e 0) X := by
    dsimp only [Y]
    rw [tri_sq αL (e 0) ρ (by decide +kernel) z X2 hm2, hya, hyi, mul_zero, add_zero]
  have hze : cf βL Y = 0 := by
    dsimp only [Y]
    rw [tri_hit' αL βL γL (by decide +kernel) z X2 hm2, hye, hyg, mul_zero, add_zero]
  have hzf : cf rc Y = 0 := by
    dsimp only [Y]
    rw [tri_hit' αL rc ρ (by decide +kernel) z X2 hm2, hyf, hyi, mul_zero, add_zero]
  have hzg : cf γL Y = 0 := by
    dsimp only [Y]
    rw [tri_stay αL γL (by decide +kernel) z X2, hyg]
  have hzi : cf ρ Y = 0 := by
    dsimp only [Y]
    rw [tri_stay αL ρ (by decide +kernel) z X2, hyi]
  have hzh : cf rb Y = 0 := by
    dsimp only [Y]
    rw [tri_stay αL rb (by decide +kernel) z X2, hyh]
  have hzj : cf (-ρ) Y = cf (-ρ) X + x^2 * cf (-rb) X + z^2 * cf (-e 0) X := by
    dsimp only [Y]
    rw [tri_sq αL (-ρ) (-e 0) (by decide +kernel) z X2 hm2, hyj, hyk]
  simp only [triL,act_cons,act_nil]
  dsimp only [Y,X2,X1] at hzc hzb hza hzj hze hzg hzh hzf hzi
  simp only [hzc,hzb,hza,hzj,hze,hzg,hzh,hzf,hzi,eq_self,and_self]

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

private def inputsL : Fin 7 → D := ![e 3,e 2,αL,-ρ,-rb,-e 0,e 0]

variable {k : Type} [Field k] {χ : D → F k}

private lemma valL (χ : D → F k) (i j : Fin 7) :
    cf (inputsL i) (scale χ (probe k (inputsL j))) =
    if i=j then χ (inputsL i) else 0 := by
  have hh : ∀ i, root (inputsL i) := by decide +kernel
  have he : ∀ i j, (inputsL i = inputsL j ∨ flip (inputsL i) = inputsL j) ↔ i=j :=
    by decide +kernel
  rw [cf_scale,probe_cf _ _ _ (hh i)]
  simp only [he,mul_ite,mul_one,mul_zero]

private lemma goneL (χ : D → F k) (j : Fin 7) (s : D)
    (h : root s ∧ ∀ j, ¬ (s = inputsL j ∨ flip s = inputsL j)) :
    cf s (scale χ (probe k (inputsL j))) = 0 := by
  rw [cf_scale,probe_cf _ _ _ h.1,ite_eq_right (h.2 j),mul_zero]

variable [CharP k 2]

set_option maxHeartbeats 1000000 in
private lemma evalL (r : F k) (hχ : ValidChi χ) (f u d h g i x y z : F k) (j : Fin 7) :
    testL r χ (crossL f u d h g i ++ triL x y z) (inputsL j) =
    let c := fun a : Fin 7 => if a = j then χ (inputsL a) else 0
    c 0 + c 1 + (x+y) * c 2 + r * c 3 + r*x^2 * c 4 + r*z^2 * c 5 + (1+r*d^2)*c 6 := by
  have hs : ∀ j, inputsL j 1 = 0 := by decide +kernel
  obtain ⟨hm,h1,hz⟩ := probe_pres χ hχ (inputsL j) (hs j)
  have hw : ∀ p ∈ triL x y z, root p.1 ∧ p.1 1 = 0 := by
    simp [triL,root_neg_iff,root_e,show root αL by decide +kernel,
      show αL 1 = 0 from rfl,show e 2 1 = 0 from rfl, show e 3 1 = 0 from rfl]
  obtain ⟨hm',h1',hz'⟩ := lev_pres hw hm h1 hz
  obtain ⟨h3,h2,h0,hmρ,hβ,hγ,hb,hc,hρ⟩ := tri_effect x y z _ hm
    (goneL χ j βL (by decide +kernel)) (goneL χ j γL (by decide +kernel))
    (goneL χ j rb (by decide +kernel)) (goneL χ j rc (by decide +kernel))
    (goneL χ j ρ (by decide +kernel))
  rw [testL,act_append,cross_formula _ _ _ _ _ _ _ _ hm' h1' hz',Ψ,
    hz' (e 1) (by decide),h3,h2,h0,hmρ,hβ,hγ,hb,hc,hρ]
  have p0 := valL χ 0 j
  have p1 := valL χ 1 j
  have p2 := valL χ 2 j
  have p3 := valL χ 3 j
  have p4 := valL χ 4 j
  have p5 := valL χ 5 j
  have p6 := valL χ 6 j
  simp only [show inputsL 0 = e 3 from rfl,show inputsL 1 = e 2 from rfl,
    show inputsL 2 = αL from rfl, show inputsL 3 = -ρ from rfl, show inputsL 4 = -rb from rfl,
    show inputsL 5 = -e 0 from rfl,show inputsL 6 = e 0 from rfl] at p0 p1 p2 p3 p4 p5 p6 ⊢
  rw [p0,p1,p2,p3,p4,p5,p6]
  ring

theorem testL_full (r : F k) {χ : D → F k} (hχ : ValidChi χ) (f u d h g i x y z : F k) :
    let w := crossL f u d h g i ++ triL x y z
    testL r χ w (e 3) = χ (e 3) ∧
    testL r χ w (e 2) = χ (e 2) ∧
    testL r χ w αL = χ αL * (x+y) ∧
    testL r χ w (-ρ) = χ (-ρ) * r ∧
    testL r χ w (-rb) = χ (-rb) * (r*x^2) ∧
    testL r χ w (-e 0) = χ (-e 0) * (r*z^2) ∧
    testL r χ w (e 0) = χ (e 0) * (1+r*d^2) := by
  dsimp only
  have hh := evalL r hχ f u d h g i x y z
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [inputsL, mul_comm] using hh 0
  · simpa [inputsL, mul_comm] using hh 1
  · simpa [inputsL, mul_comm] using hh 2
  · simpa [inputsL, mul_comm] using hh 3
  · simpa [inputsL, mul_comm] using hh 4
  · simpa [inputsL, mul_comm] using hh 5
  · simpa [inputsL, mul_comm] using hh 6

end Residual
end

namespace Residual
open RankOne QME

variable {k : Type} [Field k] [CharP k 2] {χ : D → F k} {r : F k}

def sevenTests (r : F k) (χ : D → F k) (w : W (F k)) (d x y z : F k) : Prop :=
  testL r χ w (e 3) = χ (e 3) ∧
  testL r χ w (e 2) = χ (e 2) ∧
  testL r χ w αL = χ αL * (x+y) ∧
  testL r χ w (-ρ) = χ (-ρ) * r ∧
  testL r χ w (-rb) = χ (-rb) * (r*x^2) ∧
  testL r χ w (-e 0) = χ (-e 0) * (r*z^2) ∧
  testL r χ w (e 0) = χ (e 0) * (1+r*d^2)

lemma seven_bounds (hr : r ≠ 0) (hrv : atOrder 1 r) (hχ : ValidChi χ)
    {u v : W (F k)} (hu : rad u) (hv : leviWd v)
    (hok : ok r (act u ∘ act v ∘ scale χ)) {d x y z : F k}
    (hs : sevenTests r χ v d x y z) :
    ∃ n ε : ℤ, 0 ≤ ε ∧ ε ≤ 1 ∧ LOrder χ n ε ∧
      pole k 0 x ∧ pole k 0 y ∧ pole k 0 z := by
  have test {s : D} (hh : s 1 = 0) {a : F k} (he : testL r χ v s = a) : pole k 0 a := by
    rw [← he]
    exact testL_ok hχ hu hv hok s hh
  obtain ⟨e3,e2,eα,eρ,eb,ee,e0⟩ := hs
  obtain ⟨ε,he0,he1,h0,h2,h3,hx,hy,hz⟩ :=
    full_bound hr hrv hχ d x y z (test (s:=e 3) (by decide) e3)
      (test (s:=e 2) (by decide) e2) (test (s:=αL) (by decide) eα)
      (test (s:=-ρ) (by decide) eρ) (test (s:=-rb) (by decide) eb)
      (test (s:=-e 0) (by decide) ee) (test (s:=e 0) (by decide) e0)
  obtain ⟨n,h1⟩ := atOrder_exists (hχ.nz (e 1))
  exact ⟨n,ε,he0,he1,⟨hχ,h0,h1,h2,h3⟩,hx,hy,hz⟩

omit [CharP k 2] in
lemma strip_right {u v : W (F k)} (hv : Strip χ v) :
    same (act (u++v) ∘ scale χ) (act u ∘ scale χ) := by
  have eq : act (u++v) ∘ scale χ = act u ∘ act v ∘ scale χ := by
    funext X
    exact act_append _ _ _
  rw [eq]
  exact hv.sameIm.left _

lemma eliminate_levi (hr : r ≠ 0) (hrv : atOrder 1 r) (hr1 : pole k 0 (r/t k))
    (hχ : ValidChi χ) {w : W (F k)} (hw : rad w) (f u d h g i x y z : F k)
    (hok : ok r (act w ∘ act (crossL f u d h g i ++ triL x y z) ∘ scale χ))
    (hs : sevenTests r χ (crossL f u d h g i ++ triL x y z) d x y z) :
    ∃ m : ℕ, same (act w ∘ act (crossL f u d h g i ++ triL x y z) ∘ scale χ)
      (act w ∘ tor (t k) m) := by
  have hl := (cross_levi f u d h g i).append (tri_levi x y z)
  obtain ⟨n,ε,he0,he1,hv,hx,hy,hz⟩ := seven_bounds hr hrv hχ hw hl hok hs
  have ha := strip_right (u:=crossL f u d h g i) (absorb_tri hv hx hy hz)
  have hq := ok_left (ha.left (act w)).symm hok
  have hb := cross_same hr hrv he0 he1 hv hw f u d h g i hq
  have hc := (ha.trans hb.sameIm).left (act w)
  have ho := ok_left hc.symm hok
  have ht := signed_bound r hr1 hw hχ n ε he0 he1 hv.v0 hv.v1 hv.v2 hv.v3 ho
  have he := compare_tor hχ n ε he0 he1 hv.v0 hv.v1 hv.v2 hv.v3 ht
  exact ⟨_,hc.trans (he.left _)⟩

end Residual

noncomputable section
namespace Residual
open RankOne QME

def goal (k : Type) [Field k] (r : F k) : Prop :=
  (∀ w : W (F k), valid w →
    (ok r (act w) ↔ ∃ (m : ℕ) (x y z : F k), pole k m y ∧ same (act w) (G r m x y z))) ∧
  (∀ x z : F k, centre r (C r x z) ∧
    ∀ x' z' : F k, eq (C r x z ∘ C r x' z') (C r (x + x') (z + z')) ∧
      (eq (C r x z) (C r x' z') ↔ x = x' ∧ z = z')) ∧
  (∀ w : W (F k), rad w → (centre r (act w) ↔ ∃ x z : F k, eq (act w) (C r x z))) ∧
  ∀ m : ℕ,
    (ok r (tor (t k) m) ↔ m ≠ 1) ∧
    (∀ y : F k, pole k m y →
      ∃! d : Fin (m / 2) → k, ∃ p : O k, t k ^ m * y =
        (∑ i, ι k (PowerSeries.C (d i)) * t k ^ i.val) + t k ^ (m / 2) * ι k p) ∧
    ∀ x y z : F k, pole k m y →
      ok r (G r m x y z) ∧
      (∀ j : ℕ, scaled k j ∈ G r m x y z '' base k ↔ j ≤ m) ∧
      ∀ (l : ℕ) (x' y' z' : F k), pole k l y' →
        (same (G r m x y z) (G r l x' y' z') ↔
          m = l ∧ pole k (m / 2) (x - x') ∧
          pole k ((m + 1) / 2) (y - y') ∧ pole k m (z - z')) ∧
        ((∃ u v : F k, same (C r u v ∘ G r m x y z) (G r l x' y' z')) ↔
          m = l ∧ pole k ((m + 1) / 2) (y - y'))

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k]

lemma pole_digits (m : ℕ) (y : F k) (hy : pole k m y) :
    ∃! d : Fin (m / 2) → k, ∃ p : O k, t k ^ m * y =
      (∑ i, ι k (PowerSeries.C (d i)) * t k ^ i.val) + t k ^ (m / 2) * ι k p := by
  obtain ⟨u,hu⟩ := hy
  let n := m/2
  let f := fun d : Fin n → k =>
    ∑ i, PowerSeries.C (d i) * (PowerSeries.X : O k)^i.val
  have hf (d : Fin n → k) (i : Fin n) : PowerSeries.coeff i.val (f d) = d i := by
    simp [f,← Fin.ext_iff]
  have he (d : Fin n → k) (p : O k) : t k ^ m * y =
      (∑ i, ι k (PowerSeries.C (d i)) * t k ^ i.val) + t k ^ (m / 2) * ι k p ↔
      u - f d = PowerSeries.X^n * p := by
    rw [hu,sub_eq_iff_eq_add',← (val_inj (k:=k)).eq_iff]
    simp only [t,f,n,map_add,map_mul,map_sum,map_pow]
  refine ⟨fun i => PowerSeries.coeff i.val u,?_,?_⟩
  · have hd : (PowerSeries.X : O k)^n ∣ u - f (fun i => PowerSeries.coeff i.val u) := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro j hj
      rw [map_sub,hf _ ⟨j,hj⟩,sub_self]
    obtain ⟨p,hp⟩ := hd
    exact ⟨p,(he _ _).mpr hp⟩
  · rintro d ⟨p,hp⟩
    have hd : (PowerSeries.X : O k)^n ∣ u - f d := ⟨p,(he _ _).mp hp⟩
    funext i
    have hi := PowerSeries.X_pow_dvd_iff.mp hd i.val i.isLt
    rw [map_sub,hf,sub_eq_zero] at hi
    exact hi.symm

variable [CharP k 2]

theorem tail_goal (r : F k) (hr : r ≠ 0) (hr1 : pole k 0 (r/t k)) (hr2 : pole k 0 (t k/r)) :
  (∀ x z : F k, centre r (C r x z) ∧
    ∀ x' z' : F k, eq (C r x z ∘ C r x' z') (C r (x + x') (z + z')) ∧
      (eq (C r x z) (C r x' z') ↔ x = x' ∧ z = z')) ∧
  (∀ w : W (F k), rad w → (centre r (act w) ↔ ∃ x z : F k, eq (act w) (C r x z))) ∧
  ∀ m : ℕ,
    (ok r (tor (t k) m) ↔ m ≠ 1) ∧
    (∀ y : F k, pole k m y →
      ∃! d : Fin (m / 2) → k, ∃ p : O k, t k ^ m * y =
        (∑ i, ι k (PowerSeries.C (d i)) * t k ^ i.val) + t k ^ (m / 2) * ι k p) ∧
    ∀ x y z : F k, pole k m y →
      ok r (G r m x y z) ∧
      (∀ j : ℕ, scaled k j ∈ G r m x y z '' base k ↔ j ≤ m) ∧
      ∀ (l : ℕ) (x' y' z' : F k), pole k l y' →
        (same (G r m x y z) (G r l x' y' z') ↔
          m = l ∧ pole k (m / 2) (x - x') ∧
          pole k ((m + 1) / 2) (y - y') ∧ pole k m (z - z')) ∧
        ((∃ u v : F k, same (C r u v ∘ G r m x y z) (G r l x' y' z')) ↔
          m = l ∧ pole k ((m + 1) / 2) (y - y')) := by
  refine ⟨?_,?_,fun m => ⟨ok_tor r hr1 m,pole_digits m,?_⟩⟩
  · have hc := C_laws r
    generalize C r = D at hc ⊢
    exact hc
  · have hc := rad_centre r
    generalize C r = D at hc ⊢
    exact hc
  intro x y z hy
  refine ⟨ok_G r hr hr1 hr2 m x y z hy,scaled_mem r m x y z,?_⟩
  intro l x' y' z' _
  exact ⟨same_G r hr hr1 hr2 m x y z l x' y' z',
    quotient_G r hr hr1 hr2 m x y z l x' y' z'⟩

end Residual
end

namespace Residual
open RankOne QME

lemma finish_tail {k : Type} [Field k] [CharP k 2] (r : F k)
    (hr : r ≠ 0) (hr1 : pole k 0 (r/t k)) (hr2 : pole k 0 (t k/r))
    (h : ∀ w : W (F k), valid w →
      (ok r (act w) ↔ ∃ (m : ℕ) (x y z : F k), pole k m y ∧ same (act w) (G r m x y z))) :
    goal k r := by
  unfold goal
  refine ⟨h,?_⟩
  have ht := tail_goal r hr hr1 hr2
  generalize C r = c' at ht ⊢
  generalize G r = g' at ht ⊢
  exact ht

end Residual

namespace Residual
open RankOne QME

variable {k : Type} [Field k] [CharP k 2]

lemma normal_form (r : F k) (hr : r ≠ 0) (hrv : atOrder 1 r)
    (hr1 : pole k 0 (r/t k)) (w : W (F k)) (hw : valid w) (ho : ok r (act w)) :
    ∃ (u : W (F k)) (m : ℕ), rad u ∧ same (act w) (act u ∘ tor (t k) m) := by
  obtain ⟨v,χ,hv,hχ,he⟩ := iwasawa w hw
  obtain ⟨u,f,b',d,h,g,i,x,y,z,hu,eq⟩ := levi_sort v hv
  have hd : act v ∘ scale χ =
      act u ∘ act (crossL f b' d h g i ++ triL x y z) ∘ scale χ := by
    funext X
    exact eq (scale χ X)
  rw [hd] at he
  have tests : sevenTests r χ (crossL f b' d h g i ++ triL x y z) d x y z := by
    unfold sevenTests
    exact testL_full r hχ f b' d h g i x y z
  obtain ⟨m,hm⟩ := eliminate_levi hr hrv hr1 hχ hu f b' d h g i x y z (ok_left he.symm ho) tests
  exact ⟨u,m,hu,he.trans hm⟩

lemma finish_goal (r : F k) (hr : r ≠ 0) (hrv : atOrder 1 r)
    (hr1 : pole k 0 (r/t k)) (hr2 : pole k 0 (t k/r)) : goal k r := by
  apply finish_tail r hr hr1 hr2
  intro w hw
  constructor
  · intro ho
    obtain ⟨u,m,hu,hs⟩ := normal_form r hr hrv hr1 w hw ho
    obtain ⟨x,y,z,hy,he⟩ := (ok_rad r hr hr1 hr2 m hu).mp (ok_left hs.symm ho)
    exact ⟨m,x,y,z,hy,hs.trans he⟩
  · rintro ⟨m,x,y,z,hy,hs⟩
    exact ok_left hs (ok_G r hr hr1 hr2 m x y z hy)

theorem internal (k : Type) [Field k] [CharP k 2]
    (r₀ : PowerSeries k) (hr : PowerSeries.order r₀ = 1) : goal k (ι k r₀) := by
  have hr₀ : r₀ ≠ 0 := by
    intro hz
    rw [hz,PowerSeries.order_zero] at hr
    exact (by decide : (⊤ : ℕ∞) ≠ 1) hr
  have hn : ι k r₀ ≠ 0 := by
    rw [← map_zero (ι k)]
    exact val_inj.ne hr₀
  have hv : atOrder 1 (ι k r₀) := by
    simpa only [hr,ENat.toNat_one,Nat.cast_one] using atOrder_ι hr₀
  apply finish_goal _ hn hv
  · have h := hv.div atOrder_t
    exact (h.reg_iff (div_ne_zero hn val_t_ne)).mpr (by decide)
  · have h := atOrder_t.div hv
    exact (h.reg_iff (div_ne_zero val_t_ne hn)).mpr (by decide)

end Residual
