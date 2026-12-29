import Mathlib

noncomputable section
namespace ContactE
open Module
variable {X G : Type} [AddCommGroup X] [Module ℂ X] [Group G]
abbrev gr0 (br : X →ₗ[ℂ] X →ₗ[ℂ] X) (h : X) (j : ℤ) :=
  LinearMap.ker (br h - (j : ℂ) • LinearMap.id)
abbrev d0 (br : X →ₗ[ℂ] X →ₗ[ℂ] X) (k : X →ₗ[ℂ] X →ₗ[ℂ] ℂ) (h : X) :=
  gr0 br h 0 ⊓ LinearMap.ker (k h)
def perf (p : X →ₗ[ℂ] X →ₗ[ℂ] ℂ) (U V : Submodule ℂ X) : Prop :=
  (∀ x ∈ U, ((∀ y ∈ V, p x y = 0) → x = 0)) ∧
  (∀ y ∈ V, ((∀ x ∈ U, p x y = 0) → y = 0))
def stable (ρ : G →* (X ≃ₗ[ℂ] X)) (U : Submodule ℂ X) : Prop :=
  ∀ g : G, ∀ x ∈ U, ρ g x ∈ U
def ss (ρ : G →* (X ≃ₗ[ℂ] X)) (U : Submodule ℂ X) : Prop :=
  stable ρ U ∧ ∀ V : Submodule ℂ X, V ≤ U → stable ρ V →
    ∃ Z : Submodule ℂ X, stable ρ Z ∧ V ⊓ Z = ⊥ ∧ V ⊔ Z = U

structure L (X : Type) [AddCommGroup X] [Module ℂ X] where
  br : X →ₗ[ℂ] X →ₗ[ℂ] X
  k : X →ₗ[ℂ] X →ₗ[ℂ] ℂ
  h : X
  e : X
  f : X
  dimX : finrank ℂ X = 248
  dimD : finrank ℂ ↥(d0 br k h) = 133
  dimB : finrank ℂ ↥(gr0 br h 1) = 56
  alt : ∀ x, br x x = 0
  jac : ∀ x y z, br x (br y z) = br (br x y) z + br y (br x z)
  sym : ∀ x y, k x y = k y x
  inv : ∀ x y z, k (br x y) z = k x (br y z)
  perfect : perf k ⊤ ⊤
  hh : k h h ≠ 0
  he : br h e = (2 : ℂ) • e
  hf : br h f = (-2 : ℂ) • f
  ef : br e f = h
  eB : ∀ x ∈ gr0 br h 1, br e x = 0
  dD : ∀ x ∈ d0 br k h, (∀ y ∈ d0 br k h, br x y = 0) → x = 0
  dB : ∀ x ∈ d0 br k h, (∀ y ∈ gr0 br h 1, br x y = 0) → x = 0

namespace L
variable (A : L X)
abbrev gr (j : ℤ) := gr0 A.br A.h j
abbrev D := d0 A.br A.k A.h
abbrev B := A.gr 1
abbrev C := A.gr (-1)
def decomp : Prop :=
  ∃ F : (ℂ × ↥A.D × ↥A.B × ↥A.C × ℂ × ℂ) ≃ₗ[ℂ] X,
    ∀ (b : ℂ) (x : ↥A.D) (v : ↥A.B) (y : ↥A.C) (r t : ℂ),
      F (b,x,v,y,r,t) = b • A.h + x.val + v.val + y.val + r • A.e + t • A.f

lemma mem_gr {j : ℤ} {x : X} : x ∈ A.gr j ↔ A.br A.h x = (j:ℂ) • x := by
  simp only [gr, gr0, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
lemma mem_B {x : X} : x ∈ A.B ↔ A.br A.h x = x := by simp [B, A.mem_gr]
lemma mem_C {x : X} : x ∈ A.C ↔ A.br A.h x = -x := by simp [C, A.mem_gr]
lemma mem_D {x : X} : x ∈ A.D ↔ A.br A.h x = 0 ∧ A.k A.h x = 0 := by
  change (x ∈ A.gr 0 ∧ A.k A.h x = 0) ↔ _
  simp [A.mem_gr]
lemma skew (x y : X) : A.br x y = -A.br y x := by
  have ht := A.alt (x+y)
  rw [map_add A.br, LinearMap.add_apply, map_add, map_add, A.alt, A.alt, zero_add, add_zero] at ht
  exact eq_neg_of_add_eq_zero_left ht
lemma hne : A.h ≠ 0 := by
  intro hz
  exact A.hh (by rw [hz, map_zero])
lemma ene : A.e ≠ 0 := by
  intro hz
  exact A.hne (by rw [← A.ef, hz, map_zero, LinearMap.zero_apply])
lemma fne : A.f ≠ 0 := by
  intro hz
  exact A.hne (by rw [← A.ef, hz, map_zero])
end L
end ContactE
end

noncomputable section
namespace ContactE.L
open Module
variable {X : Type} [AddCommGroup X] [Module ℂ X] (A : L X)

private abbrev Parts := ℂ × ↥A.D × ↥A.B × ↥A.C × ℂ × ℂ

private def assemble : A.Parts →ₗ[ℂ] X where
  toFun := fun ⟨b, x, v, y, r, t⟩ => b • A.h + x.val + v.val + y.val + r • A.e + t • A.f
  map_add' := by
    rintro ⟨b, x, v, y, r, t⟩ ⟨c, z, w, g, s, q⟩
    simp only [Submodule.coe_add, add_smul]
    abel
  map_smul' := by
    rintro a ⟨b, x, v, y, r, t⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, RingHom.id_apply,
      smul_add, smul_smul, smul_eq_mul]

private def pick (a b c : ℂ) : X →ₗ[ℂ] X :=
  let T := A.br A.h
  (T - a • LinearMap.id).comp ((T - b • LinearMap.id).comp ((T - c • LinearMap.id).comp T))

private def coeffPick (a b c z : ℂ) := z * (z-c) * (z-b) * (z-a)

private lemma pick_eigen (a b c z : ℂ) (x : X) (hx : A.br A.h x = z • x) :
    A.pick a b c x = coeffPick a b c z • x := by
  simp only [pick, coeffPick, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, map_smul, hx]
  module

private lemma pick_eval (a b c d : ℂ) (x : ↥A.D) (v : ↥A.B) (y : ↥A.C) (r t : ℂ) :
    A.pick a b c (d • A.h + x.val + v.val + y.val + r • A.e + t • A.f) =
      coeffPick a b c 1 • v.val + coeffPick a b c (-1) • y.val +
      coeffPick a b c 2 • (r • A.e) + coeffPick a b c (-2) • (t • A.f) := by
  have hh : A.br A.h (d • A.h) = (0:ℂ) • (d • A.h) := by rw [map_smul, A.alt, smul_zero, zero_smul]
  have hx : A.br A.h x.val = (0:ℂ) • x.val := by rw [zero_smul]; exact (A.mem_D.mp x.2).1
  have hv : A.br A.h v.val = (1:ℂ) • v.val := by rw [one_smul]; exact A.mem_B.mp v.2
  have hy : A.br A.h y.val = (-1:ℂ) • y.val := by rw [neg_one_smul]; exact A.mem_C.mp y.2
  have hr : A.br A.h (r • A.e) = (2:ℂ) • (r • A.e) := by rw [map_smul, A.he, smul_comm]
  have ht : A.br A.h (t • A.f) = (-2:ℂ) • (t • A.f) := by rw [map_smul, A.hf, smul_comm]
  rw [map_add, map_add, map_add, map_add, map_add, A.pick_eigen _ _ _ _ _ hh,
    A.pick_eigen _ _ _ _ _ hx, A.pick_eigen _ _ _ _ _ hv,
    A.pick_eigen _ _ _ _ _ hy, A.pick_eigen _ _ _ _ _ hr, A.pick_eigen _ _ _ _ _ ht]
  simp [coeffPick]

private lemma assemble_inj : Function.Injective A.assemble := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨b, x, v, y, r, t⟩ h
  change b • A.h + x.val + v.val + y.val + r • A.e + t • A.f = 0 at h
  have hp (a i j : ℂ) := A.pick_eval a i j b x v y r t
  simp only [h, map_zero] at hp
  have hv := (hp (-1) 2 (-2)).symm
  have hy := (hp 1 2 (-2)).symm
  have hr := (hp 1 (-1) (-2)).symm
  have ht := (hp 1 (-1) 2).symm
  norm_num [coeffPick, smul_eq_zero, A.ene, A.fne] at hv hy hr ht
  simp only [hv, hy, hr, ht, Submodule.coe_zero, zero_smul, add_zero] at h
  have hb := congrArg (A.k A.h) h
  rw [map_add, map_smul, (A.mem_D.mp x.2).2, map_zero, smul_eq_mul, add_zero] at hb
  have hb' := (mul_eq_zero.mp hb).resolve_right A.hh
  rw [hb', zero_smul, zero_add] at h
  have hx : x = 0 := Subtype.ext h
  rw [hb', hx, hv, hy, hr, ht]
  rfl

lemma f_to_C (v : X) (hv : v ∈ A.B) : A.br A.f v ∈ A.C := by
  rw [A.mem_C, A.jac, A.hf, map_smul, LinearMap.smul_apply, A.mem_B.mp hv]
  module

lemma ef_B (v : X) (hv : v ∈ A.B) : A.br A.e (A.br A.f v) = v := by
  rw [A.jac, A.ef, A.mem_B.mp hv, A.eB _ hv, map_zero, add_zero]

variable [FiniteDimensional ℂ X]

theorem decompose : A.decomp ∧ finrank ℂ ↥A.C = 56 := by
  let i : ↥A.B →ₗ[ℂ] ↥A.C :=
    ((A.br A.f).domRestrict A.B).codRestrict A.C (fun v => A.f_to_C v v.2)
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    have hh : A.br A.f x.val = A.br A.f y.val := congrArg Subtype.val h
    exact (A.ef_B _ x.2).symm.trans ((congrArg (A.br A.e) hh).trans (A.ef_B _ y.2))
  have hlo := LinearMap.finrank_le_finrank_of_injective hi
  have hhi := LinearMap.finrank_le_finrank_of_injective A.assemble_inj
  have hparts : finrank ℂ A.Parts = 192 + finrank ℂ ↥A.C := by
    simp only [Parts, finrank_prod, finrank_self, A.dimD, A.dimB]
    omega
  change finrank ℂ ↥A.B ≤ finrank ℂ ↥A.C at hlo
  rw [A.dimB] at hlo
  rw [hparts, A.dimX] at hhi
  have hC : finrank ℂ ↥A.C = 56 := by omega
  have he : finrank ℂ A.Parts = finrank ℂ X := by rw [hparts, A.dimX, hC]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp A.assemble_inj
  exact ⟨⟨LinearEquiv.ofBijective A.assemble ⟨A.assemble_inj, hs⟩, fun _ _ _ _ _ _ => rfl⟩, hC⟩

lemma line_e (x : X) (hx : A.br A.h x = (2 : ℂ) • x) : ∃ r : ℂ, x = r • A.e := by
  obtain ⟨F, hf⟩ := A.decompose.1
  obtain ⟨⟨d, q, v, y, r, t⟩, h⟩ := F.surjective x
  rw [hf] at h
  have hp := A.pick_eval 1 (-1) (-2) d q v y r t
  rw [h, A.pick_eigen _ _ _ _ _ hx] at hp
  norm_num [coeffPick] at hp
  exact ⟨r, hp⟩

lemma line_f (x : X) (hx : A.br A.h x = (-2 : ℂ) • x) : ∃ r : ℂ, x = r • A.f := by
  obtain ⟨F, hf⟩ := A.decompose.1
  obtain ⟨⟨d, q, v, y, r, t⟩, h⟩ := F.surjective x
  rw [hf] at h
  have hp := A.pick_eval 1 (-1) 2 d q v y r t
  rw [h, A.pick_eigen _ _ _ _ _ hx] at hp
  norm_num [coeffPick] at hp
  exact ⟨t, hp⟩


end ContactE.L
end

namespace ContactE.L

variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  (A : L X) (ρ : G →* (X ≃ₗ[ℂ] X))

omit [FiniteDimensional ℂ X] in
private theorem ss_restrict (hs : ss ρ ⊤) {U : Submodule ℂ X} (hu : stable ρ U) :
    ss ρ U := by
  refine ⟨hu, ?_⟩
  intro V hv hvs
  obtain ⟨Z,hz,hi,ht⟩ := hs.2 V le_top hvs
  refine ⟨Z ⊓ U, fun g x hx => ⟨hz g x hx.1, hu g x hx.2⟩, ?_, ?_⟩
  · rw [← inf_assoc, hi, bot_inf_eq]
  · rw [← sup_inf_assoc_of_le Z hv, ht, top_inf_eq]

omit [FiniteDimensional ℂ X] in
theorem character
    (le : ∀ x : X, A.br A.h x = (2:ℂ) • x → ∃ r : ℂ, x = r • A.e)
    (lf : ∀ x : X, A.br A.h x = (-2:ℂ) • x → ∃ r : ℂ, x = r • A.f)
    (hs : ss ρ ⊤) (hh : ∀ g, ρ g A.h = A.h)
    (ha : ∀ g x y, ρ g (A.br x y) = A.br (ρ g x) (ρ g y) ∧
      A.k (ρ g x) (ρ g y) = A.k x y) :
    ∃ χ : G →* ℂˣ, ss ρ A.D ∧ ss ρ A.B ∧ ss ρ A.C ∧ ∀ g,
      ρ g A.e = (χ g).val • A.e ∧ ρ g A.f = ((χ g).val)⁻¹ • A.f := by
  have heq (g : G) (x : X) : A.br A.h (ρ g x) = ρ g (A.br A.h x) := by
    rw [(ha g A.h x).1, hh]
  have hgr (j : ℤ) : ss ρ (A.gr j) := by
    apply ss_restrict ρ hs
    intro g x hx
    rw [A.mem_gr, heq, A.mem_gr.mp hx, map_smul]
  have hd : ss ρ A.D := by
    apply ss_restrict ρ hs
    intro g x hx
    obtain ⟨hx,hk⟩ := A.mem_D.mp hx
    rw [A.mem_D, heq, hx, map_zero]
    exact ⟨rfl, by simpa only [hh,hk] using (ha g A.h x).2⟩
  choose r hr using fun g : G => le (ρ g A.e) (by rw [heq, A.he, map_smul])
  choose t ht using fun g : G => lf (ρ g A.f) (by rw [heq, A.hf, map_smul])
  have hrt (g : G) : r g * t g = 1 := by
    apply smul_left_injective ℂ A.hne
    dsimp only
    have h := (ha g A.e A.f).1
    rw [A.ef, hh, hr, ht, map_smul A.br, LinearMap.smul_apply, map_smul, A.ef, smul_smul] at h
    rw [one_smul, h.symm]
  have hr0 (g : G) : r g ≠ 0 := left_ne_zero_of_mul_eq_one (hrt g)
  let χ : G →* ℂˣ :=
    { toFun := fun g => Units.mk0 (r g) (hr0 g)
      map_one' := by
        apply Units.ext
        change r 1 = 1
        apply smul_left_injective ℂ A.ene
        dsimp only
        rw [← hr, map_one, one_smul]
        rfl
      map_mul' := by
        intro g g'
        apply Units.ext
        change r (g*g') = r g * r g'
        apply smul_left_injective ℂ A.ene
        dsimp only
        rw [← hr, map_mul]
        change ρ g (ρ g' A.e) = _
        rw [hr, map_smul, hr, smul_smul, mul_comm] }
  refine ⟨χ, hd, hgr 1, hgr (-1), fun g => ⟨hr g, ?_⟩⟩
  change ρ g A.f = (r g)⁻¹ • A.f
  rw [(mul_eq_one_iff_inv_eq₀ (hr0 g)).mp (hrt g), ht]

end ContactE.L

noncomputable section
namespace ContactE.L

variable {X : Type} [AddCommGroup X] [Module ℂ X] (A : L X)

private theorem grade_orth {i j : ℤ} {x y : X} (hx : x ∈ A.gr i)
    (hy : y ∈ A.gr j) (hn : i+j ≠ 0) : A.k x y = 0 := by
  have hv := A.inv x A.h y
  rw [A.skew x A.h, A.mem_gr.mp hx, A.mem_gr.mp hy, map_neg, LinearMap.neg_apply,
    map_smul, LinearMap.smul_apply, map_smul] at hv
  have he : ((i:ℂ) + (j:ℂ)) • A.k x y = 0 := by
    rw [add_smul, ← hv, add_neg_cancel]
  exact (smul_eq_zero.mp he).resolve_left (by exact_mod_cast hn)

private theorem ortho_all (hd : A.decomp) {x : X} (hh : A.k x A.h = 0)
    (hD : ∀ y ∈ A.D, A.k x y = 0) (hB : ∀ y ∈ A.B, A.k x y = 0)
    (hC : ∀ y ∈ A.C, A.k x y = 0) (he : A.k x A.e = 0)
    (hf : A.k x A.f = 0) : x = 0 := by
  obtain ⟨F,hF⟩ := hd
  apply A.perfect.1 x (Submodule.mem_top)
  intro y _
  obtain ⟨⟨b,d,v,c,r,t⟩,rfl⟩ := F.surjective y
  rw [hF]
  simp only [map_add, map_smul, hh, hD _ d.property, hB _ v.property, hC _ c.property,
    he, hf, smul_zero, add_zero]

theorem pairings (hd : A.decomp) : perf A.k A.D A.D ∧ perf A.k A.B A.C := by
  have hh : A.h ∈ A.gr 0 := by simp [A.mem_gr, A.alt]
  have he : A.e ∈ A.gr 2 := by norm_num [A.mem_gr, A.he]
  have hf : A.f ∈ A.gr (-2) := by norm_num [A.mem_gr, A.hf]
  have hD : ∀ x ∈ A.D, (∀ y ∈ A.D, A.k x y = 0) → x = 0 := by
    intro x hx hz
    have h0 : x ∈ A.gr 0 := hx.1
    exact A.ortho_all hd ((A.sym x A.h).trans (A.mem_D.mp hx).2) hz
      (fun _ hy => A.grade_orth h0 hy (by decide))
      (fun _ hy => A.grade_orth h0 hy (by decide))
      (A.grade_orth h0 he (by decide)) (A.grade_orth h0 hf (by decide))
  refine ⟨⟨hD, fun y hy hz => hD y hy (fun x hx => (A.sym y x).trans (hz x hx))⟩, ?_, ?_⟩
  · intro x hx hz
    exact A.ortho_all hd (A.grade_orth hx hh (by decide))
      (fun _ hy => A.grade_orth hx (show _ ∈ A.gr 0 from hy.1) (by decide))
      (fun _ hy => A.grade_orth hx hy (by decide)) hz
      (A.grade_orth hx he (by decide)) (A.grade_orth hx hf (by decide))
  · intro y hy hz
    exact A.ortho_all hd (A.grade_orth hy hh (by decide))
      (fun _ hx => A.grade_orth hy (show _ ∈ A.gr 0 from hx.1) (by decide))
      (fun x hx => (A.sym y x).trans (hz x hx))
      (fun _ hx => A.grade_orth hy hx (by decide))
      (A.grade_orth hy he (by decide)) (A.grade_orth hy hf (by decide))

-- Lowering v gives a vector in C, orthogonal to B when [v,B] vanishes.
-- Raising it again recovers v by the Jacobi identity.
private theorem contact_kernel (hp : perf A.k A.B A.C) {v : X} (hv : v ∈ A.B)
    (hz : ∀ y ∈ A.B, A.br v y = 0) : v = 0 := by
  have hc : A.br A.f v ∈ A.C := by
    rw [A.mem_C, A.jac, A.hf, A.mem_B.mp hv, map_smul, LinearMap.smul_apply,
      neg_smul, two_smul]
    abel
  have hzero : A.br A.f v = 0 := by
    apply hp.2 _ hc
    intro x hx
    rw [A.sym, A.inv, hz x hx, map_zero]
  have hi := A.jac A.e A.f v
  rw [hzero, A.ef, A.mem_B.mp hv, A.eB v hv, map_zero, map_zero, add_zero] at hi
  exact hi.symm

theorem alternating (hd : A.decomp)
    (le : ∀ x : X, A.br A.h x = (2:ℂ) • x → ∃ r : ℂ, x = r • A.e) :
    ∃ p : X →ₗ[ℂ] X →ₗ[ℂ] ℂ, perf p A.B A.B ∧ (∀ v ∈ A.B, p v v = 0) ∧
      (∀ v ∈ A.B, ∀ y ∈ A.B, A.br v y = p v y • A.e) := by
  have hk : A.k A.e A.f ≠ 0 := by
    intro hz
    apply A.hh
    calc
      A.k A.h A.h = A.k (A.br A.h A.e) A.f := by rw [A.inv, A.ef]
      _ = 0 := by rw [A.he, map_smul, LinearMap.smul_apply, hz, smul_zero]
  let l : X →ₗ[ℂ] ℂ := (A.k A.e A.f)⁻¹ • A.k A.f
  have hl : l A.e = 1 := by
    unfold l
    rw [LinearMap.smul_apply, A.sym A.f A.e, smul_eq_mul, inv_mul_cancel₀ hk]
  let p := A.br.compr₂ l
  have hbr (v : X) (hv : v ∈ A.B) (y : X) (hy : y ∈ A.B) : A.br v y = p v y • A.e := by
    have h : A.br A.h (A.br v y) = (2:ℂ) • A.br v y := by
      rw [A.jac, A.mem_B.mp hv, A.mem_B.mp hy, two_smul]
    obtain ⟨r,hr⟩ := le _ h
    change A.br v y = l (A.br v y) • A.e
    rw [hr, map_smul, hl, smul_eq_mul, mul_one]
  have hp := (A.pairings hd).2
  refine ⟨p, ⟨?_, ?_⟩, ?_, hbr⟩
  · intro v hv hz
    apply A.contact_kernel hp hv
    intro y hy
    rw [hbr v hv y hy, hz y hy, zero_smul]
  · intro y hy hz
    apply A.contact_kernel hp hy
    intro v hv
    rw [A.skew, hbr v hv y hy, hz v hv, zero_smul, neg_zero]
  · intro v _
    change l (A.br v v) = 0
    rw [A.alt, map_zero]

end ContactE.L
end

noncomputable section
namespace ContactE.L
variable {G X W : Type} [Group G] [AddCommGroup X] [Module ℂ X]
variable (A : L X) (ρ : G →* (X ≃ₗ[ℂ] X))

def tri (p : X →ₗ[ℂ] X →ₗ[ℂ] ℂ) : X →ₗ[ℂ] X →ₗ[ℂ] X →ₗ[ℂ] ℂ where
  toFun x := p.comp (A.br x)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

lemma d_act {x y : X} (hx : x ∈ A.D) (hy : y ∈ A.B) : A.br x y ∈ A.B := by
  rw [A.mem_B, A.jac, (A.mem_D.mp hx).1, A.mem_B.mp hy, map_zero, LinearMap.zero_apply,
    zero_add]

lemma d_central (le : ∀ x, A.br A.h x = (2 : ℂ) • x → ∃ r : ℂ, x = r • A.e)
    (x : X) (hx : x ∈ A.D) : A.br x A.e = 0 := by
  obtain ⟨r, heq⟩ := le (A.br x A.e) (by
    rw [A.jac, (A.mem_D.mp hx).1, A.he, map_zero, LinearMap.zero_apply, zero_add, map_smul])
  have hk : A.k A.e A.f ≠ 0 := by
    intro h
    have hu := A.inv A.h A.e A.f
    rw [A.he, A.ef, map_smul, LinearMap.smul_apply, h, smul_zero] at hu
    exact A.hh hu.symm
  have hu := A.inv x A.e A.f
  rw [heq, map_smul, LinearMap.smul_apply, A.ef, A.sym x, (A.mem_D.mp hx).2,
    smul_eq_mul] at hu
  rw [heq, (mul_eq_zero.mp hu).resolve_right hk, zero_smul]

theorem tensor (le : ∀ x, A.br A.h x = (2 : ℂ) • x → ∃ r : ℂ, x = r • A.e)
    (χ : G →* ℂˣ) (hχ : ∀ g, ρ g A.e = (χ g).val • A.e ∧ ρ g A.f = ((χ g).val)⁻¹ • A.f)
    (ha : ∀ g x y, ρ g (A.br x y) = A.br (ρ g x) (ρ g y) ∧ A.k (ρ g x) (ρ g y) = A.k x y)
    (hb : stable ρ A.B) (p : X →ₗ[ℂ] X →ₗ[ℂ] ℂ) (hp : perf p A.B A.B)
    (hpe : ∀ v ∈ A.B, ∀ y ∈ A.B, A.br v y = p v y • A.e) :
    (∀ g, ∀ v ∈ A.B, ∀ y ∈ A.B, p (ρ g v) (ρ g y) = (χ g).val * p v y) ∧
    (∀ x ∈ A.D, ∀ v ∈ A.B, ∀ y ∈ A.B,
      A.tri p x v y = p (A.br x v) y ∧ A.tri p x v y = A.tri p x y v) ∧
    (∀ x ∈ A.D, ((∀ v ∈ A.B, ∀ y ∈ A.B, A.tri p x v y = 0) → x = 0)) ∧
    (∀ g, ∀ x ∈ A.D, ∀ v ∈ A.B, ∀ y ∈ A.B,
      A.tri p (ρ g x) (ρ g v) (ρ g y) = (χ g).val * A.tri p x v y) := by
  have hmul (g : G) (v) (hv : v ∈ A.B) (y) (hy : y ∈ A.B) :
      p (ρ g v) (ρ g y) = (χ g).val * p v y := by
    apply smul_left_injective ℂ A.ene
    change p _ _ • A.e = _ • A.e
    rw [← hpe _ (hb g _ hv) _ (hb g _ hy), ← (ha g v y).1, hpe v hv y hy, map_smul,
      (hχ g).1, smul_smul, mul_comm]
  refine ⟨hmul, ?_, ?_, ?_⟩
  · intro x hx v hv y hy
    refine ⟨rfl, ?_⟩
    have h := A.jac x v y
    rw [hpe v hv y hy, map_smul, A.d_central le x hx, smul_zero,
      A.skew v (A.br x y), ← sub_eq_add_neg, eq_comm, sub_eq_zero,
      hpe _ (A.d_act hx hv) _ hy, hpe _ (A.d_act hx hy) _ hv] at h
    exact smul_left_injective ℂ A.ene h
  · intro x hx h
    exact A.dB x hx fun v hv => hp.1 _ (A.d_act hx hv) (h v hv)
  · intro g x hx v hv y hy
    change p (A.br (ρ g x) (ρ g v)) (ρ g y) = (χ g).val * p (A.br x v) y
    rw [← (ha g x v).1, hmul _ _ (A.d_act hx hv) _ hy]

end ContactE.L
end

noncomputable section
namespace ContactE.L
variable {G X W : Type} [Group G] [AddCommGroup X] [Module ℂ X]
variable (A : L X) (ρ : G →* (X ≃ₗ[ℂ] X))

theorem fixed_zero (hfix : ∀ x ∈ A.gr 0, (∀ g, ρ g x = x) → ∀ y ∈ A.gr 0, A.br x y = 0)
    (x : X) (hx : x ∈ A.D) (he : ∀ g, ρ g x = x) : x = 0 :=
  A.dD x hx (fun y hy => hfix x hx.1 he y hy.1)

theorem pure (φ : W → G) (d : W → ℕ) (s : W → X ≃ₗ[ℂ] X) (a : ℂ)
    (χ : G →* ℂˣ) (hχ : ∀ g, ρ g A.e = (χ g).val • A.e ∧ ρ g A.f = ((χ g).val)⁻¹ • A.f)
    (ha : a ≠ 0)
    (hp : ∀ w, ∀ x : X, x ≠ 0 → ∀ z : ℂ, s w x = z • x → ‖z‖ = 1)
    (hs : ∀ w (j : ℤ), ∀ x ∈ A.gr j, ρ (φ w) x = (a ^ j) ^ (d w) • s w x) :
    let weight := fun (U : Submodule ℂ X) (w : W) (r : ℝ) =>
      ∀ x ∈ U, (x ≠ 0 → ∀ z : ℂ, (ρ (φ w) x = z • x → ‖z‖ = r))
    0 < ‖a‖ ∧ ∀ w, weight A.D w 1 ∧ weight A.B w (‖a‖ ^ (d w)) ∧
      ‖(χ (φ w)).val‖ = ‖a‖ ^ (2 * d w) := by
  have hw (w : W) (j : ℤ) (x : X) (hx : x ∈ A.gr j) (hn : x ≠ 0) (z : ℂ)
      (he : ρ (φ w) x = z • x) : ‖z‖ = ‖(a ^ j) ^ d w‖ := by
    let b := (a ^ j) ^ d w
    have hb : b ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ ha)
    have hv : s w x = (b⁻¹ * z) • x := by
      rw [mul_smul, ← he, hs w j x hx]
      exact (inv_smul_smul₀ hb _).symm
    calc
      _ = ‖b * (b⁻¹ * z)‖ := by rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
      _ = ‖b‖ := by rw [norm_mul, hp w x hn _ hv, mul_one]
  refine ⟨norm_pos_iff.mpr ha, fun w => ⟨?_, ?_, ?_⟩⟩
  · intro x hx hn z he; simpa using hw w 0 x hx.1 hn z he
  · intro x hx hn z he; simpa [norm_pow] using hw w 1 x hx hn z he
  · have h : A.e ∈ A.gr 2 := by rw [A.mem_gr]; norm_num [A.he]
    simpa [norm_pow, pow_mul, zpow_ofNat] using hw w 2 A.e h A.ene _ (hχ (φ w)).1

end ContactE.L
end

theorem Conjectures.LanglandsBridges.E8StabilizerContactModuleTest : (by
  classical
  exact
    ∀ (G X W : Type) [Group G] [AddCommGroup X] [Module ℂ X]
      [FiniteDimensional ℂ X] (ρ : G →* (X ≃ₗ[ℂ] X))
      (br : X →ₗ[ℂ] X →ₗ[ℂ] X)
      (k : X →ₗ[ℂ] X →ₗ[ℂ] ℂ) (h e f : X)
      (φ : W → G) (d : W → ℕ) (s : W → X ≃ₗ[ℂ] X) (a : ℂ),
      let gr := fun j : ℤ => LinearMap.ker (br h - (j : ℂ) • LinearMap.id)
      let D := gr 0 ⊓ LinearMap.ker (k h)
      let B := gr 1
      let C := gr (-1)
      let dim := fun U : Submodule ℂ X => Module.finrank ℂ ↥U
      let stable := fun U : Submodule ℂ X => ∀ g : G, ∀ x ∈ U, ρ g x ∈ U
      let ss := fun U : Submodule ℂ X =>
        stable U ∧ ∀ V : Submodule ℂ X, (V ≤ U → stable V →
          ∃ Z : Submodule ℂ X, stable Z ∧ V ⊓ Z = ⊥ ∧ V ⊔ Z = U)
      let perf := fun (p : X →ₗ[ℂ] X →ₗ[ℂ] ℂ) (U V : Submodule ℂ X) =>
        (∀ x ∈ U, ((∀ y ∈ V, p x y = 0) → x = 0)) ∧
        (∀ y ∈ V, ((∀ x ∈ U, p x y = 0) → y = 0))
      let weight := fun (U : Submodule ℂ X) (w : W) (r : ℝ) =>
        ∀ x ∈ U, (x ≠ 0 → ∀ z : ℂ, (ρ (φ w) x = z • x → ‖z‖ = r))
      Module.finrank ℂ X = 248 → dim D = 133 → dim B = 56 →
      (∀ x, br x x = 0) →
      (∀ x y z, br x (br y z) = br (br x y) z + br y (br x z)) →
      (∀ x y, k x y = k y x) →
      (∀ x y z, k (br x y) z = k x (br y z)) →
      perf k ⊤ ⊤ → k h h ≠ 0 →
      br h e = (2 : ℂ) • e → br h f = (-2 : ℂ) • f → br e f = h →
      (∀ x ∈ B, br e x = 0) →
      (∀ x ∈ D, ((∀ y ∈ D, br x y = 0) → x = 0)) →
      (∀ x ∈ D, ((∀ y ∈ B, br x y = 0) → x = 0)) →
      ss ⊤ →
      (∀ g, ρ g h = h) →
      (∀ g x y, ρ g (br x y) = br (ρ g x) (ρ g y) ∧ k (ρ g x) (ρ g y) = k x y) →
      (∀ x ∈ gr 0, ((∀ g, ρ g x = x) → ∀ y ∈ gr 0, br x y = 0)) →
      a ≠ 0 →
      (∀ w, ∀ x : X, (x ≠ 0 → ∀ z : ℂ, (s w x = z • x → ‖z‖ = 1))) →
      (∀ w (j : ℤ), ∀ x ∈ gr j, ρ (φ w) x = (a ^ j) ^ (d w) • s w x) →
      ∃ (χ : G →* ℂˣ) (p : X →ₗ[ℂ] X →ₗ[ℂ] ℂ)
        (u : X →ₗ[ℂ] X →ₗ[ℂ] X →ₗ[ℂ] ℂ) (z : ℝ),
        (∃ F : (ℂ × ↥D × ↥B × ↥C × ℂ × ℂ) ≃ₗ[ℂ] X,
          ∀ (b : ℂ) (x : ↥D) (v : ↥B) (y : ↥C) (r t : ℂ),
            F (b,x,v,y,r,t) = b • h + x.val + v.val + y.val + r • e + t • f) ∧
        dim C = 56 ∧ ss D ∧ ss B ∧ ss C ∧
        (∀ g, ρ g e = (χ g).val • e ∧ ρ g f = ((χ g).val)⁻¹ • f) ∧
        perf k D D ∧ perf k B C ∧
        (∀ x ∈ D, ((∀ g, ρ g x = x) → x = 0)) ∧
        perf p B B ∧
        (∀ v ∈ B, p v v = 0) ∧
        (∀ v ∈ B, ∀ y ∈ B, br v y = p v y • e) ∧
        (∀ g, ∀ v ∈ B, ∀ y ∈ B, p (ρ g v) (ρ g y) = (χ g).val * p v y) ∧
        (∀ x ∈ D, ∀ v ∈ B, ∀ y ∈ B, u x v y = p (br x v) y ∧ u x v y = u x y v) ∧
        (∀ x ∈ D, ((∀ v ∈ B, ∀ y ∈ B, u x v y = 0) → x = 0)) ∧
        (∀ g, ∀ x ∈ D, ∀ v ∈ B, ∀ y ∈ B,
          u (ρ g x) (ρ g v) (ρ g y) = (χ g).val * u x v y) ∧
        0 < z ∧ ∀ w, weight D w 1 ∧ weight B w (z ^ (d w)) ∧
          ‖(χ (φ w)).val‖ = z ^ (2 * d w)) := by
  classical
  intro G X W _ _ _ _ ρ br k h e f φ d s a gr D B C dim stable ss perf weight
    dx dd db alt jac sym inv perfect hh he hf ef eb dD dB ssall fixh equiv fixed ha hp hs
  let A : ContactE.L X :=
    ⟨br, k, h, e, f, dx, dd, db, alt, jac, sym, inv, perfect, hh, he, hf, ef, eb, dD, dB⟩
  obtain ⟨hd,hc⟩ := A.decompose
  obtain ⟨χ, sd, sb, sc, hχ⟩ := A.character ρ A.line_e A.line_f ssall fixh equiv
  obtain ⟨pd, pbc⟩ := A.pairings hd
  obtain ⟨p, pp, h0, pe⟩ := A.alternating hd A.line_e
  obtain ⟨pm, us, un, um⟩ := A.tensor ρ A.line_e χ hχ equiv sb.1 p pp pe
  exact ⟨χ, p, A.tri p, ‖a‖, hd, hc, sd, sb, sc, hχ, pd, pbc, A.fixed_zero ρ fixed,
    pp, h0, pe, pm, us, un, um, A.pure ρ φ d s a χ hχ ha hp hs⟩
