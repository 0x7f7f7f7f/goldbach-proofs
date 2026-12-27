import Mathlib
import Conjectures.GeneralizedRamanujan.ShtukaAnnulusRigidity
import Conjectures.GeneralizedRamanujan.LocalShtukaTower

open ResearchSupport.Defs.Ramanujan.C3.Disc
set_option maxHeartbeats 2000000 in
theorem Conjectures.GeneralizedRamanujan.ShtukaCocycleLift : (by
  classical
  exact ∀ (k : Type) [Field k] [Fintype k] (R : Type) [CommRing R] [Algebra k R] (H : Type) [CommRing H] [HopfAlgebra (PowerSeries k) H] (I : Ideal R) [IsAdicComplete I R] (d l : ℕ) (ρ : ResearchSupport.Defs.Ramanujan.C3.Disc.DiscRepresentation k H l), let M := ρ.act H (WithConv.toConv (AlgHom.id _ _)); Algebra.adjoin (PowerSeries k) {h : H | ∃ (b : Bool) (u v : Fin l), h = (if b then (M⁻¹).val u v else M.val u v)} = ⊤ → let P := fun (m : ℕ) (z : ∀ n : ℕ, Fin m → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H n) => ∀ i h, ∃ u : ℕ → R, (∀ t n, Ideal.Quotient.mk (I^(n+1)) (u t) = ResearchSupport.Defs.Ramanujan.C3.Disc.negative t ((z n i).ofConv h)) ∧ ∃ q : ℕ, 0 < q ∧ ∀ N : ℕ, ∃ L : ℕ, ∀ t ≥ L, u t ∈ I^(t/q+N); ∀ (S : Type) [CommRing S] [Algebra k S] (J : Ideal S), let F := {f : R →ₐ[k] S // ∀ n : ℕ, I^(n+1) ≤ (J^(n+1)).comap f}; let L := fun (f : F) (n : ℕ) => ResearchSupport.Defs.Ramanujan.C3.Disc.changeBase (Ideal.quotientMapₐ (J^(n+1)) f.val (f.property n)) H; ∀ (p q r : F) (a b : ∀ n : ℕ, Fin d → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H n), ResearchSupport.Defs.Ramanujan.C3.Disc.Coherent I k H a → ResearchSupport.Defs.Ramanujan.C3.Disc.Coherent I k H b → P d a → P d b → (∀ n, L p n ∘ a n = L r n ∘ a n) → (∀ n, L p n ∘ b n = L q n ∘ a n) → (∀ n, L q n ∘ b n = L r n ∘ b n) → ∀ y : Fin (d+1) → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H 0, ResearchSupport.Defs.Ramanujan.C3.Disc.IsChainQuasi (ResearchSupport.Defs.Ramanujan.C3.Disc.twist I k H 0) (a 0) (b 0) y → (∀ i, L q 0 (y i) * L p 0 (y i) = L r 0 (y i)) → ∃! x : ∀ n, Fin (d+1) → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H n, ResearchSupport.Defs.Ramanujan.C3.Disc.Coherent I k H x ∧ x 0 = y ∧ (∀ n, ResearchSupport.Defs.Ramanujan.C3.Disc.IsChainQuasi (ResearchSupport.Defs.Ramanujan.C3.Disc.twist I k H n) (a n) (b n) (x n)) ∧ P (d+1) x ∧ ∀ n i, L q n (x n i) * L p n (x n i) = L r n (x n i)) := by
  classical
  intro k _ _ R _ _ H _ _ I _ d l ρ M hM P S _ _ J F L p q r a b ca cb pa pb ap bp bq y hy hyc
  obtain ⟨x,⟨cx,ex,hx,px⟩,ux⟩ :=
    Conjectures.GeneralizedRamanujan.ShtukaAnnulusRigidity k R H I d l ρ hM a b ca cb pa pb y hy
  refine ⟨x,⟨cx,ex,hx,px,?_⟩,fun z hz => ux z ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1⟩⟩
  have natL (f : F) {m n : ℕ} (e : m ≤ n) (v : level I k H n) :
      restriction J k H e (L f n v) = L f m (restriction I k H e v) := by
    let g := fun j : ℕ => Ideal.quotientMapₐ (J^(j+1)) f.val (f.property j)
    have eq : (reduceDisc J k e).comp (g n) = (g m).comp (reduceDisc I k e) := by
      apply AlgHom.ext
      intro u
      obtain ⟨w,rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ u
      rfl
    unfold restriction L
    rw [change_comp,change_comp,show (reduceDisc J k e).comp (g n) = _ from eq]
  have coh (f : F) {j : ℕ} (v : ∀ n, Fin j → level I k H n) (cv : Coherent I k H v) :
      Coherent J k H (fun n => L f n ∘ v n) := by
    intro m n e i
    simp only [Function.comp_apply,natL,cv e]
  have mapped (f : F) (n : ℕ) :
      IsChainQuasi (twist J k H n) (L f n ∘ a n) (L f n ∘ b n) (L f n ∘ x n) := by
    constructor
    · intro i
      simpa only [Function.comp_apply,map_mul] using congrArg (L f n) ((hx n).1 i)
    · simp only [Function.comp_apply,(hx n).2]
      exact τ_natural _ _ _
  have h0 := mapped r 0
  rw [ex] at h0
  let w := fun n i => L q n (x n i) * L p n (x n i)
  have cw : Coherent J k H w := by
    intro m n e i
    unfold w
    rw [map_mul,natL,natL,cx e]
  have hw : ∀ n, IsChainQuasi (twist J k H n) (L r n ∘ a n) (L r n ∘ b n) (w n) := by
    intro n
    have hq := (mapped q n).1
    have hp := (mapped p n).1
    rw [← bp n,bq n] at hq
    rw [ap n] at hp
    constructor
    · intro i
      change _ * (((L q n ∘ x n) i.castSucc) * ((L p n ∘ x n) i.castSucc)) =
        (((L q n ∘ x n) i.succ) * ((L p n ∘ x n) i.succ)) * _
      rw [← mul_assoc,hq i,mul_assoc,hp i,mul_assoc]
    · unfold w
      rw [map_mul]
      exact congrArg₂ (· * ·) (mapped q n).2 (mapped p n).2
  have ew : w 0 = L r 0 ∘ y := by
    funext i
    simp only [w,ex,Function.comp_apply,hyc]
  have he := (lift_chain_tower (coh r a ca) (coh r b cb) h0).unique
    (show Coherent J k H w ∧ w 0 = L r 0 ∘ y ∧ _ from ⟨cw, ew, hw⟩)
    (show Coherent J k H (fun n => L r n ∘ x n) ∧ _ from
      ⟨coh r x cx,by rw [ex],mapped r⟩)
  exact fun n i => congrFun (congrFun he n) i
