import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace RegPair

private theorem unit_sum {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
    {r : ℕ} (a : Fin r → F) (ha : ∀ i, ‖a i‖ ≤ 1) (s : Finset (Fin r)) :
    ‖∑ i ∈ s, a i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i) ih)

theorem pair : ∀ (F E:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F)
  (e:E) (N b:Submodule F E) (L:ℤ → Submodule F E)
  (r:ℕ) (v:Module.Basis (Fin r) F N) (h:Fin r → ℤ),
  let z:=LinearMap.ker (br.flip e)
  let ω:=fun x y => B e (br x y)
  IsCompl N b → z≤b → (∀ x,br x x=0) →
  e∈L (-1) → iSupIndep L →
  (∀ x y z,B (br x y) z=B x (br y z)) →
  (∀ x,(∀ y,B x y=0) → x=0) →
  (∀ i,0<h i ∧ (v i).val∈L (h i)) →
  (∀ i j,∀ x∈L i,∀ y∈L j,br x y∈L (i+j)) →
  (∀ j:ℤ,j≠1 → ∀ x∈L j,B e x=0) →
  b=⨆ j:{j:ℤ // j≤0},L j.val →
  (∀ x∈N,∀ y∈N,ω x y=0) → (∀ x∈b,∀ y∈b,ω x y=0) →
  (∀ x,(∀ y,ω x y=0) ↔ x∈z) →
  (∀ j : Fin r, ∃ x ∈ b, ∀ i, ω (v i) x = if i=j then 1 else 0) →
  ∃ (u:Fin r → E) (H:Submodule F E),
   (∀ i,u i∈L (1-h i)) ∧ (∀ i j,ω (v i) (u j)=if i=j then 1 else 0) ∧
   H=Submodule.span F (Set.range u) ∧ H⊔z=b ∧ Disjoint H z ∧
   (∀ x∈H,(∀ y∈N,ω y x=0) → x=0) ∧
   ∀ a:Fin r → F,((∀ d:Fin r → F,(∀ i,‖d i‖≤1) →
     ‖ω (∑ i,d i • (v i).val) (∑ i,a i • u i)‖≤1) ↔ ∀ i,‖a i‖≤1) := by
  intro F E _ _ _ _ _ br B e N b L r v h z ω hcomp hzb halt _ _ _ _ hv hbr hB hb _ hbb hz hex
  have dual (j : Fin r) : ∃ y ∈ L (1 - h j), ∀ i, ω (v i) y = if i = j then 1 else 0 := by
    obtain ⟨x, hx, he⟩ := hex j
    rw [hb] at hx
    let P := fun w : E => ∃ y ∈ L (1 - h j), ∀ i, h i = h j → ω (v i) y = ω (v i) w
    have hp : P x := by
      refine Submodule.iSup_induction (motive := P) (fun k : {k : ℤ // k ≤ 0} => L k.val) hx ?_ ?_ ?_
      · intro k w hw
        by_cases hk : k.val = 1 - h j
        · exact ⟨w, hk ▸ hw, fun _ _ => rfl⟩
        refine ⟨0, (L _).zero_mem, ?_⟩
        intro i hi
        have hh := hB (h i + k.val) (by omega) _ (hbr _ _ _ (hv i).2 _ hw)
        simp [ω, hh]
      · exact ⟨0, (L _).zero_mem, fun _ _ => rfl⟩
      · rintro w t ⟨y, hy, ey⟩ ⟨p, hp, ep⟩
        refine ⟨y + p, (L _).add_mem hy hp, ?_⟩
        intro i hi
        change B e (br (v i) (y+p)) = B e (br (v i) (w+t))
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) (ey i hi) (ep i hi)
    obtain ⟨y, hy, ey⟩ := hp
    refine ⟨y, hy, ?_⟩
    intro i
    by_cases hij : h i = h j
    · exact (ey i hij).trans (he i)
    rw [ite_eq_right (show i ≠ j from fun heq => hij (congrArg h heq))]
    exact hB (h i + (1 - h j)) (by omega) _ (hbr _ _ _ (hv i).2 _ hy)
  choose u hu hpair using dual
  let H := Submodule.span F (Set.range u)
  have hHb : H ≤ b := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hb]
    have hi := (hv i).1
    exact (le_iSup (fun j : {j : ℤ // j ≤ 0} => L j.val) ⟨1 - h i, by omega⟩) (hu i)
  have basisSum (i : Fin r) (a : Fin r → F) :
      ω (v i) (∑ j, a j • u j) = a i := by
    simp only [ω, map_sum, map_smul, smul_eq_mul]
    change (∑ j, a j * ω (v i) (u j)) = a i
    simp [hpair]
  have detect (x : E) (hx : x ∈ H) (ht : ∀ y ∈ N, ω y x = 0) : x = 0 := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    have ha (i : Fin r) : a i = 0 := (basisSum i a).symm.trans (ht _ (v i).property)
    simp [ha]
  have swap (x y : E) : ω x y + ω y x = 0 := by
    have hh := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at hh
    change B e (br x y) + B e (br y x) = 0
    rw [← map_add, add_comm, hh, map_zero]
  refine ⟨u, H, hu, fun i j => hpair j i, rfl, le_antisymm (sup_le hHb hzb) ?_, ?_, detect, ?_⟩
  · intro x hx
    let a := fun i => ω (v i) x
    let w := ∑ i, a i • u i
    have hw : w ∈ H := (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨a, rfl⟩
    refine Submodule.mem_sup.mpr ⟨w, hw, x-w, (hz _).mp ?_, add_sub_cancel _ _⟩
    have hzero : ((B e).comp (br.flip (x - w))).comp N.subtype = 0 := by
      apply v.ext
      intro i
      change B e (br (v i) (x - w)) = 0
      rw [map_sub, map_sub, sub_eq_zero]
      exact (basisSum i a).symm
    intro y
    have hy : y ∈ N ⊔ b := by rw [hcomp.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨n, hn, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
    have hn0 : ω n (x - w) = 0 := DFunLike.congr_fun hzero (⟨n,hn⟩ : N)
    have hn1 := swap (x - w) n
    rw [hn0, add_zero] at hn1
    change B e (br (x - w) (n + t)) = 0
    rw [map_add, map_add]
    exact (congrArg₂ (· + ·) hn1 (hbb _ (b.sub_mem hx (hHb hw)) _ ht)).trans (add_zero _)
  · refine Submodule.disjoint_def.mpr ?_
    intro x hx hxz
    apply detect x hx
    intro y _
    have hh := swap y x
    rwa [(hz x).mpr hxz y, add_zero] at hh
  · intro a
    have test (d : Fin r → F) :
        ω (∑ i, d i • (v i).val) (∑ j, a j • u j) = ∑ i, d i * a i := by
      let w := ∑ j, a j • u j
      change B e (br.flip w (∑ i, d i • (v i).val)) = _
      rw [map_sum, map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul, map_smul, smul_eq_mul]
      exact congrArg (d i * ·) (basisSum i a)
    simp only [test]
    constructor
    · intro hd i
      have hh := hd (fun j => if j = i then 1 else 0) (by intro j; split <;> simp)
      simpa using hh
    · intro ha d hd
      apply unit_sum
      intro i
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hd i) (norm_nonneg _)).trans (by simpa using ha i)

end RegPair
