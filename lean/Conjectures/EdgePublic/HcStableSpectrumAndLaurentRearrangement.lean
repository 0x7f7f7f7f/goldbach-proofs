import Conjectures.EdgePublic.HcStableSpectrumAndLaurentRearrangement.Lift
import Conjectures.EdgePublic.HcStableSpectrumAndLaurentRearrangement.Eig
import Conjectures.EdgePublic.HcStableSpectrumAndLaurentRearrangement.Dual
import Conjectures.EdgePublic.HcStableSpectrumAndLaurentRearrangement.Split
import Conjectures.EdgePublic.HcStableSpectrumAndLaurentRearrangement.Spectrum
import Conjectures.EdgePublic.HcStableSpectrumAndLaurentRearrangement.Series

theorem Conjectures.EdgePublic.HcStableSpectrumAndLaurentRearrangement : (by
  classical
  exact ((∀ (V I:Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [Fintype I] (S:Module.End ℂ V) (m N b:ℕ) (q:ℝ)
      (u:I → V) (j:I → ℕ) (σ:Equiv.Perm I),
      let R:=LinearMap.range (S^m)
      let B:=S^b
      1<q → 0<b → (∀ i, j i≤N ∧ j (σ i)=j i) → σ^b=1 →
      (∀ i, S (u i)=(↑(q^(j i)):ℂ) • u (σ i)) →
      R=Submodule.span ℂ (Set.range u) →
      (∀ i, B (u i)=(↑(q^(b*j i)):ℂ) • u i) ∧
      (∃ s:Finset I, LinearIndependent ℂ (fun i:s => u i.val) ∧
        Submodule.span ℂ (u '' (s:Set I))=R) ∧
      (∀ z:ℂ, ∀ v∈R, v≠0 → B v=z • v → ∃ i≤N, z=(↑(q^(b*i)):ℂ)) ∧
      ∃ P:Fin (N+1) → Module.End ℂ V,
        (∀ i x, P i x∈R ∧ B (P i x)=(↑(q^(b*i.val)):ℂ) • P i x) ∧
        (∀ x, (B^m) (x-∑ i,P i x)=0) ∧
        ∀ n≥m, ∀ x, (B^n) x=∑ i,(↑(q^(b*i.val*n)):ℂ) • P i x) ∧
    (∀ (q:ℝ) (r N b k j e:ℕ) (w:Fin k → ℕ) (T:ℂ),
      let d:=r+2*N
      let L:ℤ:=(r:ℤ)+2*N-j-↑(∑ i,w i)
      let a:ℂ:=(↑(q^(-((b:ℤ)*L))):ℂ)*T^(2*N*b)
      1<q → 0<b → e<b → j≤N → (∀ i, w i≤N) →
      (∀ v:ℕ, let u:=b*v+e
        (↑(q^(-((d*u:ℕ):ℤ)+↑(b*v*(∑ i,w i))+↑(b*j*v))):ℂ)*T^(2*N*u)=
          (↑(q^(-((d*e:ℕ):ℤ))):ℂ)*T^(2*N*e)*a^v) ∧
      ∀ m n:ℕ, (1-a)*(∑ v∈Finset.range n, a^(m+v))=a^m-a^(m+n)) ∧
    ∀ (V J:Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ev:J → Module.Dual ℂ V) (N b:ℕ) (x:ℤ → Fin b → V),
      0<N → 0<b → (∀ y, (∀ t, ev t y=0) → y=0) →
      (∀ t, ∃ l:ℤ, ∀ n<l, ∀ e, ev t (x n e)=0) →
      ∃ (s:Finset J) (l:ℤ),
        (∀ L:Module.Dual ℂ V, ∃ c:J → ℂ, L=∑ t∈s, c t • ev t) ∧
        (∀ n<l, ∀ e, x n e=0) ∧
        ∀ n:ℤ, {p:ℤ × Fin b × ℕ | p.1+↑(2*N*(b*p.2.2+p.2.1.val))=n ∧
          x p.1 p.2.1≠0}.Finite)) := by
  classical
  refine ⟨?_, Stable.series, Stable.dual⟩
  intro V I _ _ _ _ S m N b q u j σ R B hq hb hj hσ hs hr
  let a : Fin (N+1) → ℂ := fun i => (q^(b*i.val):ℝ)
  let e : I → Fin (N+1) := fun i => ⟨j i, Nat.lt_succ_of_le (hj i).1⟩
  have he : ∀ i, B (u i) = a (e i) • u i :=
    Stable.eig S b q u j σ (fun i => (hj i).2) hσ hs
  obtain ⟨hbase,hSpec⟩ := Stable.spectrum V I B R N a u e he hr
  refine ⟨he,hbase,?_,?_⟩
  · intro z v hv hn hvz
    obtain ⟨i,hi⟩ := hSpec z v hv hn hvz
    exact ⟨i.val, Nat.le_of_lt_succ i.isLt, hi⟩
  obtain ⟨Q,heQ,hsQ⟩ := Stable.splitR V I B R N a u e he hr
  have ha : ∀ i, a i ≠ 0 := by
    intro i
    have : 0 < q := by linarith
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ this.ne')
  have hR (x:V) : (B^m) x ∈ R := by
    have le : m ≤ b*m := Nat.le_mul_of_pos_left m hb
    change ((S^b)^m) x ∈ LinearMap.range (S^m)
    refine ⟨(S^(b*m-m)) x, ?_⟩
    rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_of_le le, pow_mul]
  obtain ⟨P,hP,hzero,hex⟩ := Stable.liftP B R N m a ha hR Q heQ hsQ
  refine ⟨P,hP,hzero,?_⟩
  intro n hn x
  simpa only [a,pow_mul,Complex.ofReal_pow] using hex n hn x
