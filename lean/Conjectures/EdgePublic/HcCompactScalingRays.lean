import Mathlib

/-!
# Eventual integral rays in compact families of matrix scalings

Compactness controls a moving family of supports. We compare nonzero
transversal products, which also work for singular matrices. Openness
then lets us realize every limiting line at every sufficiently large
integer scale. Intersecting with an arbitrary lattice coset can leave a
genuine period.
-/
noncomputable section
namespace CartanRays
open Filter Topology Finset
variable {F : Type*} [NontriviallyNormedField F] {n : ℕ}

abbrev Mat (F : Type*) (n : ℕ) := Fin n → Fin n → F
abbrev Wt (n : ℕ) := Fin n → ℤ
abbrev Line (n : ℕ) := Wt n × Wt n

def value (k : ℕ) (l : Line n) : Wt n := fun j => l.2 j - (k : ℤ) * l.1 j

def scales (π : F) (w : Wt n) (k : ℕ) (z : Wt n) (X Y : Mat F n) :=
  ∀ i j, X i j * π ^ ((k : ℤ) * w i + z j) = Y i j

def fits (π : F) (w : Wt n) (K : Set (Mat F n × Mat F n)) (k : ℕ) (z : Wt n) :=
  ∃ X Y, (X,Y) ∈ K ∧ scales π w k z X Y

def full (X : Mat F n) := ∃ e : Equiv.Perm (Fin n), ∀ j, X (e j) j ≠ 0

def transversal (e : Equiv.Perm (Fin n)) (X : Mat F n) := ∏ j, X (e j) j

lemma transversal_limit {X : ℕ → Mat F n} {x : Mat F n} (h : Tendsto X atTop (𝓝 x))
    (e : Equiv.Perm (Fin n)) :
    Tendsto (fun k => transversal e (X k)) atTop (𝓝 (transversal e x)) :=
  tendsto_finsetProd _ (fun j _ => (h.apply_nhds (e j)).apply_nhds j)

lemma trade {π : F} (hp : π ≠ 0) {w z : Wt n} {k : ℕ} {X Y : Mat F n}
    (h : scales π w k z X Y) (e f : Equiv.Perm (Fin n)) :
    transversal e X * transversal f Y = transversal f X * transversal e Y := by
  have t (p : Equiv.Perm (Fin n)) :
      transversal p Y = transversal p X * ((∏ i, π ^ ((k : ℤ) * w i)) * ∏ j, π ^ z j) := by
    unfold transversal
    unfold scales at h
    simp_rw [← h,zpow_add₀ hp,prod_mul_distrib]
    rw [Equiv.prod_comp p (fun i => π ^ ((k : ℤ) * w i))]
  rw [t,t]
  ring

lemma common {π : F} (hp : π ≠ 0) {w : Wt n} {z : ℕ → Wt n} {N : ℕ → ℕ}
    {X Y : ℕ → Mat F n} {x y : Mat F n} (hx : Tendsto X atTop (𝓝 x))
    (hy : Tendsto Y atTop (𝓝 y)) (fx : full x) (fy : full y)
    (h : ∀ k, scales π w (N k) (z k) (X k) (Y k)) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, x (e j) j ≠ 0 ∧ y (e j) j ≠ 0 := by
  obtain ⟨e,he⟩ := fx
  obtain ⟨f,hf⟩ := fy
  have hlim : transversal e x * transversal f y = transversal f x * transversal e y := by
    refine tendsto_nhds_unique ((transversal_limit hx e).mul (transversal_limit hy f))
      (((transversal_limit hx f).mul (transversal_limit hy e)).congr' ?_)
    exact Eventually.of_forall fun k => (trade hp (h k) e f).symm
  have hn : transversal e x * transversal f y ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => he j) (prod_ne_zero_iff.mpr fun j _ => hf j)
  rw [hlim] at hn
  have hy' : transversal e y ≠ 0 := right_ne_zero_of_mul hn
  exact ⟨e,fun j => ⟨he j,prod_ne_zero_iff.mp hy' j (mem_univ j)⟩⟩

lemma settle {π : F} (hp : 0 < ‖π‖) (hq : ‖π‖ < 1)
    {X Y : ℕ → F} {x y : F} (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) {z : ℕ → ℤ}
    (he : ∀ k, X k * π ^ z k = Y k) :
    ∃ a, ∀ᶠ k in atTop, z k = a := by
  have ht : Tendsto (fun k => π ^ z k) atTop (𝓝 (y / x)) := by
    refine (hy.div hx hx0).congr' ?_
    filter_upwards [hx.eventually_ne hx0] with k hk
    rw [Pi.div_apply,div_eq_iff hk,← he,mul_comm]
  have hlt := ((ht.norm.log (norm_ne_zero_iff.mpr (div_ne_zero hy0 hx0))).div_const
    (Real.log ‖π‖))
  have hc : CauchySeq (fun k => (z k : ℝ)) := by
    refine Tendsto.cauchySeq (hlt.congr' ?_)
    filter_upwards with k
    rw [norm_zpow,Real.log_zpow,mul_div_cancel_right₀ _ (Real.log_neg hp hq).ne]
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc 1 one_pos
  refine ⟨z N,?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  have hh := hN k hk N le_rfl
  rw [Real.dist_eq] at hh
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hh))

lemma stabilize {π : F} (hp : 0 < ‖π‖) (hq : ‖π‖ < 1)
    {w : Wt n} {z : ℕ → Wt n} {N : ℕ → ℕ}
    {X Y : ℕ → Mat F n} {x y : Mat F n} (hx : Tendsto X atTop (𝓝 x))
    (hy : Tendsto Y atTop (𝓝 y)) (fx : full x) (fy : full y)
    (h : ∀ k, scales π w (N k) (z k) (X k) (Y k)) :
    ∃ l : Line n, (∃ e : Equiv.Perm (Fin n), ∀ j, l.1 j = w (e j)) ∧
      ∀ᶠ k in atTop, z k = value (N k) l := by
  obtain ⟨e,he⟩ := common (norm_pos_iff.mp hp) hx hy fx fy h
  choose b hb using fun j =>
    settle hp hq ((hx.apply_nhds (e j)).apply_nhds j) ((hy.apply_nhds (e j)).apply_nhds j)
      (he j).1 (he j).2 (z := fun k => (N k : ℤ) * w (e j) + z k j)
      (fun k => h k (e j) j)
  refine ⟨(fun j => w (e j),b),⟨e,fun _ => rfl⟩,?_⟩
  filter_upwards [eventually_all.mpr hb] with k hk
  funext j
  exact eq_sub_of_add_eq' (hk j)

lemma decay {π : F} (hp : 0 < ‖π‖) (hq : ‖π‖ < 1)
    {a : ℤ} (ha : 0 < a) (b : ℤ) :
    Tendsto (fun k : ℕ => π ^ ((k : ℤ) * a + b)) atTop (𝓝 0) := by
  have ht : ‖π ^ a‖ < 1 := by rw [norm_zpow]; exact zpow_lt_one₀ hp hq ha
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht).mul_const (π ^ b)
  rw [zero_mul] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [zpow_add₀ (norm_pos_iff.mp hp),mul_comm (k : ℤ),zpow_mul,zpow_natCast]

lemma extend_scalar {π : F} (hp : 0 < ‖π‖) (hq : ‖π‖ < 1)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {a b : ℤ}
    {X Y : ℕ → F} {x y : F} (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    (h : ∀ᶠ k in atTop, X k * π ^ ((N k : ℤ) * a + b) = Y k) :
    ∃ U V : ℕ → F, Tendsto U atTop (𝓝 x) ∧ Tendsto V atTop (𝓝 y) ∧
      ∀ k, U k * π ^ ((k : ℤ) * a + b) = V k := by
  rcases lt_trichotomy 0 a with ha|ha|ha
  · have h0 := decay hp hq ha b
    have he : y = 0 := by
      have hh := hx.mul (h0.comp hN)
      rw [mul_zero] at hh
      exact tendsto_nhds_unique hy (hh.congr' h)
    exact ⟨fun _ => x,fun k => x * π ^ ((k : ℤ) * a + b),tendsto_const_nhds,
      by simpa only [he,mul_zero] using h0.const_mul x,fun _ => rfl⟩
  · subst a
    simp only [mul_zero,zero_add] at h
    have he : x * π ^ b = y := tendsto_nhds_unique ((hx.mul_const _).congr' h) hy
    exact ⟨fun _ => x,fun _ => y,tendsto_const_nhds,tendsto_const_nhds,fun k => by simpa using he⟩
  have h0 := decay hp hq (neg_pos.mpr ha) (-b)
  have rev (k : ℕ) : π ^ ((k : ℤ) * a + b) * π ^ ((k : ℤ) * (-a) + -b) = 1 := by
    rw [← zpow_add₀ (norm_pos_iff.mp hp),show (k : ℤ) * a + b + (k * -a + -b) = 0 by ring,zpow_zero]
  have he : x = 0 := by
    have hh := hy.mul (h0.comp hN)
    rw [mul_zero] at hh
    refine tendsto_nhds_unique hx (hh.congr' ?_)
    filter_upwards [h] with k hk
    change Y k * π ^ ((N k : ℤ) * (-a) + -b) = X k
    rw [← hk,mul_assoc,rev,mul_one]
  exact ⟨fun k => y * π ^ ((k : ℤ) * (-a) + -b),fun _ => y,
    by simpa only [he,mul_zero] using h0.const_mul y,tendsto_const_nhds,
    fun k => by rw [mul_assoc,mul_comm _ (π ^ ((k : ℤ) * a + b)),rev,mul_one]⟩

section
variable {π : F} {w : Wt n} {K : Set (Mat F n × Mat F n)}

lemma realizes (hp : 0 < ‖π‖) (hq : ‖π‖ < 1) (ho : IsOpen K)
    {X Y : ℕ → Mat F n} {x y : Mat F n} (hxy : (x,y) ∈ K)
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {l : Line n}
    (h : ∀ᶠ k in atTop, scales π w (N k) (value (N k) l) (X k) (Y k)) :
    ∀ᶠ k in atTop, fits π w K k (value k l) := by
  have coeff (k : ℕ) (i j : Fin n) :
      (k : ℤ) * w i + value k l j = k * (w i - l.1 j) + l.2 j := by
    unfold value
    ring
  have point (i j : Fin n) : ∀ᶠ k in atTop,
      X k i j * π ^ ((N k : ℤ) * (w i - l.1 j) + l.2 j) = Y k i j := by
    filter_upwards [h] with k hk
    rw [← coeff]
    exact hk _ _
  choose U V hu hv he using fun i j => extend_scalar hp hq hN
    ((hx.apply_nhds i).apply_nhds j) ((hy.apply_nhds i).apply_nhds j)
    (a := w i - l.1 j) (b := l.2 j) (point i j)
  have h1 : Tendsto (fun k i j => U i j k) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hu i)
  have h2 : Tendsto (fun k i j => V i j k) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hv i)
  filter_upwards [(h1.prodMk_nhds h2).eventually (ho.mem_nhds hxy)] with k hk
  refine ⟨_,_,hk,fun i j => ?_⟩
  rw [coeff]
  exact he i j k

def persists (π : F) (w : Wt n) (K : Set (Mat F n × Mat F n)) (l : Line n) :=
  ∀ m, ∃ k ≥ m, fits π w K k (value k l)

def good (π : F) (w : Wt n) (K : Set (Mat F n × Mat F n)) (l : Line n) :=
  (∃ e : Equiv.Perm (Fin n), ∀ j, l.1 j = w (e j)) ∧
    persists π w K l ∧ (IsOpen K → ∀ᶠ k in atTop, fits π w K k (value k l))

lemma cover (hp : 0 < ‖π‖) (hq : ‖π‖ < 1) (hc : IsCompact K)
    (hk : ∀ p ∈ K, full p.1 ∧ full p.2) :
    ∃ E : Finset (Line n), (∀ l ∈ E, good π w K l) ∧
      ∀ᶠ k in atTop, ∀ z, fits π w K k z → ∃ l ∈ E, z = value k l := by
  classical
  obtain ⟨code,hi⟩ := Countable.exists_injective_nat (Line n)
  have aux : ∃ m : ℕ, ∀ k, m ≤ k → ∀ z, fits π w K k z →
      ∃ l, good π w K l ∧ code l ≤ m ∧ z = value k l := by
    by_contra! e
    choose N hn z hz hf using e
    unfold fits at hz
    choose X Y hxy he using hz
    obtain ⟨⟨x,y⟩,h0,σ,hσ,ht⟩ := hc.tendsto_subseq (x := fun k => (X k,Y k)) hxy
    have hx : Tendsto (fun k => X (σ k)) atTop (𝓝 x) := ht.fst_nhds
    have hy : Tendsto (fun k => Y (σ k)) atTop (𝓝 y) := ht.snd_nhds
    have hN : Tendsto (fun k => N (σ k)) atTop atTop :=
      (tendsto_atTop_mono hn tendsto_id).comp hσ.tendsto_atTop
    obtain ⟨l,hl,hm⟩ := stabilize hp hq (w := w) (z := fun k => z (σ k))
      (N := fun k => N (σ k)) hx hy (hk _ h0).1 (hk _ h0).2 (fun k => he (σ k))
    have hg : good π w K l := by
      refine ⟨hl,?_,fun ho => realizes hp hq ho h0 hx hy hN ?_⟩
      · intro a
        obtain ⟨k,hk',heq⟩ := ((hN.eventually (eventually_ge_atTop a)).and hm).exists
        refine ⟨N (σ k),hk',X (σ k),Y (σ k),hxy _,?_⟩
        rw [← heq]
        exact he _
      filter_upwards [hm] with k heq
      rw [← heq]
      exact he _
    obtain ⟨k,ha,hb⟩ := (hm.and (hσ.tendsto_atTop.eventually (eventually_ge_atTop (code l)))).exists
    exact hf (σ k) l hg hb ha
  obtain ⟨m,hm⟩ := aux
  let S := ((Set.finite_Iic m).preimage hi.injOn).toFinset
  refine ⟨S.filter (good π w K),fun _ h => (mem_filter.mp h).2,?_⟩
  filter_upwards [eventually_ge_atTop m] with k hk'
  intro z hz
  obtain ⟨l,hl,he,hz'⟩ := hm _ hk' _ hz
  exact ⟨l,mem_filter.mpr ⟨by simpa [S] using he,hl⟩,hz'⟩

lemma unique_line {p q : Line n} {k t : ℕ} (ht : k < t)
    (hk : value k p = value k q) (he : value t p = value t q) : p = q := by
  have hd : p.1 = q.1 := by
    funext j
    have h1 := congrFun hk j
    have h2 := congrFun he j
    unfold value at h1 h2
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show (t : ℤ) ≠ k by exact_mod_cast ht.ne'))
    linear_combination h1 - h2
  refine Prod.ext hd ?_
  funext j
  have h1 := congrFun hk j
  unfold value at h1
  rw [hd] at h1
  exact sub_left_inj.mp h1

lemma disjoint_lines (p q : Line n) :
    ∀ᶠ k in atTop, value k p = value k q → p = q := by
  by_cases h : ∃ t, value t p = value t q
  · obtain ⟨t,ht⟩ := h
    filter_upwards [eventually_gt_atTop t] with k hk
    exact unique_line hk ht
  exact Eventually.of_forall fun k hk => (h ⟨k,hk⟩).elim

lemma distinct (S : Finset (Line n)) : ∀ᶠ k in atTop, Set.InjOn (value k) (S : Set (Line n)) := by
  have h : ∀ᶠ k in atTop, ∀ p ∈ S, ∀ q ∈ S, value k p = value k q → p = q :=
    (S.eventually_all).mpr fun p _ => (S.eventually_all).mpr fun q _ => disjoint_lines p q
  exact h.mono fun _ hk p hp q hq => hk p hp q hq

lemma classify (hp : 0 < ‖π‖) (hq : ‖π‖ < 1) (hc : IsCompact K)
    (hk : ∀ p ∈ K, full p.1 ∧ full p.2) :
    ∃ S : Finset (Line n), (∀ l, l ∈ S ↔ persists π w K l) ∧
      (∀ l ∈ S, ∃ e : Equiv.Perm (Fin n), ∀ j, l.1 j = w (e j)) ∧
      ∀ᶠ k in atTop, Set.InjOn (value k) (S : Set (Line n)) ∧
        (∀ z, fits π w K k z → ∃ l ∈ S, z = value k l) ∧
        (IsOpen K → ∀ l ∈ S, fits π w K k (value k l)) := by
  obtain ⟨S,hS,h⟩ := cover (w := w) hp hq hc hk
  refine ⟨S,fun l => ⟨?_,?_⟩,fun l hl => (hS l hl).1,?_⟩
  · exact fun hl => (hS l hl).2.1
  · intro hl
    have hs : ∀ᶠ k in atTop, ∀ t ∈ S, value k l = value k t → l = t :=
      S.eventually_all.mpr fun t _ => disjoint_lines l t
    obtain ⟨m,hm⟩ := eventually_atTop.mp (h.and hs)
    obtain ⟨k,hk',he⟩ := hl m
    obtain ⟨hc',hs'⟩ := hm _ hk'
    obtain ⟨t,ht,hlt⟩ := hc' _ he
    exact (hs' t ht hlt).symm ▸ ht
  by_cases ho : IsOpen K
  · have back : ∀ᶠ k in atTop, ∀ l ∈ S, fits π w K k (value k l) :=
      S.eventually_all.mpr fun l hl => (hS _ hl).2.2 ho
    filter_upwards [distinct S,h,back] with k hi he hb
    exact ⟨hi,he,fun _ => hb⟩
  filter_upwards [distinct S,h] with k hi he
  exact ⟨hi,he,fun e => (ho e).elim⟩

end

lemma line_period (H : AddSubgroup (Wt n)) (l : Line n) :
    ∃ p : ℕ, 0 < p ∧ ∀ a : Wt n, ∀ᶠ k in atTop, ∀ t : ℕ, p ∣ t →
      (value (k+t) l - a ∈ H ↔ value k l - a ∈ H) := by
  by_cases h : ∃ p : ℕ, 0 < p ∧ (p : ℤ) • l.1 ∈ H
  · obtain ⟨p,hp,he⟩ := h
    refine ⟨p,hp,fun a => Eventually.of_forall ?_⟩
    rintro k t ⟨d,rfl⟩
    have eq : value (k+p*d) l - a = value k l - a - (d : ℤ) • (p : ℤ) • l.1 := by
      funext j
      change l.2 j - ((k+p*d : ℕ) : ℤ) * l.1 j - a j =
        l.2 j - k * l.1 j - a j - (d : ℤ) * (p * l.1 j)
      push_cast
      ring
    have hm := H.zsmul_mem he d
    rw [eq]
    exact ⟨fun hv => by simpa using H.add_mem hv hm,fun hv => H.sub_mem hv hm⟩
  refine ⟨1,one_pos,fun a => ?_⟩
  have hs : ∀ᶠ k in atTop, value k l - a ∉ H := by
    by_cases ex : ∃ b, value b l - a ∈ H
    · obtain ⟨b,hb⟩ := ex
      filter_upwards [eventually_gt_atTop b] with k hk
      intro he
      apply h
      refine ⟨k-b,by omega,?_⟩
      have eq : ((k-b : ℕ) : ℤ) • l.1 = (value b l - a) - (value k l - a) := by
        funext j
        change ((k-b : ℕ) : ℤ) * l.1 j = (l.2 j - b * l.1 j - a j) - (l.2 j - k * l.1 j - a j)
        rw [Int.natCast_sub hk.le]
        ring
      rw [eq]
      exact H.sub_mem hb he
    exact Eventually.of_forall fun k hk => ex ⟨k,hk⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  exact eventually_atTop.mpr ⟨N,fun k hk t _ => iff_of_false (hN _ (by omega)) (hN k hk)⟩

def count (π : F) (w : Wt n) (K : Set (Mat F n × Mat F n))
    (H : AddSubgroup (Wt n)) (a : Wt n) (k : ℕ) :=
  Set.ncard {z | fits π w K k z ∧ z - a ∈ H}

lemma periodic {π : F} {w : Wt n} {K : Set (Mat F n × Mat F n)} (S : Finset (Line n))
    (hf : ∀ᶠ k in atTop, Set.InjOn (value k) (S : Set (Line n)) ∧
      ∀ z, fits π w K k z ↔ ∃ l ∈ S, z = value k l) (H : AddSubgroup (Wt n)) :
    ∃ p : ℕ, 0 < p ∧ ∀ a : Wt n, ∃ N : ℕ, ∀ k ≥ N, count π w K H a (k+p) = count π w K H a k := by
  classical
  choose p hp ht using line_period H
  let P := ∏ l ∈ S, p l
  refine ⟨P,prod_pos (fun l _ => hp l),fun a => eventually_atTop.mp ?_⟩
  have h1 : ∀ᶠ k in atTop, count π w K H a k = (S.filter fun l => value k l - a ∈ H).card := by
    filter_upwards [hf] with k hk
    let T := S.filter fun l => value k l - a ∈ H
    have eq : {z | fits π w K k z ∧ z - a ∈ H} = (↑(T.image (value k)) : Set (Wt n)) := by
      ext z
      simp only [Set.mem_ofPred_eq,hk.2,T,mem_coe,mem_image,mem_filter]
      constructor
      · rintro ⟨⟨l,hl,rfl⟩,he⟩
        exact ⟨l,⟨hl,he⟩,rfl⟩
      rintro ⟨l,⟨hl,he⟩,rfl⟩
      exact ⟨⟨l,hl,rfl⟩,he⟩
    have inj : Set.InjOn (value k) (T : Set (Line n)) :=
      hk.1.mono fun _ h => (mem_filter.mp h).1
    rw [count,eq,Set.ncard_coe_finset,card_image_of_injOn inj]
  have h2 : ∀ᶠ k in atTop, ∀ l ∈ S, value (k+P) l - a ∈ H ↔ value k l - a ∈ H :=
    S.eventually_all.mpr fun l hl => (ht l a).mono fun k hk => hk P (dvd_prod_of_mem p hl)
  have h3 : Tendsto (fun k => k+P) atTop atTop := tendsto_atTop_mono
    (fun k => Nat.le_add_right k P) tendsto_id
  filter_upwards [h1,h2,h3.eventually h1] with k hk hh hk'
  rw [hk',hk,filter_congr hh]

theorem spectrum {π : F} {w : Wt n} {K : Set (Mat F n × Mat F n)}
    (hp : 0 < ‖π‖) (hq : ‖π‖ < 1) (hc : IsCompact K)
    (hk : ∀ p ∈ K, full p.1 ∧ full p.2) :
    ∃ S : Finset (Line n), (∀ l, l ∈ S ↔ persists π w K l) ∧
      (∀ l ∈ S, ∃ e : Equiv.Perm (Fin n), ∀ j, l.1 j = w (e j)) ∧
      (∃ N : ℕ, ∀ k ≥ N, Set.InjOn (value k) (S : Set (Line n)) ∧
        (∀ z, fits π w K k z → ∃ l ∈ S, z = value k l) ∧
        (IsOpen K → ∀ l ∈ S, fits π w K k (value k l))) ∧
      (IsOpen K → ∀ H : AddSubgroup (Wt n),
        ∃ p : ℕ, 0 < p ∧ ∀ a : Wt n, ∃ N : ℕ, ∀ k ≥ N,
          count π w K H a (k+p) = count π w K H a k) := by
  obtain ⟨S,hs,hd,he⟩ := classify (w := w) hp hq hc hk
  refine ⟨S,hs,hd,eventually_atTop.mp he,fun ho H => periodic S ?_ H⟩
  apply he.mono
  rintro k ⟨hi,hf,hb⟩
  refine ⟨hi,fun z => ⟨hf z,?_⟩⟩
  rintro ⟨l,hl,rfl⟩
  exact hb ho l hl

end CartanRays
end

theorem Conjectures.EdgePublic.HcCompactScalingRays : (by
  classical
  exact
    ∀ {F : Type*} [NontriviallyNormedField F] {n : ℕ} {π : F} {w : Fin n → ℤ}
      {K : Set ((Fin n → Fin n → F) × (Fin n → Fin n → F))},
      0 < ‖π‖ → ‖π‖ < 1 → IsCompact K →
      (∀ p ∈ K, (∃ e : Equiv.Perm (Fin n), ∀ j, p.1 (e j) j ≠ 0) ∧
        (∃ e : Equiv.Perm (Fin n), ∀ j, p.2 (e j) j ≠ 0)) →
      let value := fun k : ℕ => fun l : (Fin n → ℤ) × (Fin n → ℤ) =>
        fun j => l.2 j - (k : ℤ) * l.1 j
      let fits := fun (k : ℕ) (z : Fin n → ℤ) =>
        ∃ X Y, (X,Y) ∈ K ∧ ∀ i j, X i j * π ^ ((k : ℤ) * w i + z j) = Y i j
      let count := fun (H : AddSubgroup (Fin n → ℤ)) (a : Fin n → ℤ) (k : ℕ) =>
        Set.ncard {z | fits k z ∧ z - a ∈ H}
      ∃ S : Finset ((Fin n → ℤ) × (Fin n → ℤ)),
        (∀ l, l ∈ S ↔ ∀ m, ∃ k ≥ m, fits k (value k l)) ∧
        (∀ l ∈ S, ∃ e : Equiv.Perm (Fin n), ∀ j, l.1 j = w (e j)) ∧
        (∃ N : ℕ, ∀ k ≥ N, Set.InjOn (value k) (S : Set ((Fin n → ℤ) × (Fin n → ℤ))) ∧
          (∀ z, fits k z → ∃ l ∈ S, z = value k l) ∧
          (IsOpen K → ∀ l ∈ S, fits k (value k l))) ∧
        (IsOpen K → ∀ H : AddSubgroup (Fin n → ℤ),
          ∃ p : ℕ, 0 < p ∧ ∀ a : Fin n → ℤ, ∃ N : ℕ, ∀ k ≥ N,
            count H a (k+p) = count H a k)) := by
  intro F _ n π w K hp hq hc hk
  exact CartanRays.spectrum (w := w) hp hq hc hk
