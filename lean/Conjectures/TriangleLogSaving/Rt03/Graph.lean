import Conjectures.TriangleLogSaving.Rt03.GraphPos

open Finset
open RQTenData (pick pick_mono stamp denied10)
open scoped Classical
namespace RTThree

/-- Each of these masks is an obstruction to realizing all its rows
    simultaneously under one permutation. -/
def rejects : List ℕ :=
  [55, 125, 333, 1095, 1099, 1107, 2101, 2380, 2388, 3161, 3331, 4149, 4393, 4425, 6157, 6172,
  6201, 6232, 6245, 6480, 7193, 8263, 8455, 8459, 8465, 8515, 8518, 8521, 8528, 10247, 10261,
  10309, 10310, 10324, 10329, 10508, 11273, 12303, 12313, 12325, 12361, 12553, 14449, 14600,
  16785, 17859, 18469, 18501, 18581, 18640, 18817, 19469, 19481, 19491, 19497, 19504, 19616,
  20561, 20581, 20901, 20929, 21571, 22593, 22624, 22660, 22664, 22672, 22852, 22912, 24963,
  26629, 26644, 26776, 27684, 27944, 32828, 33038, 34839, 34883, 34900, 34928, 35075, 35081,
  35092, 35096, 35110, 35112, 35152, 35851, 35869, 35936, 36903, 38939, 38961, 39238, 39240,
  39264, 40974, 41065, 41257, 41320, 43019, 43021, 43028, 43048, 43081, 43088, 43272, 45097,
  47113, 47128, 49414, 49537, 51205, 51219, 51220, 51236, 51468, 51472, 55427, 59396, 65613,
  65621, 65625, 65733, 65865, 65866, 65868, 66881, 66888, 67653, 67657, 67665, 67668, 67688,
  67854, 67912, 67940, 68621, 68944, 69701, 69705, 69713, 69914, 70723, 70976, 71700, 71717,
  71745, 73735, 73798, 73801, 73876, 73987, 74116, 75781, 75796, 75800, 75812, 75848, 75908,
  76040, 76096, 77833, 81973, 82001, 82187, 83973, 84112, 84228, 85024, 86036, 86065, 86081,
  88089, 92172, 98341, 98372, 98565, 98570, 100357, 100372, 100440, 102420, 106629, 106668,
  108552, 108800, 114709, 114952, 114961, 115008, 122937]

private def core : Finset ℕ :=
  {53, 332, 1091, 2132, 2384, 3081, 4133, 4145, 6168, 6464, 8199, 8262, 8265, 8451, 10245,
  10260, 10320, 10504, 12297, 16769, 18437, 18576, 19488, 20545, 22656, 26628, 33030, 33033,
  34819, 34836, 34896, 34912, 35080, 35088, 41000, 43016, 51204, 65605, 65609, 65617, 65802,
  65864, 66880, 67656, 69652, 69697, 73860, 75784, 76032, 81937, 98309, 114944}

private def u : ℕ := 67589
private def v : ℕ := 67604
private def w : ℕ := 67620
private def selection : Finset ℕ := insert u core
private def demand : Finset ℕ := insert v (insert w selection)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem rejects_nonempty : ∀ m ∈ rejects, (pick m).Nonempty := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem in_list : ∀ k ∈ demand, k ∈ denied10 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem distinct_keys : ∀ k ∈ selection, stamp (pick k) = k := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem count_selection : selection.card = 53 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem outside : v ∉ selection ∧ w ∉ selection := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem triple : ∃ r ∈ rejects, r &&& (u ||| v ||| w) = r := by decide +kernel

/-- For each pair, a short index points into the list of obstructions. -/
private def numbering : List ℕ :=
  [53, 332, 1091, 2132, 2384, 3081, 4133, 4145, 6168, 6464, 8199, 8262, 8265, 8451, 10245,
  10260, 10320, 10504, 12297, 16769, 18437, 18576, 19488, 20545, 22656, 26628, 33030, 33033,
  34819, 34836, 34896, 34912, 35080, 35088, 41000, 43016, 51204, 65605, 65609, 65617, 65802,
  65864, 66880, 67656, 69652, 69697, 73860, 75784, 76032, 81937, 98309, 114944, 67589, 67604,
  67620]

private def refIndex (x y : ℕ) :=
  (0x74537100b2bebb6b9aadab88bfbdb3a57db1a96bbd76bdbf575351bd6f7844adaa767170296b1c4746991b1a16bf54acb0525708807fa4b0b4b4b200bc9b66b88cb77980024c7a79b17166b05352824fb4b4b2b246408c2e307170a3231e1e9b16791595820e0bb08a084f0302b006a7a7bebc00189d9839ab7b807ba6a57b7a719dc0765250847172bd6f1e423937a8a72c2618841e1e187b159513aeac0b34842f0502a49e9c9bbb9b1800a19a949288a288a1181b1f786b56bb6ba21c535152bba9443eaaa8463229a11c9c9b991b1a16a22b1827241c080a07069e9c9b6b669da100a0280f9f8188a122831f78ba68546b686a67655223af4128aa484632a3a19d9c9b1783201d2b9d100e241c210407069e989b9ab8989aa0007c989f9a7f9a7a797c78a0b953239e21671d9a9aa0407c3847469aa32321989b167996959a0f0b27240821037f98127a82ad8c3994287c007a83800d0d8e8d8c2f2828130d94844f4e0d8c1f3ead3e312f3c280d841e1f1928151594118e8c83137a90020b929292abb7ab920f987a000f917f8f7a797a730f4b530f4f4f924db2b74740393740922c260f21921e16269695080f0b0b0e0885037f0b86857988797b889f9f830f0081887e7b8379b19f68548886b64f4e52079f413e86312f3228889d211f178320158811100e838885040701890880bf8080a2819a80918100817e807d80a96b6457815a57080a7db1a24480aa312f800d811c081f191b1a03911180807d8b08807f7a070702bd027b88887f0d7f8881007e7b7d02076b6454885654074e7d4c07410d8131027d0d881c0702171b1a0288110c027d8807047f01878787b34ca6a1a19a0d8f7e7e7e007b7d024c6bb354b356544c51b34c23410daaa887a617a11c231617171a167e8f0c0c0a7e07047e00067a7aa57aa518227a8e7a7b807b7b007b7a2f2262575250844f4e7b7a1e313937312f2c2618841e1e187b151513118e0b09847a05027a7979797d797b1b83798d79837d7d7d7b00792f69625252837b4f4e7d021f3e8d36312f7d281b221e1f179715150d117b79837b79040201827a82b1b17a1f1f7c8c7a798002027a79002f1f620802824f4f4e02b11f2f8c2e2f2f7c28021e1e1f15791515820e0b8c79087a03027a747371a971717878782f73b1a9074c2f2f2f0078685375744f7371526f78402f747371320e23214746161f201d430f062e33084f0307066867666b669d6bbaa0280f9f6b6b6b22691f780068546b686a67655223784128684846326d6b6a67661769201d2b6e100e241c21040706684b66bdb0c05668b9284b686464b3626262686800545668504b65634c68412868482e636c56504b66176261612b682627241c2104644b535353765376bb545313535457545457520853545400545057535152534742133776532c18541c53181818081613545d06525708050706565352bd52526b6b230d0f888188b3525202756b56540056545351524c23410d56545232296b1c2323171b07165f540c0c525407040706b14f82bf8250a2689e944f865a5656508382746868505600504f4e5255743f3e5a312e32285650211f19622015601150125a504f4e07064f4f4f574f841c6a21844fb6575454847b4f4f6a50575450004f4e520821313937312f2c111c6a211e182220151311500609574f050706b5b5b453b4715367674f924f08074c4f4f4f73674b53534f4f004d525347402f3773712c0e2321671e161e201d080f060659084f030706b04db451b47251651d4e4d4e0a4e514e4e4e71656551514e4e4d0051511d773e3572713265174e1d1d514e151d4e5c5d5b584e4d4e0200525252bdb2bd52529a0db2527d7db37b7d02525263525252525251004c23320d362c52702952181823171b02160d520c0c52520204024b5553516fb26fbb239a8cb707b14c4c7a02b16f234c534c550853514c006f406f5553516f162308531616021a165e0f005b0a0808034c009e474678461ea9afa01f479fa207231e1f1f78786847237421471d236f00401f494746320e23214746161f201d430f06272408210307064040404440424441403e4041444141313e2f40414142413f314077324040003e38424032412b3140403228201d4441422e4113313d0706122f2fad8c393e287cad393e800d0d398d8c2f2828130d3e392f3e0d6f1f3e003e312f3c280d391e1f192815153e11393a3e132f3d020baa372eaa2e37aaaa383e3786aa81aa37362e74686837565a373735365549383e00372e32244a37372e0a24201d3f37372e363737350706a8a8307630a8a848473140313131a831312f7348487654313173722c534742313700302c264831471e1822201d134142063431310507062ea7a77171a74646462f922f2f02872f2f2f71462e53522e2f7171525146402f2e3000320e231e1e46161f151d2f0e062e33082f0302062e2c3270702c32329a3c2c32807da62c7d7c3232632c32322c2c32706f32323c322c32002932181832451b1516322c2c3b322c082d022c0e0e0e29a32629a3a32826280d0d172628280e6d6c182928110e6529160e412824260e290029110e0e172815250d262627240d0e04020b2323236b2318a1a1230d0f888188a1181b02236b56546b561c23175223232b0d4a48233229001c2323171b07162b2b0c0c241c0704070621211e1c1e841c9d2184219d1c1c1c84221e216a501c1c506a214e180821313937311e18111c00211e1822201513112a06091c210507069c9c1e471e1e9c9c981e92210807231e1e1e47674b53232121671d185347401e37471e180e2321001e161e201d080f06061e08210307069b1e9b469b1e9b9b9b1f1e1f1f02161e1f1f46666618231f1e1e1d231646401f2e1e46320e231e1e00161f151d1f0e062724081e03020616161699161899171619161719171718171516171718171918165117161632190a181645171718161600171516191718160a18081902001f1e1f1b797b1b83792826831b1b177b97791f6962181b62221e4e1b021f282824221f1b281b221e1f170015150d11262724181e0402012020151a15151a20961596201a1a1a151515202061080720202015021a202015202015151507202015151500151a0f0015030820031a001d1d1d169595161d951595150302161515151d1d61161615151d1d16161d1d151d1d1d162516151d1d16151500150e00271d0815030200890882bf8213a22b9a94088891887e130d82432b2b135f6013084e0d5e43443e3f132f320d2b13081f190d1a15001113120d13080a07060f0f0e540eae2b9d0f110f1111118f11110e0f6e68545411110f5c520f0f411137410e2c262b110f0e17110f0e1100100614110f040706060606ac0bac18100b8e0b10800c0c8e7b0b0610265d0c5050065d0c000642393742062c260c2a0606182600001310000b10130605010b930693b0b00b270e278c0b0e80020c0b798c2e0e27060c1206065b0c5b272e3a2e062e3b270c0606271627152712060b000e060603020b8a8a8a528a34242424830e837d7d0a09837933242452525a095958520a24413e363433322424091e240a24031d0d14100e0009090402060808085708841c1c081308888b887e847b08081c1c57545057084e52080813133731082c0d1c1c0808181808081311130609000805070685857a084f2f0821217a85850807077a797a4f212108074f4f4f4d020821312f37312f080e0721211e081e2015080f06060908000307060303038003050a040390030480040405040303040405044e05034e0403033d3d3505032d0404050303190403030a0405030405030002000707027f020207077f027f077f7f7e020202070764070707070702024c07070207070202020707070202021a0207070102020707020001060606a4b0a40606980b0b017a01007a017a06064b0606060606004b0006060b0606062c0b060606060001000006060b0b060606000100 >>>
    (8 * (55 * numbering.idxOf x + numbering.idxOf y))) % 256

private def key (i : ℕ) := rejects.getD i 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem key_mem : ∀ i ∈ range 193, key i ∈ rejects := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem check_table : ∀ k ∈ core, ∀ l ∈ demand, k ≠ l →
    refIndex k l < 193 ∧ key (refIndex k l) &&& (k ||| l) = key (refIndex k l) := by
  decide +kernel

private theorem edges : ∀ k ∈ core, ∀ l ∈ demand,
    k ≠ l → ∃ r ∈ rejects, r &&& (k ||| l) = r := by
  intro k hk l hl he
  obtain ⟨hr,hh⟩ := check_table k hk l hl he
  exact ⟨_,key_mem _ (mem_range.mpr hr),hh⟩

private def Rows (g : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ x ∈ pick m, ∃ J, Hit g J ∧ x ∈ J

private theorem to_rows {g : ℕ → ℕ} {m : ℕ} (h : Hit g (pick m)) : Rows g m :=
  fun _ hx => ⟨_, h, hx⟩

private theorem join_rows {g : ℕ → ℕ} {m n : ℕ} (a : Rows g m) (b : Rows g n) :
    Rows g (m ||| n) := by
  intro x hx
  obtain ⟨hc,hb⟩ := mem_filter.mp hx
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hm | hn
  · exact a x (mem_filter.mpr ⟨hc,hm⟩)
  exact b x (mem_filter.mpr ⟨hc,hn⟩)

private theorem excluded
    (no : ∀ m ∈ rejects, ∀ g, (∀ x ∈ pick m, ∃ J, Hit g J ∧ x ∈ J) → False)
    {g : ℕ → ℕ} {k : ℕ} (bad : ∃ r ∈ rejects, r &&& k = r) (h : Rows g k) : False := by
  obtain ⟨r,hr,hh⟩ := bad
  exact no r hr g (fun x hx => h x (pick_mono hh hx))

private theorem sub : selection ⊆ demand :=
  fun _ h => mem_insert_of_mem (mem_insert_of_mem h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
/-- Any 53-slot cover would assign the 53 members of the selection
    bijectively to all its slots. The two other targets can then only
    use the slot assigned to u, but the resulting triple is impossible. -/
theorem negative {W : Finset (Finset ℕ)}
    (hw : ∀ k ∈ denied10, pick k ∈ W)
    (no : ∀ m ∈ rejects, ∀ g, (∀ x ∈ pick m, ∃ J, Hit g J ∧ x ∈ J) → False) :
    ¬ Cover W 53 ∧ Pack W 53 := by
  have disj : ∀ k ∈ core, ∀ l ∈ demand, ∀ g,
      Hit g (pick k) → Hit g (pick l) → k = l := by
    intro k hk l hl g h1 h2
    by_contra hn
    exact excluded no (edges k hk l hl hn) (join_rows (to_rows h1) (to_rows h2))
  have single : ∀ k ∈ selection, ∀ l ∈ selection, ∀ g,
      Hit g (pick k) → Hit g (pick l) → k = l := by
    intro k hk l hl g h1 h2
    rcases mem_insert.mp hk with rfl | hc
    · rcases mem_insert.mp hl with rfl | hd
      · rfl
      exact (disj l hd _ (sub hk) g h2 h1).symm
    exact disj k hc l (sub hl) g h1 h2
  constructor
  · rintro ⟨G,hG⟩
    have choose_slot : ∀ k : ℕ, ∃ j : ℕ, k ∈ selection →
        j ∈ range 53 ∧ Hit (G j) (pick k) := by
      intro k
      by_cases hk : k ∈ selection
      · obtain ⟨j,hj,h⟩ := hG _ (hw _ (in_list k (sub hk)))
        exact ⟨j,fun _ => ⟨hj,h⟩⟩
      exact ⟨0,fun h => (hk h).elim⟩
    obtain ⟨f,hf⟩ := Classical.skolem.mp choose_slot
    have inj : Set.InjOn f (↑selection : Set ℕ) := by
      intro k hk l hl h
      exact single k hk l hl (G (f l)) (h ▸ (hf k hk).2) (hf l hl).2
    have onto : selection.image f = range 53 := by
      apply eq_of_subset_of_card_le
      · intro j hj
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        exact (hf k hk).1
      rw [card_image_iff.mpr inj, count_selection, card_range]
    have extra : ∀ k ∈ demand, k ∉ selection → Hit (G (f u)) (pick k) := by
      intro k hk hn
      obtain ⟨j,hj,h⟩ := hG _ (hw _ (in_list k hk))
      rw [← onto] at hj
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      rcases mem_insert.mp hl with rfl | hc
      · exact h
      exact (hn (disj l hc k hk _ (hf l hl).2 h ▸ hl)).elim
    have hu := (hf u (mem_insert_self _ _)).2
    have hv := extra v (mem_insert_self _ _) outside.1
    have hw' := extra w (mem_insert_of_mem (mem_insert_self _ _)) outside.2
    exact excluded no triple (join_rows (join_rows (to_rows hu) (to_rows hv)) (to_rows hw'))
  refine ⟨selection.image pick, mem_powerset.mpr ?_, ?_, ?_⟩
  · intro J hJ
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hJ
    exact hw _ (in_list k (sub hk))
  · rw [← count_selection]
    apply card_image_iff.mpr
    intro k hk l hl h
    exact (distinct_keys k hk).symm.trans ((congrArg stamp h).trans (distinct_keys l hl))
  intro g
  apply card_le_one.mpr
  intro J hJ K hK
  obtain ⟨hj,h1⟩ := mem_filter.mp hJ
  obtain ⟨hk,h2⟩ := mem_filter.mp hK
  obtain ⟨k,hk',rfl⟩ := mem_image.mp hj
  obtain ⟨l,hl',rfl⟩ := mem_image.mp hk
  exact congrArg pick (single k hk' l hl' g h1 h2)

end RTThree
