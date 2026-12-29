import Mathlib

open Polynomial

noncomputable def P122 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P122 l

def N122 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N122 l n

noncomputable def M122 : Polynomial ℤ := P122 [-1, 57, 1653, -30856, -455126, 5006386, 50063860, -386206920, -2944827765, 17341763505, 107518933731, -508271323092, -2668424446233, 10468434365991, 47855699958816, -159518999862720, -648045936942300, 1867897112363100, 6848956078664700, -17302625882942400, -57963796707857040, 129728497393775280, 400978991944396320, -801957983888792640, -2305629203680278840, 4150132566624501912, 11173433833219812840, -18208558839321176480, -46171702771135840360, 68461490315822108120, 164307576757973059488, -222610265284995758016, -507829667681396572974, 630939890149613923998, 1373222113855042069878, -1569396701548619508432, -3269576461559623975900, 3446310324346630677300, 6892620648693261354600, -6715886785906254653200, -12928082062869540207410, 11666805764052999699370, 21666924990384142298830, -18139751154740212157160, -32569098664192653645810, 25331521183260952835630, 44054819449149483192400, -31869443856831541032800, -53779686508403225492850, 36218972546475641658450, 59399114976220052319858, -37270032926255719102656, -59488706401523551644624, 34795281102777926433648, 54125992826543441119008, -29523268814478240610368, -44812104450547329497880, 22799140860804781674360, 33805622655676055586120, -16043346345066602651040, -23262852200346573844008, 10296672285399303176856, 14614631630889333541344, -6031435276240042413888, -8387464681021308981813, 3225947954238964993005, 4399019937598588626825, -1575768335856210851400, -2108748802395811580550, 702916267465270526850, 923832808668641263860, -286258053390283208520, -369749985629115811005, 106366434222074411385, 135114119146959387435, -36030431772522503316, -45038039715653129145, 11113282527239083815, 13677886187371180080, -3116480397122547360, -3778732481511088674, 793067310934426018, 947812152092362802, -182710776306961504, -215337700647490344, 38000770702498296, 44186942677323600, -7110542499799200, -8160963550905900, 1192050855750300, 1350990969850340, -178152655364880, -199453516332420, 23591276125340, 26100986351440, -2747472247520, -3005047770725, 278818865325, 301579589025, -24370067800, -26075972546, 1807245622, 1913554188, -111469176, -116828271, 5563251, 5773185, -215820, -221815, 6105, 6216, -112, -113, 1, 1]

noncomputable def H122 : Polynomial ℤ := P122 [-90695141633796115782192075619565, 5169623073126378599584948310315205, -146041851815820195438274789766404527, 2726114567228643648181129408972884504, -37824839620297430618513170549498776350, 416073235823271736803644876044486539850, -3779331892061384942633107624070752319772, 29154846024473540986026830242831517895384, -194973032788666805344054427248935800063313, 1148174526422148964803876071577066378150621, -6027916263716282065220349375779597618202585, 28495604155749697035587106140049006922412220, -122293634501759116444394663851043675886657573, 479767335353054995281855988954094420786118171, -1730589316809234090123837674441554501105841760, 5768631056030780300412792248138515003686139200, -17846702329595226554402076017678535777622738860, 51440494950009770656805983815661661947265541420, -138603555837526326491949456392199426138545698740, 350156351589540193242819679306609076560536502080, -831621335025157958951696738353196989396921266000, 1861247749818210670034749842980964690555014262000, -3934000925752127098027993986300672420298157558880, 7868001851504254196055987972601344840596315117760, -14916420176810148580022810531390066301088511760600, 26849556318258267444041058956502119341959321169080, -45954048313942034663839504752474701371188710760504, 74888078733831463896627341078106920753048269387488, -116343979461488167125117476317773577037036406390856, 172510038511861765047587982126353924572157430165752, -244389221225137500484082974679000252119051095699680, 331107977143734678075209191500580986741940194173760, -429405657858280910628786920227319445466348767377814, 533503999157258101084250416040002947397584832196678, -635497410760851561585651230871170702931091496970690, 726282755155258927526458549567052231921247425109360, -796893578573131323258197575219426329423334655599276, 839968907144651935326208254961016941824595988334372, -851021129607081566054184679368353397502230848303544, 829200075001771782309205585025575105258583903475248, -777375070314161045914880235961560609764746237691210, 701533600039608748752452895867749818568185629135970, -609666104796326650701536445218262737496589261038410, 510418134248087428494309582043196710462260776683320, -411814631041070538898817958239603479476991538144010, 320300268587499308032413967519691595148771196334230, -240225201440624481024310475639493353740021212980720, 173779932957047496911203322803037745258738749815840, -121283911542939398885943985706618733085336747694730, 81681001651367350270125541394253432486043115794410, -53092651073388777675581601905902541390463268849782, 33313035967616487953306103156644731852839698101824, -20180012172690757125560427874095078265914968264592, 11803403346290820205516476681074479740440830494384, -6666737075219815116078750717692110954297340127072, 3636402041028990063315682209650242338707640069312, -1915604646613485836925225449990067560698473256248, 974605872838440162646167334205472969478170604056, -478901161653371459231306362300972572409059851352, 227275127564311878957230138041139525889045353184, -104167766800309611188730480069216835574700808968, 46107044321448516427798737079817287877326587576, -19707043137393317505430105281722935258862951328, 8133065421781369129225122814679306614768837056, -3240518253991014262425634918594374324947289873, 1246353174611928562471398045613220894210496105, -462661405727155299705291674311362648313252395, 165729458767936226760104480350338859097284440, -57274151191860313659742001119369575248406030, 19091383730620104553247333706456525082802010, -6136516199127890749258066527673401167539740, 1901455723673430936389823431110067967406680, -567795806374705071283074262470738283900665, 163338519642038445163624102902541150163205, -45249184495429569268300553057905169474865, 12066449198781218471546814148774711859964, -3095996833897812634147116988381488717381, 763947270702057662971366529600627086107, -181192621897282907243137489183948481424, 41284394862672054814892086143178135008, -9030961376209511990777121846302232954, 1895386955500761775842111992433801978, -381388838606860601231686758776713654, 73520739972406862888036001691896608, -13566327018717933033998969218784264, 2394057709185517594235112215079576, -403649264920814012760566764737264, 64955054125188461823539479383008, -9964695803295957251966525245116, 1455517364526375778377132900972, -202155189517552184818763704300, 26657827189127760635441367600, -3332228398640971047651124020, 394134541774738511012498540, -44025666900369601808438000, 4634280726354694927204000, -458600696878864328589185, 42550580122781226363945, -3690611541260214435315, 298231235657391065480, -22367342674426180250, 1550211868524586750, -98788011220648932, 5754641430329064, -304331999255235, 14491999964535, -615226387347, 22999117284, -745342763, 20514021, -466200, 8400, -113, 1]

theorem F122 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P122 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P122, ih]

theorem C122 : ∀ (l : List ℤ) (n : ℕ), (P122 l).coeff n = N122 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P122, N122]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P122, N122]
    | succ n =>
      show (C a + X * P122 l).coeff (n + 1) = N122 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D122 : ∀ l : List ℤ, (P122 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P122]
  | cons a l ih =>
    cases l with
    | nil => simp [P122]
    | cons b l =>
      show (C a + X * P122 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E122 : ∀ l : List ℤ, eval 2 (P122 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P122]
  | cons a l ih => simp [P122, ih]

theorem HC122_0 : M122.coeff 0 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 0 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_1 : M122.coeff 1 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 1 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_2 : M122.coeff 2 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 2 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_3 : M122.coeff 3 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 3 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_4 : M122.coeff 4 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 4 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_5 : M122.coeff 5 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 5 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_6 : M122.coeff 6 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 6 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_7 : M122.coeff 7 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 7 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_8 : M122.coeff 8 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 8 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_9 : M122.coeff 9 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 9 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_10 : M122.coeff 10 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 10 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_11 : M122.coeff 11 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 11 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_12 : M122.coeff 12 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 12 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_13 : M122.coeff 13 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 13 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_14 : M122.coeff 14 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 14 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_15 : M122.coeff 15 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 15 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_16 : M122.coeff 16 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 16 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_17 : M122.coeff 17 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 17 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_18 : M122.coeff 18 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 18 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_19 : M122.coeff 19 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 19 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_20 : M122.coeff 20 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 20 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_21 : M122.coeff 21 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 21 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_22 : M122.coeff 22 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 22 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_23 : M122.coeff 23 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 23 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_24 : M122.coeff 24 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 24 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_25 : M122.coeff 25 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 25 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_26 : M122.coeff 26 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 26 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_27 : M122.coeff 27 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 27 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_28 : M122.coeff 28 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 28 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_29 : M122.coeff 29 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 29 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_30 : M122.coeff 30 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 30 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_31 : M122.coeff 31 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 31 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_32 : M122.coeff 32 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 32 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_33 : M122.coeff 33 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 33 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_34 : M122.coeff 34 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 34 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_35 : M122.coeff 35 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 35 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_36 : M122.coeff 36 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 36 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_37 : M122.coeff 37 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 37 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_38 : M122.coeff 38 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 38 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_39 : M122.coeff 39 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 39 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_40 : M122.coeff 40 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 40 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_41 : M122.coeff 41 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 41 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_42 : M122.coeff 42 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 42 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_43 : M122.coeff 43 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 43 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_44 : M122.coeff 44 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 44 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_45 : M122.coeff 45 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 45 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_46 : M122.coeff 46 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 46 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_47 : M122.coeff 47 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 47 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_48 : M122.coeff 48 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 48 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_49 : M122.coeff 49 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 49 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_50 : M122.coeff 50 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 50 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_51 : M122.coeff 51 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 51 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_52 : M122.coeff 52 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 52 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_53 : M122.coeff 53 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 53 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_54 : M122.coeff 54 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 54 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_55 : M122.coeff 55 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 55 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_56 : M122.coeff 56 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 56 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_57 : M122.coeff 57 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 57 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_58 : M122.coeff 58 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 58 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_59 : M122.coeff 59 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 59 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_60 : M122.coeff 60 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 60 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_61 : M122.coeff 61 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 61 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_62 : M122.coeff 62 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 62 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_63 : M122.coeff 63 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 63 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_64 : M122.coeff 64 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 64 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_65 : M122.coeff 65 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 65 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_66 : M122.coeff 66 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 66 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_67 : M122.coeff 67 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 67 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_68 : M122.coeff 68 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 68 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_69 : M122.coeff 69 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 69 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_70 : M122.coeff 70 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 70 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_71 : M122.coeff 71 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 71 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_72 : M122.coeff 72 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 72 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_73 : M122.coeff 73 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 73 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_74 : M122.coeff 74 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 74 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_75 : M122.coeff 75 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 75 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_76 : M122.coeff 76 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 76 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_77 : M122.coeff 77 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 77 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_78 : M122.coeff 78 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 78 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_79 : M122.coeff 79 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 79 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_80 : M122.coeff 80 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 80 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_81 : M122.coeff 81 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 81 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_82 : M122.coeff 82 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 82 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_83 : M122.coeff 83 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 83 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_84 : M122.coeff 84 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 84 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_85 : M122.coeff 85 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 85 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_86 : M122.coeff 86 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 86 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_87 : M122.coeff 87 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 87 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_88 : M122.coeff 88 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 88 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_89 : M122.coeff 89 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 89 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_90 : M122.coeff 90 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 90 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_91 : M122.coeff 91 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 91 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_92 : M122.coeff 92 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 92 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_93 : M122.coeff 93 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 93 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_94 : M122.coeff 94 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 94 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_95 : M122.coeff 95 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 95 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_96 : M122.coeff 96 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 96 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_97 : M122.coeff 97 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 97 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_98 : M122.coeff 98 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 98 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_99 : M122.coeff 99 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 99 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_100 : M122.coeff 100 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 100 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_101 : M122.coeff 101 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 101 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_102 : M122.coeff 102 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 102 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_103 : M122.coeff 103 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 103 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_104 : M122.coeff 104 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 104 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_105 : M122.coeff 105 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 105 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_106 : M122.coeff 106 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 106 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_107 : M122.coeff 107 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 107 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_108 : M122.coeff 108 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 108 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_109 : M122.coeff 109 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 109 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_110 : M122.coeff 110 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 110 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_111 : M122.coeff 111 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 111 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_112 : M122.coeff 112 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 112 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_113 : M122.coeff 113 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 113 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HC122_114 : M122.coeff 114 = ((X - C (2 : ℤ)) ^ 114 + C 229 * H122).coeff 114 := by
  simp only [M122, H122, C122, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N122, Nat.choose_eq_factorial_div_factorial]

theorem HD1_122 : M122.natDegree ≤ 114 := by
  have hh := D122 [-1, 57, 1653, -30856, -455126, 5006386, 50063860, -386206920, -2944827765, 17341763505, 107518933731, -508271323092, -2668424446233, 10468434365991, 47855699958816, -159518999862720, -648045936942300, 1867897112363100, 6848956078664700, -17302625882942400, -57963796707857040, 129728497393775280, 400978991944396320, -801957983888792640, -2305629203680278840, 4150132566624501912, 11173433833219812840, -18208558839321176480, -46171702771135840360, 68461490315822108120, 164307576757973059488, -222610265284995758016, -507829667681396572974, 630939890149613923998, 1373222113855042069878, -1569396701548619508432, -3269576461559623975900, 3446310324346630677300, 6892620648693261354600, -6715886785906254653200, -12928082062869540207410, 11666805764052999699370, 21666924990384142298830, -18139751154740212157160, -32569098664192653645810, 25331521183260952835630, 44054819449149483192400, -31869443856831541032800, -53779686508403225492850, 36218972546475641658450, 59399114976220052319858, -37270032926255719102656, -59488706401523551644624, 34795281102777926433648, 54125992826543441119008, -29523268814478240610368, -44812104450547329497880, 22799140860804781674360, 33805622655676055586120, -16043346345066602651040, -23262852200346573844008, 10296672285399303176856, 14614631630889333541344, -6031435276240042413888, -8387464681021308981813, 3225947954238964993005, 4399019937598588626825, -1575768335856210851400, -2108748802395811580550, 702916267465270526850, 923832808668641263860, -286258053390283208520, -369749985629115811005, 106366434222074411385, 135114119146959387435, -36030431772522503316, -45038039715653129145, 11113282527239083815, 13677886187371180080, -3116480397122547360, -3778732481511088674, 793067310934426018, 947812152092362802, -182710776306961504, -215337700647490344, 38000770702498296, 44186942677323600, -7110542499799200, -8160963550905900, 1192050855750300, 1350990969850340, -178152655364880, -199453516332420, 23591276125340, 26100986351440, -2747472247520, -3005047770725, 278818865325, 301579589025, -24370067800, -26075972546, 1807245622, 1913554188, -111469176, -116828271, 5563251, 5773185, -215820, -221815, 6105, 6216, -112, -113, 1, 1]
  simpa [M122] using hh

theorem HDH122 : H122.natDegree ≤ 113 := by
  have hh := D122 [-90695141633796115782192075619565, 5169623073126378599584948310315205, -146041851815820195438274789766404527, 2726114567228643648181129408972884504, -37824839620297430618513170549498776350, 416073235823271736803644876044486539850, -3779331892061384942633107624070752319772, 29154846024473540986026830242831517895384, -194973032788666805344054427248935800063313, 1148174526422148964803876071577066378150621, -6027916263716282065220349375779597618202585, 28495604155749697035587106140049006922412220, -122293634501759116444394663851043675886657573, 479767335353054995281855988954094420786118171, -1730589316809234090123837674441554501105841760, 5768631056030780300412792248138515003686139200, -17846702329595226554402076017678535777622738860, 51440494950009770656805983815661661947265541420, -138603555837526326491949456392199426138545698740, 350156351589540193242819679306609076560536502080, -831621335025157958951696738353196989396921266000, 1861247749818210670034749842980964690555014262000, -3934000925752127098027993986300672420298157558880, 7868001851504254196055987972601344840596315117760, -14916420176810148580022810531390066301088511760600, 26849556318258267444041058956502119341959321169080, -45954048313942034663839504752474701371188710760504, 74888078733831463896627341078106920753048269387488, -116343979461488167125117476317773577037036406390856, 172510038511861765047587982126353924572157430165752, -244389221225137500484082974679000252119051095699680, 331107977143734678075209191500580986741940194173760, -429405657858280910628786920227319445466348767377814, 533503999157258101084250416040002947397584832196678, -635497410760851561585651230871170702931091496970690, 726282755155258927526458549567052231921247425109360, -796893578573131323258197575219426329423334655599276, 839968907144651935326208254961016941824595988334372, -851021129607081566054184679368353397502230848303544, 829200075001771782309205585025575105258583903475248, -777375070314161045914880235961560609764746237691210, 701533600039608748752452895867749818568185629135970, -609666104796326650701536445218262737496589261038410, 510418134248087428494309582043196710462260776683320, -411814631041070538898817958239603479476991538144010, 320300268587499308032413967519691595148771196334230, -240225201440624481024310475639493353740021212980720, 173779932957047496911203322803037745258738749815840, -121283911542939398885943985706618733085336747694730, 81681001651367350270125541394253432486043115794410, -53092651073388777675581601905902541390463268849782, 33313035967616487953306103156644731852839698101824, -20180012172690757125560427874095078265914968264592, 11803403346290820205516476681074479740440830494384, -6666737075219815116078750717692110954297340127072, 3636402041028990063315682209650242338707640069312, -1915604646613485836925225449990067560698473256248, 974605872838440162646167334205472969478170604056, -478901161653371459231306362300972572409059851352, 227275127564311878957230138041139525889045353184, -104167766800309611188730480069216835574700808968, 46107044321448516427798737079817287877326587576, -19707043137393317505430105281722935258862951328, 8133065421781369129225122814679306614768837056, -3240518253991014262425634918594374324947289873, 1246353174611928562471398045613220894210496105, -462661405727155299705291674311362648313252395, 165729458767936226760104480350338859097284440, -57274151191860313659742001119369575248406030, 19091383730620104553247333706456525082802010, -6136516199127890749258066527673401167539740, 1901455723673430936389823431110067967406680, -567795806374705071283074262470738283900665, 163338519642038445163624102902541150163205, -45249184495429569268300553057905169474865, 12066449198781218471546814148774711859964, -3095996833897812634147116988381488717381, 763947270702057662971366529600627086107, -181192621897282907243137489183948481424, 41284394862672054814892086143178135008, -9030961376209511990777121846302232954, 1895386955500761775842111992433801978, -381388838606860601231686758776713654, 73520739972406862888036001691896608, -13566327018717933033998969218784264, 2394057709185517594235112215079576, -403649264920814012760566764737264, 64955054125188461823539479383008, -9964695803295957251966525245116, 1455517364526375778377132900972, -202155189517552184818763704300, 26657827189127760635441367600, -3332228398640971047651124020, 394134541774738511012498540, -44025666900369601808438000, 4634280726354694927204000, -458600696878864328589185, 42550580122781226363945, -3690611541260214435315, 298231235657391065480, -22367342674426180250, 1550211868524586750, -98788011220648932, 5754641430329064, -304331999255235, 14491999964535, -615226387347, 22999117284, -745342763, 20514021, -466200, 8400, -113, 1]
  simpa [H122] using hh

theorem HD2_122 : ((X - C (2 : ℤ)) ^ 114 + C (229 : ℤ) * H122).natDegree ≤ 114 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (229 : ℤ) _) ?_
    have hh := HDH122
    omega

theorem HDG122 : ∀ n : ℕ, ¬ n < 115 → M122.coeff n = ((X - C (2 : ℤ)) ^ 114 + C (229 : ℤ) * H122).coeff n := by
  intro n hn
  have h1 := HD1_122
  have h2 := HD2_122
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM122 : M122 = (X - C (2 : ℤ)) ^ 114 + C 229 * H122 := by
  ext n
  by_cases hn : n < 115
  ·
    by_cases h0_115 : n < 57
    ·
      by_cases h0_57 : n < 28
      ·
        by_cases h0_28 : n < 14
        ·
          by_cases h0_14 : n < 7
          ·
            by_cases h0_7 : n < 3
            ·
              by_cases h0_3 : n < 1
              ·
                have hnk : n = 0 := by omega
                subst hnk
                exact HC122_0
              ·
                by_cases h1_3 : n < 2
                ·
                  have hnk : n = 1 := by omega
                  subst hnk
                  exact HC122_1
                ·
                  have hnk : n = 2 := by omega
                  subst hnk
                  exact HC122_2
            ·
              by_cases h3_7 : n < 5
              ·
                by_cases h3_5 : n < 4
                ·
                  have hnk : n = 3 := by omega
                  subst hnk
                  exact HC122_3
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC122_4
              ·
                by_cases h5_7 : n < 6
                ·
                  have hnk : n = 5 := by omega
                  subst hnk
                  exact HC122_5
                ·
                  have hnk : n = 6 := by omega
                  subst hnk
                  exact HC122_6
          ·
            by_cases h7_14 : n < 10
            ·
              by_cases h7_10 : n < 8
              ·
                have hnk : n = 7 := by omega
                subst hnk
                exact HC122_7
              ·
                by_cases h8_10 : n < 9
                ·
                  have hnk : n = 8 := by omega
                  subst hnk
                  exact HC122_8
                ·
                  have hnk : n = 9 := by omega
                  subst hnk
                  exact HC122_9
            ·
              by_cases h10_14 : n < 12
              ·
                by_cases h10_12 : n < 11
                ·
                  have hnk : n = 10 := by omega
                  subst hnk
                  exact HC122_10
                ·
                  have hnk : n = 11 := by omega
                  subst hnk
                  exact HC122_11
              ·
                by_cases h12_14 : n < 13
                ·
                  have hnk : n = 12 := by omega
                  subst hnk
                  exact HC122_12
                ·
                  have hnk : n = 13 := by omega
                  subst hnk
                  exact HC122_13
        ·
          by_cases h14_28 : n < 21
          ·
            by_cases h14_21 : n < 17
            ·
              by_cases h14_17 : n < 15
              ·
                have hnk : n = 14 := by omega
                subst hnk
                exact HC122_14
              ·
                by_cases h15_17 : n < 16
                ·
                  have hnk : n = 15 := by omega
                  subst hnk
                  exact HC122_15
                ·
                  have hnk : n = 16 := by omega
                  subst hnk
                  exact HC122_16
            ·
              by_cases h17_21 : n < 19
              ·
                by_cases h17_19 : n < 18
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC122_17
                ·
                  have hnk : n = 18 := by omega
                  subst hnk
                  exact HC122_18
              ·
                by_cases h19_21 : n < 20
                ·
                  have hnk : n = 19 := by omega
                  subst hnk
                  exact HC122_19
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC122_20
          ·
            by_cases h21_28 : n < 24
            ·
              by_cases h21_24 : n < 22
              ·
                have hnk : n = 21 := by omega
                subst hnk
                exact HC122_21
              ·
                by_cases h22_24 : n < 23
                ·
                  have hnk : n = 22 := by omega
                  subst hnk
                  exact HC122_22
                ·
                  have hnk : n = 23 := by omega
                  subst hnk
                  exact HC122_23
            ·
              by_cases h24_28 : n < 26
              ·
                by_cases h24_26 : n < 25
                ·
                  have hnk : n = 24 := by omega
                  subst hnk
                  exact HC122_24
                ·
                  have hnk : n = 25 := by omega
                  subst hnk
                  exact HC122_25
              ·
                by_cases h26_28 : n < 27
                ·
                  have hnk : n = 26 := by omega
                  subst hnk
                  exact HC122_26
                ·
                  have hnk : n = 27 := by omega
                  subst hnk
                  exact HC122_27
      ·
        by_cases h28_57 : n < 42
        ·
          by_cases h28_42 : n < 35
          ·
            by_cases h28_35 : n < 31
            ·
              by_cases h28_31 : n < 29
              ·
                have hnk : n = 28 := by omega
                subst hnk
                exact HC122_28
              ·
                by_cases h29_31 : n < 30
                ·
                  have hnk : n = 29 := by omega
                  subst hnk
                  exact HC122_29
                ·
                  have hnk : n = 30 := by omega
                  subst hnk
                  exact HC122_30
            ·
              by_cases h31_35 : n < 33
              ·
                by_cases h31_33 : n < 32
                ·
                  have hnk : n = 31 := by omega
                  subst hnk
                  exact HC122_31
                ·
                  have hnk : n = 32 := by omega
                  subst hnk
                  exact HC122_32
              ·
                by_cases h33_35 : n < 34
                ·
                  have hnk : n = 33 := by omega
                  subst hnk
                  exact HC122_33
                ·
                  have hnk : n = 34 := by omega
                  subst hnk
                  exact HC122_34
          ·
            by_cases h35_42 : n < 38
            ·
              by_cases h35_38 : n < 36
              ·
                have hnk : n = 35 := by omega
                subst hnk
                exact HC122_35
              ·
                by_cases h36_38 : n < 37
                ·
                  have hnk : n = 36 := by omega
                  subst hnk
                  exact HC122_36
                ·
                  have hnk : n = 37 := by omega
                  subst hnk
                  exact HC122_37
            ·
              by_cases h38_42 : n < 40
              ·
                by_cases h38_40 : n < 39
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC122_38
                ·
                  have hnk : n = 39 := by omega
                  subst hnk
                  exact HC122_39
              ·
                by_cases h40_42 : n < 41
                ·
                  have hnk : n = 40 := by omega
                  subst hnk
                  exact HC122_40
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC122_41
        ·
          by_cases h42_57 : n < 49
          ·
            by_cases h42_49 : n < 45
            ·
              by_cases h42_45 : n < 43
              ·
                have hnk : n = 42 := by omega
                subst hnk
                exact HC122_42
              ·
                by_cases h43_45 : n < 44
                ·
                  have hnk : n = 43 := by omega
                  subst hnk
                  exact HC122_43
                ·
                  have hnk : n = 44 := by omega
                  subst hnk
                  exact HC122_44
            ·
              by_cases h45_49 : n < 47
              ·
                by_cases h45_47 : n < 46
                ·
                  have hnk : n = 45 := by omega
                  subst hnk
                  exact HC122_45
                ·
                  have hnk : n = 46 := by omega
                  subst hnk
                  exact HC122_46
              ·
                by_cases h47_49 : n < 48
                ·
                  have hnk : n = 47 := by omega
                  subst hnk
                  exact HC122_47
                ·
                  have hnk : n = 48 := by omega
                  subst hnk
                  exact HC122_48
          ·
            by_cases h49_57 : n < 53
            ·
              by_cases h49_53 : n < 51
              ·
                by_cases h49_51 : n < 50
                ·
                  have hnk : n = 49 := by omega
                  subst hnk
                  exact HC122_49
                ·
                  have hnk : n = 50 := by omega
                  subst hnk
                  exact HC122_50
              ·
                by_cases h51_53 : n < 52
                ·
                  have hnk : n = 51 := by omega
                  subst hnk
                  exact HC122_51
                ·
                  have hnk : n = 52 := by omega
                  subst hnk
                  exact HC122_52
            ·
              by_cases h53_57 : n < 55
              ·
                by_cases h53_55 : n < 54
                ·
                  have hnk : n = 53 := by omega
                  subst hnk
                  exact HC122_53
                ·
                  have hnk : n = 54 := by omega
                  subst hnk
                  exact HC122_54
              ·
                by_cases h55_57 : n < 56
                ·
                  have hnk : n = 55 := by omega
                  subst hnk
                  exact HC122_55
                ·
                  have hnk : n = 56 := by omega
                  subst hnk
                  exact HC122_56
    ·
      by_cases h57_115 : n < 86
      ·
        by_cases h57_86 : n < 71
        ·
          by_cases h57_71 : n < 64
          ·
            by_cases h57_64 : n < 60
            ·
              by_cases h57_60 : n < 58
              ·
                have hnk : n = 57 := by omega
                subst hnk
                exact HC122_57
              ·
                by_cases h58_60 : n < 59
                ·
                  have hnk : n = 58 := by omega
                  subst hnk
                  exact HC122_58
                ·
                  have hnk : n = 59 := by omega
                  subst hnk
                  exact HC122_59
            ·
              by_cases h60_64 : n < 62
              ·
                by_cases h60_62 : n < 61
                ·
                  have hnk : n = 60 := by omega
                  subst hnk
                  exact HC122_60
                ·
                  have hnk : n = 61 := by omega
                  subst hnk
                  exact HC122_61
              ·
                by_cases h62_64 : n < 63
                ·
                  have hnk : n = 62 := by omega
                  subst hnk
                  exact HC122_62
                ·
                  have hnk : n = 63 := by omega
                  subst hnk
                  exact HC122_63
          ·
            by_cases h64_71 : n < 67
            ·
              by_cases h64_67 : n < 65
              ·
                have hnk : n = 64 := by omega
                subst hnk
                exact HC122_64
              ·
                by_cases h65_67 : n < 66
                ·
                  have hnk : n = 65 := by omega
                  subst hnk
                  exact HC122_65
                ·
                  have hnk : n = 66 := by omega
                  subst hnk
                  exact HC122_66
            ·
              by_cases h67_71 : n < 69
              ·
                by_cases h67_69 : n < 68
                ·
                  have hnk : n = 67 := by omega
                  subst hnk
                  exact HC122_67
                ·
                  have hnk : n = 68 := by omega
                  subst hnk
                  exact HC122_68
              ·
                by_cases h69_71 : n < 70
                ·
                  have hnk : n = 69 := by omega
                  subst hnk
                  exact HC122_69
                ·
                  have hnk : n = 70 := by omega
                  subst hnk
                  exact HC122_70
        ·
          by_cases h71_86 : n < 78
          ·
            by_cases h71_78 : n < 74
            ·
              by_cases h71_74 : n < 72
              ·
                have hnk : n = 71 := by omega
                subst hnk
                exact HC122_71
              ·
                by_cases h72_74 : n < 73
                ·
                  have hnk : n = 72 := by omega
                  subst hnk
                  exact HC122_72
                ·
                  have hnk : n = 73 := by omega
                  subst hnk
                  exact HC122_73
            ·
              by_cases h74_78 : n < 76
              ·
                by_cases h74_76 : n < 75
                ·
                  have hnk : n = 74 := by omega
                  subst hnk
                  exact HC122_74
                ·
                  have hnk : n = 75 := by omega
                  subst hnk
                  exact HC122_75
              ·
                by_cases h76_78 : n < 77
                ·
                  have hnk : n = 76 := by omega
                  subst hnk
                  exact HC122_76
                ·
                  have hnk : n = 77 := by omega
                  subst hnk
                  exact HC122_77
          ·
            by_cases h78_86 : n < 82
            ·
              by_cases h78_82 : n < 80
              ·
                by_cases h78_80 : n < 79
                ·
                  have hnk : n = 78 := by omega
                  subst hnk
                  exact HC122_78
                ·
                  have hnk : n = 79 := by omega
                  subst hnk
                  exact HC122_79
              ·
                by_cases h80_82 : n < 81
                ·
                  have hnk : n = 80 := by omega
                  subst hnk
                  exact HC122_80
                ·
                  have hnk : n = 81 := by omega
                  subst hnk
                  exact HC122_81
            ·
              by_cases h82_86 : n < 84
              ·
                by_cases h82_84 : n < 83
                ·
                  have hnk : n = 82 := by omega
                  subst hnk
                  exact HC122_82
                ·
                  have hnk : n = 83 := by omega
                  subst hnk
                  exact HC122_83
              ·
                by_cases h84_86 : n < 85
                ·
                  have hnk : n = 84 := by omega
                  subst hnk
                  exact HC122_84
                ·
                  have hnk : n = 85 := by omega
                  subst hnk
                  exact HC122_85
      ·
        by_cases h86_115 : n < 100
        ·
          by_cases h86_100 : n < 93
          ·
            by_cases h86_93 : n < 89
            ·
              by_cases h86_89 : n < 87
              ·
                have hnk : n = 86 := by omega
                subst hnk
                exact HC122_86
              ·
                by_cases h87_89 : n < 88
                ·
                  have hnk : n = 87 := by omega
                  subst hnk
                  exact HC122_87
                ·
                  have hnk : n = 88 := by omega
                  subst hnk
                  exact HC122_88
            ·
              by_cases h89_93 : n < 91
              ·
                by_cases h89_91 : n < 90
                ·
                  have hnk : n = 89 := by omega
                  subst hnk
                  exact HC122_89
                ·
                  have hnk : n = 90 := by omega
                  subst hnk
                  exact HC122_90
              ·
                by_cases h91_93 : n < 92
                ·
                  have hnk : n = 91 := by omega
                  subst hnk
                  exact HC122_91
                ·
                  have hnk : n = 92 := by omega
                  subst hnk
                  exact HC122_92
          ·
            by_cases h93_100 : n < 96
            ·
              by_cases h93_96 : n < 94
              ·
                have hnk : n = 93 := by omega
                subst hnk
                exact HC122_93
              ·
                by_cases h94_96 : n < 95
                ·
                  have hnk : n = 94 := by omega
                  subst hnk
                  exact HC122_94
                ·
                  have hnk : n = 95 := by omega
                  subst hnk
                  exact HC122_95
            ·
              by_cases h96_100 : n < 98
              ·
                by_cases h96_98 : n < 97
                ·
                  have hnk : n = 96 := by omega
                  subst hnk
                  exact HC122_96
                ·
                  have hnk : n = 97 := by omega
                  subst hnk
                  exact HC122_97
              ·
                by_cases h98_100 : n < 99
                ·
                  have hnk : n = 98 := by omega
                  subst hnk
                  exact HC122_98
                ·
                  have hnk : n = 99 := by omega
                  subst hnk
                  exact HC122_99
        ·
          by_cases h100_115 : n < 107
          ·
            by_cases h100_107 : n < 103
            ·
              by_cases h100_103 : n < 101
              ·
                have hnk : n = 100 := by omega
                subst hnk
                exact HC122_100
              ·
                by_cases h101_103 : n < 102
                ·
                  have hnk : n = 101 := by omega
                  subst hnk
                  exact HC122_101
                ·
                  have hnk : n = 102 := by omega
                  subst hnk
                  exact HC122_102
            ·
              by_cases h103_107 : n < 105
              ·
                by_cases h103_105 : n < 104
                ·
                  have hnk : n = 103 := by omega
                  subst hnk
                  exact HC122_103
                ·
                  have hnk : n = 104 := by omega
                  subst hnk
                  exact HC122_104
              ·
                by_cases h105_107 : n < 106
                ·
                  have hnk : n = 105 := by omega
                  subst hnk
                  exact HC122_105
                ·
                  have hnk : n = 106 := by omega
                  subst hnk
                  exact HC122_106
          ·
            by_cases h107_115 : n < 111
            ·
              by_cases h107_111 : n < 109
              ·
                by_cases h107_109 : n < 108
                ·
                  have hnk : n = 107 := by omega
                  subst hnk
                  exact HC122_107
                ·
                  have hnk : n = 108 := by omega
                  subst hnk
                  exact HC122_108
              ·
                by_cases h109_111 : n < 110
                ·
                  have hnk : n = 109 := by omega
                  subst hnk
                  exact HC122_109
                ·
                  have hnk : n = 110 := by omega
                  subst hnk
                  exact HC122_110
            ·
              by_cases h111_115 : n < 113
              ·
                by_cases h111_113 : n < 112
                ·
                  have hnk : n = 111 := by omega
                  subst hnk
                  exact HC122_111
                ·
                  have hnk : n = 112 := by omega
                  subst hnk
                  exact HC122_112
              ·
                by_cases h113_115 : n < 114
                ·
                  have hnk : n = 113 := by omega
                  subst hnk
                  exact HC122_113
                ·
                  have hnk : n = 114 := by omega
                  subst hnk
                  exact HC122_114
  · exact HDG122 n hn

theorem MM122 : Polynomial.map (Int.castRingHom (ZMod 229)) M122 = (X - C (2 : ZMod 229)) ^ 114 := by
  rw [HM122]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 229) 229 = 0 by decide, show Int.castRingHom (ZMod 229) 2 = 2 by decide]
  have h229p : (229 : Polynomial (ZMod 229)) = 0 := by
    rw [← Polynomial.C_ofNat, show (229 : ZMod 229) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 229)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h229p, h2p]
  simp

theorem G122 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 229)) u = (X - C (2 : ZMod 229)) ^ 114 → (Polynomial.map (Int.castRingHom (ZMod 229)) v).natDegree ≤ 113 → ((Polynomial.resultant u v 114 113 : ℤ) : ZMod 229) = ((eval 2 v : ℤ) : ZMod 229) ^ 114 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 114 113 (Int.castRingHom (ZMod 229))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 229) (Polynomial.resultant u v 114 113) = ((eval 2 v : ℤ) : ZMod 229) ^ 114
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 229) = ((2 : ℤ) : ZMod 229) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwoHundredTwentyNineTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv bw bx bz ca cb cc cd ce cf cg ch ci cj ck cl cm sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([-1, 57, 1653, -30856, -455126, 5006386, 50063860, -386206920, -2944827765, 17341763505, 107518933731, -508271323092, -2668424446233, 10468434365991, 47855699958816, -159518999862720, -648045936942300, 1867897112363100, 6848956078664700, -17302625882942400, -57963796707857040, 129728497393775280, 400978991944396320, -801957983888792640, -2305629203680278840, 4150132566624501912, 11173433833219812840, -18208558839321176480, -46171702771135840360, 68461490315822108120, 164307576757973059488, -222610265284995758016, -507829667681396572974, 630939890149613923998, 1373222113855042069878, -1569396701548619508432, -3269576461559623975900, 3446310324346630677300, 6892620648693261354600, -6715886785906254653200, -12928082062869540207410, 11666805764052999699370, 21666924990384142298830, -18139751154740212157160, -32569098664192653645810, 25331521183260952835630, 44054819449149483192400, -31869443856831541032800, -53779686508403225492850, 36218972546475641658450, 59399114976220052319858, -37270032926255719102656, -59488706401523551644624, 34795281102777926433648, 54125992826543441119008, -29523268814478240610368, -44812104450547329497880, 22799140860804781674360, 33805622655676055586120, -16043346345066602651040, -23262852200346573844008, 10296672285399303176856, 14614631630889333541344, -6031435276240042413888, -8387464681021308981813, 3225947954238964993005, 4399019937598588626825, -1575768335856210851400, -2108748802395811580550, 702916267465270526850, 923832808668641263860, -286258053390283208520, -369749985629115811005, 106366434222074411385, 135114119146959387435, -36030431772522503316, -45038039715653129145, 11113282527239083815, 13677886187371180080, -3116480397122547360, -3778732481511088674, 793067310934426018, 947812152092362802, -182710776306961504, -215337700647490344, 38000770702498296, 44186942677323600, -7110542499799200, -8160963550905900, 1192050855750300, 1350990969850340, -178152655364880, -199453516332420, 23591276125340, 26100986351440, -2747472247520, -3005047770725, 278818865325, 301579589025, -24370067800, -26075972546, 1807245622, 1913554188, -111469176, -116828271, 5563251, 5773185, -215820, -221815, 6105, 6216, -112, -113, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj, ck, cl, cm].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 114 113 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj, ck, cl, cm].foldr (fun a b => a + 2 * b) 0) = sgn + 229 * wit) → res = 1 := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv bw bx bz ca cb cc cd ce cf cg ch ci cj ck cl cm sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P122 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj, ck, cl, cm]).natDegree ≤ 113 := by
    have hh := D122 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj, ck, cl, cm]
    simpa using hh
  have heval : eval 2 (P122 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj, ck, cl, cm]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj, ck, cl, cm].foldr (fun a b => a + 2 * b) 0) := E122 _
  have hG := G122 _ _ MM122 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 229) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj, ck, cl, cm].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 229) ^ 114 := by
    rw [hres, F122, F122]
    exact hG
  have hmod : ((res : ℤ) : ZMod 229) = ((1 : ℤ) : ZMod 229) := by
    rw [key, hwit]
    push_cast
    rw [show (229 : ZMod 229) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (229 : ℤ) ∣ res - 1 := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res 1 229).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : (1 : ℤ) - res = - (res - 1) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w122, hk⟩ := hdvd
  rcases hsgn with rfl | rfl <;> rcases hvals with h | h | h | h | h | h <;> omega
