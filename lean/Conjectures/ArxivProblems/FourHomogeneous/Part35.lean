import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part10
import Conjectures.ArxivProblems.FourHomogeneous.Part18
import Conjectures.ArxivProblems.FourHomogeneous.Part26
import Conjectures.ArxivProblems.FourHomogeneous.Part30
import Conjectures.ArxivProblems.FourHomogeneous.Part31
import Conjectures.ArxivProblems.FourHomogeneous.Part32

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- EarlySheets -/
section
namespace Chroma.Short.Early
open Forest

def pairSheet : Sheet := ⟨2,4,[0,1,2,3,3],
  [([1],0x1dd7bdf9efbdf5dfbd79f),
   ([1,2],0x1ffffffffffffffffffff),
   ([1,3],0x1f3d7bf75f7bef3f7bd77),
   ([2],0x1f3d7bf75f7bef3f7bd77),
   ([2,3],0x1dd7bdf9efbdf5dfbd79f),
   ([3],0x1ffffffffffffffffffff)]⟩

theorem pairSheet_7 : Front early7 7 [2,5,6,8] pairSheet :=
  front_of_check (ws := [212276,212596,212148,212280,212600,212152,212532,212084,212404,212536,212088,212408]) (by decide +kernel)

theorem pairSheet_6 : Front early6 7 [5,2,6,8] pairSheet :=
  front_of_check (ws := [212273,212593,212145,212530,212082,212402,212529,212081,212401,212274,212594,212146]) (by decide +kernel)

def unitSheet : Sheet := ⟨2,4,[0,1,2,3],
  [([1],0x1f3f7ff77f7bff3ffbf77),
   ([1,2],0x1ffffffffffffffffffff),
   ([1,3],0x1ddfbff9ffbdfddffdf9f),
   ([2],0x1ddfbff9ffbdfddffdf9f),
   ([2,3],0x1f3f7ff77f7bff3ffbf77),
   ([3],0x1ffffffffffffffffffff)]⟩

theorem unitSheet_10 : Front early10 9 [2,5,6,8] unitSheet :=
  front_of_check (ws := [228657,245362,228977,245170,228529,244850,245298,228465,228785,228913,245042,244914]) (by decide +kernel)

theorem unitSheet_9 : Front early9 9 [5,2,8,6] unitSheet :=
  front_of_check (ws := [228660,245304,228532,244856,228980,245176,228916,228468,228788,245048,245368,244920]) (by decide +kernel)

def mixedSheet : Sheet := ⟨2,4,[0,1,2,3,3],
  [([1],0x1dfdfff7bfbffe8000000),
   ([1,2],0x1fffffffffffff8000000),
   ([1,3],0x1f7bffefef7ffd8000000),
   ([2],0x1f7bffefef7ffd8000000),
   ([2,3],0x1dfdfff7bfbffe8000000),
   ([3],0x1fffffffffffff8000000)]⟩

theorem mixedSheet_5 : Front early5 7 [2,5,6,8] mixedSheet :=
  front_of_check (ws := [212084,212153,212082,212146,212148,212089,212088,212152,212081,212145]) (by decide +kernel)

def flipSheet : Sheet := ⟨1,4,[0,1,2,2,3,3],
  [([1],0x1b6c36db6d86db0000000),
   ([2],0x36db6d86db6db0000000),
   ([3],0x1861b6db0c36db0000000)]⟩

theorem flipSheet_7 : Front early7 2 [5,6,7,8] flipSheet :=
  front_of_check (ws := [261188,261256,261252,261192]) (by decide +kernel)

def soloSheet : Sheet := ⟨1,4,[0,1,2,3,3],
  [([1],0x1c7eff7f37fb6c77fefff),
   ([2],0x1fdbada2fe3fbfefeffff),
   ([3],0x3f77bfddfc7f7bdf5fff)]⟩

theorem soloSheet_8 : Front early8 2 [5,6,8,9] soloSheet :=
  front_of_check (ws := [998980,1031752,1015176,1014916,998792,1031236,1031748,1031240,1015172,1014920,998788,998984]) (by decide +kernel)

theorem soloSheet_11 : Front early11 8 [3,4,7,9] soloSheet :=
  front_of_check (ws := [842724,845784,837577,838628,842692,845768,837592,842721,845778,838598,845769,838596,837576,842705,845793,842706,845794,842694]) (by decide +kernel)

def sevenSheet : Sheet := ⟨2,4,[0,1,2,3,3],
  [([1],0x1ddfbff9ffbdfddffdf9f),
   ([1,2],0x1ffffffffffffffffffff),
   ([1,3],0x1f3f7ff77f7bff3ffbf77),
   ([2],0x1f3f7ff77f7bff3ffbf77),
   ([2,3],0x1ddfbff9ffbdfddffdf9f),
   ([3],0x1ffffffffffffffffffff)]⟩

theorem sevenSheet_7 : Front early7 7 [2,5,6,8] sevenSheet :=
  front_of_check (ws := [212276,212088,212596,212536,212148,212408,212532,212084,212404,212280,212600,212152]) (by decide +kernel)

def lastSheet : Sheet := ⟨1,4,[0,1,2,3,3],
  [([1],0xfefedffeeefdff7ff7ee),
   ([2],0xefdffdff7eeefff6fefe),
   ([3],0xfffffffffefffffffffe)]⟩

theorem lastSheet_12 : Front early12 8 [4,5,7,9] lastSheet :=
  front_of_check (ws := [843588,847769,847684,843554,843673,847650,843656,843537,843622,847752,847633,847718]) (by decide +kernel)


end Chroma.Short.Early
end

/- EarlyMixedA -/
section
namespace Chroma.Short.Early
open Forest


theorem check_mixedSheet_1 : Checked true mixedSheet w7_1 :=
  checked (data := [
    [0,0,1,2,3,7],[0,0,1,2,3,7],[0,0,1,2,3,7],[6035,82823],
    [7571,85127],[256097,250953,250185],[0,0,1,2,3,7],[0,0,1,2,3,7],
    [11164,82733],[11932,85037],[256148,256041,254505],[0,0,1,2,3,7],
    [6001],[7537],[201841,201073],[6100],
    [7636],[201940,201172],[0,4,5,8],[0,4,5,6,8],
    [0,4,5,6,8]]) (by decide +kernel)

theorem check_mixedSheet_2 : Checked true mixedSheet w7_2 :=
  checked (data := [
    [1958953,1958185],[840817,840049],[840787,840019],[807763,1255265],
    [810067,1256801],[455703,454935],[840825],[840796,840028],
    [562012,1779548],[564316,1781084],[1631324,1630556],[2545908,2544372],
    [807793,3068436],[810097,3069972],[0,2,6,8,9,10],[1294804,1771457],
    [1295572,1772993],[0,3,6,8,9,10],[0,4,5,7],[0,4,5,6,7,10],
    [0,4,5,6,7,10]]) (by decide +kernel)

theorem check_mixedSheet_3 : Checked true mixedSheet w7_3 :=
  checked (data := [
    [3606825,3606633],[2316833,2316449,1295665],[3409351,2016481],[3409735,2017057],
    [3623209,3623017],[1816083,1815699],[512308,2611508,512116],[807388,2008284],
    [807772,2008860],[0,1,5,6,7,10],[0,1,5,6,7,10],[0,2,3,4,8,9],
    [0,2,3,4,8,9],[2562356,2562164],[2586929,2611316,2611508],[0,3,4,8],
    [1191124,941249],[3029204,3045569],[1191700,941825],[3029780,3046145],
    [0,5,6,7,10]]) (by decide +kernel)

theorem check_mixedSheet_4 : Checked true mixedSheet w7_4 :=
  checked (data := [
    [0,0,1,2,9,10],[0,0,1,2,9,10],[2564563,2558419],[2564947,2558803],
    [1629703,1629319],[1635847,1635463],[0,0,1,2,9,10],[0,1,3,4,7,9],
    [0,1,3,4,7,9],[708124,1105453],[717340,1111597],[2334964,467449],
    [2335540,467833],[0,2,5,6,8,10],[0,2,5,6,8,10],[0,3,4,7],
    [3202132,984532],[3208276,987604],[3202324,984916],[3208468,987988],
    [0,5,6,8]]) (by decide +kernel)

theorem check_mixedSheet_5 : Checked true mixedSheet w7_5 :=
  checked (data := [
    [0,0,1,7],[3458161,2031895],[3458257,2031943],[0,0,1,4,7,9],
    [253249,253201],[0,0,1,6,7,9],[3458164,2031901],[3458260,2031949],
    [0,0,1,4,7,9],[253252,253204],[0,0,1,6,7,9],[0,2,3,8],
    [251668,251665],[0,2,3,5,8,10],[0,2,3,6,8,10],[251716,251713],
    [0,2,3,5,8,10],[0,2,3,6,8,10],[0,4,5,6,9,10],[0,4,5,6,9,10],
    [0,4,5,6,9,10]]) (by decide +kernel)

theorem check_mixedSheet_6 : Checked true mixedSheet w7_6 :=
  checked (data := [
    [0,0,1,7],[3458161,2031895],[3458257,2031943],[0,0,1,4,7],
    [3922305,3922209],[0,0,1,4,6,7,9,10],[3458164,2031901],[3458260,2031949],
    [0,0,1,4,7],[3922308,3922212],[0,0,1,4,6,7,9,10],[0,2,3,8],
    [2091300,2091297],[0,2,3,5,8],[0,2,3,5,6,8,9,10],[2091396,2091393],
    [0,2,3,5,8],[0,2,3,5,6,8,9,10],[0,4,5,6,9,10],[0,4,6,9,10],
    [0,5,6,9,10]]) (by decide +kernel)

end Chroma.Short.Early
end

/- EarlyDualA -/
section
namespace Chroma.Short.Early
open Forest


theorem check_pairSheet_1 : Checked true pairSheet w7_1 :=
  checked (data := [
    [0,0,1,2,3,7],[0,0,1,2,3,7],[0,0,1,2,3,7],[6035],
    [7571],[256097],[0,0,1,2,3,7],[0,0,1,2,3,7],
    [11164],[11932],[256148],[0,0,1,2,3,7],
    [6001],[7537],[201841,201073],[6100],
    [7636],[201940,201172],[0,4,5,8],[0,4,5,6,8],
    [0,4,5,6,8]]) (by decide +kernel)

theorem check_pairSheet_2 : Checked true pairSheet w7_2 :=
  checked (data := [
    [1958953],[840817,840049],[840787,840019],[807763],
    [810067],[455703],[1959092,840057],[840796,840028],
    [562012],[564316],[513037],[2545908],
    [3068436],[3069972],[0,2,6,8,9,10],[1294804],
    [1295572],[0,3,6,8,9,10],[0,4,5,7],[0,4,5,6,7,10],
    [0,4,5,6,7,10]]) (by decide +kernel)

theorem check_pairSheet_3 : Checked true pairSheet w7_3 :=
  checked (data := [
    [3606825],[2316833],[3409351],[3409735],
    [3623209],[1816083],[512308],[2008284],
    [2008860],[0,1,5,6,7,10],[0,1,5,6,7,10],[0,2,3,4,8,9],
    [0,2,3,4,8,9],[1295665],[2586929],[0,3,4,8],
    [1191124],[3029204],[1191700],[3029780],
    [0,5,6,7,10]]) (by decide +kernel)

theorem check_pairSheet_4 : Checked true pairSheet w7_4 :=
  checked (data := [
    [0,0,1,2,9,10],[0,0,1,2,9,10],[2564563],[2564947],
    [1629703],[1635847],[0,0,1,2,9,10],[0,1,3,4,7,9],
    [0,1,3,4,7,9],[708124],[717340],[2334964],
    [2335540],[0,2,5,6,8,10],[0,2,5,6,8,10],[0,3,4,7],
    [3202132,984532],[3208276,987604],[3202324,984916],[3208468,987988],
    [0,5,6,8]]) (by decide +kernel)

theorem check_pairSheet_5 : Checked true pairSheet w7_5 :=
  checked (data := [
    [0,0,1,7],[3458161],[3458257],[0,0,1,4,7,9],
    [253249,253201],[0,0,1,6,7,9],[3458164],[3458260],
    [0,0,1,4,7,9],[253252,253204],[0,0,1,6,7,9],[0,2,3,8],
    [251668,251665],[0,2,3,5,8,10],[0,2,3,6,8,10],[251716,251713],
    [0,2,3,5,8,10],[0,2,3,6,8,10],[0,4,5,6,9,10],[0,4,5,6,9,10],
    [0,4,5,6,9,10]]) (by decide +kernel)

theorem check_pairSheet_6 : Checked true pairSheet w7_6 :=
  checked (data := [
    [0,0,1,7],[3458161],[3458257],[0,0,1,4,7],
    [3922305],[0,0,1,4,6,7,9,10],[3458164],[3458260],
    [0,0,1,4,7],[3922308],[0,0,1,4,6,7,9,10],[0,2,3,8],
    [2091300],[0,2,3,5,8],[0,2,3,5,6,8,9,10],[2091396],
    [0,2,3,5,8],[0,2,3,5,6,8,9,10],[0,4,5,6,9,10],[0,4,6,9,10],
    [0,5,6,9,10]]) (by decide +kernel)

end Chroma.Short.Early
end

/- EarlyMixedB -/
section
namespace Chroma.Short.Early
open Forest


theorem check_mixedSheet_7 : Checked true mixedSheet w7_7 :=
  checked (data := [
    [0,0,1,7],[3182963,3523633],[894403,1991379],[0,0,1,4,7,9],
    [2956551,2058819],[0,0,1,6,7,9],[3182972,3523636],[894412,1991388],
    [0,0,1,4,7,9],[2956557,2058828],[0,0,1,6,7,9],[0,2,3,5,8,10],
    [3199828,3199825],[0,2,3,5,8,10],[3199348,3199345],[1493972,1493825,1493969],
    [0,3,5,8,10],[0,3,5,6,8,10],[187220],[3199828,3199825],
    [0,3,5,6,8,10]]) (by decide +kernel)

theorem check_mixedSheet_10 : Checked true mixedSheet w7_10 :=
  checked (data := [
    [192853],[192853],[0,0,2,5,7],[114837],
    [0,0,2,4,5,7],[192853],[192853],[0,0,2,5,7],
    [114837],[0,0,2,4,5,7],[213093],[0,1,3,6,8],
    [0,1,3,4,6,8],[213093],[0,1,3,6,8],[0,1,3,4,6,8],
    [0,2,3,4,5,6,7,8],[0,2,4,5,7],[0,3,4,6,8]]) (by decide +kernel)

theorem check_mixedSheet_11 : Checked true mixedSheet w7_11 :=
  checked (data := [
    [197965],[198001],[198085],[198481],
    [0,0,5,6,8],[197965],[198001],[198085],
    [198481],[0,0,5,6,8],[0,1,2,3,4,7],[0,1,2,3,4,7],
    [0,1,2,3,4,7],[197965],[0,1,2,3,4,7],[0,1,2,3,4,7],
    [198001],[0,1,2,3,4,7],[0,3,5,6,7,8],[0,4,5,6,7,8]]) (by decide +kernel)

theorem check_mixedSheet_12 : Checked true mixedSheet w7_12 :=
  checked (data := [
    [194585,193049],[115765,114997],[128161,193105,127393],[198481],
    [200017],[194585,193049],[115765,114997],[128161,193105,127393],
    [198481],[200017],[0,1,2,3,6,8],[0,1,2,3,6,8],
    [41821],[44125],[0,1,2,3,6,8],[238449,202608],
    [240753,204144],[0,3,4,5,7,8],[0,3,4,5,7,8],[0,4,5,7]]) (by decide +kernel)

theorem check_mixedSheet_13 : Checked true mixedSheet w7_13 :=
  checked (data := [
    [50461],[194065,193681,64037,63653],[62609,80357],[62993,80741],
    [118021,117829],[50461],[194065,193681,64037,63653],[62609,80357],
    [62993,80741],[118021,117829],[0,1,2,5,6,8],[198105],
    [198489],[0,1,2,5,6,8],[0,2,3,4,7,8],[0,2,3,4,7,8],
    [0,1,2,5,6,8],[0,3,4,7],[0,3,4,5,7,8],[0,3,4,5,7,8]]) (by decide +kernel)

theorem check_mixedSheet_14 : Checked true mixedSheet w7_14 :=
  checked (data := [
    [1017101,1016909],[1017137,1016945],[967889,967877],[968465,968453],
    [0,0,5,6,9],[1017101,1016909],[1017137,1016945],[967889,967877],
    [968465,968453],[0,0,5,6,9],[0,1,2,7],[0,1,2,3,4,7,8,10],
    [0,1,2,3,4,7,8,10],[0,1,2,5,6,7,9,10],[0,1,2,3,4,7,8,10],[0,1,2,3,4,7,8,10],
    [0,1,2,5,6,7,9,10],[0,3,4,8],[0,3,4,5,6,8,9,10],[0,3,4,5,6,8,9,10]]) (by decide +kernel)

end Chroma.Short.Early
end

/- EarlyDualB -/
section
namespace Chroma.Short.Early
open Forest


theorem check_pairSheet_7 : Checked true pairSheet w7_7 :=
  checked (data := [
    [0,0,1,7],[3182963],[894403],[0,0,1,4,7,9],
    [2956551],[0,0,1,6,7,9],[3182972],[894412],
    [0,0,1,4,7,9],[2956557],[0,0,1,6,7,9],[0,2,3,5,8,10],
    [3199828,3199825],[0,2,3,5,8,10],[3199348,3199345],[1493972],
    [0,3,5,8,10],[0,3,5,6,8,10],[124836,187220],[3199828,3199825],
    [0,3,5,6,8,10]]) (by decide +kernel)

theorem check_pairSheet_10 : Checked true pairSheet w7_10 :=
  checked (data := [
    [192853],[192853],[0,0,2,5,7],[114837],
    [0,0,2,4,5,7],[192853],[192853],[0,0,2,5,7],
    [114837],[0,0,2,4,5,7],[213093],[0,1,3,6,8],
    [0,1,3,4,6,8],[213093],[0,1,3,6,8],[0,1,3,4,6,8],
    [0,2,3,4,5,6,7,8],[0,2,4,5,7],[0,3,4,6,8]]) (by decide +kernel)

theorem check_pairSheet_11 : Checked true pairSheet w7_11 :=
  checked (data := [
    [197965],[198001],[198085],[198481],
    [0,0,5,6,8],[197965],[198001],[198085],
    [198481],[0,0,5,6,8],[0,1,2,3,4,7],[0,1,2,3,4,7],
    [0,1,2,3,4,7],[197965],[0,1,2,3,4,7],[0,1,2,3,4,7],
    [198001],[0,1,2,3,4,7],[0,3,5,6,7,8],[0,4,5,6,7,8]]) (by decide +kernel)

theorem check_pairSheet_12 : Checked true pairSheet w7_12 :=
  checked (data := [
    [194585],[115765,114997],[128161],[198481],
    [200017],[194585],[115765,114997],[128161],
    [198481],[200017],[0,1,2,3,6,8],[0,1,2,3,6,8],
    [41821],[44125],[0,1,2,3,6,8],[202608],
    [204144],[0,3,4,5,7,8],[0,3,4,5,7,8],[0,4,5,7]]) (by decide +kernel)

theorem check_pairSheet_13 : Checked true pairSheet w7_13 :=
  checked (data := [
    [50461],[64037],[62609],[62993],
    [118021,117829],[50461],[64037],[62609],
    [62993],[118021,117829],[0,1,2,5,6,8],[198105],
    [198489],[0,1,2,5,6,8],[0,2,3,4,7,8],[0,2,3,4,7,8],
    [0,1,2,5,6,8],[0,3,4,7],[0,3,4,5,7,8],[0,3,4,5,7,8]]) (by decide +kernel)

theorem check_pairSheet_14 : Checked true pairSheet w7_14 :=
  checked (data := [
    [1017101,1016909],[1017137,1016945],[967889,967877],[968465,968453],
    [0,0,5,6,9],[1017101,1016909],[1017137,1016945],[967889,967877],
    [968465,968453],[0,0,5,6,9],[0,1,2,7],[0,1,2,3,4,7,8,10],
    [0,1,2,3,4,7,8,10],[0,1,2,5,6,7,9,10],[0,1,2,3,4,7,8,10],[0,1,2,3,4,7,8,10],
    [0,1,2,5,6,7,9,10],[0,3,4,8],[0,3,4,5,6,8,9,10],[0,3,4,5,6,8,9,10]]) (by decide +kernel)

end Chroma.Short.Early
end

/- EarlySingle -/
section
namespace Chroma.Short.Early
open Forest


theorem check_unitSheet_0 : Checked true unitSheet w6_0 :=
  checked (data := [
    [0,0,1,2,3,6],[0,0,1,2,3,6],[0,0,1,2,3,6],[49491],
    [50259],[0,0,1,2,3,6],[0,0,1,2,3,6],[49500],
    [50268],[0,0,1,2,3,6],[0,2,4,5,6,7],[0,2,4,5,6,7],
    [0,3,4,5,6,7],[0,3,4,5,6,7],[0,4,5,7]]) (by decide +kernel)

theorem check_unitSheet_1 : Checked true unitSheet w6_1 :=
  checked (data := [
    [54281],[49761],[45769],[53857],
    [10579],[54329],[14484],[34396],
    [30868],[13524],[0,2,4,5,6,7],[0,2,4,5,6,7],
    [0,3,4,5,6,7],[0,3,4,5,6,7],[0,4,5,6,7]]) (by decide +kernel)

theorem check_unitSheet_2 : Checked true unitSheet w6_2 :=
  checked (data := [
    [0,0,1,6],[0,0,1,2,3,6,7,9],[0,0,1,2,3,6,7,9],[0,0,1,4,5,6,8,9],
    [0,0,1,4,5,6,8,9],[0,0,1,2,3,6,7,9],[0,0,1,2,3,6,7,9],[0,0,1,4,5,6,8,9],
    [0,0,1,4,5,6,8,9],[0,2,3,7],[0,2,3,4,5,7,8,9],[0,2,3,4,5,7,8,9],
    [0,2,3,4,5,7,8,9],[0,2,3,4,5,7,8,9],[0,4,5,8]]) (by decide +kernel)

theorem check_unitSheet_3 : Checked true unitSheet w6_3 :=
  checked (data := [
    [3493],[3673],[3153],[3333],
    [3493],[3673],[3153],[3333],
    [0,1,2,3,4,5],[0,1,2,3,4,5],[0,1,2,3,4,5],[0,1,2,3,4,5],
    [0,1,2,3,4,5],[0,1,2,3,4,5]]) (by decide +kernel)

theorem check_unitSheet_4 : Checked true unitSheet w6_4 :=
  checked (data := [
    [48453],[48465],[0,0,3,5,7],[0,0,3,4,5,7],
    [48453],[48465],[0,0,3,5,7],[0,0,3,4,5,7],
    [0,1,2,6],[0,1,2,3,4,5,6,7],[0,1,2,4,6],[0,1,2,3,4,5,6,7],
    [0,1,2,4,6],[0,3,4,5,7]]) (by decide +kernel)

theorem check_soloSheet_0 : Checked true soloSheet w6_0 :=
  checked (data := [
    [51283],[51292],[54324],[54465],
    [29460],[31764]]) (by decide +kernel)

theorem check_soloSheet_1 : Checked true soloSheet w6_1 :=
  checked (data := [
    [10323],[33372],[54324],[29121],
    [19220],[7745]]) (by decide +kernel)

theorem check_soloSheet_2 : Checked true soloSheet w6_2 :=
  checked (data := [
    [255043],[255052],[242740],[242884],
    [193348],[195652]]) (by decide +kernel)

theorem check_soloSheet_4 : Checked true soloSheet w6_4 :=
  checked (data := [
    [48465],[48465],[50460],[50484],
    [13776],[64101,64089]]) (by decide +kernel)

theorem check_lastSheet_0 : Checked true lastSheet w6_0 :=
  checked (data := [
    [51283],[51292],[54324],[54465],
    [29460],[31764]]) (by decide +kernel)

theorem check_lastSheet_1 : Checked true lastSheet w6_1 :=
  checked (data := [
    [10323],[33372],[54324],[29121],
    [19220],[7745]]) (by decide +kernel)

theorem check_lastSheet_2 : Checked true lastSheet w6_2 :=
  checked (data := [
    [255043],[255052],[242740],[242884],
    [193348],[195652]]) (by decide +kernel)

theorem check_lastSheet_4 : Checked true lastSheet w6_4 :=
  checked (data := [
    [31761,31749],[31761,31749],[50460],[50484],
    [13776],[64101,64089]]) (by decide +kernel)

end Chroma.Short.Early
end

/- EarlySmall -/
section
namespace Chroma.Short.Early
open Forest


theorem check_pairSheet_0 : Checked true pairSheet w7_0 :=
  checked (data := [
    [1293],[4209],[9697,6739],[6985,9607],
    [7251],[13575],[9652,6748],[4308],
    [4956],[11561,9517],[13581],[1524],
    [1812],[7281],[14441,6265],[5076],
    [3393],[12649,8681],[3433,2921],[12609],
    [13332]]) (by decide +kernel)

theorem check_flipSheet_8 : Checked true flipSheet w7_8 :=
  checked (data := [
    [11621,3397],[11621,3397],[14693,12613],[14693,12613],
    [2420,8561,2357],[8549,2373],[2405,8517]]) (by decide +kernel)

theorem check_sevenSheet_9 : Checked true sevenSheet w7_9 :=
  checked (data := [
    [3461,12581],[3461,12581],[11553],[11329],
    [4625],[3461,12581],[3461,12581],[11553],
    [11329],[4625],[14356],[14724],
    [1604],[14356],[14724],[1604],
    [0,2,3,4,5,6],[0,2,3,4,5,6],[0,2,3,4,5,6]]) (by decide +kernel)

end Chroma.Short.Early
end

/- EarlyCases -/
section
namespace Chroma.Short.Early
open Finset Forest

variable {W R : Table}

theorem singles (hw : W ∈ forests false 6) (hn : W.length ≠ 6) :
    Checked true soloSheet W ∧ Checked true lastSheet W := by
  have hm : W ∈ (forests false 6).filter (fun s => s.length != 6) :=
    List.mem_filter.mpr ⟨hw,bne_iff_ne.mpr hn⟩
  change W ∈ [w6_0,w6_1,w6_2,w6_4] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact ⟨check_soloSheet_0,check_lastSheet_0⟩
  · exact ⟨check_soloSheet_1,check_lastSheet_1⟩
  · exact ⟨check_soloSheet_2,check_lastSheet_2⟩
  · exact ⟨check_soloSheet_4,check_lastSheet_4⟩

theorem units (hw : W ∈ forests false 6) : Checked true unitSheet W := by
  change W ∈ [w6_0,w6_1,w6_2,w6_3,w6_4] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact check_unitSheet_0
  · exact check_unitSheet_1
  · exact check_unitSheet_2
  · exact check_unitSheet_3
  · exact check_unitSheet_4

theorem doubles (hw : W ∈ forests false 7) (hn : W.length ≠ 7) :
    Checked true mixedSheet W ∧ Checked true pairSheet W := by
  have hm : W ∈ (forests false 7).filter (fun s => s.length != 7) :=
    List.mem_filter.mpr ⟨hw,bne_iff_ne.mpr hn⟩
  change W ∈ [w7_1,w7_2,w7_3,w7_4,w7_5,w7_6,w7_7,w7_10,w7_11,w7_12,w7_13,w7_14] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨check_mixedSheet_1,check_pairSheet_1⟩
  · exact ⟨check_mixedSheet_2,check_pairSheet_2⟩
  · exact ⟨check_mixedSheet_3,check_pairSheet_3⟩
  · exact ⟨check_mixedSheet_4,check_pairSheet_4⟩
  · exact ⟨check_mixedSheet_5,check_pairSheet_5⟩
  · exact ⟨check_mixedSheet_6,check_pairSheet_6⟩
  · exact ⟨check_mixedSheet_7,check_pairSheet_7⟩
  · exact ⟨check_mixedSheet_10,check_pairSheet_10⟩
  · exact ⟨check_mixedSheet_11,check_pairSheet_11⟩
  · exact ⟨check_mixedSheet_12,check_pairSheet_12⟩
  · exact ⟨check_mixedSheet_13,check_pairSheet_13⟩
  · exact ⟨check_mixedSheet_14,check_pairSheet_14⟩

theorem sevens (hw : W ∈ forests false 7) :
    Checked true pairSheet W ∨ Checked true flipSheet W ∨ Checked true sevenSheet W := by
  by_cases hn : W.length = 7
  · have hm : W ∈ (forests false 7).filter (fun s => s.length == 7) :=
      List.mem_filter.mpr ⟨hw,beq_iff_eq.mpr hn⟩
    change W ∈ [w7_0,w7_8,w7_9] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · exact .inl check_pairSheet_0
    · exact .inr (.inl check_flipSheet_8)
    · exact .inr (.inr check_sevenSheet_9)
  exact .inl (doubles hw hn).2

theorem Front.not_sixteen {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {y : ℕ} {P : List ℕ} {A : Sheet} (h : Front R y P A)
    (hl : G.Level) (hs : S ⊆ G.verts) (hr : (G.restrict S).Has R)
    (hm : (G.restrict (G.verts \ S)).Has W) {X : Finset ℕ}
    (hx : X ⊆ range R.length ∧ X.card = 4 ∧ rowCut R X ≤ 4) : W.length + R.length ≠ 16 := by
  intro he
  have hn := (order_eq hs hr hm).trans he
  obtain ⟨f,mr⟩ := hr
  have hv := hl.no_four_16 hn ((row_sub mr hx.1).trans hs) ((row_size mr hx.1).trans hx.2.1)
  rw [row_cross hl.cubic mr h.well hx.1] at hv
  exact (Nat.not_succ_le_self 4) (hv.trans hx.2.2)

end Chroma.Short.Early
end

/- EarlyFinal -/
section
namespace Chroma.Frame
open Finset Short Short.Early

theorem High.early_block {V : Type} [DecidableEq V] {G : Frame V} (h : G.High)
    {S : Finset V} (hs : S ⊆ G.verts) {R : Table} (hr : R ∈ early.drop 4)
    (hm : (G.restrict S).Has R) {W : Table} (hw : W ∈ Chroma.Short.forests false (OS.slots R).length)
    (hw' : (G.restrict (G.verts \ S)).Has W) : False := by
  have ht : true = true → G.NoSmallFour := fun _ => h.tight
  change R ∈ [early5,early6,early7,early8,early9,early10,early11,early12] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hn := mixedSheet_5.not_sixteen h.toLevel hs hm hw' (X := {0,1,2,6}) (by decide +kernel)
    have hk : W.length ≠ 7 := by intro e; apply hn; rw [e]; rfl
    exact mixedSheet_5.reject (doubles hw hk).1 h.toLevel ht hs hm hw'
  · have hn := pairSheet_6.not_sixteen h.toLevel hs hm hw' (X := {1,2,3,6}) (by decide +kernel)
    have hk : W.length ≠ 7 := by intro e; apply hn; rw [e]; rfl
    exact pairSheet_6.reject (doubles hw hk).2 h.toLevel ht hs hm hw'
  · rcases sevens hw with hv|hv|hv
    · exact pairSheet_7.reject hv h.toLevel ht hs hm hw'
    · exact flipSheet_7.reject hv h.toLevel ht hs hm hw'
    exact sevenSheet_7.reject hv h.toLevel ht hs hm hw'
  · have hn := soloSheet_8.not_sixteen h.toLevel hs hm hw' (X := {0,1,2,6}) (by decide +kernel)
    have hk : W.length ≠ 6 := by intro e; apply hn; rw [e]; rfl
    exact soloSheet_8.reject (singles hw hk).1 h.toLevel ht hs hm hw'
  · exact unitSheet_9.reject (units hw) h.toLevel ht hs hm hw'
  · exact unitSheet_10.reject (units hw) h.toLevel ht hs hm hw'
  · have hn := soloSheet_11.not_sixteen h.toLevel hs hm hw' (X := {0,1,2,3}) (by decide +kernel)
    have hk : W.length ≠ 6 := by intro e; apply hn; rw [e]; rfl
    exact soloSheet_11.reject (singles hw hk).1 h.toLevel ht hs hm hw'
  have hn := lastSheet_12.not_sixteen h.toLevel hs hm hw' (X := {0,1,2,3}) (by decide +kernel)
  have hk : W.length ≠ 6 := by intro e; apply hn; rw [e]; rfl
  exact lastSheet_12.reject (singles hw hk).2 h.toLevel ht hs hm hw'

end Chroma.Frame
end

/- ITube5Block1 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube5_part9 : tube5Book.Rows (((groups 6).drop 9).take 16) :=
  Scale.of_batch (zs := [2143259695158794038966070160349650623005621467933142857550133078787909737550739642257152347287915259122186874548953916204342216523249328031094753035551045158233492602410542081797724739,124520406290846864954617067874605380726186792865910322719465304943502626588066333,48937329828587482013809554698,16905604558461699333365347817483,5122160925672372231549077463682677293226115041182625552167838162263659822129760914038744440920634641930860892551066830112788261693637677569529443921857810186647315503550514446742481987,127380764309454578765387272967258888217012718272462262384244269105663867675,8797795374087751385243276593173478577155975288555048385293567302936,1810550033906560971729787865562574321064461059360853626543174111627211546,1691360177156,13240400227729471487908231256117726543706273550850300621381733674076691553932506162352225136411726430816428247539769993419939133107396923295301563664981818251281930708325185167928197842435257298499145,4529985421369473640463412105736956350513104584751241099059150103,8845228869877138535799846527802894076251386434201092140544709143,5274468022323062397868101666523485401993863908130205713826824455704,137908739,4776603763907363337456753996299,81816462596])
    (by decide +kernel)

end Chroma.Short
end

/- ITube2Block4 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube2_part74 : tube2Book.Rows (((groups 6).drop 74).take 32) :=
  Scale.of_batch (zs := [3913728515,27823618,3910983683,18689,117290417903534071592327181057583799963748431360884515840185082653075851570692927865226810506518885842630343632416127354730355087851934975233981281585941472338580053023540186837130757321319830196291100625803904757207715833682,27725601293999571468512731558184277367895446801642706601265174,622981119665632535708233203210703557873428363181021236209756164574705761819,1082056493696456022331421819367726267179514547932489117893268326825074259995,2969443075,11010803542968411113796512633774490653535798357242957521833707799,61464876462855532456968,10208731495035269267165072517260589678524986197127567394837,51153117878951757831,483315715,1050739384823386648625637249978151829755733372818696291977543180282120218,346093259340104220167,3438408386564,7096322,19729116293277339301930932666123,2959906307,3924217859,2969491203,32513,13021866846820367292765333514,4906697731,945737731,3760991010564,46849,17807732952424143506120770156729658121073921670639397056310169471809949195521087242948947054051155976175388218291179345457057758221990701724631845900889884512813682879032034921793,2669140163749987344829333330431328138703175948539296955056173974964505,34777545069382636211774305460015299527757813709583022959010070,7114134081647704866227724732912616759485123404205793564844500613144])
    (by decide +kernel)

end Chroma.Short
end

/- ITube2Block5 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube2_part106 : tube2Book.Rows (((groups 6).drop 106).take 44) :=
  Scale.of_batch (zs := [1150444035,12978248769148129311825918489539795150933274491800421511103410455,559397641540356358,1566520460315782369887367820418886204333038211067236197213482100070937,182078857985068356607240,3631749635,835969192842001879267333967539157505172744064397378655219189387247897,364972947112638562567,15912701443,249048221956,163588223307179961033322761,4721648131,4729131011,6318642947,46849,32965896092952561436400548606219,829801903620,5577129731,111602856196,32513,8283140295166814914707113134347,278058755,1745504515,453390649604,25601,18355671759141146272140102515920671713607745124542226559403887141361341177413764319935043794328194015747372777965742314669714991556661670624121284134996848590491747617510835989714014868791989087834342205259,799789977430643156249618906038480111665553914863264545809933731441180166427,9252060346212518991908716776857150603469999131856680647003670,1174815124421939736464284963960651719792571672624601846792015371637384730,210937859,3130202617490694590782146030243128000205303897352026798914164271229209,1392056146479365,6381383695502240328210630104302951457968532816686213682572439063,239890059675685371655,3105647107,3192031442711524252643336974942281462972125169301212872381696279,172527053218403334,15906686723,3632582915,28625074059019990363688067850,3640561155,3786862595,3638483715,32513])
    (by decide +kernel)

end Chroma.Short
end

/- ITube2Block3 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube2_part46 : tube2Book.Rows (((groups 6).drop 46).take 28) :=
  Scale.of_batch (zs := [1203461153786511679067488695069476210456781082535890900107704336685168104987,11323340759639446882902856481690273869670707293295163212128618775,4668238441385113761579828567870494920238019239497413541242680648696345,2712583683,47102172876146636489722967087914383958561666188871138851861,133152154569534571924433929,237696495304477293746510569575218025367799870878989546467460194103253862780268829,125851390109621745491262985,2699218435,35590437458725346758077758240705825841306450558982958675019286,68212650548289228458244984586,29548034,2699228675,34042277161988176444065227711324631790564599692721208173806506871576034754965305004342646029472868290260550104088625459473991758917760214786405461871613829855915382144760742994465606553854845769588829002,330060234869727260566183922793758756961131163456079773336877847,4692775743047130666310238693683339080749177016692586819563669974296,61369141080932972259669835669998181161562546954932620308,3637026819,44368826020319257751483888196967069230902398041168141887253,162342208275364614,2141593589264313844178220945286397931689199931324288295374242656632336666,17071474803043592966911497,289460227,113127940051361310251278997951355617148614109461798861228424759322897178,4336422001864335541423312138,1583181860100,112633711876,78078614316768025773707129098])
    (by decide +kernel)

end Chroma.Short
end

/- ITube5Block3 -/
section
namespace Chroma.Short
open Mix Mix.Tile

theorem tube5_part46 : tube5Book.Rows (((groups 6).drop 46).take 23) :=
  Scale.of_batch (zs := [11623616540077044999810325895188013387528377455040579355646793525753158717656498221551555595298,1894613047584426565707251243473568355223363194482836807671962528419972122,248490489331227429335857242756345033290411615146547719360852158988596856211671069,863129659950085,162379592891865720797921713737348069804158988339095225010690960082671836097143154718,11703294573350609844307703969886732,1209034938249528872143736761967039909210331508916853283899809719552207005979,43983214931114877999473774858,565440800785413,63690803326782246958452709714291603457135407556855448787859444650516354867792743924767,13982029967882186001513145722635,9632655363,1413603825668,23466281387344034951975404435345187776912614191887672822339357442194054674689364601234622299165071097713318589250525938128168647199231893780352634169761429264641864298101617808302209759223641773521390188363,1783728204106255027772960535995140821858647318861033589160623617236035866,6801298226648606863496806044455027515122170587771918970005542543128,983651156533476027910939913548570507031073193479755143765170600235039479067,45510727172,2348570871399339847993293743410343530040344317167639925785732878446105,104256539435793981133320,12349342036220412839148677350087349342607787754069386558086869271,370863007263380742,15796809219])
    (by decide +kernel)

end Chroma.Short
end

/- SqDiagonal -/
section
/-! Opposite tips with a common neighbour would give a hexagon
whose vertices at positions zero and four share the fourth corner. -/
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {a b c d p q r s z : V}

omit [DecidableEq V] in
theorem SqTip.common_out {S : Finset V} (t : G.SqTip S a p) (u : G.SqTip S b q)
    (hab : a ≠ b) (hp : z ∈ G.nb p) (hq : z ∈ G.nb q) : z ∉ S :=
  fun e => hab ((t.only e hp).symm.trans (u.only e hq))

theorem Sq.diagonal (h : G.Sq a b c d p q r s)
    (avoid : G.Avoids [early5,early6,early7,early8,early9,early10]) :
    Disjoint (G.nb p) (G.nb r) := by
  apply disjoint_left.mpr
  intro z hp hr
  let v := fun i => [a,p,z,r,c,b].getD i a
  have hout := h.tipP.common_out h.tipR h.ac hp hr
  have ha : ({a,b,c} : Finset V) ⊆ {a,b,c,d} := by
    simp [insert_subset_iff]
  have hb : ({a,p,z,r,c,b} : Finset V) = {z,p,r,a,b,c} := by
    ext
    simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
  have hv : (range 6).image v = {z,p,r,a,b,c} := by
    rw [show range 6 = {0,1,2,3,4,5} by decide,← hb]
    simp only [image_insert,image_singleton]
    rfl
  have hr' : r ∉ ({a,b,c} : Finset V) := fun e => h.outR (ha e)
  have hp' : p ∉ ({r,a,b,c} : Finset V) :=
    fun e => (mem_insert.mp e).elim h.nePR (fun e' => h.outP (ha e'))
  have hz' : z ∉ ({p,r,a,b,c} : Finset V) :=
    fun e => (mem_insert.mp e).elim (G.ne hp).symm (fun e' =>
      (mem_insert.mp e').elim (G.ne hr).symm (fun e'' => hout (ha e'')))
  have inj : Set.InjOn v (↑(range 6) : Set ℕ) := by
    apply card_image_iff.mp
    rw [hv,card_insert_of_notMem hz',card_insert_of_notMem hp',card_insert_of_notMem hr',
      card_insert_of_notMem (by simp [G.ne h.ab,h.ac]),card_pair (G.ne h.bc),card_range]
  have hc : G.Circuit 6 v := by
    refine ⟨by decide,inj,?_⟩
    intro i hi
    interval_cases i
    · exact h.ap
    · exact hp
    · exact G.symm hr
    · exact G.symm h.cr
    · exact G.symm h.bc
    · exact G.symm h.ab
  have hd : d ∉ (range 6).image v := by
    have hd' : d ≠ z := fun e => hout (e ▸ h.tipS.root)
    rw [hv]
    simp [hd',h.tipP.not_of_mem h.tipS.root,h.tipR.not_of_mem h.tipS.root,
      G.ne h.da,h.bd.symm,(G.ne h.cd).symm]
  exact h.toHigh.six_no_share avoid hc (i := 0) (j := 4) (by decide) (by decide)
    (by decide) hd (G.symm h.da) h.cd

end Chroma.Frame
end

/- SqBend -/
section
/-! An adjacent pair of tips sharing a neighbour gives a seven-vertex
shore with five edges leaving it.  The five outer endpoints are distinct. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {a b c d p q r s z : V}

structure SqBend (G : Frame V) (a b c d p q r s z : V) : Prop extends G.Sq a b c d p q r s where
  pz : z ∈ G.nb p
  qz : z ∈ G.nb q

namespace SqBend
variable (h : G.SqBend a b c d p q r s z)
include h

theorem flip : G.SqBend b a d c q p s r z := ⟨h.toSq.flip,h.qz,h.pz⟩

theorem outside : z ∉ ({a,b,c,d} : Finset V) :=
  h.tipP.common_out h.tipQ (G.ne h.ab) h.pz h.qz

theorem seven : G.SqPatch {z,q,p,a,b,c,d} 7 5 := by
  have T := h.tipQ.away h.nePQ.symm (fun e => h.missPQ (G.symm e))
  have P := (h.patch.rise h.cubic h.tipP).rise h.cubic T
  have hz : z ∉ ({q,p,a,b,c,d} : Finset V) := fun e =>
    (mem_insert.mp e).elim (G.ne h.qz).symm
      (fun e' => (mem_insert.mp e').elim (G.ne h.pz).symm h.outside)
  have hs := insert_subset (G.sub h.pz) P.sub
  have hn : ({z,q,p,a,b,c,d} : Finset V).card = 7 := by rw [card_insert_of_notMem hz,P.size]
  refine ⟨hs,hn,le_antisymm ?_ (h.tight _ hs (by omega) (by omega))⟩
  have h2 : 1 < (G.nb z ∩ {q,p,a,b,c,d}).card := one_lt_card_iff.mpr
    ⟨p,q,mem_inter.mpr ⟨G.symm h.pz,by simp⟩,mem_inter.mpr ⟨G.symm h.qz,by simp⟩,h.nePQ⟩
  have hc := G.cross_insert_balance P.sub (G.sub h.pz) hz
  rw [P.cut,h.cubic z (G.sub h.pz)] at hc
  omega

theorem armR : G.SqTip {z,q,p,a,b,c,d} c r := by
  have er : r ≠ z := fun e => h.missPR (e.symm ▸ h.pz)
  refine h.seven.tip h.toHigh (by decide) (by simp) h.cr ?_
  rw [mem_insert,mem_insert,mem_insert]
  exact fun e => e.elim er (fun e' =>
    e'.elim h.neQR.symm (fun e'' => e''.elim h.nePR.symm h.outR))

theorem armS : G.SqTip {z,q,p,a,b,c,d} d s := by
  have H := h.flip.armR
  rw [insert_comm p q,insert_comm b a,pair_comm d c] at H
  exact H

private theorem next {x i j : V} (hx : x ∈ ({z,q,p,a,b,c,d} : Finset V))
    (he : G.nb x ∩ {z,q,p,a,b,c,d} = {i,j}) (hne : i ≠ j) :
    ∃ u, G.SqTip {z,q,p,a,b,c,d} x u := by
  have h1 := h.cubic.cut_one_tip h.seven.sub hx
    (by rw [G.restrict_nb hx,he,card_pair hne])
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (G.nb x \ {z,q,p,a,b,c,d}).card by omega)
  exact ⟨u,h.seven.tip h.toHigh (by decide) hx (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2⟩

theorem armP : ∃ u, G.SqTip {z,q,p,a,b,c,d} p u := by
  exact h.next (i := z) (j := a) (by simp)
    (by rw [Hex.take h.pz,Hex.skip h.missPQ,Hex.skip (G.loop p),h.nbp])
    (fun e => h.outside (e.symm ▸ h.tipP.root))

theorem armQ : ∃ v, G.SqTip {z,q,p,a,b,c,d} q v := by
  have H := h.flip.armP
  rw [insert_comm p q,insert_comm b a,pair_comm d c] at H
  exact H

theorem armZ : ∃ w, G.SqTip {z,q,p,a,b,c,d} z w := by
  have e : G.nb z ∩ {a,b,c,d} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    have T := h.patch.tip h.toHigh (by decide) h2 (G.symm h1) h.outside
    exact h.patch.miss h.toHigh rfl rfl h.tipP T h.pz
  exact h.next (i := q) (j := p) (by simp)
    (by rw [Hex.skip (G.loop z),Hex.take (G.symm h.qz),Hex.take (G.symm h.pz),e,
      insert_empty_eq]) h.nePQ.symm

end SqBend
end Chroma.Frame
end

/- SqEars -/
section
/-! The two ears at an adjacent pair give exactly early11 and early12.
In each case the extra leaf is the endpoint of a third arm. -/
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {a b c d p q r s z u v w : V}

theorem SqPatch.preserved {S : Finset V} (P : G.SqPatch S 7 5) (h : G.High)
    (t : G.SqTip S a u) (t' : G.SqTip S b v) (t'' : G.SqTip S c w)
    (e : v ∈ G.nb u) (ca : c ≠ a) (cb : c ≠ b) :
    G.SqTip (insert v (insert u S)) c w := by
  refine (P.join h.cubic t t' e).tip h (by decide)
    (mem_insert_of_mem (mem_insert_of_mem t''.root)) t''.adj ?_
  rw [mem_insert,mem_insert]
  exact fun he => he.elim (t''.fresh t' cb) (fun he' => he'.elim (t''.fresh t ca) t''.out)

namespace SqBend
variable (h : G.SqBend a b c d p q r s z)
include h

theorem ear11 (tv : G.SqTip {z,q,p,a,b,c,d} q v) (e : v ∈ G.nb r) :
    G.Appears early11 := by
  obtain ⟨w,tw⟩ := h.armZ
  have T := h.seven.preserved h.toHigh h.armR tv tw e
    (fun eq => h.outside (eq.symm ▸ h.tipR.root)) (G.ne h.qz).symm
  have P := (h.seven.join h.cubic h.armR tv e).rise h.cubic T
  refine ⟨_,P.sub,P.has h.cubic early11 [a,b,c,d,p,q,z,r,v,w] a rfl
    (by unfold WellFormed; decide) rfl (by decide) ?_ ?_⟩
  · ext
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,false_or,mem_insert,
      mem_singleton,or_comm,or_left_comm]
  exact ⟨⟨h.ab,G.symm h.da,h.ap,trivial⟩,⟨G.symm h.ab,h.bc,h.bq,trivial⟩,
    ⟨G.symm h.bc,h.cd,h.cr,trivial⟩,⟨h.da,G.symm h.cd,trivial⟩,
    ⟨G.symm h.ap,h.pz,trivial⟩,⟨G.symm h.bq,h.qz,tv.adj,trivial⟩,
    ⟨G.symm h.pz,G.symm h.qz,tw.adj,trivial⟩,⟨G.symm h.cr,e,trivial⟩,
    ⟨tv.edge,G.symm e,trivial⟩,⟨tw.edge,trivial⟩,trivial⟩

theorem ear12 (tw : G.SqTip {z,q,p,a,b,c,d} z w) (e : w ∈ G.nb r) :
    G.Appears early12 := by
  have T := h.seven.preserved h.toHigh h.armR tw h.armS e
    (G.ne h.cd).symm (fun eq => h.outside (eq ▸ h.tipS.root))
  have P := (h.seven.join h.cubic h.armR tw e).rise h.cubic T
  refine ⟨_,P.sub,P.has h.cubic early12 [a,b,c,d,p,q,z,r,w,s] a rfl
    (by unfold WellFormed; decide) rfl (by decide) ?_ ?_⟩
  · ext
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,false_or,mem_insert,
      mem_singleton,or_comm,or_left_comm]
  exact ⟨⟨h.ab,G.symm h.da,h.ap,trivial⟩,⟨G.symm h.ab,h.bc,h.bq,trivial⟩,
    ⟨G.symm h.bc,h.cd,h.cr,trivial⟩,⟨h.da,G.symm h.cd,h.ds,trivial⟩,
    ⟨G.symm h.ap,h.pz,trivial⟩,⟨G.symm h.bq,h.qz,trivial⟩,
    ⟨G.symm h.pz,G.symm h.qz,tw.adj,trivial⟩,⟨G.symm h.cr,e,trivial⟩,
    ⟨tw.edge,G.symm e,trivial⟩,⟨G.symm h.ds,trivial⟩,trivial⟩

theorem sided (tu : G.SqTip {z,q,p,a,b,c,d} p u)
    (tv : G.SqTip {z,q,p,a,b,c,d} q v) (tw : G.SqTip {z,q,p,a,b,c,d} z w) :
    w ∉ G.nb u ∨ w ∉ G.nb v := by
  by_cases e : w ∈ G.nb u
  · have T := h.seven.preserved h.toHigh tu tw tv e h.nePQ.symm (G.ne h.qz)
    exact .inr fun f => tw.not_of_mem tv.root (T.only (mem_insert_self ..) f).symm
  exact .inl e

end SqBend
end Chroma.Frame
end

/- SqSplit -/
section
/-! Either a pair of adjacent tips produces start41, or all six pairs
are separated.  In the latter case the square starts and the four
triangles are the only remaining alternatives. -/
namespace Chroma.Frame
open Finset Short
variable {V : Type} [DecidableEq V] {G : Frame V} {a b c d p q r s z u v w x : V}

namespace SqBend

private theorem exchange {y t : V} (T : G.SqTip {z,q,p,a,b,c,d} y t) :
    G.SqTip {z,p,q,b,a,d,c} y t := by
  rw [insert_comm p q,insert_comm b a,pair_comm d c]
  exact T

variable (h : G.SqBend a b c d p q r s z)
include h

private theorem addBoth (tx : G.SqTip {z,q,p,a,b,c,d} x u)
    (xc : x ≠ c) (xd : x ≠ d) (hr : u ∉ G.nb r) (hs : u ∉ G.nb s) :
    G.SqTip {s,r,z,q,p,a,b,c,d} x u :=
  (tx.away (tx.fresh h.armR xc) (fun e => hr (G.symm e))).away
    (tx.fresh h.armS xd) (fun e => hs (G.symm e))

private theorem directed (avoid : G.Avoids [early5,early6,early7,early8,early9,early10])
    (e11 : ¬ G.Appears early11) (e12 : ¬ G.Appears early12)
    (tu : G.SqTip {z,q,p,a,b,c,d} p u) (tw : G.SqTip {z,q,p,a,b,c,d} z w)
    (uw : w ∉ G.nb u) : G.Appears start41 := by
  have U := h.addBoth tu (h.tipP.not_of_mem h.tipR.root).symm
    (h.tipP.not_of_mem h.tipS.root).symm (disjoint_left.mp (h.diagonal avoid) tu.adj)
    (fun e => e11 (h.flip.ear11 (exchange tu) e))
  have W := h.addBoth tw (fun e => h.outside (e.symm ▸ h.tipR.root))
    (fun e => h.outside (e.symm ▸ h.tipS.root)) (fun e => e12 (h.ear12 tw e))
    (fun e => e12 (h.flip.ear12 (exchange tw) e))
  have T := h.armS.away h.neRS.symm (fun e => h.missRS (G.symm e))
  have P := ((h.seven.rise h.cubic h.armR).rise h.cubic T).rise h.cubic U
  have R := P.rise h.cubic (W.away (W.fresh U (G.ne h.pz).symm)
    (fun e => uw (G.symm e)))
  refine ⟨_,R.sub,R.has h.cubic start41 [a,b,c,d,p,q,z,r,s,u,w] a rfl
    (by unfold WellFormed; decide) rfl (by decide) ?_ ?_⟩
  · ext
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,false_or,mem_insert,
      mem_singleton,or_comm,or_left_comm]
  exact ⟨⟨h.ab,G.symm h.da,h.ap,trivial⟩,⟨G.symm h.ab,h.bc,h.bq,trivial⟩,
    ⟨G.symm h.bc,h.cd,h.cr,trivial⟩,⟨h.da,G.symm h.cd,h.ds,trivial⟩,
    ⟨G.symm h.ap,h.pz,tu.adj,trivial⟩,⟨G.symm h.bq,h.qz,trivial⟩,
    ⟨G.symm h.pz,G.symm h.qz,tw.adj,trivial⟩,⟨G.symm h.cr,trivial⟩,
    ⟨G.symm h.ds,trivial⟩,⟨tu.edge,trivial⟩,⟨tw.edge,trivial⟩,trivial⟩

theorem start41_of_common (avoid : G.Avoids [early5,early6,early7,early8,early9,early10])
    (e11 : ¬ G.Appears early11) (e12 : ¬ G.Appears early12) :
    G.Appears start41 := by
  obtain ⟨u,tu⟩ := h.armP
  obtain ⟨v,tv⟩ := h.armQ
  obtain ⟨w,tw⟩ := h.armZ
  rcases h.sided tu tv tw with e|e
  · exact h.directed avoid e11 e12 tu tw e
  exact h.flip.directed avoid e11 e12 (exchange tv) (exchange tw) e

end SqBend

theorem Sq.bare (h : G.Sq a b c d p q r s)
    (avoid : G.Avoids [early5,early6,early7,early8,early9,early10])
    (e11 : ¬ G.Appears early11) (e12 : ¬ G.Appears early12)
    (e41 : ¬ G.Appears start41) : G.BareSq a b c d p q r s := by
  have near {i j k l A B C D : V} (t : G.Sq i j k l A B C D) :
      Disjoint (G.nb A) (G.nb B) := by
    apply disjoint_left.mpr
    intro z he he'
    have F : G.SqBend i j k l A B C D z := ⟨t,he,he'⟩
    exact e41 (F.start41_of_common avoid e11 e12)
  exact ⟨h,near h,h.diagonal avoid,(near h.turn.turn.turn).symm,near h.turn,
    h.turn.diagonal avoid,near h.turn.turn⟩

theorem High.square_free (h : G.High)
    (avoid : G.Avoids [early5,early6,early7,early8,early9,early10])
    (e11 : ¬ G.Appears early11) (e12 : ¬ G.Appears early12)
    (e41 : ¬ G.Appears start41)
    (h4 : ∀ S ⊆ G.verts, (G.restrict S).Has start4 →
      ∀ x ∈ G.verts \ S, (G.nb x ∩ (G.verts \ S)).card = 2)
    (fold : ∀ {a b c d p q r s}, G.BareSq a b c d p q r s →
      G.HasTri p → G.HasTri q → G.HasTri r → G.HasTri s → False) : ¬ G.HasCircuit 4 := by
  intro hc
  obtain ⟨a,b,c,d,p,q,r,s,H⟩ := h.square hc
  have T := H.bare avoid e11 e12 e41
  have tri {i j k l A B C D : V} (t : G.BareSq i j k l A B C D) : G.HasTri C :=
    by_contra fun hn => t.noC9 hn h4
  exact fold T (tri T.turn.turn) (tri T.turn.turn.turn) (tri T) (tri T.turn)

end Chroma.Frame
end

/- OpenInterior -/
section
namespace Chroma.Short.OpenExit
open Finset OS PortAtlas

/-- A mask of permitted sums with a distinguished exit of colour zero.
The unique old neighbour at that exit has colour one. -/
structure Interior (R : Table) (y : ℕ) (P : List ℕ) (m : ℕ) : Prop where
  width : (slots R).count y = 2
  choose : ∀ r : ℕ → ℕ, m.testBit (project r P) = true →
    ∃ c : ℕ → Hue, LegalOn R c ∧ c y = 0 ∧ (typed R y).image c = {1} ∧
      ∀ i < R.length, (typed R i).card ≠ 3 → i ≠ y →
        c i = topHue ∧ (innerSum R c i + r i) % 3 ≠ 0

def checkInterior (R : Table) (y : ℕ) (P : List ℕ) (m : ℕ) (ws : List ℕ) : Bool :=
  checksTable R && decide ((slots R).count y = 2 ∧
    ∀ i ∈ range R.length, (typed R i).card ≠ 3 → i ≠ y → i ∈ P) &&
  ws.all (checksWord R P) &&
  ws.all (fun w => decide (pickHue w y = 0 ∧ (typed R y).image (pickHue w) = {1})) &&
  (m &&& masks R P ws == m)

theorem checked {R : Table} {y m : ℕ} {P ws : List ℕ}
    (h : checkInterior R y P m ws = true) : Interior R y P m := by
  simp only [checkInterior,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ht,hy,hp⟩,hw⟩,hb⟩,hm⟩ := h
  refine ⟨hy,?_⟩
  intro r hr
  have he := congrArg (fun n : ℕ => n.testBit (project r P)) hm
  simp only [Nat.testBit_and,hr,Bool.true_and] at he
  obtain ⟨w,mem,hl,hg⟩ := masks_sound ht hw he
  obtain ⟨hc,hs⟩ := of_decide_eq_true (List.all_eq_true.mp hb w mem)
  exact ⟨_,hl,hc,hs,fun i hi hd hn => hg i (hp i (mem_range.mpr hi) hd hn)⟩

/-- Trit zero is the sum at a second double exit. The signed difference
on the other four exits may be zero or two. -/
def signedMask := formBits 5 [3,632]

end Chroma.Short.OpenExit
end

/- OpenExitSigned -/
section
namespace Chroma.Short.OpenExit
open Finset PortAtlas

def diff (f g s t : ℕ) := (2 + (f+s) + 2*(g+t)) % 3

/-- At the ordered exits the two forms have coefficients
(1,0,0,0,0) and (0,1,2,1,2), and constant terms zero and two. -/
theorem signed_bit {r : ℕ → ℕ} {b f g s t : ℕ}
    (hb : r b % 3 ≠ 0) (h : diff (r f) (r g) (r s) (r t) ≠ 0) :
    signedMask.testBit (project r [b,f,g,s,t]) = true := by
  let p := [b,f,g,s,t]
  let z := project r p
  have h0 : digit3 z 0 = r b % 3 := (project_digit r p 0 (by simp [p])).symm
  have h1 : digit3 z 1 = r f % 3 := (project_digit r p 1 (by simp [p])).symm
  have h2 : digit3 z 2 = r g % 3 := (project_digit r p 2 (by simp [p])).symm
  have h3 : digit3 z 3 = r s % 3 := (project_digit r p 3 (by simp [p])).symm
  have h4 : digit3 z 4 = r t % 3 := (project_digit r p 4 (by simp [p])).symm
  refine (formBits_iff (show z < 3^5 from project_lt r p)).mpr ?_
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · simp only [affineValue,sum_range_succ,sum_range_zero]
    change (0 + (0 + 1 * digit3 z 0 + 0 * digit3 z 1 + 0 * digit3 z 2 +
      0 * digit3 z 3 + 0 * digit3 z 4)) % 3 ≠ 0
    simpa only [h0,one_mul,zero_mul,add_zero,zero_add,Nat.mod_mod] using hb
  simp only [affineValue,sum_range_succ,sum_range_zero]
  change (2 + (0 + 0 * digit3 z 0 + 1 * digit3 z 1 + 2 * digit3 z 2 +
    1 * digit3 z 3 + 2 * digit3 z 4)) % 3 ≠ 0
  rw [h1,h2,h3,h4,zero_mul,one_mul,one_mul]
  unfold diff at h
  omega

private theorem triple {x y z x' y' z' r : ℕ}
    (hx : (x+x') % 3 = r) (hy : (y+y') % 3 = r) (hz : (z+z') % 3 = r) :
    ((x+(y+z)) + (x'+(y'+z'))) % 3 = 0 := by omega

/-- The signed difference cannot vanish twice, because in both groups of
three the corresponding pair sums are constant modulo three. -/
theorem signed_pair {w v : ℕ → Hue} {h i j k l m r : ℕ}
    (hc : ∀ x ∈ [h,i,j,k,l,m], ((w x).val + (v x).val) % 3 = r) :
    diff (w h).val (w i).val ((w j).val+(w k).val) ((w l).val+(w m).val) ≠ 0 ∨
    diff (v h).val (v i).val ((v j).val+(v k).val) ((v l).val+(v m).val) ≠ 0 := by
  have h₁ := triple (hc h (by simp)) (hc j (by simp)) (hc k (by simp))
  have h₂ := triple (hc i (by simp)) (hc l (by simp)) (hc m (by simp))
  unfold diff
  omega

end Chroma.Short.OpenExit
end

/- OpenExitWires -/
section
namespace Chroma.Short.OpenExit
open Finset OS

variable {R W : Table} {p P : List ℕ} {a b y : ℕ}

def spare (p : List ℕ) (y : ℕ) : List ℕ :=
  (List.range p.length).filter fun k => p.getD k 0 != y

structure Picked (W : Table) (p : List ℕ) (y a b : ℕ) : Prop where
  ends : (gateSet p y).image (fun k => (slots W).getD k 0) = {a,b}
  rest : ((spare p y).map (fun k => (slots W).getD k 0)).Perm (openRest W a b)

/-- The two actual wires at y are removed by position, so that other
wires at the same exterior vertices remain present with their multiplicities. -/
theorem pick (h : Wiring R W p) (hw : (slots R).count y = 2)
    (hab : a < b) (ha : (a,y) ∈ (slots W).zip p) (hb : (b,y) ∈ (slots W).zip p) :
    Picked W p y a b := by
  obtain ⟨i,hi,hix,hiy⟩ := (gate_zip h.len).mp ha
  obtain ⟨j,hj,hjx,hjy⟩ := (gate_zip h.len).mp hb
  have ne : i ≠ j := fun e => hab.ne (hix.symm.trans (e.symm ▸ hjx))
  have he : gateSet p y = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact mem_gateSet.mpr ⟨hi,hiy⟩
      rw [mem_singleton] at hk
      subst k
      exact mem_gateSet.mpr ⟨hj,hjy⟩
    rw [gateSet_card,h.perm.count_eq,hw,card_pair ne]
  refine ⟨by rw [he,image_insert,image_singleton,hix,hjx],?_⟩
  have nd : (i :: j :: spare p y).Nodup := by
    have ni : i ∉ spare p y := fun h => (bne_iff_ne.mp (List.mem_filter.mp h).2) hiy
    have nj : j ∉ spare p y := fun h => (bne_iff_ne.mp (List.mem_filter.mp h).2) hjy
    exact List.nodup_cons.mpr ⟨by simp [ne,ni],
      List.nodup_cons.mpr ⟨nj,List.nodup_range.filter _⟩⟩
  have perm : (i :: j :: spare p y).Perm (List.range p.length) := by
    refine (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr fun k => ?_
    simp only [List.mem_cons,spare,List.mem_filter,bne_iff_ne,List.mem_range]
    constructor
    · rintro (rfl | rfl | ⟨hk,_⟩) <;> assumption
    intro hk
    by_cases hy : p.getD k 0 = y
    · have hm := mem_gateSet.mpr ⟨hk,hy⟩
      rw [he,mem_insert,mem_singleton] at hm
      exact hm.imp_right Or.inl
    exact .inr (.inr ⟨hk,hy⟩)
  have hm := perm.map (fun k => (slots W).getD k 0)
  rw [List.map_cons,List.map_cons,hix,hjx,h.len,gate_list] at hm
  simpa only [List.erase_cons_head,openRest] using (hm.erase a).erase b

private theorem reorder {f : ℕ → ℕ} {l t : List ℕ} (h : (l.map f).Perm t) :
    ∃ q : List ℕ, q.Perm l ∧ q.map f = t := by
  induction t generalizing l with
  | nil =>
    have he := h.length_eq
    simp only [List.length_map,List.length_nil,List.length_eq_zero_iff] at he
    subst l
    exact ⟨[],.refl _,rfl⟩
  | cons x t ih =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (h.symm.subset List.mem_cons_self)
    have hp := List.perm_cons_erase ha
    have ht := (hp.symm.map f).trans h
    rw [List.map_cons,List.perm_cons] at ht
    obtain ⟨q,hq,hf⟩ := ih ht
    exact ⟨a :: q,(hq.cons a).trans hp.symm,by rw [List.map_cons,hf]⟩

def grouped (w : ℕ → Hue) (i : ℕ) : List ℕ → List ℕ → ℕ
  | j :: js, x :: xs => (if j = i then (w x).val else 0) + grouped w i js xs
  | _, _ => 0

private theorem grouped_sum (w : ℕ → Hue) (i : ℕ) (q : List ℕ) (f g : ℕ → ℕ) :
    grouped w i (q.map f) (q.map g) =
      ((q.filter (fun k => f k == i)).map (fun k => (w (g k)).val)).sum := by
  induction q with
  | nil => rfl
  | cons k q ih =>
    by_cases he : f k = i <;> simp [grouped,ih,he]

/-- Arbitrarily reorder the remaining wires according to their specified
interior labels. The same ordering of exterior labels works for every colouring. -/
theorem Picked.order (e : Picked W p y a b) (h : Wiring R W p)
    (hp : ((slots R).filter (· != y)).Perm P) :
    ∃ l : List ℕ, l.length = P.length ∧ l.Perm (openRest W a b) ∧
      ∀ (w : ℕ → Hue) i, i ≠ y → gateSum p (slots W) w i = grouped w i P l := by
  obtain ⟨q,hq,rfl⟩ := reorder ((h.rest_perm y).trans hp)
  refine ⟨q.map (fun k => (slots W).getD k 0),by rw [List.length_map,List.length_map],
    (hq.map _).trans e.rest,?_⟩
  intro w i hi
  have hf := hq.filter (fun k => p.getD k 0 == i)
  have he : ((spare p y).filter (fun k => p.getD k 0 == i)).toFinset = gateSet p i := by
    ext k
    simp only [List.mem_toFinset,List.mem_filter,spare,List.mem_range,beq_iff_eq,bne_iff_ne,
      mem_gateSet]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩
  unfold spare at he
  rw [grouped_sum,(hf.map _).sum_eq,
    ← List.sum_toFinset _ ((List.nodup_range.filter _).filter _),he]
  rfl

end Chroma.Short.OpenExit
end

/- OpenExitTables -/
section
namespace Chroma.Short.OpenExit
open OS

def Nine (R : Table) (y n : ℕ) : Prop :=
  ∃ role < n, ∃ f s t u : ℕ, [y,f,s,t,u].Nodup ∧
    ((slots R).filter (· != y)).Perm [f,s,s,t,t,u,u] ∧
      Interior R y [f,s,t,u] (roleMask role)

def Ten (R : Table) (y : ℕ) : Prop :=
  ∃ b f g s t : ℕ, [y,b,f,g,s,t].Nodup ∧
    ((slots R).filter (· != y)).Perm [b,b,f,g,s,s,t,t] ∧
      Interior R y [b,f,g,s,t] signedMask

theorem choices4 (y : ℕ) (hy : y ∈ double4) : Nine start4 y 6 := by
  simp only [double4,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact ⟨4,by decide,0,6,7,8,by decide,by decide,
      checked (ws := [260167,259207,260231]) (by decide +kernel)⟩
  · exact ⟨4,by decide,0,4,7,8,by decide,by decide,
      checked (ws := [248647,247627,248651]) (by decide +kernel)⟩
  · exact ⟨5,by decide,0,4,6,8,by decide,by decide,
      checked (ws := [210823,210763,210827]) (by decide +kernel)⟩
  · exact ⟨5,by decide,0,4,6,7,by decide,by decide,
      checked (ws := [63367,63307,63371]) (by decide +kernel)⟩

theorem choices41 (y : ℕ) (hy : y ∈ double41) : Nine start41 y 4 := by
  simp only [double41,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact ⟨0,by decide,5,8,9,10,by decide,by decide,
      checked (ws := [4136081,4132379,4140443,4135961,4132499,4140179,4140059,4136473,4132251]) (by decide +kernel)⟩
  · exact ⟨1,by decide,5,7,9,10,by decide,by decide,
      checked (ws := [3992678,3984967,3988551,3989063,3992647]) (by decide +kernel)⟩
  · exact ⟨2,by decide,5,7,8,10,by decide,by decide,
      checked (ws := [3403144,3394850,3394971,3403042,3394835,3394955]) (by decide +kernel)⟩
  · exact ⟨3,by decide,5,7,8,9,by decide,by decide,
      checked (ws := [1039513,1039431,1039463,1039499]) (by decide +kernel)⟩

theorem choices6 (y : ℕ) (hy : y ∈ double6) : Ten start6 y := by
  simp only [double6,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact ⟨7,2,5,8,9,by decide,by decide,
      checked (ws := [1035569,1035377,1035825,1035889,1035441,1035697]) (by decide +kernel)⟩
  · exact ⟨6,5,2,9,8,by decide,by decide,
      checked (ws := [998708,998516,998964,999028,998580,998836]) (by decide +kernel)⟩
  · exact ⟨9,5,2,6,7,by decide,by decide,
      checked (ws := [851060,851057,851064,851065,851058,851062]) (by decide +kernel)⟩
  · exact ⟨8,2,5,7,6,by decide,by decide,
      checked (ws := [261428,261425,261432,261433,261426,261430]) (by decide +kernel)⟩

end Chroma.Short.OpenExit
end

/- OpenExitPaint -/
section
namespace Chroma.Short.OpenExit
open Finset OS PortAtlas
variable {R W : Table} {p P : List ℕ} {a b y m : ℕ} {c w : ℕ → Hue}

private theorem image_colour {J : Finset ℕ} {B : Prop} [Decidable B] {n : ℕ}
    (hc : c y = 0) (hy : y ∈ J ↔ B) (hj : J.card = 3 - n)
    (ht : ∀ i ∈ J, i ≠ y → c i = topHue) :
    J.image c = (if B then {0} else ∅) ∪
      (if n + (if B then 1 else 0) < 3 then {topHue} else ∅) := by
  have hi : J.image c = (if B then {0} else ∅) ∪ (J.erase y).image c := by
    by_cases h : B
    · rw [ite_eq_left h,singleton_union,← hc,← image_insert,insert_erase (hy.mpr h)]
    rw [ite_eq_right h,empty_union,erase_eq_of_notMem (mt hy.mp h)]
  rw [hi]
  have hp : (J.erase y).Nonempty ↔ n + (if B then 1 else 0) < 3 := by
    rw [← card_pos]
    by_cases h : B
    · rw [ite_eq_left h,card_erase_of_mem (hy.mpr h),hj]
      omega
    rw [ite_eq_right h,erase_eq_of_notMem (mt hy.mp h),hj]
    omega
  by_cases hn : (J.erase y).Nonempty
  · rw [ite_eq_left (hp.mp hn)]
    have he : (J.erase y).image c = {topHue} := by
      ext x
      rw [mem_image,mem_singleton]
      constructor
      · rintro ⟨i,h,rfl⟩
        exact ht i (mem_erase.mp h).2 (mem_erase.mp h).1
      rintro rfl
      obtain ⟨i,h⟩ := hn
      exact ⟨i,h,ht i (mem_erase.mp h).2 (mem_erase.mp h).1⟩
    rw [he]
  rw [ite_eq_right (mt hp.mpr hn),not_nonempty_iff_eq_empty.mp hn,image_empty]

private theorem Picked.exterior (e : Picked W p y a b) (h : Wiring R W p)
    (hc : c y = 0) (ht : ∀ i < R.length, (typed R i).card ≠ 3 → i ≠ y → c i = topHue)
    (i : ℕ) (hi : i < W.length) : gateHues (slots W) p c i = openHues W a b i := by
  let J := (gateSet (slots W) i).image (fun k => p.getD k 0)
  have hy : y ∈ J ↔ i = a ∨ i = b := by
    have hj : y ∈ J ↔ i ∈ (gateSet p y).image (fun k => (slots W).getD k 0) := by
      constructor
      · intro hm
        obtain ⟨k,hk,he⟩ := mem_image.mp hm
        obtain ⟨hk,hk'⟩ := mem_gateSet.mp hk
        exact mem_image.mpr ⟨k,mem_gateSet.mpr ⟨h.len.symm ▸ hk,he⟩,hk'⟩
      intro hm
      obtain ⟨k,hk,he⟩ := mem_image.mp hm
      obtain ⟨hk,hk'⟩ := mem_gateSet.mp hk
      exact mem_image.mpr ⟨k,mem_gateSet.mpr ⟨h.len ▸ hk,he⟩,hk'⟩
    rw [hj,e.ends,mem_insert,mem_singleton]
  have hj : J.card = 3 - (typed W i).card := by
    dsimp only [J]
    rw [card_image_of_injOn (h.slot_inj i),gateSet_card,slot_count hi]
  have he : gateHues (slots W) p c i = J.image c := by
    dsimp only [J]
    rw [image_image]
    rfl
  rw [he]
  refine image_colour hc hy hj ?_
  intro j hm hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
  have hu : k < p.length := h.len.symm ▸ (mem_gateSet.mp hk).1
  have hd := List.count_pos_iff.mpr (h.perm.subset (gate_getD_mem hu))
  rw [slot_count (h.small hu)] at hd
  exact ht _ (h.small hu) (by omega) hn

theorem Interior.paint (hr : Interior R y P m) (h : Wiring R W p) (e : Picked W p y a b)
    (hw : WLit W a b w)
    (hm : m.testBit (project (gateSum p (slots W) w) P) = true) :
    ∃ c w, GateFit R W p c w := by
  obtain ⟨c,hl,hc,hs,ht⟩ := hr.choose _ hm
  have marks (i : ℕ) (hi : i < W.length) := hw.marks i hi
  have real (i : ℕ) (hi : i < W.length) :
      w i ∉ gateHues (slots W) p c i ∧
      ((typed W i).image w ∪ gateHues (slots W) p c i).card = 2 := by
    rw [e.exterior h hc (fun j hj hd hn => (ht j hj hd hn).1) i hi]
    exact marks i hi
  refine ⟨c,w,⟨hl,?_⟩,hw.legal,fun i hi _ => ⟨(real i hi).1,.inl (real i hi).2⟩⟩
  intro i hi hd
  refine ⟨?_,?_⟩
  · intro hi'
    obtain ⟨k,hk,he⟩ := mem_image.mp hi'
    obtain ⟨hk,he'⟩ := mem_gateSet.mp hk
    exact (real _ (h.outside hk)).1
      (mem_image.mpr ⟨k,mem_gateSet.mpr ⟨h.len ▸ hk,rfl⟩,(congrArg c he').trans he.symm⟩)
  by_cases he : i = y
  · subst i
    left
    have hy : gateHues p (slots W) w y = {w a,w b} := by
      have he := congrArg (Finset.image w) e.ends
      rw [image_image,image_insert,image_singleton] at he
      exact he
    rw [hs,hy,singleton_union]
    exact hw.pair
  exact .inr (ht i hi hd he)

end Chroma.Short.OpenExit
end

/- OpenExitUse -/
section
namespace Chroma.Short.OpenExit
open Finset OS PortAtlas
variable {R W : Table} {p : List ℕ} {a b y n : ℕ}

private theorem uncons {l : List ℕ} {k : ℕ} (h : l.length = k+1) :
    ∃ x t, l = x :: t ∧ t.length = k := by
  cases l with
  | nil => simp at h
  | cons x t => exact ⟨x,t,rfl,Nat.succ.inj h⟩

private theorem seven {l : List ℕ} (h : l.length = 7) :
    ∃ a b c d e f g, l = [a,b,c,d,e,f,g] := by
  obtain ⟨a,t1,rfl,h1⟩ := uncons h
  obtain ⟨b,t2,rfl,h2⟩ := uncons h1
  obtain ⟨c,t3,rfl,h3⟩ := uncons h2
  obtain ⟨d,t4,rfl,h4⟩ := uncons h3
  obtain ⟨e,t5,rfl,h5⟩ := uncons h4
  obtain ⟨f,t6,rfl,h6⟩ := uncons h5
  obtain ⟨g,t7,rfl,h7⟩ := uncons h6
  rw [List.length_eq_zero_iff.mp h7]
  exact ⟨a,b,c,d,e,f,g,rfl⟩

theorem Nine.fit (h : Wiring R W p) (hr : Nine R y n)
    (hab : a < b) (ha : (a,y) ∈ (slots W).zip p) (hb : (b,y) ∈ (slots W).zip p)
    (hw : Resp9 n W a b) : ∃ c w, GateFit R W p c w := by
  obtain ⟨role,hrole,F,S,T,U,nd,perm,int⟩ := hr
  have e := pick h int.width hab ha hb
  obtain ⟨l,hl,hp,hg⟩ := e.order h perm
  obtain ⟨f,g,i,j,k,u,v,rfl⟩ := seven hl
  obtain ⟨w,lit,ok⟩ := hw role hrole f g i j k u v hp
  have hf : (w f).val < 3 := by
    have ne : (w f).val ≠ 3 :=
      fun he => lit.finite f (hp.subset List.mem_cons_self) (Fin.ext he)
    omega
  refine int.paint h e lit ?_
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
    and_true,not_or,not_false_eq_true] at nd
  obtain ⟨⟨yf,ys,yt,yu⟩,⟨fs,ft,fu⟩,⟨st,su⟩,tu⟩ := nd
  simp only [project,hg w F (Ne.symm yf),hg w S (Ne.symm ys),hg w T (Ne.symm yt),hg w U (Ne.symm yu)]
  simp [grouped,fs,(Ne.symm fs),ft,(Ne.symm ft),fu,(Ne.symm fu),st,(Ne.symm st),su,(Ne.symm su),tu,(Ne.symm tu)]
  unfold accept at ok
  convert ok using 2
  omega

theorem Ten.fit (h : Wiring R W p) (hr : Ten R y)
    (hab : a < b) (ha : (a,y) ∈ (slots W).zip p) (hb : (b,y) ∈ (slots W).zip p)
    (hw : Resp10 W a b) : ∃ c w, GateFit R W p c w := by
  obtain ⟨B,F,G,S,T,nd,perm,int⟩ := hr
  have e := pick h int.width hab ha hb
  obtain ⟨l,hl,hp,hg⟩ := e.order h perm
  obtain ⟨f,t,rfl,ht⟩ := uncons (show l.length = 7+1 from hl)
  obtain ⟨g,i,j,k,u,v,z,rfl⟩ := seven ht
  obtain ⟨w,w',r,lit,lit',nz,nz',pairs⟩ := hw f g i j k u v z hp
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
    and_true,not_or,not_false_eq_true] at nd
  obtain ⟨⟨yb,yf,yg,ys,yt⟩,⟨bf,bg,bs,bt⟩,⟨fg,fs,ft⟩,⟨gs,gt⟩,st⟩ := nd
  have good (x : ℕ → Hue) (hx : WLit W a b x)
      (hn : ((x f).val + (x g).val) % 3 ≠ 0)
      (hd : diff (x i).val (x j).val ((x k).val + (x u).val) ((x v).val + (x z).val) ≠ 0) :
      ∃ c w, GateFit R W p c w := by
    refine int.paint h e hx (signed_bit ?_ ?_)
    · rw [hg x B (Ne.symm yb)]
      simpa [grouped,(Ne.symm bf),(Ne.symm bg),(Ne.symm bs),(Ne.symm bt)] using hn
    rw [hg x F (Ne.symm yf),hg x G (Ne.symm yg),hg x S (Ne.symm ys),hg x T (Ne.symm yt)]
    simpa [grouped,bf,bg,bs,bt,fg,(Ne.symm fg),fs,(Ne.symm fs),ft,(Ne.symm ft),
      gs,(Ne.symm gs),gt,(Ne.symm gt),st,(Ne.symm st)] using hd
  exact (signed_pair pairs).elim (good w lit nz) (good w' lit' nz')

end Chroma.Short.OpenExit
end

/- OpenResp -/
section
namespace Chroma.Short
open Finset OpenExit

variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {W : Table} {f g : ℕ → V} {p : List ℕ} {m : ℕ}

theorem open4_fit (h : Wiring start4 W p) (hp : OpenPair W p double4 m)
    (hr : ∀ a b, a < b → b < 16 → m.testBit (a*16+b) = true → Resp9 6 W a b) :
    ∃ c w, GateFit start4 W p c w := by
  obtain ⟨y,a,b,hy,hab,hb,ha,he,hm⟩ := hp
  exact (choices4 y hy).fit h hab ha he (hr a b hab hb hm)

theorem open4_fill (h : Wired G start4 W f g p) (hc : G.Cubic) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models start4 f) (mw : (G.restrict (G.verts \ S)).Models W g)
    (hw : WellFormed W) (hp : OpenPair W p double4 m)
    (hr : ∀ a b, a < b → b < 16 → m.testBit (a*16+b) = true → Resp9 6 W a b) :
    G.Filled := by
  obtain ⟨c,w,hm⟩ := open4_fit h.toWiring hp hr
  exact h.fill hc hs mr mw start4_starts.1 hw hm

theorem open41_fit (h : Wiring start41 W p) (hp : OpenPair W p double41 m)
    (hr : ∀ a b, a < b → b < 16 → m.testBit (a*16+b) = true → Resp9 4 W a b) :
    ∃ c w, GateFit start41 W p c w := by
  obtain ⟨y,a,b,hy,hab,hb,ha,he,hm⟩ := hp
  exact (choices41 y hy).fit h hab ha he (hr a b hab hb hm)

theorem open41_fill (h : Wired G start41 W f g p) (hc : G.Cubic) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models start41 f) (mw : (G.restrict (G.verts \ S)).Models W g)
    (hw : WellFormed W) (hp : OpenPair W p double41 m)
    (hr : ∀ a b, a < b → b < 16 → m.testBit (a*16+b) = true → Resp9 4 W a b) :
    G.Filled := by
  obtain ⟨c,w,hm⟩ := open41_fit h.toWiring hp hr
  exact h.fill hc hs mr mw start41_starts.1 hw hm

theorem open6_fit (h : Wiring start6 W p) (hp : OpenPair W p double6 m)
    (hr : ∀ a b, a < b → b < 16 → m.testBit (a*16+b) = true → Resp10 W a b) :
    ∃ c w, GateFit start6 W p c w := by
  obtain ⟨y,a,b,hy,hab,hb,ha,he,hm⟩ := hp
  exact (choices6 y hy).fit h hab ha he (hr a b hab hb hm)

theorem open6_fill (h : Wired G start6 W f g p) (hc : G.Cubic) (hs : S ⊆ G.verts)
    (mr : (G.restrict S).Models start6 f) (mw : (G.restrict (G.verts \ S)).Models W g)
    (hw : WellFormed W) (hp : OpenPair W p double6 m)
    (hr : ∀ a b, a < b → b < 16 → m.testBit (a*16+b) = true → Resp10 W a b) :
    G.Filled := by
  obtain ⟨c,w,hm⟩ := open6_fit h.toWiring hp hr
  exact h.fill hc hs mr mw start6_starts.1 hw hm

end Chroma.Short
end

/- FoldSpokes -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y p q : Fin 4 → V}

/-- Square with independent tips having disjoint neighbourhoods. -/
structure FoldSpokes (G : Frame V) (x y : Fin 4 → V) : Prop extends G.High where
  row : ∀ i, G.nb (x i) = {x (i-1),x (i+1),y i}
  far : ∀ {i j}, i ≠ j → Disjoint (G.nb (y i)) (G.nb (y j))
  miss : ∀ i j, y j ∉ G.nb (y i)

structure FoldFan (G : Frame V) (x y p q : Fin 4 → V) : Prop extends G.FoldSpokes x y where
  ep : ∀ i, p i ∈ G.nb (y i)
  eq : ∀ i, q i ∈ G.nb (y i)
  pq : ∀ i, q i ∈ G.nb (p i)

namespace FoldSpokes
variable (h : G.FoldSpokes x y)
include h

theorem ex (i) : x i ∈ G.nb (y i) :=
  G.symm (by rw [h.row]; simp)

theorem same {i j : Fin 4} {z : V} (hi : z ∈ G.nb (y i)) (hj : z ∈ G.nb (y j)) :
    i = j :=
  by_contra fun e => disjoint_left.mp (h.far e) hi hj

theorem injX : Function.Injective x :=
  fun i j e => h.same (h.ex i) (e.symm ▸ h.ex j)

theorem injY : Function.Injective y :=
  fun i _ e => h.same (h.ex i) (e ▸ h.ex i)

theorem xy (i j) : x i ≠ y j :=
  fun e => h.miss i j (e ▸ h.ex i)

theorem no_tip_nbr {i : Fin 4} {w z : V} (hw : w ∈ G.nb (y i))
    (hz : z ∈ G.nb (y i)) (he : z ∈ G.nb w) (j : Fin 4) : x j ≠ w := by
  rintro rfl
  have hn := G.ne he
  rw [h.row,mem_insert,mem_insert,mem_singleton] at he
  have hj : j = i := h.same (h.ex j) hw
  rcases he with rfl | rfl | rfl
  · exact hn (congrArg x (hj.trans (h.same (h.ex (j-1)) hz).symm))
  · exact hn (congrArg x (hj.trans (h.same (h.ex (j+1)) hz).symm))
  exact h.miss i j hz

theorem fan (ht : ∀ i, G.HasTri (y i)) : ∃ p q, G.FoldFan x y p q := by
  choose p hp q hq he using ht
  exact ⟨p,q,h,hp,hq,he⟩

end FoldSpokes

theorem BareSq.fold_spokes {a b c d p q r s : V} (h : G.BareSq a b c d p q r s) :
    G.FoldSpokes ![a,b,c,d] ![p,q,r,s] := by
  have tip (i : Fin 4) : G.SqTip {a,b,c,d} (![a,b,c,d] i) (![p,q,r,s] i) := by
    fin_cases i
    · exact h.tipP
    · exact h.tipQ
    · exact h.tipR
    · exact h.tipS
  refine ⟨h.toHigh,?_,?_,fun i j => h.patch.miss h.toHigh rfl rfl (tip i) (tip j)⟩
  · intro i
    rw [insert_comm]
    fin_cases i
    · exact h.nba
    · exact h.nbb
    · exact h.nbc
    · exact h.nbd
  intro i j hn
  fin_cases i <;> fin_cases j
  · exact (hn rfl).elim
  · exact h.farPQ
  · exact h.farPR
  · exact h.farPS
  · exact h.farPQ.symm
  · exact (hn rfl).elim
  · exact h.farQR
  · exact h.farQS
  · exact h.farPR.symm
  · exact h.farQR.symm
  · exact (hn rfl).elim
  · exact h.farRS
  · exact h.farPS.symm
  · exact h.farQS.symm
  · exact h.farRS.symm
  · exact (hn rfl).elim

end Chroma.Frame
end

/- FoldFan -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y p q : Fin 4 → V}

def foldWing (y p q : Fin 4 → V) (i : Fin 4) : Finset V := {y i,p i,q i}
def foldRest (G : Frame V) (x y p q : Fin 4 → V) : Finset V :=
  G.verts \ (univ.image x ∪ univ.biUnion (foldWing y p q))

namespace FoldFan
variable (h : G.FoldFan x y p q)
include h

theorem xp (i j) : x i ≠ p j := h.no_tip_nbr (h.ep j) (h.eq j) (h.pq j) i
theorem xq (i j) : x i ≠ q j := h.no_tip_nbr (h.eq j) (h.ep j) (G.symm (h.pq j)) i
theorem yp (i j) : y i ≠ p j := fun e => h.miss j i (e.symm ▸ h.ep j)
theorem yq (i j) : y i ≠ q j := fun e => h.miss j i (e.symm ▸ h.eq j)
theorem neq (i j) : p i ≠ q j := by
  intro e
  have he : i = j := h.same (h.ep i) (e.symm ▸ h.eq j)
  exact G.ne (h.pq j) ((congrArg p he.symm).trans e)
theorem injP : Function.Injective p :=
  fun i j e => h.same (h.ep i) (e.symm ▸ h.ep j)
theorem injQ : Function.Injective q :=
  fun i j e => h.same (h.eq i) (e.symm ▸ h.eq j)

theorem nbY (i) : G.nb (y i) = {x i,p i,q i} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset (h.ex i)
    (insert_subset (h.ep i) (singleton_subset_iff.mpr (h.eq i))))
  rw [card_insert_of_notMem (by simp [h.xp,h.xq]),card_pair (h.neq i i)]
  exact G.bound _

theorem wing_sub (i) : foldWing y p q i ⊆ G.verts :=
  insert_subset (G.src (h.ep i)) (insert_subset (G.sub (h.ep i))
    (singleton_subset_iff.mpr (G.sub (h.eq i))))

theorem wing_card (i) : (foldWing y p q i).card = 3 := by
  rw [foldWing,card_insert_of_notMem (by simp [h.yp,h.yq]),card_pair (h.neq i i)]

theorem wing_cut (i) : G.cross (foldWing y p q i) = 3 := by
  have hs := (insert_subset_iff.mp (h.wing_sub i)).2
  have ht : ({p i,q i} : Finset V) ⊆ G.nb (y i) :=
    insert_subset (h.ep i) (singleton_subset_iff.mpr (h.eq i))
  have he := G.cross_insert_balance hs (G.src (h.ep i)) (by simp [h.yp,h.yq])
  rw [inter_eq_right.mpr ht,card_pair (h.neq i i),h.cubic.cross_pair (h.pq i),
    h.cubic _ (G.src (h.ep i))] at he
  unfold foldWing
  omega

theorem wing_disj {i j} (hn : i ≠ j) : Disjoint (foldWing y p q i) (foldWing y p q j) := by
  refine disjoint_left.mpr ?_
  intro z hz hw
  simp only [foldWing,mem_insert,mem_singleton] at hz hw
  rcases hz with rfl | rfl | rfl
  · exact hw.elim (fun e => hn (h.injY e)) (fun e => e.elim (h.yp i j) (h.yq i j))
  · exact hw.elim (h.yp j i).symm (fun e => e.elim (fun a => hn (h.injP a)) (h.neq i j))
  exact hw.elim (h.yq j i).symm (fun e => e.elim (h.neq j i).symm (fun a => hn (h.injQ a)))

theorem wing_far {i j} (hn : i ≠ j) {z w}
    (hz : z ∈ foldWing y p q i) (hw : w ∈ foldWing y p q j) : w ∉ G.nb z :=
  h.no_triangle_pair (h.wing_sub i) (h.wing_sub j) (h.wing_disj hn) (h.wing_card i)
    (h.wing_card j) ((h.cubic.boundary (h.wing_sub i)).trans (h.wing_cut i))
    ((h.cubic.boundary (h.wing_sub j)).trans (h.wing_cut j)) hz hw

theorem rest_card : (G.foldRest x y p q).card + 16 = G.verts.card := by
  have hsub : univ.image x ∪ univ.biUnion (foldWing y p q) ⊆ G.verts := by
    apply union_subset
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact G.sub (h.ex i)
    intro z hz
    obtain ⟨i,_,hz⟩ := mem_biUnion.mp hz
    exact h.wing_sub i hz
  have hd : Disjoint (univ.image x) (univ.biUnion (foldWing y p q)) := by
    refine disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,hm⟩ := mem_biUnion.mp hw
    simp [foldWing,h.xy,h.xp,h.xq] at hm
  have he := card_sdiff_add_card_eq_card hsub
  rw [card_union_of_disjoint hd,card_image_of_injective _ h.injX,
    card_biUnion (fun i _ j _ hn => h.wing_disj hn)] at he
  simpa only [foldRest,h.wing_card,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] using he

omit h in
theorem rest_iff {z : V} : z ∈ G.foldRest x y p q ↔
    z ∈ G.verts ∧ (∀ i, z ≠ x i) ∧ ∀ i, z ∉ foldWing y p q i := by
  simp only [foldRest,mem_sdiff,mem_union,mem_image,mem_univ,true_and,mem_biUnion,
    not_or,not_exists,ne_eq,eq_comm]

theorem endpoint {i : Fin 4} {z w : V} (hw : w ∈ foldWing y p q i)
    (hw' : ∀ j, x j ≠ w) (hy : ∀ j, y j ≠ w) (hz : z ∈ G.nb w)
    (ho : z ∉ foldWing y p q i) : z ∈ G.foldRest x y p q := by
  refine rest_iff.mpr ⟨G.sub hz,?_,?_⟩
  · intro j he
    have hm : w ∈ G.nb (x j) := he ▸ G.symm hz
    simp [h.row,Ne.symm (hw' _),Ne.symm (hy _)] at hm
  intro j hj
  by_cases e : i = j
  · exact ho (e.symm ▸ hj)
  exact h.wing_far e hw hj hz

end FoldFan
end Chroma.Frame
end

/- FoldFork -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y p q u v : Fin 4 → V}

structure FoldFork (G : Frame V) (x y p q u v : Fin 4 → V) : Prop extends G.FoldFan x y p q where
  memU : ∀ i, u i ∈ G.foldRest x y p q
  memV : ∀ i, v i ∈ G.foldRest x y p q
  nbP : ∀ i, G.nb (p i) = {y i,q i,u i}
  nbQ : ∀ i, G.nb (q i) = {y i,p i,v i}

private theorem fold_third (hc : G.Cubic) {a b c : V}
    (hb : b ∈ G.nb a) (hd : c ∈ G.nb a) (he : b ≠ c) :
    ∃ z ∈ G.nb a, z ∉ ({a,b,c} : Finset V) ∧ G.nb a = {b,c,z} := by
  have hm := mem_erase.mpr (show c ≠ b ∧ c ∈ G.nb a from ⟨he.symm,hd⟩)
  have hn : (((G.nb a).erase b).erase c).card = 1 := by
    rw [card_erase_of_mem hm,card_erase_of_mem hb,hc _ (G.src hb)]
  obtain ⟨z,hz⟩ := card_eq_one.mp hn
  have hz' : z ∈ ((G.nb a).erase b).erase c := by rw [hz]; simp
  obtain ⟨hec,he'⟩ := mem_erase.mp hz'
  obtain ⟨heb,hz'⟩ := mem_erase.mp he'
  exact ⟨z,hz',by simp [heb,hec,(G.ne hz').symm],by rw [← hz,insert_erase hm,insert_erase hb]⟩

theorem FoldFan.fork (h : G.FoldFan x y p q) : ∃ u v, G.FoldFork x y p q u v := by
  choose u hu su nu using fun i => fold_third h.cubic (G.symm (h.ep i)) (h.pq i) (h.yq i i)
  choose v hv sv nv using fun i =>
    fold_third h.cubic (G.symm (h.eq i)) (G.symm (h.pq i)) (h.yp i i)
  refine ⟨u,v,h,?_,?_,nu,nv⟩
  · intro i
    refine h.endpoint (i := i) (by simp [foldWing]) (fun j => h.xp j i) (fun j => h.yp j i)
      (hu i) ?_
    rw [foldWing,insert_comm]
    exact su i
  intro i
  refine h.endpoint (i := i) (by simp [foldWing]) (fun j => h.xq j i) (fun j => h.yq j i)
    (hv i) ?_
  rw [foldWing,pair_comm (p i),insert_comm]
  exact sv i

namespace FoldFork
variable (h : G.FoldFork x y p q u v)

theorem outX (i) : x i ∉ G.foldRest x y p q :=
  fun e => (FoldFan.rest_iff.mp e).2.1 i rfl
theorem outY (i) : y i ∉ G.foldRest x y p q :=
  fun e => (FoldFan.rest_iff.mp e).2.2 i (by simp [foldWing])
theorem outP (i) : p i ∉ G.foldRest x y p q :=
  fun e => (FoldFan.rest_iff.mp e).2.2 i (by simp [foldWing])
theorem outQ (i) : q i ∉ G.foldRest x y p q :=
  fun e => (FoldFan.rest_iff.mp e).2.2 i (by simp [foldWing])

theorem vertices (z : V) (hz : z ∈ G.verts) :
    z ∈ G.foldRest x y p q ∨ (∃ i, z = x i) ∨ (∃ i, z = y i) ∨
      (∃ i, z = p i) ∨ ∃ i, z = q i := by
  by_cases ha : z ∈ univ.image x ∪ univ.biUnion (foldWing y p q)
  · rcases mem_union.mp ha with he | he
    · obtain ⟨i,_,hi⟩ := mem_image.mp he
      exact .inr (.inl ⟨i,hi.symm⟩)
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    simp only [foldWing,mem_insert,mem_singleton] at hi
    exact .inr (.inr (hi.imp (fun e => ⟨i,e⟩) (Or.imp (fun e => ⟨i,e⟩) (fun e => ⟨i,e⟩))))
  exact .inl (mem_sdiff.mpr ⟨hz,ha⟩)

include h
theorem eu (i) : u i ∈ G.nb (p i) := by rw [h.nbP]; simp
theorem ev (i) : v i ∈ G.nb (q i) := by rw [h.nbQ]; simp

end FoldFork
end Chroma.Frame
end

/- FoldExpand -/
section
namespace Chroma.Frame.FoldFork
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y p q u v : Fin 4 → V}
  {S : Finset V} {I : Finset (Fin 4)} (h : G.FoldFork x y p q u v)
include h

private theorem add_wing {i} (hs : S ⊆ G.verts) (hd : Disjoint S (foldWing y p q i))
    (hu : u i ∈ S) (hv : v i ∈ S) :
    G.cross (S ∪ foldWing y p q i) + 1 ≤ G.cross S := by
  let T := foldWing y p q i
  let A := G.restrict (S ∪ T)
  have he : G.cross T + G.cross S = 2 * A.cross T + G.cross (S ∪ T) := by
    have e := G.cross_partition (union_subset hs (h.wing_sub i)) subset_union_right
    rwa [union_sdiff_cancel_right hd] at e
  have one {w z} (hw : w ∈ T) (hz : z ∈ S) (e : z ∈ G.nb w) :
      1 ≤ (A.nb w \ T).card :=
    card_pos.mpr ⟨z,mem_sdiff.mpr ⟨G.restrict_mem.mpr
      ⟨mem_union_right _ hw,e,mem_union_left _ hz⟩,disjoint_left.mp hd hz⟩⟩
  have hp := one (w := p i) (by simp [T,foldWing]) hu (h.eu i)
  have hq := one (w := q i) (by simp [T,foldWing]) hv (h.ev i)
  have ha : 2 ≤ A.cross T := by
    change 2 ≤ ∑ z ∈ ({y i,p i,q i} : Finset V), (A.nb z \ T).card
    rw [sum_insert (by simp [h.yp,h.yq]),sum_pair (h.neq i i)]
    omega
  have ht : G.cross T = 3 := h.wing_cut i
  change G.cross (S ∪ T) + 1 ≤ G.cross S
  omega

/-- Restoring an internal designated edge to a triangle adds three vertices
and lowers the ambient cut by at least one. -/
theorem expand (hs : S ⊆ G.foldRest x y p q) (hi : ∀ i ∈ I, u i ∈ S ∧ v i ∈ S) :
    ∃ Z ⊆ G.verts, S ⊆ Z ∧ Z.card = S.card + 3 * I.card ∧
      G.cross Z + I.card ≤ G.cross S ∧ ∀ j ∉ I, Disjoint Z (foldWing y p q j) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨S,hs.trans sdiff_subset,Subset.refl _,by simp,by simp,?_⟩
    intro j _
    exact disjoint_left.mpr (fun _ hz => (FoldFan.rest_iff.mp (hs hz)).2.2 j)
  | @insert i I hn ih =>
    obtain ⟨Z,hz,ht,hc,he,hd⟩ := ih (fun j hj => hi j (mem_insert_of_mem hj))
    obtain ⟨hu,hv⟩ := hi i (mem_insert_self ..)
    have hw := hd i hn
    refine ⟨Z ∪ foldWing y p q i,union_subset hz (h.wing_sub i),
      ht.trans subset_union_left,?_,?_,?_⟩
    · rw [card_union_of_disjoint hw,h.wing_card,hc,card_insert_of_notMem hn]
      omega
    · have := h.add_wing hz hw (ht hu) (ht hv)
      rw [card_insert_of_notMem hn]
      omega
    intro j hj
    rw [mem_insert,not_or] at hj
    exact disjoint_union_left.mpr ⟨hd j hj.2,h.wing_disj (Ne.symm hj.1)⟩

theorem estimate (hs : S ⊆ G.foldRest x y p q) (hn : S.Nonempty)
    (hi : ∀ i ∈ I, u i ∈ S ∧ v i ∈ S) :
    3 + I.card ≤ G.cross S ∧
    (4 ≤ S.card + 3 * I.card → 4 + I.card ≤ G.cross S) ∧
    (6 ≤ S.card + 3 * I.card → S.card + 3 * I.card ≤ 12 → 5 + I.card ≤ G.cross S) := by
  obtain ⟨Z,hz,ht,hc,he,_⟩ := h.expand hs hi
  have hi4 : I.card ≤ 4 := (card_le_univ I).trans (Fintype.card_fin 4).le
  have hz4 : 4 ≤ (G.verts \ Z).card := by
    have := card_le_card hs
    have := h.rest_card
    have := card_sdiff_add_card_eq_card hz
    omega
  have ht' : Z ⊂ G.verts := by
    refine ⟨hz,fun e => ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr e,card_empty] at hz4
    contradiction
  have := h.linked Z ht' (hn.mono ht)
  refine ⟨by omega,?_,?_⟩
  · intro ha
    have := h.three _ hz (hc.symm ▸ ha) hz4
    omega
  intro ha hb
  have := h.tight _ hz (hc.symm ▸ ha) (hc.symm ▸ hb)
  omega

end Chroma.Frame.FoldFork
end

/- FoldDistinct -/
section
namespace Chroma.Frame.FoldFork
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y p q u v : Fin 4 → V}
  (h : G.FoldFork x y p q u v)
include h

theorem pair_sub (i) : ({u i,v i} : Finset V) ⊆ G.foldRest x y p q :=
  insert_subset (h.memU i) (singleton_subset_iff.mpr (h.memV i))

theorem apart (i) : u i ≠ v i := by
  intro e
  have hi : ∀ j ∈ ({i} : Finset (Fin 4)), u j ∈ ({u i} : Finset V) ∧ v j ∈ ({u i} : Finset V) :=
    by simp [e]
  have hc := (h.estimate (singleton_subset_iff.mpr (h.memU i)) (singleton_nonempty _) hi).1
  rw [card_singleton,G.cross_single] at hc
  exact (by decide : ¬ 3 + 1 ≤ 3) (hc.trans (G.bound _))

theorem fresh (i) : v i ∉ G.nb (u i) := by
  intro e
  have hc := (h.estimate (I := {i}) (h.pair_sub i) (insert_nonempty ..) (by simp)).2.1
  rw [card_singleton,card_pair (h.apart i),h.cubic.cross_pair e] at hc
  exact (by decide : ¬ (4 ≤ 2 + 3 * 1 → 4 + 1 ≤ 4)) hc

theorem uniq : Function.Injective (fun i => ({u i,v i} : Finset V)) := by
  intro i j he
  by_contra hn
  let S : Finset V := {u i,v i}
  have hi : ∀ k ∈ ({i,j} : Finset (Fin 4)), u k ∈ S ∧ v k ∈ S := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · simp [S]
    rw [mem_singleton.mp hk,show S = {u j,v j} from he]
    simp
  have hc := (h.estimate (h.pair_sub i) (insert_nonempty ..) hi).2.2
  rw [card_pair hn,card_pair (h.apart i)] at hc
  have hc' := hc (by decide) (by decide)
  rw [cross,sum_pair (h.apart i)] at hc'
  have hb (z : V) : (G.nb z \ S).card ≤ 3 :=
    (card_le_card sdiff_subset).trans (G.bound z)
  exact (by decide : ¬ 5 + 2 ≤ 3 + 3) (hc'.trans (Nat.add_le_add (hb _) (hb _)))

/-- A surviving vertex sees p and q precisely where the designated edges
will be inserted. -/
theorem original {z} (hz : z ∈ G.foldRest x y p q) :
    G.nb z = G.nb z ∩ G.foldRest x y p q ∪
       ((univ.filter fun i => u i = z).image p) ∪ ((univ.filter fun i => v i = z).image q) := by
  ext w
  simp only [mem_union,mem_inter,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · intro he
    rcases vertices w (G.sub he) (x := x) (y := y) (p := p) (q := q) with
        hr | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact .inl (.inl ⟨he,hr⟩)
    · have e := G.symm he
      rw [h.row,mem_insert,mem_insert,mem_singleton] at e
      rcases e with rfl | rfl | rfl
      · exact (outX _ hz).elim
      · exact (outX _ hz).elim
      exact (outY _ hz).elim
    · have e := G.symm he
      rw [h.nbY,mem_insert,mem_insert,mem_singleton] at e
      rcases e with rfl | rfl | rfl
      · exact (outX _ hz).elim
      · exact (outP _ hz).elim
      exact (outQ _ hz).elim
    · have e := G.symm he
      rw [h.nbP,mem_insert,mem_insert,mem_singleton] at e
      rcases e with rfl | rfl | e
      · exact (outY _ hz).elim
      · exact (outQ _ hz).elim
      exact .inl (.inr ⟨i,e.symm,rfl⟩)
    · have e := G.symm he
      rw [h.nbQ,mem_insert,mem_insert,mem_singleton] at e
      rcases e with rfl | rfl | e
      · exact (outY _ hz).elim
      · exact (outP _ hz).elim
      exact .inr ⟨i,e.symm,rfl⟩
  rintro ((⟨he,_⟩ | ⟨i,rfl,rfl⟩) | ⟨i,rfl,rfl⟩)
  · exact he
  · exact G.symm (h.eu i)
  exact G.symm (h.ev i)

end Chroma.Frame.FoldFork
end

/- FoldDegree -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y p q u v : Fin 4 → V}

def foldNbr (G : Frame V) (x y p q u v : Fin 4 → V) (z : V) : Finset V :=
  (G.nb z ∩ G.foldRest x y p q) ∪ ((univ.filter fun i => u i = z).image v) ∪
    ((univ.filter fun i => v i = z).image u)

private theorem fold_count (S : Finset V) (I J : Finset (Fin 4)) (a b : Fin 4 → V)
    (ha : ∀ i ∈ I, a i ∉ S) (hb : ∀ j ∈ J, b j ∉ S)
    (hd : ∀ i ∈ I, ∀ j ∈ J, a i ≠ b j)
    (hi : Set.InjOn a I) (hj : Set.InjOn b J) :
    (S ∪ I.image a ∪ J.image b).card = S.card + I.card + J.card := by
  have hi' : Disjoint S (I.image a) := by
    refine disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨i,he,rfl⟩ := mem_image.mp hw
    exact ha i he hz
  have hj' : Disjoint (S ∪ I.image a) (J.image b) := by
    refine disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨j,he,rfl⟩ := mem_image.mp hw
    rcases mem_union.mp hz with hs|hs
    · exact hb j he hs
    obtain ⟨i,hf,heq⟩ := mem_image.mp hs
    exact hd i hf j he heq
  rw [card_union_of_disjoint hj',card_union_of_disjoint hi',card_image_of_injOn hi,
    card_image_of_injOn hj]

theorem FoldFork.degree (h : G.FoldFork x y p q u v) {z} (hz : z ∈ G.foldRest x y p q) :
    (G.foldNbr x y p q u v z).card = 3 := by
  let S := G.nb z ∩ G.foldRest x y p q
  let I := univ.filter fun i => u i = z
  let J := univ.filter fun j => v j = z
  have hu (i) (hi : i ∈ I) : u i = z := (mem_filter.mp hi).2
  have hv (j) (hj : j ∈ J) : v j = z := (mem_filter.mp hj).2
  have ha : (G.nb z).card = S.card + I.card + J.card := by
    rw [h.original hz]
    exact fold_count S I J p q (fun i _ e => outP _ (mem_inter.mp e).2)
      (fun j _ e => outQ _ (mem_inter.mp e).2) (fun i _ j _ => h.neq i j)
      h.injP.injOn h.injQ.injOn
  rw [h.cubic z (mem_sdiff.mp hz).1] at ha
  refine Eq.trans (fold_count S I J v u ?_ ?_ ?_ ?_ ?_) ha.symm
  · intro i hi e
    exact h.fresh i (by rw [hu i hi]; exact (mem_inter.mp e).1)
  · intro j hj e
    exact h.fresh j (G.symm (by rw [hv j hj]; exact (mem_inter.mp e).1))
  · intro i hi j hj e
    have hij : i = j := h.uniq (by
      change ({u i,v i} : Finset V) = {u j,v j}
      rw [hu i hi,hv j hj,e,pair_comm])
    exact (h.apart i).symm (e.trans (congrArg u hij.symm))
  · intro i hi j hj e
    exact h.uniq (by
      change ({u i,v i} : Finset V) = {u j,v j}
      rw [hu i hi,hu j hj,e])
  intro i hi j hj e
  exact h.uniq (by
    change ({u i,v i} : Finset V) = {u j,v j}
    rw [hv i hi,hv j hj,e])

end Chroma.Frame
end

/- FoldGraph -/
section
namespace Chroma.Frame.FoldFork
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y p q u v : Fin 4 → V}
  (h : G.FoldFork x y p q u v)

theorem nbr {z w} : w ∈ G.foldNbr x y p q u v z ↔
    (w ∈ G.nb z ∧ w ∈ G.foldRest x y p q) ∨
    (∃ i, u i = z ∧ v i = w) ∨ ∃ i, v i = z ∧ u i = w := by
  simp only [foldNbr,mem_union,mem_inter,mem_image,mem_filter,mem_univ,true_and,or_assoc]

include h in
private theorem nbr_sub {z w} (he : w ∈ G.foldNbr x y p q u v z) :
    w ∈ G.foldRest x y p q := by
  rcases nbr.mp he with ⟨_,hw⟩ | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
  · exact hw
  · exact h.memV i
  exact h.memU i

/-- Replace the four wings by their respective edges. -/
def graph : Frame V where
  verts := G.foldRest x y p q
  nb z := if z ∈ G.foldRest x y p q then G.foldNbr x y p q u v z else ∅
  sub := by
    intro z w he
    split at he
    · exact h.nbr_sub he
    exact (notMem_empty _ he).elim
  symm := by
    intro z w he
    split at he
    · rename_i hz
      rw [ite_eq_left (h.nbr_sub he),nbr]
      rcases nbr.mp he with ⟨he,_⟩ | ⟨i,e,f⟩ | ⟨i,e,f⟩
      · exact .inl ⟨G.symm he,hz⟩
      · exact .inr (.inr ⟨i,f,e⟩)
      exact .inr (.inl ⟨i,f,e⟩)
    exact (notMem_empty _ he).elim
  loop := by
    intro z
    split
    · intro he
      rcases nbr.mp he with ⟨he,_⟩ | ⟨i,e,f⟩ | ⟨i,e,f⟩
      · exact G.loop _ he
      · exact h.apart i (e.trans f.symm)
      exact h.apart i (f.trans e.symm)
    exact notMem_empty _
  bound := by
    intro z
    split
    · exact (h.degree (by assumption)).le
    simp

theorem rowH {z} (hz : z ∈ G.foldRest x y p q) :
    h.graph.nb z = G.foldNbr x y p q u v z := ite_eq_left hz

theorem cubicH : h.graph.Cubic := by
  intro z hz
  rw [h.rowH hz,h.degree hz]

theorem edge (i) : v i ∈ h.graph.nb (u i) := by
  rw [h.rowH (h.memU i),nbr]
  exact .inr (.inl ⟨i,rfl,rfl⟩)

end Chroma.Frame.FoldFork
end

/- FoldCut -/
section
namespace Chroma.Frame.FoldFork
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y p q u v : Fin 4 → V}
  {S : Finset V} (h : G.FoldFork x y p q u v)

def inside (u v : Fin 4 → V) (S : Finset V) : Finset (Fin 4) :=
  univ.filter fun i => u i ∈ S ∧ v i ∈ S

theorem mem_inside {i} : i ∈ inside u v S ↔ u i ∈ S ∧ v i ∈ S := by simp [inside]

private theorem nb_inside {z} (hz : z ∈ S) (hs : S ⊆ h.graph.verts) :
    (h.graph.nb z ∩ S).card ≤ (G.nb z ∩ S).card +
      ((inside u v S).filter fun i => u i = z).card +
      ((inside u v S).filter fun i => v i = z).card := by
  let I := (inside u v S).filter fun i => u i = z
  let J := (inside u v S).filter fun i => v i = z
  have hl : h.graph.nb z ∩ S ⊆ G.nb z ∩ S ∪ I.image v ∪ J.image u := by
    intro w hw0
    obtain ⟨he,hw⟩ := mem_inter.mp hw0
    rw [h.rowH (hs hz),nbr] at he
    rcases he with ⟨he,_⟩ | ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨he,hw⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _
        (mem_filter.mpr ⟨mem_inside.mpr ⟨hz,hw⟩,rfl⟩)))
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_inside.mpr ⟨hw,hz⟩,rfl⟩))
  exact (card_le_card hl).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) card_image_le))

/-- Cutting the designated edges inside S can increase its cut by at most
two per edge. -/
theorem cut_gain (hs : S ⊆ h.graph.verts) :
    G.cross S ≤ h.graph.cross S + (inside u v S).card + (inside u v S).card := by
  let I := inside u v S
  have hu : Set.MapsTo u (↑I : Set (Fin 4)) (↑S : Set V) :=
    fun _ hi => (mem_inside.mp hi).1
  have hv : Set.MapsTo v (↑I : Set (Fin 4)) (↑S : Set V) :=
    fun _ hi => (mem_inside.mp hi).2
  have he (z) (hz : z ∈ S) :
      3 - (G.nb z ∩ S).card ≤ 3 - (h.graph.nb z ∩ S).card +
        (I.filter fun i => u i = z).card + (I.filter fun i => v i = z).card := by
    have := h.nb_inside hz hs
    unfold I
    omega
  have hl := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,← card_eq_sum_card_fiberwise hu,
    ← card_eq_sum_card_fiberwise hv] at hl
  rw [← h.cubic.boundary (hs.trans (show h.graph.verts ⊆ G.verts from sdiff_subset)),
    ← h.cubicH.boundary hs]
  exact hl

private theorem small_shore (hs : S ⊆ h.graph.verts) (hn : S.Nonempty)
    (hc : h.graph.cross S ≤ 2) :
    2 ≤ (inside u v S).card ∧ ((inside u v S).card = 2 →
      h.graph.cross S = 2 ∧ 8 ≤ S.card) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.estimate hs hn (I := inside u v S) (fun _ e => mem_inside.mp e)
  have := h.cut_gain hs
  have := card_pos.mpr hn
  have := h.cubicH.cross_parity hs
  omega

theorem small_cut (hs : S ⊂ h.graph.verts) (hn : S.Nonempty) (hc : h.graph.cross S ≤ 2) :
    h.graph.cross S = 2 ∧ 8 ≤ S.card := by
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hs.2
  have hp := (h.small_shore (S := h.graph.verts \ S) sdiff_subset
    ⟨z,mem_sdiff.mpr ⟨hz,hz'⟩⟩ (by rw [h.graph.cross_compl hs.1]; exact hc)).1
  have hd : Disjoint (inside u v S) (inside u v (h.graph.verts \ S)) :=
    disjoint_left.mpr fun _ hi hj =>
      (mem_sdiff.mp (mem_inside.mp hj).1).2 (mem_inside.mp hi).1
  have hb := card_le_univ (inside u v S ∪ inside u v (h.graph.verts \ S))
  rw [card_union_of_disjoint hd,Fintype.card_fin] at hb
  obtain ⟨hl,he⟩ := h.small_shore hs.1 hn hc
  exact he (by omega)

theorem linkedH : h.graph.Linked 2 := by
  intro S hs hn
  by_cases hc : h.graph.cross S ≤ 2
  · exact (h.small_cut hs hn hc).1.ge
  exact (lt_of_not_ge hc).le

end Chroma.Frame.FoldFork
end

/- FoldReady -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y p q u v : Fin 4 → V}

theorem FoldFork.geom (h : G.FoldFork x y p q u v) :
    G.FoldGeom h.graph x y p q u v :=
  ⟨h.cubicH,h.linkedH,h.rest_card,vertices,h.memU,h.memV,outX,outY,outP,outQ,h.injX,
    h.injY,h.injP,h.injQ,h.xy,h.xp,h.xq,h.yp,h.yq,h.neq,h.row,h.nbY,h.nbP,h.nbQ,
    fun _ hz => h.rowH hz,h.edge,h.fresh,h.uniq⟩

/-- The three expansions of the tetrahedron have the same six vertices on
one side of a two-edge cut. -/
private theorem FoldFork.no_chain (h : G.FoldFork x y p q u v) {s : Table}
    (hs : s = tenC ∨ s = chainSixteen ∨ s = chainTwentyTwo)
    {f : ℕ → V} (m : h.graph.Models s f) : False := by
  let A : Finset ℕ := {4,5,6,7,8,9}
  have hv : A ⊆ range s.length ∧ A.card < s.length ∧
      (∑ i ∈ A, (typed s i \ A).card) ≤ 2 := by
    rcases hs with rfl|rfl|rfl <;> unfold A <;> decide +kernel
  have hi := m.inj.mono (coe_subset.mpr hv.1)
  have ht : A.image f ⊂ h.graph.verts := by
    rw [m.verts]
    refine ⟨image_mono f hv.1,fun e => ?_⟩
    have he := card_le_card e
    rw [card_image_of_injOn m.inj,card_range,card_image_of_injOn hi] at he
    exact hv.2.1.not_ge he
  have he : h.graph.cross (A.image f) ≤ 2 := by
    rw [cross,sum_image hi]
    refine le_trans (sum_le_sum ?_) hv.2.2
    intro i hia
    rw [m.nb i (mem_range.mp (hv.1 hia))]
    refine le_trans (card_le_card ?_) (card_image_le (s := typed s i \ A) (f := f))
    intro z hz
    obtain ⟨hy,hu⟩ := mem_sdiff.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hj,fun e => hu (mem_image_of_mem f e)⟩)
  have hc := (h.small_cut ht (Nonempty.image (by unfold A; decide) f) he).2
  rw [card_image_of_injOn hi] at hc
  exact (by unfold A; decide : ¬ 8 ≤ A.card) hc

theorem FoldFork.ready (h : G.FoldFork x y p q u v) :
    h.graph.Has kFour ∨ h.graph.Paint ∨ h.graph.Has tenA ∨
      h.graph.Has tenB ∨ h.graph.Has petersenSeven := by
  by_cases hp : h.graph.Paint
  · exact .inr (.inl hp)
  have lt : h.graph.verts.card < G.verts.card := by have := h.geom.smaller; omega
  obtain ⟨s,hs,f,m⟩ := h.least.reduced h.linkedH (.inl lt) hp
  simp only [badEight,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | ht
  · exact .inl ⟨f,m⟩
  · have hi : 6 < capSeven.length := by decide
    have hc := h.cubicH _ (m.copy.verts (mem_image_of_mem f (mem_range.mpr hi)))
    rw [m.nb _ hi] at hc
    have hb := card_image_le (s := typed capSeven 6) (f := f)
    rw [hc,show (typed capSeven 6).card = 2 by decide] at hb
    contradiction
  · exact .inr (.inr (.inl ⟨f,m⟩))
  · exact .inr (.inr (.inr (.inl ⟨f,m⟩)))
  · exact .inr (.inr (.inr (.inr ⟨f,m⟩)))
  exact (h.no_chain ht m).elim

theorem BareSq.fold {a b c d l m n o : V} (h : G.BareSq a b c d l m n o)
    (hl : G.HasTri l) (hm : G.HasTri m) (hn : G.HasTri n) (ho : G.HasTri o) :
    ∃ H x y p q u v, G.FoldGeom H x y p q u v ∧
      (H.Has kFour ∨ H.Paint ∨ H.Has tenA ∨ H.Has tenB ∨ H.Has petersenSeven) := by
  have ht : ∀ i : Fin 4, G.HasTri (![l,m,n,o] i) := by
    intro i
    fin_cases i
    · exact hl
    · exact hm
    · exact hn
    exact ho
  obtain ⟨p,q,hf⟩ := h.fold_spokes.fan ht
  obtain ⟨u,v,hs⟩ := hf.fork
  exact ⟨_,_,_,_,_,_,_,hs.geom,hs.ready⟩

end Chroma.Frame
end
