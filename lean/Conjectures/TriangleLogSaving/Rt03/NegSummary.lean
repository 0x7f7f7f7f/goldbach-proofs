import Conjectures.TriangleLogSaving.Rt03.Graph
import Conjectures.TriangleLogSaving.Rt03.Reused
import Conjectures.TriangleLogSaving.Rt03.Sound
import Conjectures.TriangleLogSaving.Rt03.Block000
import Conjectures.TriangleLogSaving.Rt03.Block001
import Conjectures.TriangleLogSaving.Rt03.Block002
import Conjectures.TriangleLogSaving.Rt03.Block003
import Conjectures.TriangleLogSaving.Rt03.Block004
import Conjectures.TriangleLogSaving.Rt03.Block005
import Conjectures.TriangleLogSaving.Rt03.Block006
import Conjectures.TriangleLogSaving.Rt03.Block007
import Conjectures.TriangleLogSaving.Rt03.Block008
import Conjectures.TriangleLogSaving.Rt03.Block009
import Conjectures.TriangleLogSaving.Rt03.Block010
import Conjectures.TriangleLogSaving.Rt03.Block011
import Conjectures.TriangleLogSaving.Rt03.Block012
import Conjectures.TriangleLogSaving.Rt03.Block013
import Conjectures.TriangleLogSaving.Rt03.Block014
import Conjectures.TriangleLogSaving.Rt03.Block015
import Conjectures.TriangleLogSaving.Rt03.Block016
import Conjectures.TriangleLogSaving.Rt03.Block017
import Conjectures.TriangleLogSaving.Rt03.Block018
import Conjectures.TriangleLogSaving.Rt03.Block019
import Conjectures.TriangleLogSaving.Rt03.Block020
import Conjectures.TriangleLogSaving.Rt03.Block021
import Conjectures.TriangleLogSaving.Rt03.Block022
import Conjectures.TriangleLogSaving.Rt03.Block023
import Conjectures.TriangleLogSaving.Rt03.Block024
import Conjectures.TriangleLogSaving.Rt03.Block025
import Conjectures.TriangleLogSaving.Rt03.Block026
import Conjectures.TriangleLogSaving.Rt03.Block027
import Conjectures.TriangleLogSaving.Rt03.Block028
import Conjectures.TriangleLogSaving.Rt03.Block029
import Conjectures.TriangleLogSaving.Rt03.Block030
import Conjectures.TriangleLogSaving.Rt03.Block031
import Conjectures.TriangleLogSaving.Rt03.Block032
import Conjectures.TriangleLogSaving.Rt03.Block033
import Conjectures.TriangleLogSaving.Rt03.Block034
import Conjectures.TriangleLogSaving.Rt03.Block035
import Conjectures.TriangleLogSaving.Rt03.Block036
import Conjectures.TriangleLogSaving.Rt03.Block037
import Conjectures.TriangleLogSaving.Rt03.Block038
import Conjectures.TriangleLogSaving.Rt03.Block039
import Conjectures.TriangleLogSaving.Rt03.Block040
import Conjectures.TriangleLogSaving.Rt03.Block041
import Conjectures.TriangleLogSaving.Rt03.Block042
import Conjectures.TriangleLogSaving.Rt03.Block043
import Conjectures.TriangleLogSaving.Rt03.Block044
import Conjectures.TriangleLogSaving.Rt03.Block045
import Conjectures.TriangleLogSaving.Rt03.Block046
import Conjectures.TriangleLogSaving.Rt03.Block047
import Conjectures.TriangleLogSaving.Rt03.Block048
import Conjectures.TriangleLogSaving.Rt03.Block049
import Conjectures.TriangleLogSaving.Rt03.Block050
import Conjectures.TriangleLogSaving.Rt03.Block051
import Conjectures.TriangleLogSaving.Rt03.Block052
import Conjectures.TriangleLogSaving.Rt03.Block053
import Conjectures.TriangleLogSaving.Rt03.Block054
import Conjectures.TriangleLogSaving.Rt03.Block055
import Conjectures.TriangleLogSaving.Rt03.Block056
import Conjectures.TriangleLogSaving.Rt03.Block057
import Conjectures.TriangleLogSaving.Rt03.Block058
import Conjectures.TriangleLogSaving.Rt03.Block059
import Conjectures.TriangleLogSaving.Rt03.Block060
import Conjectures.TriangleLogSaving.Rt03.Block061
import Conjectures.TriangleLogSaving.Rt03.Block062
import Conjectures.TriangleLogSaving.Rt03.Block063
import Conjectures.TriangleLogSaving.Rt03.Block064
import Conjectures.TriangleLogSaving.Rt03.Block065
import Conjectures.TriangleLogSaving.Rt03.Block066
import Conjectures.TriangleLogSaving.Rt03.Block067
import Conjectures.TriangleLogSaving.Rt03.Block068
import Conjectures.TriangleLogSaving.Rt03.Block069
import Conjectures.TriangleLogSaving.Rt03.Block070
import Conjectures.TriangleLogSaving.Rt03.Block071
import Conjectures.TriangleLogSaving.Rt03.Block072
import Conjectures.TriangleLogSaving.Rt03.Block073
import Conjectures.TriangleLogSaving.Rt03.Block074

namespace RTThreeNo

/- These 193 obstructions jointly rule out all 1,482 required pairs
   and one simultaneous triple. Each one has its own checked derivation. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem rejected : Rejected RTThree.rejects :=
  consRejected 55 (impossible_of_cleared blocked55) <|
  consRejected 125 (impossible_of_cleared blocked125) <|
  consRejected 333 (impossible_of_cleared blocked333) <|
  consRejected 1095 (impossible_of_cleared blocked1095) <|
  consRejected 1099 (impossible_of_cleared blocked1099) <|
  consRejected 1107 (impossible_of_cleared blocked1107) <|
  consRejected 2101 (impossible_of_cleared blocked2101) <|
  consRejected 2380 (impossible_of_cleared blocked2380) <|
  consRejected 2388 (impossible_of_cleared blocked2388) <|
  consRejected 3161 (impossible_of_cleared blocked3161) <|
  consRejected 3331 (impossible_of_cleared blocked3331) <|
  consRejected 4149 (impossible_of_cleared blocked4149) <|
  consRejected 4393 (impossible_of_cleared blocked4393) <|
  consRejected 4425 (impossible_of_cleared blocked4425) <|
  consRejected 6157 (impossible_of_cleared blocked6157) <|
  consRejected 6172 (impossible_of_cleared blocked6172) <|
  consRejected 6201 (impossible_of_cleared blocked6201) <|
  consRejected 6232 (impossible_of_cleared blocked6232) <|
  consRejected 6245 (impossible_of_cleared blocked6245) <|
  consRejected 6480 (impossible_of_cleared blocked6480) <|
  consRejected 7193 (impossible_of_cleared blocked7193) <|
  consRejected 8263 (impossible_of_cleared blocked8263) <|
  consRejected 8455 (impossible_of_cleared blocked8455) <|
  consRejected 8459 (impossible_of_cleared blocked8459) <|
  consRejected 8465 reused8465 <|
  consRejected 8515 (impossible_of_cleared blocked8515) <|
  consRejected 8518 (impossible_of_cleared blocked8518) <|
  consRejected 8521 (impossible_of_cleared blocked8521) <|
  consRejected 8528 reused8528 <|
  consRejected 10247 (impossible_of_cleared blocked10247) <|
  consRejected 10261 (impossible_of_cleared blocked10261) <|
  consRejected 10309 (impossible_of_cleared blocked10309) <|
  consRejected 10310 (impossible_of_cleared blocked10310) <|
  consRejected 10324 (impossible_of_cleared blocked10324) <|
  consRejected 10329 (impossible_of_cleared blocked10329) <|
  consRejected 10508 (impossible_of_cleared blocked10508) <|
  consRejected 11273 (impossible_of_cleared blocked11273) <|
  consRejected 12303 (impossible_of_cleared blocked12303) <|
  consRejected 12313 (impossible_of_cleared blocked12313) <|
  consRejected 12325 (impossible_of_cleared blocked12325) <|
  consRejected 12361 (impossible_of_cleared blocked12361) <|
  consRejected 12553 (impossible_of_cleared blocked12553) <|
  consRejected 14449 (impossible_of_cleared blocked14449) <|
  consRejected 14600 (impossible_of_cleared blocked14600) <|
  consRejected 16785 (impossible_of_cleared blocked16785) <|
  consRejected 17859 (impossible_of_cleared blocked17859) <|
  consRejected 18469 (impossible_of_cleared blocked18469) <|
  consRejected 18501 (impossible_of_cleared blocked18501) <|
  consRejected 18581 (impossible_of_cleared blocked18581) <|
  consRejected 18640 (impossible_of_cleared blocked18640) <|
  consRejected 18817 (impossible_of_cleared blocked18817) <|
  consRejected 19469 (impossible_of_cleared blocked19469) <|
  consRejected 19481 (impossible_of_cleared blocked19481) <|
  consRejected 19491 (impossible_of_cleared blocked19491) <|
  consRejected 19497 (impossible_of_cleared blocked19497) <|
  consRejected 19504 (impossible_of_cleared blocked19504) <|
  consRejected 19616 (impossible_of_cleared blocked19616) <|
  consRejected 20561 (impossible_of_cleared blocked20561) <|
  consRejected 20581 (impossible_of_cleared blocked20581) <|
  consRejected 20901 (impossible_of_cleared blocked20901) <|
  consRejected 20929 (impossible_of_cleared blocked20929) <|
  consRejected 21571 (impossible_of_cleared blocked21571) <|
  consRejected 22593 (impossible_of_cleared blocked22593) <|
  consRejected 22624 (impossible_of_cleared blocked22624) <|
  consRejected 22660 (impossible_of_cleared blocked22660) <|
  consRejected 22664 (impossible_of_cleared blocked22664) <|
  consRejected 22672 (impossible_of_cleared blocked22672) <|
  consRejected 22852 (impossible_of_cleared blocked22852) <|
  consRejected 22912 (impossible_of_cleared blocked22912) <|
  consRejected 24963 (impossible_of_cleared blocked24963) <|
  consRejected 26629 (impossible_of_cleared blocked26629) <|
  consRejected 26644 (impossible_of_cleared blocked26644) <|
  consRejected 26776 (impossible_of_cleared blocked26776) <|
  consRejected 27684 (impossible_of_cleared blocked27684) <|
  consRejected 27944 (impossible_of_cleared blocked27944) <|
  consRejected 32828 (impossible_of_cleared blocked32828) <|
  consRejected 33038 (impossible_of_cleared blocked33038) <|
  consRejected 34839 (impossible_of_cleared blocked34839) <|
  consRejected 34883 (impossible_of_cleared blocked34883) <|
  consRejected 34900 (impossible_of_cleared blocked34900) <|
  consRejected 34928 (impossible_of_cleared blocked34928) <|
  consRejected 35075 (impossible_of_cleared blocked35075) <|
  consRejected 35081 (impossible_of_cleared blocked35081) <|
  consRejected 35092 (impossible_of_cleared blocked35092) <|
  consRejected 35096 (impossible_of_cleared blocked35096) <|
  consRejected 35110 (impossible_of_cleared blocked35110) <|
  consRejected 35112 (impossible_of_cleared blocked35112) <|
  consRejected 35152 (impossible_of_cleared blocked35152) <|
  consRejected 35851 (impossible_of_cleared blocked35851) <|
  consRejected 35869 (impossible_of_cleared blocked35869) <|
  consRejected 35936 (impossible_of_cleared blocked35936) <|
  consRejected 36903 (impossible_of_cleared blocked36903) <|
  consRejected 38939 (impossible_of_cleared blocked38939) <|
  consRejected 38961 (impossible_of_cleared blocked38961) <|
  consRejected 39238 (impossible_of_cleared blocked39238) <|
  consRejected 39240 (impossible_of_cleared blocked39240) <|
  consRejected 39264 (impossible_of_cleared blocked39264) <|
  consRejected 40974 (impossible_of_cleared blocked40974) <|
  consRejected 41065 (impossible_of_cleared blocked41065) <|
  consRejected 41257 (impossible_of_cleared blocked41257) <|
  consRejected 41320 (impossible_of_cleared blocked41320) <|
  consRejected 43019 (impossible_of_cleared blocked43019) <|
  consRejected 43021 (impossible_of_cleared blocked43021) <|
  consRejected 43028 (impossible_of_cleared blocked43028) <|
  consRejected 43048 (impossible_of_cleared blocked43048) <|
  consRejected 43081 (impossible_of_cleared blocked43081) <|
  consRejected 43088 (impossible_of_cleared blocked43088) <|
  consRejected 43272 (impossible_of_cleared blocked43272) <|
  consRejected 45097 (impossible_of_cleared blocked45097) <|
  consRejected 47113 (impossible_of_cleared blocked47113) <|
  consRejected 47128 (impossible_of_cleared blocked47128) <|
  consRejected 49414 (impossible_of_cleared blocked49414) <|
  consRejected 49537 (impossible_of_cleared blocked49537) <|
  consRejected 51205 (impossible_of_cleared blocked51205) <|
  consRejected 51219 (impossible_of_cleared blocked51219) <|
  consRejected 51220 (impossible_of_cleared blocked51220) <|
  consRejected 51236 (impossible_of_cleared blocked51236) <|
  consRejected 51468 (impossible_of_cleared blocked51468) <|
  consRejected 51472 (impossible_of_cleared blocked51472) <|
  consRejected 55427 (impossible_of_cleared blocked55427) <|
  consRejected 59396 (impossible_of_cleared blocked59396) <|
  consRejected 65613 (impossible_of_cleared blocked65613) <|
  consRejected 65621 (impossible_of_cleared blocked65621) <|
  consRejected 65625 (impossible_of_cleared blocked65625) <|
  consRejected 65733 (impossible_of_cleared blocked65733) <|
  consRejected 65865 (impossible_of_cleared blocked65865) <|
  consRejected 65866 (impossible_of_cleared blocked65866) <|
  consRejected 65868 (impossible_of_cleared blocked65868) <|
  consRejected 66881 (impossible_of_cleared blocked66881) <|
  consRejected 66888 (impossible_of_cleared blocked66888) <|
  consRejected 67653 (impossible_of_cleared blocked67653) <|
  consRejected 67657 (impossible_of_cleared blocked67657) <|
  consRejected 67665 (impossible_of_cleared blocked67665) <|
  consRejected 67668 (impossible_of_cleared blocked67668) <|
  consRejected 67688 (impossible_of_cleared blocked67688) <|
  consRejected 67854 (impossible_of_cleared blocked67854) <|
  consRejected 67912 (impossible_of_cleared blocked67912) <|
  consRejected 67940 (impossible_of_cleared blocked67940) <|
  consRejected 68621 (impossible_of_cleared blocked68621) <|
  consRejected 68944 (impossible_of_cleared blocked68944) <|
  consRejected 69701 (impossible_of_cleared blocked69701) <|
  consRejected 69705 (impossible_of_cleared blocked69705) <|
  consRejected 69713 (impossible_of_cleared blocked69713) <|
  consRejected 69914 (impossible_of_cleared blocked69914) <|
  consRejected 70723 (impossible_of_cleared blocked70723) <|
  consRejected 70976 (impossible_of_cleared blocked70976) <|
  consRejected 71700 (impossible_of_cleared blocked71700) <|
  consRejected 71717 (impossible_of_cleared blocked71717) <|
  consRejected 71745 (impossible_of_cleared blocked71745) <|
  consRejected 73735 (impossible_of_cleared blocked73735) <|
  consRejected 73798 (impossible_of_cleared blocked73798) <|
  consRejected 73801 (impossible_of_cleared blocked73801) <|
  consRejected 73876 (impossible_of_cleared blocked73876) <|
  consRejected 73987 (impossible_of_cleared blocked73987) <|
  consRejected 74116 (impossible_of_cleared blocked74116) <|
  consRejected 75781 (impossible_of_cleared blocked75781) <|
  consRejected 75796 (impossible_of_cleared blocked75796) <|
  consRejected 75800 (impossible_of_cleared blocked75800) <|
  consRejected 75812 (impossible_of_cleared blocked75812) <|
  consRejected 75848 (impossible_of_cleared blocked75848) <|
  consRejected 75908 (impossible_of_cleared blocked75908) <|
  consRejected 76040 (impossible_of_cleared blocked76040) <|
  consRejected 76096 (impossible_of_cleared blocked76096) <|
  consRejected 77833 (impossible_of_cleared blocked77833) <|
  consRejected 81973 (impossible_of_cleared blocked81973) <|
  consRejected 82001 (impossible_of_cleared blocked82001) <|
  consRejected 82187 (impossible_of_cleared blocked82187) <|
  consRejected 83973 (impossible_of_cleared blocked83973) <|
  consRejected 84112 (impossible_of_cleared blocked84112) <|
  consRejected 84228 (impossible_of_cleared blocked84228) <|
  consRejected 85024 (impossible_of_cleared blocked85024) <|
  consRejected 86036 (impossible_of_cleared blocked86036) <|
  consRejected 86065 (impossible_of_cleared blocked86065) <|
  consRejected 86081 (impossible_of_cleared blocked86081) <|
  consRejected 88089 (impossible_of_cleared blocked88089) <|
  consRejected 92172 (impossible_of_cleared blocked92172) <|
  consRejected 98341 (impossible_of_cleared blocked98341) <|
  consRejected 98372 reused98372 <|
  consRejected 98565 (impossible_of_cleared blocked98565) <|
  consRejected 98570 (impossible_of_cleared blocked98570) <|
  consRejected 100357 (impossible_of_cleared blocked100357) <|
  consRejected 100372 (impossible_of_cleared blocked100372) <|
  consRejected 100440 (impossible_of_cleared blocked100440) <|
  consRejected 102420 (impossible_of_cleared blocked102420) <|
  consRejected 106629 (impossible_of_cleared blocked106629) <|
  consRejected 106668 (impossible_of_cleared blocked106668) <|
  consRejected 108552 (impossible_of_cleared blocked108552) <|
  consRejected 108800 (impossible_of_cleared blocked108800) <|
  consRejected 114709 (impossible_of_cleared blocked114709) <|
  consRejected 114952 (impossible_of_cleared blocked114952) <|
  consRejected 114961 (impossible_of_cleared blocked114961) <|
  consRejected 115008 (impossible_of_cleared blocked115008) <|
  consRejected 122937 (impossible_of_cleared blocked122937) <|
  nil_rejected

theorem no : ∀ m ∈ RTThree.rejects, ∀ g,
    (∀ x ∈ RQTenData.pick m, ∃ J, RTThree.Hit g J ∧ x ∈ J) → False := by
  intro m hm g hg
  obtain ⟨σ,h⟩ := from_hits m (RTThree.rejects_nonempty m hm) g hg
  exact rejected m hm σ h

end RTThreeNo
