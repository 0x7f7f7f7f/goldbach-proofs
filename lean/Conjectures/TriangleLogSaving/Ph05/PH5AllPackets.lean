import Conjectures.TriangleLogSaving.Ph05.PH5Families4
import Conjectures.TriangleLogSaving.Ph05.PH5Packet0_0
import Conjectures.TriangleLogSaving.Ph05.PH5Packet0_1
import Conjectures.TriangleLogSaving.Ph05.PH5Packet0_2
import Conjectures.TriangleLogSaving.Ph05.PH5Packet0_3
import Conjectures.TriangleLogSaving.Ph05.PH5Packet0_4
import Conjectures.TriangleLogSaving.Ph05.PH5Packet0_5
import Conjectures.TriangleLogSaving.Ph05.PH5Packet1_0
import Conjectures.TriangleLogSaving.Ph05.PH5Packet1_1
import Conjectures.TriangleLogSaving.Ph05.PH5Packet1_2
import Conjectures.TriangleLogSaving.Ph05.PH5Packet1_3
import Conjectures.TriangleLogSaving.Ph05.PH5Packet1_4
import Conjectures.TriangleLogSaving.Ph05.PH5Packet1_5
import Conjectures.TriangleLogSaving.Ph05.PH5Packet2_0
import Conjectures.TriangleLogSaving.Ph05.PH5Packet2_1
import Conjectures.TriangleLogSaving.Ph05.PH5Packet2_2
import Conjectures.TriangleLogSaving.Ph05.PH5Packet2_3
import Conjectures.TriangleLogSaving.Ph05.PH5Packet2_4
import Conjectures.TriangleLogSaving.Ph05.PH5Packet2_5
import Conjectures.TriangleLogSaving.Ph05.PH5Packet2_6
import Conjectures.TriangleLogSaving.Ph05.PH5Packet2_7
import Conjectures.TriangleLogSaving.Ph05.PH5Packet3_0
import Conjectures.TriangleLogSaving.Ph05.PH5Packet3_1
import Conjectures.TriangleLogSaving.Ph05.PH5Packet3_2
import Conjectures.TriangleLogSaving.Ph05.PH5Packet3_3
import Conjectures.TriangleLogSaving.Ph05.PH5Packet3_4
import Conjectures.TriangleLogSaving.Ph05.PH5Packet3_5
import Conjectures.TriangleLogSaving.Ph05.PH5Packet3_6
import Conjectures.TriangleLogSaving.Ph05.PH5Packet3_7
import Conjectures.TriangleLogSaving.Ph05.PH5Packet3_8
import Conjectures.TriangleLogSaving.Ph05.PH5Packet4_0
import Conjectures.TriangleLogSaving.Ph05.PH5Packet4_1

/- PH5Complete0 -/
section
namespace F.PH5Support.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem group0_cert : groupList0.all (familyOk 0) = true := by
  change (sheet0_0 ++ sheet0_1 ++ sheet0_2 ++ sheet0_3 ++ sheet0_4 ++ sheet0_5).all (familyOk 0) = true
  simp only [List.all_append,Bool.and_self,sheet0_0_pass,sheet0_1_pass,sheet0_2_pass,sheet0_3_pass,sheet0_4_pass,sheet0_5_pass]
end F.PH5Support.Batch
end

/- PH5Complete1 -/
section
namespace F.PH5Support.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem group1_cert : groupList1.all (familyOk 1) = true := by
  change (sheet1_0 ++ sheet1_1 ++ sheet1_2 ++ sheet1_3 ++ sheet1_4 ++ sheet1_5).all (familyOk 1) = true
  simp only [List.all_append,Bool.and_self,sheet1_0_pass,sheet1_1_pass,sheet1_2_pass,sheet1_3_pass,sheet1_4_pass,sheet1_5_pass]
end F.PH5Support.Batch
end

/- PH5Complete2 -/
section
namespace F.PH5Support.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem group2_cert : groupList2.all (familyOk 2) = true := by
  change (sheet2_0 ++ sheet2_1 ++ sheet2_2 ++ sheet2_3 ++ sheet2_4 ++ sheet2_5 ++ sheet2_6 ++ sheet2_7).all (familyOk 2) = true
  simp only [List.all_append,Bool.and_self,sheet2_0_pass,sheet2_1_pass,sheet2_2_pass,sheet2_3_pass,sheet2_4_pass,sheet2_5_pass,sheet2_6_pass,sheet2_7_pass]
end F.PH5Support.Batch
end

/- PH5Complete3 -/
section
namespace F.PH5Support.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem group3_cert : groupList3.all (familyOk 3) = true := by
  change (sheet3_0 ++ sheet3_1 ++ sheet3_2 ++ sheet3_3 ++ sheet3_4 ++ sheet3_5 ++ sheet3_6 ++ sheet3_7 ++ sheet3_8).all (familyOk 3) = true
  simp only [List.all_append,Bool.and_self,sheet3_0_pass,sheet3_1_pass,sheet3_2_pass,sheet3_3_pass,sheet3_4_pass,sheet3_5_pass,sheet3_6_pass,sheet3_7_pass,sheet3_8_pass]
end F.PH5Support.Batch
end

/- PH5Complete4 -/
section
namespace F.PH5Support.Batch
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem group4_cert : groupList4.all (familyOk 4) = true := by
  change (sheet4_0 ++ sheet4_1).all (familyOk 4) = true
  simp only [List.all_append,Bool.and_self,sheet4_0_pass,sheet4_1_pass]
end F.PH5Support.Batch
end

/- PH5AllPackets -/
section
namespace F.PH5Support.Batch
theorem group_cert (p : Fin 5) : (groupList p).all (familyOk p.val) = true := by
  match p with
  | ⟨0,_⟩ => exact group0_cert
  | ⟨1,_⟩ => exact group1_cert
  | ⟨2,_⟩ => exact group2_cert
  | ⟨3,_⟩ => exact group3_cert
  | ⟨4,_⟩ => exact group4_cert
end F.PH5Support.Batch
end
