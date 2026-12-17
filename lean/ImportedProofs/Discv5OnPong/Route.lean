import ImportedProofs.Discv5OnPong.Flow

namespace Discv5.OnPong
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable (i : Input) (d : SendMessage.Input)

def leaveOps (_i : Input) (_d : SendMessage.Input) : List Op :=
  (.body .leave) :: []

theorem leave_path : Path (Edge i d) .leave (leaveOps i d) .returned :=
  .cons .leave (.nil _)

theorem leave_bound : (leaveOps i d).length ≤ 1 := by
  rw [leaveOps,List.length_cons]
  decide

def requestOps (i : Input) (d : SendMessage.Input) : List Op :=
  .request :: (leaveOps i d)

theorem request_path : Path (Edge i d) .request (requestOps i d) .returned :=
  .cons .request (leave_path i d)

theorem request_bound : (requestOps i d).length ≤ 2 := by
  rw [requestOps,List.length_cons]
  exact Nat.succ_le_succ (leave_bound i d)

def compareOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .compare) :: (if (i.stored (peerOf i)).toNat < (sequenceOf i).toNat then (requestOps i d) else (leaveOps i d))

theorem compare_path : Path (Edge i d) .compare (compareOps i d) .returned := by
  unfold compareOps
  split
  · exact .cons (.compare (by assumption)) (request_path i d)
  · exact .cons (.stale (by assumption)) (leave_path i d)

theorem compare_bound : (compareOps i d).length ≤ 3 := by
  rw [compareOps,List.length_cons]
  split
  · have := (request_bound i d); omega
  · have := (leave_bound i d); omega

def findTestOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .findTest) :: (if found i (indexOf i) ≠ none then (compareOps i d) else (leaveOps i d))

theorem findTest_path : Path (Edge i d) .findTest (findTestOps i d) .returned := by
  unfold findTestOps
  split
  · exact .cons (.findTest (by assumption)) (compare_path i d)
  · exact .cons (.noPeer (by assumption)) (leave_path i d)

theorem findTest_bound : (findTestOps i d).length ≤ 4 := by
  rw [findTestOps,List.length_cons]
  split
  · have := (compare_bound i d); omega
  · have := (leave_bound i d); omega

def findOps (i : Input) (d : SendMessage.Input) : List Op :=
  .find :: (findTestOps i d)

theorem find_path : Path (Edge i d) .find (findOps i d) .returned :=
  .cons .find (findTest_path i d)

theorem find_bound : (findOps i d).length ≤ 5 := by
  rw [findOps,List.length_cons]
  exact Nat.succ_le_succ (findTest_bound i d)

def retireOps (i : Input) (d : SendMessage.Input) : List Op :=
  .retire :: (findOps i d)

theorem retire_path : Path (Edge i d) .retire (retireOps i d) .returned :=
  .cons .retire (find_path i d)

theorem retire_bound : (retireOps i d).length ≤ 6 := by
  rw [retireOps,List.length_cons]
  exact Nat.succ_le_succ (find_bound i d)

def copyIdOps (i : Input) (d : SendMessage.Input) : List Op :=
  .copyId :: (retireOps i d)

theorem copyId_path : Path (Edge i d) .copyId (copyIdOps i d) .returned :=
  .cons .copyId (retire_path i d)

theorem copyId_bound : (copyIdOps i d).length ≤ 7 := by
  rw [copyIdOps,List.length_cons]
  exact Nat.succ_le_succ (retire_bound i d)

def copyIPOps (i : Input) (d : SendMessage.Input) : List Op :=
  .copyIP :: (copyIdOps i d)

theorem copyIP_path : Path (Edge i d) .copyIP (copyIPOps i d) .returned :=
  .cons .copyIP (copyId_path i d)

theorem copyIP_bound : (copyIPOps i d).length ≤ 8 := by
  rw [copyIPOps,List.length_cons]
  exact Nat.succ_le_succ (copyId_bound i d)

def payloadOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .payload) :: (copyIPOps i d)

theorem payload_path : Path (Edge i d) .payload (payloadOps i d) .returned :=
  .cons .payload (copyIP_path i d)

theorem payload_bound : (payloadOps i d).length ≤ 9 := by
  rw [payloadOps,List.length_cons]
  exact Nat.succ_le_succ (copyIP_bound i d)

def versionOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .version) :: (payloadOps i d)

theorem version_path : Path (Edge i d) .version (versionOps i d) .returned :=
  .cons .version (payload_path i d)

theorem version_bound : (versionOps i d).length ≤ 10 := by
  rw [versionOps,List.length_cons]
  exact Nat.succ_le_succ (payload_bound i d)

def writePortOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .writePort) :: (versionOps i d)

theorem writePort_path : Path (Edge i d) .writePort (writePortOps i d) .returned :=
  .cons .writePort (version_path i d)

theorem writePort_bound : (writePortOps i d).length ≤ 11 := by
  rw [writePortOps,List.length_cons]
  exact Nat.succ_le_succ (version_bound i d)

def roomOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .room) :: (if 80 ≤ d.capacity - 24 - d.used then (writePortOps i d) else (retireOps i d))

theorem room_path : Path (Edge i d) .room (roomOps i d) .returned := by
  unfold roomOps
  split
  · exact .cons (.room (by assumption)) (writePort_path i d)
  · exact .cons (.full (by assumption)) (retire_path i d)

theorem room_bound : (roomOps i d).length ≤ 12 := by
  rw [roomOps,List.length_cons]
  split
  · have := (writePort_bound i d); omega
  · have := (retire_bound i d); omega

def reserveOps (i : Input) (d : SendMessage.Input) : List Op :=
  .reserve :: (roomOps i d)

theorem reserve_path : Path (Edge i d) .reserve (reserveOps i d) .returned :=
  .cons .reserve (room_path i d)

theorem reserve_bound : (reserveOps i d).length ≤ 13 := by
  rw [reserveOps,List.length_cons]
  exact Nat.succ_le_succ (room_bound i d)

def portBoundOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .portBound) :: (if (portOf i).toNat < 65536 then (reserveOps i d) else (retireOps i d))

theorem portBound_path : Path (Edge i d) .portBound (portBoundOps i d) .returned := by
  unfold portBoundOps
  split
  · exact .cons (.portBound (by assumption)) (reserve_path i d)
  · exact .cons (.outOfRange (by assumption)) (retire_path i d)

theorem portBound_bound : (portBoundOps i d).length ≤ 14 := by
  rw [portBoundOps,List.length_cons]
  split
  · have := (reserve_bound i d); omega
  · have := (retire_bound i d); omega

def portTestOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .portTest) :: (if number i.query 3 ≠ none then (portBoundOps i d) else (retireOps i d))

theorem portTest_path : Path (Edge i d) .portTest (portTestOps i d) .returned := by
  unfold portTestOps
  split
  · exact .cons (.portTest (by assumption)) (portBound_path i d)
  · exact .cons (.invalidPort (by assumption)) (retire_path i d)

theorem portTest_bound : (portTestOps i d).length ≤ 15 := by
  rw [portTestOps,List.length_cons]
  split
  · have := (portBound_bound i d); omega
  · have := (retire_bound i d); omega

def portItemOps (i : Input) (d : SendMessage.Input) : List Op :=
  .portItem :: (portTestOps i d)

theorem portItem_path : Path (Edge i d) .portItem (portItemOps i d) .returned :=
  .cons .portItem (portTest_path i d)

theorem portItem_bound : (portItemOps i d).length ≤ 16 := by
  rw [portItemOps,List.length_cons]
  exact Nat.succ_le_succ (portTest_bound i d)

def portFieldOps (i : Input) (d : SendMessage.Input) : List Op :=
  .portField :: (portItemOps i d)

theorem portField_path : Path (Edge i d) .portField (portFieldOps i d) .returned :=
  .cons .portField (portItem_path i d)

theorem portField_bound : (portFieldOps i d).length ≤ 17 := by
  rw [portFieldOps,List.length_cons]
  exact Nat.succ_le_succ (portItem_bound i d)

def sixteenOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .sixteen) :: (if octets i = 16 then (portFieldOps i d) else (retireOps i d))

theorem sixteen_path : Path (Edge i d) .sixteen (sixteenOps i d) .returned := by
  unfold sixteenOps
  split
  · exact .cons (.sixteen (by assumption)) (portField_path i d)
  · exact .cons (.wrongWidth (by assumption)) (retire_path i d)

theorem sixteen_bound : (sixteenOps i d).length ≤ 18 := by
  rw [sixteenOps,List.length_cons]
  split
  · have := (portField_bound i d); omega
  · have := (retire_bound i d); omega

def fourOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .four) :: (if octets i = 4 then (portFieldOps i d) else (sixteenOps i d))

theorem four_path : Path (Edge i d) .four (fourOps i d) .returned := by
  unfold fourOps
  split
  · exact .cons (.four (by assumption)) (portField_path i d)
  · exact .cons (.notFour (by assumption)) (sixteen_path i d)

theorem four_bound : (fourOps i d).length ≤ 19 := by
  rw [fourOps,List.length_cons]
  split
  · have := (portField_bound i d); omega
  · have := (sixteen_bound i d); omega

def ipKindOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .ipKind) :: (if ipLength i.query ≠ none then (fourOps i d) else (retireOps i d))

theorem ipKind_path : Path (Edge i d) .ipKind (ipKindOps i d) .returned := by
  unfold ipKindOps
  split
  · exact .cons (.ipKind (by assumption)) (four_path i d)
  · exact .cons (.notBytes (by assumption)) (retire_path i d)

theorem ipKind_bound : (ipKindOps i d).length ≤ 20 := by
  rw [ipKindOps,List.length_cons]
  split
  · have := (four_bound i d); omega
  · have := (retire_bound i d); omega

def ipTestOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .ipTest) :: (if i.query.children[2]? ≠ none then (ipKindOps i d) else (retireOps i d))

theorem ipTest_path : Path (Edge i d) .ipTest (ipTestOps i d) .returned := by
  unfold ipTestOps
  split
  · exact .cons (.ipTest (by assumption)) (ipKind_path i d)
  · exact .cons (.noAddress (by assumption)) (retire_path i d)

theorem ipTest_bound : (ipTestOps i d).length ≤ 21 := by
  rw [ipTestOps,List.length_cons]
  split
  · have := (ipKind_bound i d); omega
  · have := (retire_bound i d); omega

def ipFieldOps (i : Input) (d : SendMessage.Input) : List Op :=
  .ipField :: (ipTestOps i d)

theorem ipField_path : Path (Edge i d) .ipField (ipFieldOps i d) .returned :=
  .cons .ipField (ipTest_path i d)

theorem ipField_bound : (ipFieldOps i d).length ≤ 22 := by
  rw [ipFieldOps,List.length_cons]
  exact Nat.succ_le_succ (ipTest_bound i d)

def saveRequestOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .saveRequest) :: (ipFieldOps i d)

theorem saveRequest_path : Path (Edge i d) .saveRequest (saveRequestOps i d) .returned :=
  .cons .saveRequest (ipField_path i d)

theorem saveRequest_bound : (saveRequestOps i d).length ≤ 23 := by
  rw [saveRequestOps,List.length_cons]
  exact Nat.succ_le_succ (ipField_bound i d)

def matchTestOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .matchTest) :: (if matched i ≠ none then (saveRequestOps i d) else (leaveOps i d))

theorem matchTest_path : Path (Edge i d) .matchTest (matchTestOps i d) .returned := by
  unfold matchTestOps
  split
  · exact .cons (.matchTest (by assumption)) (saveRequest_path i d)
  · exact .cons (.noRequest (by assumption)) (leave_path i d)

theorem matchTest_bound : (matchTestOps i d).length ≤ 24 := by
  rw [matchTestOps,List.length_cons]
  split
  · have := (saveRequest_bound i d); omega
  · have := (leave_bound i d); omega

def identifyOps (i : Input) (d : SendMessage.Input) : List Op :=
  .identify :: (matchTestOps i d)

theorem identify_path : Path (Edge i d) .identify (identifyOps i d) .returned :=
  .cons .identify (matchTest_path i d)

theorem identify_bound : (identifyOps i d).length ≤ 25 := by
  rw [identifyOps,List.length_cons]
  exact Nat.succ_le_succ (matchTest_bound i d)

def loadIdOps (i : Input) (d : SendMessage.Input) : List Op :=
  .loadId :: (identifyOps i d)

theorem loadId_path : Path (Edge i d) .loadId (loadIdOps i d) .returned :=
  .cons .loadId (identify_path i d)

theorem loadId_bound : (loadIdOps i d).length ≤ 26 := by
  rw [loadIdOps,List.length_cons]
  exact Nat.succ_le_succ (identify_bound i d)

def saveSeqOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .saveSeq) :: (loadIdOps i d)

theorem saveSeq_path : Path (Edge i d) .saveSeq (saveSeqOps i d) .returned :=
  .cons .saveSeq (loadId_path i d)

theorem saveSeq_bound : (saveSeqOps i d).length ≤ 27 := by
  rw [saveSeqOps,List.length_cons]
  exact Nat.succ_le_succ (loadId_bound i d)

def seqTestOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .seqTest) :: (if number i.query 1 ≠ none then (saveSeqOps i d) else (leaveOps i d))

theorem seqTest_path : Path (Edge i d) .seqTest (seqTestOps i d) .returned := by
  unfold seqTestOps
  split
  · exact .cons (.seqTest (by assumption)) (saveSeq_path i d)
  · exact .cons (.invalidSeq (by assumption)) (leave_path i d)

theorem seqTest_bound : (seqTestOps i d).length ≤ 28 := by
  rw [seqTestOps,List.length_cons]
  split
  · have := (saveSeq_bound i d); omega
  · have := (leave_bound i d); omega

def seqItemOps (i : Input) (d : SendMessage.Input) : List Op :=
  .seqItem :: (seqTestOps i d)

theorem seqItem_path : Path (Edge i d) .seqItem (seqItemOps i d) .returned :=
  .cons .seqItem (seqTest_path i d)

theorem seqItem_bound : (seqItemOps i d).length ≤ 29 := by
  rw [seqItemOps,List.length_cons]
  exact Nat.succ_le_succ (seqTest_bound i d)

def seqFieldOps (i : Input) (d : SendMessage.Input) : List Op :=
  .seqField :: (seqItemOps i d)

theorem seqField_path : Path (Edge i d) .seqField (seqFieldOps i d) .returned :=
  .cons .seqField (seqItem_path i d)

theorem seqField_bound : (seqFieldOps i d).length ≤ 30 := by
  rw [seqFieldOps,List.length_cons]
  exact Nat.succ_le_succ (seqItem_bound i d)

def idSizeOps (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .idSize) :: (if i.id.length = 8 then (seqFieldOps i d) else (leaveOps i d))

theorem idSize_path : Path (Edge i d) .idSize (idSizeOps i d) .returned := by
  unfold idSizeOps
  split
  · exact .cons (.idSize (by assumption)) (seqField_path i d)
  · exact .cons (.badId (by assumption)) (leave_path i d)

theorem idSize_bound : (idSizeOps i d).length ≤ 31 := by
  rw [idSizeOps,List.length_cons]
  split
  · have := (seqField_bound i d); omega
  · have := (leave_bound i d); omega

def route (i : Input) (d : SendMessage.Input) : List Op :=
  (.body .enter) :: (idSizeOps i d)

theorem program_path : Path (Edge i d) .entry (route i d) .returned :=
  .cons .enter (idSize_path i d)

theorem route_bound : (route i d).length ≤ 32 := by
  rw [route,List.length_cons]
  exact Nat.succ_le_succ (idSize_bound i d)

end Discv5.OnPong
