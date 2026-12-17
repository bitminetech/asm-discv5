import ImportedProofs.Discv5Timers.Schedule
import Proofs.Discv5TimersARM64Gates
import Proofs.Discv5TimersARM64Choices
import Proofs.Discv5TimersARM64Deadlines
import Proofs.Discv5TimersARM64Checks
import Proofs.Discv5TimersARM64Received
import Proofs.Discv5TimersARM64Sweep

namespace Discv5.Timers.ARM64

def position : Op → Site
  | .enter => 0
  | .check _ => 16
  | .retire _ => 24
  | .nextRequest _ => 27
  | .checkPing => 30
  | .armPing => 33
  | .scan _ => 38
  | .testPeer => 54
  | .ping _ => 55
  | .allocation _ => 61
  | .pending _ => 62
  | .checkRefresh => 67
  | .armRefresh => 71
  | .start => 77
  | .lookups => 80
  | .advance _ => 86
  | .nextLookup _ => 89
  | .leave => 92

theorem vacant_case (v : Byte) :
    vacantTarget v = if v = 0 then 27 else 18 := by
  simp [vacantTarget]

theorem member_case (v : Byte) :
    forPeerTarget v = if v = 1 then 41 else 51 := by
  by_cases h : v = 1 <;> simp [forPeerTarget,forPeerJump,h]

theorem pending_case (v : Byte) :
    isPendingTarget v = if v = 0 then 43 else 51 := by
  by_cases h : v = 0 <;> simp [isPendingTarget,h]

theorem answer_eq (q : Request) : answerCode q.received = q.answered := by
  simp [answerCode,Request.answered]

theorem deadline_case (q : Request) (now : Word) :
    notExpiredNext q.deadline now =
    if q.deadline.toNat ≤ now.toNat then 21 else 27 := by
  simp [notExpiredNext, ← Nat.not_le, ite_not]

theorem ping_case (i : Input) :
    checkLaterNext i.nextPing i.now = if pingDue i then 33 else 67 := by
  simp [checkLaterNext, pingDue, ← Nat.not_le, ite_not]

theorem due_case (p : Peer) (now : Word) :
    notDueNext p.check now = if p.check.toNat ≤ now.toNat then 46 else 51 := by
  simp [notDueNext, ← Nat.not_le, ite_not]

theorem prefer_case (i : Input) (j k : Nat) :
    noEarlierNext (i.peer j).check (i.peer k).check =
    if earlier i j k then 50 else 51 := by
  simp [noEarlierNext, earlier, ← Nat.not_lt, ite_not]

theorem first_case (q : Word) : firstChoiceTarget q = if q = 0 then 50 else 47 := by
  simp [firstChoiceTarget]

theorem absent_case (q : Word) : noPeerTarget q = if q = 0 then 67 else 55 := by
  simp [noPeerTarget]

theorem allocation_case (q : Word) :
    request_startResultTarget q = if q = 0 then 67 else 62 := by
  simp [request_startResultTarget]

theorem disabled_case (q : Word) : disabledTarget q = if q = 0 then 80 else 69 := by
  simp [disabledTarget]

theorem refresh_case (i : Input) (enabled : i.nextRefresh ≠ 0) :
    waitingNext i.nextRefresh i.now = if refreshDue i then 71 else 80 := by
  have on : i.nextRefresh ≠ 0#64 := enabled
  simp [waitingNext, refreshDue, on, ← Nat.not_le, ite_not]

theorem request_next {j : Nat} (bound : j < 32) :
    requestLoopTarget (BitVec.ofNat 64 (32 - j)) = position (requestPoint (j+1)) := by
  unfold requestLoopTarget requestPoint
  by_cases h : j+1 < 32
  · have ne : BitVec.ofNat 64 (32 - j) ≠ 1#64 :=
      mt (counter_eq (n := 32 - j) (k := 1) (by omega) (by decide)).mp (by omega)
    simp [ne,h,position]
  · have eq : BitVec.ofNat 64 (32 - j) = 1#64 :=
      (counter_eq (n := 32 - j) (k := 1) (by omega) (by decide)).mpr (by omega)
    simp [eq,h,position]

theorem peer_next {j : Nat} (bound : j < NodeFind.slotCount) :
    peerLoopTarget (BitVec.ofNat 64 (NodeFind.slotCount - j)) = position (peerPoint (j+1)) := by
  unfold peerLoopTarget peerPoint NodeFind.slotCount
  change j < 442 at bound
  by_cases h : j+1 < 442
  · have ne : BitVec.ofNat 64 (442 - j) ≠ 1#64 :=
      mt (counter_eq (n := 442 - j) (k := 1) (by omega) (by decide)).mp (by omega)
    simp [ne,h,position]
  · have eq : BitVec.ofNat 64 (442 - j) = 1#64 :=
      (counter_eq (n := 442 - j) (k := 1) (by omega) (by decide)).mpr (by omega)
    simp [eq,h,position]

theorem lookup_next {j : Nat} (bound : j < 4) :
    lookupLoopTarget (BitVec.ofNat 64 (4 - j)) = position (lookupPoint (j+1)) := by
  unfold lookupLoopTarget lookupPoint
  by_cases h : j+1 < 4
  · have ne : BitVec.ofNat 64 (4 - j) ≠ 1#64 :=
      mt (counter_eq (n := 4 - j) (k := 1) (by omega) (by decide)).mp (by omega)
    simp [ne,h,position]
  · have eq : BitVec.ofNat 64 (4 - j) = 1#64 :=
      (counter_eq (n := 4 - j) (k := 1) (by omega) (by decide)).mpr (by omega)
    simp [eq,h,position]

end Discv5.Timers.ARM64
