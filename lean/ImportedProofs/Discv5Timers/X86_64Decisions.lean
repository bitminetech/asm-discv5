import ImportedProofs.Discv5Timers.Schedule
import Proofs.Discv5TimersX86_64Gates
import Proofs.Discv5TimersX86_64Deadlines
import Proofs.Discv5TimersX86_64Checks
import Proofs.Discv5TimersX86_64Received
import Proofs.Discv5TimersX86_64Sweep

namespace Discv5.Timers.X86_64

def position : Op → Site
  | .enter => 0
  | .check _ => 12
  | .retire _ => 19
  | .nextRequest _ => 22
  | .checkPing => 25
  | .armPing => 27
  | .scan _ => 32
  | .testPeer => 47
  | .ping _ => 49
  | .allocation _ => 55
  | .pending _ => 57
  | .checkRefresh => 60
  | .armRefresh => 65
  | .start => 68
  | .lookups => 71
  | .advance _ => 73
  | .nextLookup _ => 76
  | .leave => 79

theorem vacant_case (v : Byte) :
    vacantTarget v = if v = 0 then 22 else 14 := by
  simp [vacantTarget,vacantJump]

theorem member_case (v : Byte) :
    forPeerTarget v = if v = 1 then 34 else 44 := by
  by_cases h : v = 1 <;> simp [forPeerTarget,forPeerJump,h]

theorem pending_case (v : Byte) :
    isPendingTarget v = if v = 0 then 36 else 44 := by
  by_cases h : v = 0 <;> simp [isPendingTarget,isPendingJump,h]

theorem answer_eq (q : Request) : answerCode q.received = q.answered := by
  simp [answerCode,Request.answered]

theorem deadline_case (q : Request) (now : Word) :
    notExpiredNext now q.deadline =
    if q.deadline.toNat ≤ now.toNat then 16 else 22 := by
  simp [notExpiredNext, ← Nat.not_le, ite_not]

theorem ping_case (i : Input) :
    checkLaterNext i.now i.nextPing = if pingDue i then 27 else 60 := by
  simp [checkLaterNext, pingDue, ← Nat.not_le, ite_not]

theorem due_case (p : Peer) (now : Word) :
    notDueNext p.check now = if p.check.toNat ≤ now.toNat then 39 else 44 := by
  simp [notDueNext, ← Nat.not_le, ite_not]

theorem prefer_case (i : Input) (j k : Nat) :
    noEarlierNext (i.peer j).check (i.peer k).check =
    if earlier i j k then 43 else 44 := by
  simp [noEarlierNext, earlier, ← Nat.not_lt, ite_not]

theorem first_case (q : Word) : firstChoiceTarget q = if q = 0 then 43 else 41 := by
  simp [firstChoiceTarget]

theorem absent_case (q : Word) : noPeerTarget q = if q = 0 then 60 else 49 := by
  simp [noPeerTarget]

theorem allocation_case (q : Word) :
    request_startResultTarget q = if q = 0 then 60 else 57 := by
  simp [request_startResultTarget]

theorem disabled_case (q : Word) : disabledTarget q = if q = 0 then 71 else 63 := by
  simp [disabledTarget]

theorem refresh_case (i : Input) (enabled : i.nextRefresh ≠ 0) :
    waitingNext i.now i.nextRefresh = if refreshDue i then 65 else 71 := by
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

end Discv5.Timers.X86_64
