import ImportedProofs.Discv5Timers.Schedule
import Proofs.Discv5TimersRISCV64Gates
import Proofs.Discv5TimersRISCV64Checks
import Proofs.Discv5TimersRISCV64Received

namespace Discv5.Timers.RISCV64

def position : Op → SiteIndex
  | .enter => 0
  | .check _ => 21
  | .retire _ => 27
  | .nextRequest _ => 30
  | .checkPing => 33
  | .armPing => 35
  | .scan _ => 42
  | .testPeer => 56
  | .ping _ => 57
  | .allocation _ => 63
  | .pending _ => 64
  | .checkRefresh => 70
  | .armRefresh => 73
  | .start => 77
  | .lookups => 80
  | .advance _ => 84
  | .nextLookup _ => 87
  | .leave => 90

theorem vacant_case (v : Byte) :
    vacantTarget (v.zeroExtend 64) = if v = 0 then 30 else 23 := by
  revert v; decide +kernel

theorem member_case (v : Byte) :
    forPeerTarget (v.zeroExtend 64) = if v = 1 then 45 else 53 := by
  revert v; decide +kernel

theorem pending_case (v : Byte) :
    isPendingTarget (v.zeroExtend 64) = if v = 0 then 47 else 53 := by
  revert v; decide +kernel

theorem answer_eq (q : Request) : answerCode q.received = q.answered := by
  simp [answerCode,Request.answered]

theorem deadline_case (q : Request) (now : Word) :
    notExpiredNext now q.deadline =
    if q.deadline.toNat ≤ now.toNat then 25 else 30 := by
  simp [notExpiredNext, ← Nat.not_le, ite_not]

theorem ping_case (i : Input) :
    checkLaterNext i.now i.nextPing = if pingDue i then 35 else 70 := by
  simp [checkLaterNext, pingDue, ← Nat.not_le, ite_not]

theorem due_case (p : Peer) (now : Word) :
    notDueNext now p.check = if p.check.toNat ≤ now.toNat then 49 else 53 := by
  simp [notDueNext, ← Nat.not_le, ite_not]

theorem prefer_case (i : Input) (j k : Nat) :
    noEarlierNext (i.peer j).check (i.peer k).check =
    if earlier i j k then 52 else 53 := by
  simp [noEarlierNext, earlier, ← Nat.not_lt, ite_not]

theorem first_case (q : Word) : firstChoiceTarget q = if q = 0 then 52 else 50 := by
  simp [firstChoiceTarget]

theorem absent_case (q : Word) : noPeerTarget q = if q = 0 then 70 else 57 := by
  simp [noPeerTarget]

theorem allocation_case (q : Word) :
    request_startResultTarget q = if q = 0 then 70 else 64 := by
  simp [request_startResultTarget]

theorem disabled_case (q : Word) : disabledTarget q = if q = 0 then 80 else 72 := by
  simp [disabledTarget]

theorem refresh_case (i : Input) (enabled : i.nextRefresh ≠ 0) :
    waitingNext i.now i.nextRefresh = if refreshDue i then 73 else 80 := by
  have on : i.nextRefresh ≠ 0#64 := enabled
  simp [waitingNext, refreshDue, on, ← Nat.not_le, ite_not]

theorem request_next {j : Nat} (bound : j < 32) :
    moreRequestsTarget (BitVec.ofNat 64 (32 - j - 1)) = position (requestPoint (j+1)) := by
  unfold moreRequestsTarget requestPoint
  by_cases h : j+1 < 32
  · have ne : BitVec.ofNat 64 (32 - j - 1) ≠ 0#64 :=
      mt (counter_eq (n := 32 - j - 1) (k := 0) (by omega) (by decide)).mp (by omega)
    simp [ne,h,position]
  · have eq : BitVec.ofNat 64 (32 - j - 1) = 0#64 :=
      (counter_eq (n := 32 - j - 1) (k := 0) (by omega) (by decide)).mpr (by omega)
    simp [eq,h,position]

theorem peer_next {j : Nat} (bound : j < NodeFind.slotCount) :
    morePeersTarget (BitVec.ofNat 64 (NodeFind.slotCount - j - 1)) = position (peerPoint (j+1)) := by
  unfold morePeersTarget peerPoint NodeFind.slotCount
  change j < 442 at bound
  by_cases h : j+1 < 442
  · have ne : BitVec.ofNat 64 (442 - j - 1) ≠ 0#64 :=
      mt (counter_eq (n := 442 - j - 1) (k := 0) (by omega) (by decide)).mp (by omega)
    simp [ne,h,position]
  · have eq : BitVec.ofNat 64 (442 - j - 1) = 0#64 :=
      (counter_eq (n := 442 - j - 1) (k := 0) (by omega) (by decide)).mpr (by omega)
    simp [eq,h,position]

theorem lookup_next {j : Nat} (bound : j < 4) :
    moreLookupsTarget (BitVec.ofNat 64 (4 - j - 1)) = position (lookupPoint (j+1)) := by
  unfold moreLookupsTarget lookupPoint
  by_cases h : j+1 < 4
  · have ne : BitVec.ofNat 64 (4 - j - 1) ≠ 0#64 :=
      mt (counter_eq (n := 4 - j - 1) (k := 0) (by omega) (by decide)).mp (by omega)
    simp [ne,h,position]
  · have eq : BitVec.ofNat 64 (4 - j - 1) = 0#64 :=
      (counter_eq (n := 4 - j - 1) (k := 0) (by omega) (by decide)).mpr (by omega)
    simp [eq,h,position]

end Discv5.Timers.RISCV64
