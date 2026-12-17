import ImportedProofs.Discv5OnPong.ARM64SaveArgs
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

theorem portBound_rule (o : Start l i d code initial)
    (ok : (portOf i).toNat < 65536)
    (w : Inv l i d code initial .portBound s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .portBound) s (Inv l i d code initial .reserve) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,decoded,value⟩ := w
  obtain ⟨pathA,curA⟩ := takePort_run o.entry (h.cursor o guard)
  have stepA := travel_takePort initial.pc s
  have readVal : (takePortState initial.pc s).readReg64 (.gpr 25) = (portOf i) := value
  obtain ⟨path,cursor⟩ := badPort_run o.entry curA readVal
  have step := stepA.trans (travel_badPort initial.pc (portOf i) (takePortState initial.pc s))
  have pins := step.pins h cursor.pc
  have branch : ¬ (65536 ≤ (portOf i).toNat) := Nat.not_le.mpr ok
  have pick : badPortNext (portOf i) = 51 := by simp [badPortNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  obtain ⟨loc,len⟩ := proper.locate o.before.decoded o.before.valid decoded ok
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,
    seq,
    req,
    loc,
    len,
    ptr,
    size,
    readVal⟩

theorem outOfRange_rule (o : Start l i d code initial)
    (bad : ¬ ((portOf i).toNat < 65536))
    (w : Inv l i d code initial .portBound s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .portBound) s (Inv l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,decoded,value⟩ := w
  obtain ⟨pathA,curA⟩ := takePort_run o.entry (h.cursor o guard)
  have stepA := travel_takePort initial.pc s
  have readVal : (takePortState initial.pc s).readReg64 (.gpr 25) = (portOf i) := value
  obtain ⟨path,cursor⟩ := badPort_run o.entry curA readVal
  have step := stepA.trans (travel_badPort initial.pc (portOf i) (takePortState initial.pc s))
  have pins := step.pins h cursor.pc
  have branch : 65536 ≤ (portOf i).toNat := Nat.le_of_not_gt bad
  have pick : badPortNext (portOf i) = 74 := by simp [badPortNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,selected,
    seq,
    req,
    skipped_port (.inr bad) (by rw [step.data]; exact clean)⟩

theorem compare_rule (o : Start l i d code initial)
    (ok : (i.stored (peerOf i)).toNat < (sequenceOf i).toNat)
    (w : Inv l i d code initial .compare s) (guard : Guard initial s)
    (read : s.mem.canRead ((member l (peerOf i))+112#64) 8 = true) :
    Total (Step c) (Audit c) (.body .compare) s (Inv l i d code initial .request) := by
  obtain ⟨h,selected,seq,closed,hit,value⟩ := w
  have foundIndex := peer_present hit
  have bound := ((NodeFind.reference_is_first _ _ _).mp foundIndex).1
  have dataEq : s.mem.read64 ((member l (peerOf i))+112#64) = (i.stored (peerOf i)) :=
    (closed.searchable o.before selected.hit).sequence _ bound
  obtain ⟨pathA,curA⟩ := selectPeer_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 0) + 112#64 = ((member l (peerOf i))+112#64) by rw [value]) dataEq read
  have stepA := travel_selectPeer initial.pc (i.stored (peerOf i)) s
  have readVal : (selectPeerState initial.pc (i.stored (peerOf i)) s).readReg64 (.gpr 9) = (i.stored (peerOf i)) := rfl
  have seqVal : (selectPeerState initial.pc (i.stored (peerOf i)) s).readReg64 (.gpr 20) = (sequenceOf i) := seq
  obtain ⟨path,cursor⟩ := stale_run o.entry curA seqVal readVal
  have step := stepA.trans (travel_stale initial.pc (sequenceOf i) (i.stored (peerOf i)) (selectPeerState initial.pc (i.stored (peerOf i)) s))
  have pins := step.pins h cursor.pc
  have branch : ¬ ((sequenceOf i).toNat ≤ (i.stored (peerOf i)).toNat) := Nat.not_le.mpr ok
  have pick : staleNext (sequenceOf i) (i.stored (peerOf i)) = 86 := by simp [staleNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,selected,
    by rw [step.data]; exact closed,
    by rw [refresh_if hit,if_pos ok],
    value⟩

theorem stale_rule (o : Start l i d code initial)
    (bad : ¬ ((i.stored (peerOf i)).toNat < (sequenceOf i).toNat))
    (w : Inv l i d code initial .compare s) (guard : Guard initial s)
    (read : s.mem.canRead ((member l (peerOf i))+112#64) 8 = true) :
    Total (Step c) (Audit c) (.body .compare) s (Inv l i d code initial .leave) := by
  obtain ⟨h,selected,seq,closed,hit,value⟩ := w
  have foundIndex := peer_present hit
  have bound := ((NodeFind.reference_is_first _ _ _).mp foundIndex).1
  have dataEq : s.mem.read64 ((member l (peerOf i))+112#64) = (i.stored (peerOf i)) :=
    (closed.searchable o.before selected.hit).sequence _ bound
  obtain ⟨pathA,curA⟩ := selectPeer_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 0) + 112#64 = ((member l (peerOf i))+112#64) by rw [value]) dataEq read
  have stepA := travel_selectPeer initial.pc (i.stored (peerOf i)) s
  have readVal : (selectPeerState initial.pc (i.stored (peerOf i)) s).readReg64 (.gpr 9) = (i.stored (peerOf i)) := rfl
  have seqVal : (selectPeerState initial.pc (i.stored (peerOf i)) s).readReg64 (.gpr 20) = (sequenceOf i) := seq
  obtain ⟨path,cursor⟩ := stale_run o.entry curA seqVal readVal
  have step := stepA.trans (travel_stale initial.pc (sequenceOf i) (i.stored (peerOf i)) (selectPeerState initial.pc (i.stored (peerOf i)) s))
  have pins := step.pins h cursor.pc
  have branch : (sequenceOf i).toNat ≤ (i.stored (peerOf i)).toNat := Nat.le_of_not_gt bad
  have pick : staleNext (sequenceOf i) (i.stored (peerOf i)) = 92 := by simp [staleNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,finished selected (by rw [refresh_if hit,if_neg bad]) (by rw [step.data]; exact closed)⟩

end Discv5.OnPong.ARM64
