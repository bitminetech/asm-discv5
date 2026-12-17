import ImportedProofs.Discv5OnPong.X86_64SaveArgs
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

theorem portBound_rule (o : Start l i d code initial)
    (ok : (portOf i).toNat < 65536)
    (w : Inv l i d code initial .portBound s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .portBound) s (Inv l i d code initial .reserve) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,decoded,value⟩ := w
  obtain ⟨path,cursor⟩ := badPort_run o.entry (h.cursor o guard) value (o.valid _)
  have step := travel_badPort initial.rip (portOf i) s
  have pins := step.pins h cursor.pc
  have branch : ¬ (65536 ≤ (portOf i).toNat) := Nat.not_le.mpr ok
  have pick : badPortNext (portOf i) = 52 := by simp [badPortNext,branch]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  obtain ⟨loc,len⟩ := proper.locate o.before.decoded o.before.valid decoded ok
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,
    seq,
    req,
    loc,
    len,
    ptr,
    size,
    value⟩

theorem outOfRange_rule (o : Start l i d code initial)
    (bad : ¬ ((portOf i).toNat < 65536))
    (w : Inv l i d code initial .portBound s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .portBound) s (Inv l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,proper,ptr,size,decoded,value⟩ := w
  obtain ⟨path,cursor⟩ := badPort_run o.entry (h.cursor o guard) value (o.valid _)
  have step := travel_badPort initial.rip (portOf i) s
  have pins := step.pins h cursor.pc
  have branch : 65536 ≤ (portOf i).toNat := Nat.le_of_not_gt bad
  have pick : badPortNext (portOf i) = 76 := by simp [badPortNext,branch]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,selected,
    seq,
    req,
    skipped_port (.inr bad) (by rw [step.data]; exact clean)⟩

theorem compare_rule (o : Start l i d code initial)
    (ok : (i.stored (peerOf i)).toNat < (sequenceOf i).toNat)
    (w : Inv l i d code initial .compare s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .compare) s (Inv l i d code initial .request) := by
  obtain ⟨h,selected,seq,closed,hit,value⟩ := w
  have foundIndex := peer_present hit
  have bound := ((NodeFind.reference_is_first _ _ _).mp foundIndex).1
  have dataEq : (byteView s.mem).read64 ((member l (peerOf i))+112#64) = (i.stored (peerOf i)) :=
    (closed.searchable o.before selected.hit).sequence _ bound
  have raw : s.mem.readSize .q ((member l (peerOf i))+112#64) = (i.stored (peerOf i)) := by
    rw [byteView_read64]
    exact dataEq
  obtain ⟨pathA,curA⟩ := selectPeer_run o.entry (h.cursor o guard)
  have stepA := travel_selectPeer initial.rip s
  have seqVal : (selectPeerState initial.rip s).regs.rbp = (sequenceOf i) := seq
  obtain ⟨path,cursor⟩ := stale_run o.entry curA seqVal (show (selectPeerState initial.rip s).regs.r12 + 112#64 = ((member l (peerOf i))+112#64) by exact congrArg (fun w : Word => w+112#64) value) raw (o.valid _)
  have step := stepA.trans (travel_stale initial.rip (sequenceOf i) (i.stored (peerOf i)) (selectPeerState initial.rip s))
  have pins := step.pins h cursor.pc
  have branch : ¬ ((sequenceOf i).toNat ≤ (i.stored (peerOf i)).toNat) := Nat.not_le.mpr ok
  have pick : staleNext (sequenceOf i) (i.stored (peerOf i)) = 88 := by simp [staleNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,selected,
    by rw [step.data]; exact closed,
    by rw [refresh_if hit,if_pos ok],
    value⟩

theorem stale_rule (o : Start l i d code initial)
    (bad : ¬ ((i.stored (peerOf i)).toNat < (sequenceOf i).toNat))
    (w : Inv l i d code initial .compare s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .compare) s (Inv l i d code initial .leave) := by
  obtain ⟨h,selected,seq,closed,hit,value⟩ := w
  have foundIndex := peer_present hit
  have bound := ((NodeFind.reference_is_first _ _ _).mp foundIndex).1
  have dataEq : (byteView s.mem).read64 ((member l (peerOf i))+112#64) = (i.stored (peerOf i)) :=
    (closed.searchable o.before selected.hit).sequence _ bound
  have raw : s.mem.readSize .q ((member l (peerOf i))+112#64) = (i.stored (peerOf i)) := by
    rw [byteView_read64]
    exact dataEq
  obtain ⟨pathA,curA⟩ := selectPeer_run o.entry (h.cursor o guard)
  have stepA := travel_selectPeer initial.rip s
  have seqVal : (selectPeerState initial.rip s).regs.rbp = (sequenceOf i) := seq
  obtain ⟨path,cursor⟩ := stale_run o.entry curA seqVal (show (selectPeerState initial.rip s).regs.r12 + 112#64 = ((member l (peerOf i))+112#64) by exact congrArg (fun w : Word => w+112#64) value) raw (o.valid _)
  have step := stepA.trans (travel_stale initial.rip (sequenceOf i) (i.stored (peerOf i)) (selectPeerState initial.rip s))
  have pins := step.pins h cursor.pc
  have branch : (sequenceOf i).toNat ≤ (i.stored (peerOf i)).toNat := Nat.le_of_not_gt bad
  have pick : staleNext (sequenceOf i) (i.stored (peerOf i)) = 94 := by simp [staleNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,finished selected (by rw [refresh_if hit,if_neg bad]) (by rw [step.data]; exact closed)⟩

end Discv5.OnPong.X86_64
