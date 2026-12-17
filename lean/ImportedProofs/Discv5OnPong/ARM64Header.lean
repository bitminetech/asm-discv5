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

theorem idSize_rule (o : Start l i d code initial)
    (ok : i.id.length = 8)
    (w : Inv l i d code initial .idSize s) (guard : Guard initial s)
    (read : s.mem.canRead (l.scratch.base+72#64) 8 = true) :
    Total (Step c) (Audit c) (.body .idSize) s (Inv l i d code initial .seqField) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : s.mem.read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  obtain ⟨pathA,curA⟩ := readSize_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 28) + 72#64 = (l.scratch.base+72#64) by rw [h.work]) dataEq read
  have stepA := travel_readSize initial.pc (BitVec.ofNat 64 i.id.length) s
  have readVal : (readSizeState initial.pc (BitVec.ofNat 64 i.id.length) s).readReg64 (.gpr 9) = (BitVec.ofNat 64 i.id.length) := rfl
  obtain ⟨path,cursor⟩ := idSize_run o.entry curA readVal
  have step := stepA.trans (travel_idSize initial.pc (BitVec.ofNat 64 i.id.length) (readSizeState initial.pc (BitVec.ofNat 64 i.id.length) s))
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 i.id.length) = 8#64 := by
    rw [ok]
  have pick : idSizeNext (BitVec.ofNat 64 i.id.length) = 11 := by simp [idSizeNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    ok,
    arg⟩

theorem badId_rule (o : Start l i d code initial)
    (bad : ¬ (i.id.length = 8))
    (w : Inv l i d code initial .idSize s) (guard : Guard initial s)
    (read : s.mem.canRead (l.scratch.base+72#64) 8 = true) :
    Total (Step c) (Audit c) (.body .idSize) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : s.mem.read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  obtain ⟨pathA,curA⟩ := readSize_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 28) + 72#64 = (l.scratch.base+72#64) by rw [h.work]) dataEq read
  have stepA := travel_readSize initial.pc (BitVec.ofNat 64 i.id.length) s
  have readVal : (readSizeState initial.pc (BitVec.ofNat 64 i.id.length) s).readReg64 (.gpr 9) = (BitVec.ofNat 64 i.id.length) := rfl
  obtain ⟨path,cursor⟩ := idSize_run o.entry curA readVal
  have step := stepA.trans (travel_idSize initial.pc (BitVec.ofNat 64 i.id.length) (readSizeState initial.pc (BitVec.ofNat 64 i.id.length) s))
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 i.id.length) ≠ 8#64 := by
    intro h
    apply bad
    exact data.size.symm.trans (congrArg BitVec.toNat (dataEq.trans h))
  have pick : idSizeNext (BitVec.ofNat 64 i.id.length) = 92 := by simp [idSizeNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,rejected (not_selected (.inl bad)) (by rw [step.data]; exact clean)⟩

theorem ipKind_rule (o : Start l i d code initial)
    (ok : ipLength i.query ≠ none)
    (w : Inv l i d code initial .ipKind s) (guard : Guard initial s)
    (read : s.mem.canRead (ipRoot l i.query) 8 = true) :
    Total (Step c) (Audit c) (.body .ipKind) s (Inv l i d code initial .four) := by
  obtain ⟨h,clean,selected,seq,req,live,value⟩ := w
  have data := o.before.keep clean
  have dataEq : s.mem.read64 (ipRoot l i.query) = (s.mem.read64 (ipRoot l i.query)) := rfl
  obtain ⟨pathA,curA⟩ := readKind_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 0) + 0#64 = (ipRoot l i.query) by rw [value,BitVec.add_zero]) dataEq read
  have stepA := travel_readKind initial.pc (s.mem.read64 (ipRoot l i.query)) s
  have readVal : (readKindState initial.pc (s.mem.read64 (ipRoot l i.query)) s).readReg64 (.gpr 9) = (s.mem.read64 (ipRoot l i.query)) := rfl
  obtain ⟨path,cursor⟩ := kind_run o.entry curA readVal
  have step := stepA.trans (travel_kind initial.pc (s.mem.read64 (ipRoot l i.query)) (readKindState initial.pc (s.mem.read64 (ipRoot l i.query)) s))
  have pins := step.pins h cursor.pc
  have branch : (s.mem.read64 (ipRoot l i.query)) = 1#64 := by
    exact (data.decoded.ip_kind live).mpr ok
  have pick : kindNext (s.mem.read64 (ipRoot l i.query)) = 36 := by simp [kindNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,
    seq,
    req,
    live,
    ok,
    value⟩

theorem notBytes_rule (o : Start l i d code initial)
    (bad : ¬ (ipLength i.query ≠ none))
    (w : Inv l i d code initial .ipKind s) (guard : Guard initial s)
    (read : s.mem.canRead (ipRoot l i.query) 8 = true) :
    Total (Step c) (Audit c) (.body .ipKind) s (Inv l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,live,value⟩ := w
  have data := o.before.keep clean
  have dataEq : s.mem.read64 (ipRoot l i.query) = (s.mem.read64 (ipRoot l i.query)) := rfl
  obtain ⟨pathA,curA⟩ := readKind_run o.entry (h.cursor o guard) (show s.readReg64 (.gpr 0) + 0#64 = (ipRoot l i.query) by rw [value,BitVec.add_zero]) dataEq read
  have stepA := travel_readKind initial.pc (s.mem.read64 (ipRoot l i.query)) s
  have readVal : (readKindState initial.pc (s.mem.read64 (ipRoot l i.query)) s).readReg64 (.gpr 9) = (s.mem.read64 (ipRoot l i.query)) := rfl
  obtain ⟨path,cursor⟩ := kind_run o.entry curA readVal
  have step := stepA.trans (travel_kind initial.pc (s.mem.read64 (ipRoot l i.query)) (readKindState initial.pc (s.mem.read64 (ipRoot l i.query)) s))
  have pins := step.pins h cursor.pc
  have branch : (s.mem.read64 (ipRoot l i.query)) ≠ 1#64 := by
    exact fun e => bad ((data.decoded.ip_kind live).mp e)
  have pick : kindNext (s.mem.read64 (ipRoot l i.query)) = 74 := by simp [kindNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,selected,
    seq,
    req,
    skipped_ip (data.decoded.bad_kind live branch) (by rw [step.data]; exact clean)⟩

end Discv5.OnPong.ARM64
