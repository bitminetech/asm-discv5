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

theorem idSize_rule (o : Start l i d code initial)
    (ok : i.id.length = 8)
    (w : Inv l i d code initial .idSize s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .idSize) s (Inv l i d code initial .seqField) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : (byteView s.mem).read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : s.mem.readSize .q (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [byteView_read64]
    exact dataEq
  obtain ⟨path,cursor⟩ := idSize_run o.entry (h.cursor o guard) h.work raw (o.valid _)
  have step := travel_idSize initial.rip (BitVec.ofNat 64 i.id.length) s
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 i.id.length) = 8#64 := by
    rw [ok]
  have pick : idSizeNext (BitVec.ofNat 64 i.id.length) = 10 := by simp [idSizeNext,branch]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    ok,
    arg⟩

theorem badId_rule (o : Start l i d code initial)
    (bad : ¬ (i.id.length = 8))
    (w : Inv l i d code initial .idSize s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .idSize) s (Inv l i d code initial .leave) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : (byteView s.mem).read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : s.mem.readSize .q (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [byteView_read64]
    exact dataEq
  obtain ⟨path,cursor⟩ := idSize_run o.entry (h.cursor o guard) h.work raw (o.valid _)
  have step := travel_idSize initial.rip (BitVec.ofNat 64 i.id.length) s
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 i.id.length) ≠ 8#64 := by
    intro h
    apply bad
    exact data.size.symm.trans (congrArg BitVec.toNat (dataEq.trans h))
  have pick : idSizeNext (BitVec.ofNat 64 i.id.length) = 94 := by simp [idSizeNext,branch]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,rejected (not_selected (.inl bad)) (by rw [step.data]; exact clean)⟩

theorem ipKind_rule (o : Start l i d code initial)
    (ok : ipLength i.query ≠ none)
    (w : Inv l i d code initial .ipKind s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .ipKind) s (Inv l i d code initial .four) := by
  obtain ⟨h,clean,selected,seq,req,live,value⟩ := w
  have data := o.before.keep clean
  have dataEq : (byteView s.mem).read64 (ipRoot l i.query) = ((byteView s.mem).read64 (ipRoot l i.query)) := rfl
  have raw : s.mem.readSize .q ((ipRoot l i.query)+0#64) = ((byteView s.mem).read64 (ipRoot l i.query)) := by
    rw [BitVec.add_zero,byteView_read64]
  obtain ⟨pathA,curA⟩ := readKind_run o.entry (h.cursor o guard)
  have stepA := travel_readKind initial.rip s
  obtain ⟨path,cursor⟩ := kind_run o.entry curA (show (readKindState initial.rip s).regs.r13 = (ipRoot l i.query) from value) raw (o.valid _)
  have step := stepA.trans (travel_kind initial.rip ((byteView s.mem).read64 (ipRoot l i.query)) (readKindState initial.rip s))
  have pins := step.pins h cursor.pc
  have branch : ((byteView s.mem).read64 (ipRoot l i.query)) = 1#64 := by
    exact (data.decoded.ip_kind live).mpr ok
  have pick : kindNext ((byteView s.mem).read64 (ipRoot l i.query)) = 37 := by simp [kindNext,branch]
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
    (w : Inv l i d code initial .ipKind s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .ipKind) s (Inv l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,live,value⟩ := w
  have data := o.before.keep clean
  have dataEq : (byteView s.mem).read64 (ipRoot l i.query) = ((byteView s.mem).read64 (ipRoot l i.query)) := rfl
  have raw : s.mem.readSize .q ((ipRoot l i.query)+0#64) = ((byteView s.mem).read64 (ipRoot l i.query)) := by
    rw [BitVec.add_zero,byteView_read64]
  obtain ⟨pathA,curA⟩ := readKind_run o.entry (h.cursor o guard)
  have stepA := travel_readKind initial.rip s
  obtain ⟨path,cursor⟩ := kind_run o.entry curA (show (readKindState initial.rip s).regs.r13 = (ipRoot l i.query) from value) raw (o.valid _)
  have step := stepA.trans (travel_kind initial.rip ((byteView s.mem).read64 (ipRoot l i.query)) (readKindState initial.rip s))
  have pins := step.pins h cursor.pc
  have branch : ((byteView s.mem).read64 (ipRoot l i.query)) ≠ 1#64 := by
    exact fun e => bad ((data.decoded.ip_kind live).mp e)
  have pick : kindNext ((byteView s.mem).read64 (ipRoot l i.query)) = 76 := by simp [kindNext,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,selected,
    seq,
    req,
    skipped_ip (data.decoded.bad_kind live branch) (by rw [step.data]; exact clean)⟩

end Discv5.OnPong.X86_64
