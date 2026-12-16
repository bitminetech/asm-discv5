import ImportedProofs.Discv5PacketEncode.ARM64WordFrame

namespace Discv5.PacketEncode.ARM64

open Crypto.Baseline (Address)
open Arm64

set_option maxRecDepth 33000
set_option maxHeartbeats 2300000

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

theorem aadList_frame (s : State)
    (fit : Crypto.Baseline.Region.Valid ⟨(s.readReg64 (.gpr 19) + 528#64),24⟩) :
    WriteFrame l f text s.mem (aadListState s).mem ⟨(s.readReg64 (.gpr 19) + 528#64),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) s.mem (s.readReg64 (.gpr 19) + 528#64) 536 (s.readReg64 (.gpr 25)).toNat fit
  rw [BitVec.ofNat_toNat] at words
  simp only [BitVec.add_assoc,show 528#64 + 8#64 = 536#64 by rfl,show 528#64 + 16#64 = 544#64 by rfl] at words
  let u1 := aadList1 s
  have mem0 : u1.mem = (s.mem.write64 (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25))) :=
    putWord_memory s (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25)) rfl
  let u2 := aadList2 s
  let u3 := aadList3 s
  have mem2 : u3.mem = ((s.mem.write64 (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25))).write64 (s.readReg64 (.gpr 19) + 528#64) (536#64)) :=
    putWord_memory u2 (s.readReg64 (.gpr 19) + 528#64) (536#64) mem0
  let u4 := aadList4 s
  let u5 := aadListState s
  have mem4 : u5.mem = (((s.mem.write64 (s.readReg64 (.gpr 19) + 544#64) (s.readReg64 (.gpr 25))).write64 (s.readReg64 (.gpr 19) + 528#64) (536#64)).write64 (s.readReg64 (.gpr 19) + 536#64) (24#64)) :=
    putWord_memory u4 (s.readReg64 (.gpr 19) + 536#64) (24#64) mem2
  change WriteFrame l f text s.mem u5.mem _
  rw [mem4]
  exact words

theorem plainList_frame (s : State)
    (fit : Crypto.Baseline.Region.Valid ⟨(s.sp),24⟩) :
    WriteFrame l f text s.mem (plainListState s).mem ⟨(s.sp),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) s.mem (s.sp) 520 (s.readReg64 (.gpr 25) - 16#64).toNat fit
  rw [BitVec.ofNat_toNat] at words
  simp only [plainListState,plainList5,plainList4,plainList3,plainList2,plainList1,BitVec.add_zero]
  exact words

theorem maskList_frame (s : State)
    (fit : Crypto.Baseline.Region.Valid ⟨(s.sp + 520#64),24⟩) :
    WriteFrame l f text s.mem (maskListState s).mem ⟨(s.sp + 520#64),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) s.mem (s.sp + 520#64) 520 0 fit
  simp only [BitVec.add_assoc,show 520#64 + 8#64 = 528#64 by rfl,show 520#64 + 16#64 = 536#64 by rfl] at words
  let u1 := maskList1 s
  have mem0 : u1.mem = (s.mem.write64 (s.sp + 536#64) (0#64)) :=
    putWord_memory s (s.sp + 536#64) (0#64) rfl
  let u2 := maskList2 s
  let u3 := maskList3 s
  have mem2 : u3.mem = ((s.mem.write64 (s.sp + 536#64) (0#64)).write64 (s.sp + 520#64) (520#64)) :=
    putWord_memory u2 (s.sp + 520#64) (520#64) mem0
  let u4 := maskList4 s
  let u5 := maskListState s
  have mem4 : u5.mem = (((s.mem.write64 (s.sp + 536#64) (0#64)).write64 (s.sp + 520#64) (520#64)).write64 (s.sp + 528#64) (24#64)) :=
    putWord_memory u4 (s.sp + 528#64) (24#64) mem2
  change WriteFrame l f text s.mem u5.mem _
  rw [mem4]
  exact words

theorem wireList_frame (s : State)
    (fit : Crypto.Baseline.Region.Valid ⟨(s.readReg64 (.gpr 23)),24⟩) :
    WriteFrame l f text s.mem (wireListState s).mem ⟨(s.readReg64 (.gpr 23)),24⟩ := by
  have words := publish_frame (l := l) (f := f) (text := text) s.mem (s.readReg64 (.gpr 23)) (s.readReg64 (.gpr 26)).toNat fit
  rw [BitVec.ofNat_toNat] at words
  exact words

theorem cipherList_frame (s : State)
    (fit : Crypto.Baseline.Region.Valid ⟨(s.sp + 1040#64),24⟩) :
    WriteFrame l f text s.mem (cipherListState s).mem ⟨(s.sp + 1040#64),24⟩ := by
  have words := init_frame (l := l) (f := f) (text := text) s.mem (s.sp + 1040#64) 1304 0 fit
  let u1 := cipherList1 s
  let u2 := cipherList2 s
  have mem1 : u2.mem = (s.mem.write64 (s.sp + 1040#64 + 16#64) (0#64)) :=
    putWord_memory u1 (s.sp + 1040#64 + 16#64) (0#64) rfl
  let u3 := cipherList3 s
  let u4 := cipherList4 s
  have mem3 : u4.mem = ((s.mem.write64 (s.sp + 1040#64 + 16#64) (0#64)).write64 (s.sp + 1040#64 + 0#64) (1304#64)) :=
    putWord_memory u3 (s.sp + 1040#64 + 0#64) (1304#64) mem1
  let u5 := cipherList5 s
  let u6 := cipherListState s
  have mem5 : u6.mem = (((s.mem.write64 (s.sp + 1040#64 + 16#64) (0#64)).write64 (s.sp + 1040#64 + 0#64) (1304#64)).write64 (s.sp + 1040#64 + 8#64) (24#64)) :=
    putWord_memory u5 (s.sp + 1040#64 + 8#64) (24#64) mem3
  change WriteFrame l f text s.mem u6.mem _
  rw [mem5,BitVec.add_zero]
  exact words

end Discv5.PacketEncode.ARM64
