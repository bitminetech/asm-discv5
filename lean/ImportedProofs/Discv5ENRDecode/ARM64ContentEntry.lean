import ImportedProofs.Discv5ENRDecode.ARM64DigestEntry

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def signatureCopyEntry (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : State :=
  let signatureRow := s.mem.read64 (s.sp + 104#64)
  let signatureOffset := s.mem.read64 (signatureRow + 8#64)
  let wireSignature := s.readReg64 .x22 + signatureOffset
  let scratchSignature := s.readReg64 .x20 + 8
  let a := (s.writeReg64 .x12 signatureRow).advancePC
  let b := (a.writeReg64 .x9 signatureOffset).advancePC
  let c := (b.writeReg64 .x1 wireSignature).advancePC
  let d := (c.writeReg64 .x0 scratchSignature).advancePC
  let e := (d.writeReg64 .x2 64).advancePC
  (e.writeReg64 .lr (base + 0x418)).setPC (target .copy)

/-- Copy the 64 signature bytes from their canonical parser row to aligned scratch. -/
theorem signatureCopyEntry_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x400) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .copy - (base + 0x414) = imm.signExtend 64 <<< 2)
    (aligned : s.spAligned = true)
    (slot : s.mem.canRead (s.sp + 104#64) 8 = true)
    (signatureRead : s.mem.canRead ((s.mem.read64 (s.sp + 104#64)) + 8#64) 8 = true)
    : Steps (program base target) s (signatureCopyEntry base target s) := by
  let signatureRow := s.mem.read64 (s.sp + 104#64)
  let signatureOffset := s.mem.read64 (signatureRow + 8#64)
  let wireSignature := s.readReg64 .x22 + signatureOffset
  let scratchSignature := s.readReg64 .x20 + 8
  let a := (s.writeReg64 .x12 signatureRow).advancePC
  let b := (a.writeReg64 .x9 signatureOffset).advancePC
  let c := (b.writeReg64 .x1 wireSignature).advancePC
  let d := (c.writeReg64 .x0 scratchSignature).advancePC
  let e := (d.writeReg64 .x2 64).advancePC
  let t := (e.writeReg64 .lr (e.pc + 4)).setPC (target .copy)
  have aWord : instruction base target 256 = some (.ldr .W64 .X64 false .x12 (.Offset .sp 104)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have bWord : instruction base target 257 = some (.ldr .W64 .X64 false .x9 (.Offset .x12 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have cWord : instruction base target 258 = some (.addSubShift .W64 .ADD .x1 .x22 .x9 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have dWord : instruction base target 259 = some (.addSubImm .W64 .ADD .x0 .x20 8 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have eWord : instruction base target 260 = some (.moveWide .W64 .MOVZ .x2 64 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have aPC : a.pc = base + 0x404 := by simp [a, pc, BitVec.add_assoc]
  have bPC : b.pc = base + 0x408 := by simp [b, aPC, BitVec.add_assoc]
  have cPC : c.pc = base + 0x40c := by simp [c, bPC, BitVec.add_assoc]
  have dPC : d.pc = base + 0x410 := by simp [d, cPC, BitVec.add_assoc]
  have ePC : e.pc = base + 0x414 := by simp [e, dPC, BitVec.add_assoc]
  have aStep : Step (program base target) s a := by
    have grant : s.mem.canRead (s.sp + 104#64) 8 = true := slot
    have data : s.mem.read64 (s.sp + 104#64) = signatureRow := rfl
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes,
      Memory.readSized, State.writeReg, aligned, grant, data, a, Reg.x12] using stepLoaded (by decide) aWord pc loaded live
  have bStep : Step (program base target) a b := by
    have reg12 : a.readReg64 .x12 = signatureRow := by
      simp (config := {decide := true}) [a, Reg.x12]
    have grant : a.mem.canRead (signatureRow + 8#64) 8 = true := signatureRead
    have data : a.mem.read64 (signatureRow + 8#64) = signatureOffset := rfl
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes,
      Memory.readSized, State.writeReg, reg12, grant, data, b, Reg.x9] using stepLoaded (by decide) bWord aPC loaded live
  have cStep : Step (program base target) b c := by
    have reg22 : b.readReg64 .x22 = s.readReg64 .x22 := by
      simp (config := {decide := true}) [b, a, Reg.x22, Reg.x12, Reg.x9]
    have reg9 : b.readReg64 .x9 = signatureOffset := by
      simp (config := {decide := true}) [b, a, Reg.x9, Reg.x12]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg, State.writeReg,
      c, reg22, reg9, wireSignature, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) cWord bPC loaded live
  have dStep : Step (program base target) c d := by
    have reg20 : c.readReg64 .x20 = s.readReg64 .x20 := by
      simp (config := {decide := true}) [c, b, a, Reg.x20, Reg.x12, Reg.x9, Reg.x1]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
      d, reg20, scratchSignature, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) dWord cPC loaded live
  have eStep : Step (program base target) d e := stepLoaded (by decide) eWord dPC loaded live
  have call : Step (program base target) e t :=
    stepLinked (i := 261) (by decide) (by decide) (by decide) disp ePC loaded live
  have next : e.pc + 4#64 = base + 0x418 := by rw [ePC, BitVec.add_assoc]; rfl
  have eq : t = signatureCopyEntry base target s :=
    congrArg (fun link => (e.writeReg64 .lr link).setPC (target .copy)) next
  exact eq ▸ .step aStep (.step bStep (.step cStep (.step dStep (.step eStep (.step call (.refl _))))))

def contentHeaderEntry (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : State :=
  let signatureRow := s.mem.read64 (s.sp + 104#64)
  let signatureOffset := s.mem.read64 (signatureRow + 8#64)
  let contentOffset := signatureOffset + 64
  let rootOffset := s.mem.read64 (s.readReg64 .x23 + 8#64)
  let rootLength := s.mem.read64 (s.readReg64 .x23 + 16#64)
  let recordEnd := rootOffset + rootLength
  let contentLength := recordEnd - contentOffset
  let contentScratch := s.readReg64 .x20 + 72
  let a := (s.writeReg64 .x12 signatureRow).advancePC
  let b := (a.writeReg64 .x25 signatureOffset).advancePC
  let c := (b.writeReg64 .x25 contentOffset).advancePC
  let d := (c.writeReg64 .x9 rootOffset).advancePC
  let e := (d.writeReg64 .x10 rootLength).advancePC
  let f := (e.writeReg64 .x26 recordEnd).advancePC
  let g := (f.writeReg64 .x26 contentLength).advancePC
  let h := (g.writeReg64 .x0 contentScratch).advancePC
  let i := (h.writeReg64 .x1 contentLength).advancePC
  let j := (i.writeReg64 .x2 192).advancePC
  (j.writeReg64 .lr (base + 0x444)).setPC (target .rlpHeader)

/-- Construct the list header arguments from the signature and root rows. -/
theorem contentHeaderEntry_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x418) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .rlpHeader - (base + 0x440) = imm.signExtend 64 <<< 2)
    (aligned : s.spAligned = true)
    (slot : s.mem.canRead (s.sp + 104#64) 8 = true)
    (signatureRead : s.mem.canRead ((s.mem.read64 (s.sp + 104#64)) + 8#64) 8 = true)
    (rootOffsetRead : s.mem.canRead (s.readReg64 .x23 + 8#64) 8 = true)
    (rootLengthRead : s.mem.canRead (s.readReg64 .x23 + 16#64) 8 = true)
    : Steps (program base target) s (contentHeaderEntry base target s) := by
  let signatureRow := s.mem.read64 (s.sp + 104#64)
  let signatureOffset := s.mem.read64 (signatureRow + 8#64)
  let contentOffset := signatureOffset + 64
  let rootOffset := s.mem.read64 (s.readReg64 .x23 + 8#64)
  let rootLength := s.mem.read64 (s.readReg64 .x23 + 16#64)
  let recordEnd := rootOffset + rootLength
  let contentLength := recordEnd - contentOffset
  let contentScratch := s.readReg64 .x20 + 72
  let a := (s.writeReg64 .x12 signatureRow).advancePC
  let b := (a.writeReg64 .x25 signatureOffset).advancePC
  let c := (b.writeReg64 .x25 contentOffset).advancePC
  let d := (c.writeReg64 .x9 rootOffset).advancePC
  let e := (d.writeReg64 .x10 rootLength).advancePC
  let f := (e.writeReg64 .x26 recordEnd).advancePC
  let g := (f.writeReg64 .x26 contentLength).advancePC
  let h := (g.writeReg64 .x0 contentScratch).advancePC
  let i := (h.writeReg64 .x1 contentLength).advancePC
  let j := (i.writeReg64 .x2 192).advancePC
  let t := (j.writeReg64 .lr (j.pc + 4)).setPC (target .rlpHeader)
  have aWord : instruction base target 262 = some (.ldr .W64 .X64 false .x12 (.Offset .sp 104)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have bWord : instruction base target 263 = some (.ldr .W64 .X64 false .x25 (.Offset .x12 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have cWord : instruction base target 264 = some (.addSubImm .W64 .ADD .x25 .x25 64 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have dWord : instruction base target 265 = some (.ldr .W64 .X64 false .x9 (.Offset .x23 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have eWord : instruction base target 266 = some (.ldr .W64 .X64 false .x10 (.Offset .x23 16)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have fWord : instruction base target 267 = some (.addSubShift .W64 .ADD .x26 .x9 .x10 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have gWord : instruction base target 268 = some (.addSubShift .W64 .SUB .x26 .x26 .x25 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have hWord : instruction base target 269 = some (.addSubImm .W64 .ADD .x0 .x20 72 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have iWord : instruction base target 270 = some (.logicalShift .W64 .ORR .x1 .xzr .x26 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have jWord : instruction base target 271 = some (.moveWide .W64 .MOVZ .x2 192 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have aPC : a.pc = base + 0x41c := by simp [a, pc, BitVec.add_assoc]
  have bPC : b.pc = base + 0x420 := by simp [b, aPC, BitVec.add_assoc]
  have cPC : c.pc = base + 0x424 := by simp [c, bPC, BitVec.add_assoc]
  have dPC : d.pc = base + 0x428 := by simp [d, cPC, BitVec.add_assoc]
  have ePC : e.pc = base + 0x42c := by simp [e, dPC, BitVec.add_assoc]
  have fPC : f.pc = base + 0x430 := by simp [f, ePC, BitVec.add_assoc]
  have gPC : g.pc = base + 0x434 := by simp [g, fPC, BitVec.add_assoc]
  have hPC : h.pc = base + 0x438 := by simp [h, gPC, BitVec.add_assoc]
  have iPC : i.pc = base + 0x43c := by simp [i, hPC, BitVec.add_assoc]
  have jPC : j.pc = base + 0x440 := by simp [j, iPC, BitVec.add_assoc]
  have aStep : Step (program base target) s a := by
    have grant : s.mem.canRead (s.sp + 104#64) 8 = true := slot
    have data : s.mem.read64 (s.sp + 104#64) = signatureRow := rfl
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes,
      Memory.readSized, State.writeReg, aligned, grant, data, a, Reg.x12] using stepLoaded (by decide) aWord pc loaded live
  have bStep : Step (program base target) a b := by
    have reg12 : a.readReg64 .x12 = signatureRow := by
      simp (config := {decide := true}) [a, Reg.x12]
    have grant : a.mem.canRead (signatureRow + 8#64) 8 = true := signatureRead
    have data : a.mem.read64 (signatureRow + 8#64) = signatureOffset := rfl
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes,
      Memory.readSized, State.writeReg, reg12, grant, data, b, Reg.x25] using stepLoaded (by decide) bWord aPC loaded live
  have cStep : Step (program base target) b c := by
    have reg25 : b.readReg64 .x25 = signatureOffset := by
      simp (config := {decide := true}) [b, a, Reg.x25, Reg.x12]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
      c, reg25, contentOffset, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) cWord bPC loaded live
  have dStep : Step (program base target) c d := by
    have reg23 : c.readReg64 .x23 = s.readReg64 .x23 := by
      simp (config := {decide := true}) [c, b, a, Reg.x23, Reg.x12, Reg.x25]
    have grant : c.mem.canRead (s.readReg64 .x23 + 8#64) 8 = true := rootOffsetRead
    have data : c.mem.read64 (s.readReg64 .x23 + 8#64) = rootOffset := rfl
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes,
      Memory.readSized, State.writeReg, reg23, grant, data, d, Reg.x9] using stepLoaded (by decide) dWord cPC loaded live
  have eStep : Step (program base target) d e := by
    have reg23 : d.readReg64 .x23 = s.readReg64 .x23 := by
      simp (config := {decide := true}) [d, c, b, a, Reg.x23, Reg.x12, Reg.x25, Reg.x9]
    have grant : d.mem.canRead (s.readReg64 .x23 + 16#64) 8 = true := rootLengthRead
    have data : d.mem.read64 (s.readReg64 .x23 + 16#64) = rootLength := rfl
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes,
      Memory.readSized, State.writeReg, reg23, grant, data, e, Reg.x10] using stepLoaded (by decide) eWord dPC loaded live
  have fStep : Step (program base target) e f := by
    have reg9 : e.readReg64 .x9 = rootOffset := by
      simp (config := {decide := true}) [e, d, c, b, a, Reg.x9, Reg.x12, Reg.x25, Reg.x10]
    have reg10 : e.readReg64 .x10 = rootLength := by
      simp (config := {decide := true}) [e, d, c, b, a, Reg.x10, Reg.x12, Reg.x25, Reg.x9]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg, State.writeReg,
      f, reg9, reg10, recordEnd, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) fWord ePC loaded live
  have gStep : Step (program base target) f g := by
    have reg26 : f.readReg64 .x26 = recordEnd := by
      simp (config := {decide := true}) [f, e, d, c, b, a, Reg.x26, Reg.x12, Reg.x25, Reg.x9, Reg.x10]
    have reg25 : f.readReg64 .x25 = contentOffset := by
      simp (config := {decide := true}) [f, e, d, c, b, a, Reg.x25, Reg.x12, Reg.x9, Reg.x10, Reg.x26]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg, State.writeReg,
      g, reg26, reg25, contentLength, Crypto.ARM64.Imported.addWithCarry64_sub] using stepLoaded (by decide) gWord fPC loaded live
  have hStep : Step (program base target) g h := by
    have reg20 : g.readReg64 .x20 = s.readReg64 .x20 := by
      simp (config := {decide := true}) [g, f, e, d, c, b, a, Reg.x20, Reg.x12, Reg.x25, Reg.x9, Reg.x10, Reg.x26]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
      h, reg20, contentScratch, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) hWord gPC loaded live
  have iStep : Step (program base target) h i := by
    have reg26 : h.readReg64 .x26 = contentLength := by
      simp (config := {decide := true}) [h, g, f, e, d, c, b, a, Reg.x26, Reg.x12, Reg.x25, Reg.x9, Reg.x10, Reg.x0]
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, i, reg26, contentLength] using stepLoaded (by decide) iWord hPC loaded live
  have jStep : Step (program base target) i j := stepLoaded (by decide) jWord iPC loaded live
  have call : Step (program base target) j t :=
    stepLinked (i := 272) (by decide) (by decide) (by decide) disp jPC loaded live
  have next : j.pc + 4#64 = base + 0x444 := by rw [jPC, BitVec.add_assoc]; rfl
  have eq : t = contentHeaderEntry base target s := by
    change (j.writeReg64 .lr (j.pc + 4#64)).setPC (target .rlpHeader) =
      (j.writeReg64 .lr (base + 0x444)).setPC (target .rlpHeader)
    exact congrArg (fun link => (j.writeReg64 .lr link).setPC (target .rlpHeader)) next
  have path : Steps (program base target) s t :=
    .step aStep (.step bStep (.step cStep (.step dStep (.step eStep (.step fStep
      (.step gStep (.step hStep (.step iStep (.step jStep (.step call (.refl _)))))))))))
  rw [← eq]
  exact path

def contentCopyEntry (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : State :=
  let source := s.readReg64 .x22 + s.readReg64 .x25
  let length := s.readReg64 .x26
  let a := (s.writeReg64 .x1 source).advancePC
  let b := (a.writeReg64 .x2 length).advancePC
  (b.writeReg64 .lr (base + 0x450)).setPC (target .copy)

/-- Append the untouched original content bytes to the newly written list header. -/
theorem contentCopyEntry_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x444) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .copy - (base + 0x44c) = imm.signExtend 64 <<< 2)
    : Steps (program base target) s (contentCopyEntry base target s) := by
  let source := s.readReg64 .x22 + s.readReg64 .x25
  let length := s.readReg64 .x26
  let a := (s.writeReg64 .x1 source).advancePC
  let b := (a.writeReg64 .x2 length).advancePC
  let t := (b.writeReg64 .lr (b.pc + 4)).setPC (target .copy)
  have aWord : instruction base target 273 = some (.addSubShift .W64 .ADD .x1 .x22 .x25 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have bWord : instruction base target 274 = some (.logicalShift .W64 .ORR .x2 .xzr .x26 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have aPC : a.pc = base + 0x448 := by simp [a, pc, BitVec.add_assoc]
  have bPC : b.pc = base + 0x44c := by simp [b, aPC, BitVec.add_assoc]
  have aStep : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, a, source, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) aWord pc loaded live
  have bStep : Step (program base target) a b := by
    have reg26 : a.readReg64 .x26 = s.readReg64 .x26 := by
      simp (config := {decide := true}) [a, Reg.x26, Reg.x1]
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, b, reg26, length] using stepLoaded (by decide) bWord aPC loaded live
  have call : Step (program base target) b t :=
    stepLinked (i := 275) (by decide) (by decide) (by decide) disp bPC loaded live
  have next : b.pc + 4#64 = base + 0x450 := by rw [bPC, BitVec.add_assoc]; rfl
  have eq : t = contentCopyEntry base target s :=
    congrArg (fun link => (b.writeReg64 .lr link).setPC (target .copy)) next
  exact eq ▸ .step aStep (.step bStep (.step call (.refl _)))

end Discv5.ENRDecode.ARM64
