import ImportedProofs.Discv5ENRDecode.ARM64Gate
import Proofs.ARM64.ImportedMemory

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.ARM64.Imported (cells_write8_outside codeLoaded_iff)

set_option maxRecDepth 8192

theorem writeWord_outside (m : Memory) (address query : BitVec 64) {value : BitVec 64}
    (outside : ∀ j < 8, query ≠ address + BitVec.ofNat 64 j) :
    (m.write64 address value).cells query = m.cells query := by
  have h0 : query ≠ address := by simpa using outside 0 (by decide)
  have h1 : query ≠ address + 1#64 := outside 1 (by decide)
  have h2 : query ≠ address + 2#64 := outside 2 (by decide)
  have h3 : query ≠ address + 3#64 := outside 3 (by decide)
  have h4 : query ≠ address + 4#64 := outside 4 (by decide)
  have h5 : query ≠ address + 5#64 := outside 5 (by decide)
  have h6 : query ≠ address + 6#64 := outside 6 (by decide)
  have h7 : query ≠ address + 7#64 := outside 7 (by decide)
  simp [Memory.write64, h0, h1, h2, h3, h4, h5, h6, h7]

theorem loadedAfterWordStore {p : Program} {m : Memory} {address value : BitVec 64}
    (loaded : p.CodeLoaded m)
    (apart : ∀ i < p.code.length, ∀ j < 8, p.base + BitVec.ofNat 64 i ≠ address + BitVec.ofNat 64 j) :
    p.CodeLoaded (m.write64 address value) := by
  obtain ⟨align, valid, code⟩ := codeLoaded_iff.mp loaded
  refine codeLoaded_iff.mpr ⟨align, valid, ?_⟩
  intro i bound
  have same := writeWord_outside m address _ (value := value) (apart i bound)
  simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same] using code i bound

/-- The caller loads the actual payload offset and passes the original ByteList
and the scratch item-table descriptor into the linked RLP decoder. The store
is solely the eight-byte size word at the start of the item table. -/
theorem prepareRLP {base : BitVec 64} {target : Callee → BitVec 64} {s : State} {imm : BitVec 26}
    (pc : s.pc = base + 0x5c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + 480) 8 = true)
    (apart : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x20 + 480 + BitVec.ofNat 64 j)
    (disp : target .rlpDecode - (base + 0x74) = imm.signExtend 64 <<< 2) :
    ∃ t, Steps (program base target) s t ∧
      t.mem = s.mem.write64 (s.readReg64 .x20 + 480) 9624 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.pc = target .rlpDecode ∧ t.readReg64 .lr = base + 0x78 ∧
      t.readReg64 .x0 = s.readReg64 .x19 ∧ t.readReg64 .x1 = s.readReg64 .x20 + 480 ∧
      t.readReg64 .x22 = s.readReg64 .x19 + s.mem.read64 (s.readReg64 .x19 + 8) ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      t.readReg64 .x21 = s.readReg64 .x21 := by
  let descriptor := s.readReg64 .x20 + 480
  let wire := s.readReg64 .x19 + s.mem.read64 (s.readReg64 .x19 + 8)
  let a := (s.writeReg64 .x22 (s.mem.read64 (s.readReg64 .x19 + 8))).advancePC
  let b := (a.writeReg64 .x22 wire).advancePC
  let c := (b.writeReg64 .x1 descriptor).advancePC
  let d := (c.writeReg64 .x9 9624).advancePC
  let e := (d.setMem (s.mem.write64 descriptor 9624)).advancePC
  let f := (e.writeReg64 .x0 (s.readReg64 .x19)).advancePC
  let t := (f.writeReg64 .lr (f.pc + 4)).setPC (target .rlpDecode)
  have wa : instruction base target 23 = some (.ldr .W64 .X64 false .x22 (.Offset .x19 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 24 = some (.addSubShift .W64 .ADD .x22 .x19 .x22 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 25 = some (.addSubImm .W64 .ADD .x1 .x20 480 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 26 = some (.moveWide .W64 .MOVZ .x9 0x2598 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 27 = some (.str .X64 .x9 (.Offset .x1 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wf : instruction base target 28 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x60 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x64 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x68 := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x6c := by simp [d, cpc, BitVec.add_assoc]
  have epc : e.pc = base + 0x70 := by simp [e, dpc, BitVec.add_assoc]
  have fpc : f.pc = base + 0x74 := by simp [f, epc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) wa pc loaded live
    simp [Reg.x19] at read
    simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, a, Reg.x19, read] using step
  have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
    simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
  have sb : Step (program base target) a b := by
    have step := stepLoaded (by decide) wb apc (show (program base target).CodeLoaded a.mem from loaded)
      (show a.status = .Running from live)
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, add, a, b, wire, Reg.x19, Reg.x22] using step
  have sc : Step (program base target) b c := by
    have step := stepLoaded (by decide) wc bpc (show (program base target).CodeLoaded b.mem from loaded)
      (show b.status = .Running from live)
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg,
      State.writeReg, add, a, b, c, descriptor, Reg.x20, Reg.x22] using step
  have sd : Step (program base target) c d := stepLoaded (by decide) wd cpc loaded live
  have se : Step (program base target) d e := by
    have step := stepLoaded (by decide) we dpc (show (program base target).CodeLoaded d.mem from loaded)
      (show d.status = .Running from live)
    have store : s.mem.canWrite descriptor 8 = true := write
    simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, State.writeReg, store, e, d, c, b, a, Reg.x1, Reg.x9] using step
  have post : (program base target).CodeLoaded e.mem := loadedAfterWordStore loaded apart
  have sf : Step (program base target) e f := by
    have step := stepLoaded (by decide) wf epc post (show e.status = .Running from live)
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, f, e, d, c, b, a, Reg.x0, Reg.x1, Reg.x9, Reg.x19, Reg.x22] using step
  have st : Step (program base target) f t :=
    stepLinked (i := 29) (by decide) (by decide) (by decide) disp fpc post live
  refine ⟨t, .step sa (.step sb (.step sc (.step sd (.step se (.step sf (.step st (.refl t))))))),
    rfl, rfl, live, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t, fpc, BitVec.add_assoc]
  all_goals
    simp (config := {decide := true}) [t, f, e, d, c, b, a, Reg.lr, Reg.x0, Reg.x1, Reg.x9, Reg.x19, Reg.x20, Reg.x21, Reg.x22]
    try rfl

end Discv5.ENRDecode.ARM64
