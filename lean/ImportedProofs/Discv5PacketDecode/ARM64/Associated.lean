import ImportedProofs.Discv5PacketDecode.ARM64.AuthEnvelope

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

def addImmediate (r base : Reg) (imm : BitVec 12) : Instr := .addSubImm .W64 .ADD r base imm false
def storeWord (r base : Reg) (off : Addr) : Instr := .str .X64 r (.Offset base off)
def moveImmediate (r : Reg) (value : BitVec 16) : Instr := .moveWide .W64 .MOVZ r value 0
def moveRegister (r source : Reg) : Instr := .logicalShift .W64 .ORR r .xzr source .LSL 0

theorem store_word_effect (s : State) (r base : Reg) (off : Addr)
    (notSP : base ≠ .sp) (writable : s.mem.canWrite (s.readReg64 base + off) 8 = true) :
    execute (storeWord r base off) s =
      (s.setMem (s.mem.write64 (s.readReg64 base + off) (s.readReg64 r))).advancePC := by
  simp [storeWord, execute, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, writable, Memory.writeSized]

def associatedOps : List Instr :=
  [addImmediate .x9 .x26 39, addImmediate .x10 .x21 528, storeWord .x9 .x10 16#64,
   moveImmediate .x17 536, storeWord .x17 .x10 0#64, moveImmediate .x17 24, storeWord .x17 .x10 8#64,
   addImmediate .x0 .x21 552, addImmediate .x1 .x21 0, moveImmediate .x2 16]

def associatedArgs (s : State) : State :=
  let h := s.readReg64 .x21
  let staged := (s.writeReg64 .x9 (s.readReg64 .x26 + 39#64)).writeReg64 .x10 (h + 528#64)
  let r := (((staged.writeReg64 .x17 24#64).writeReg64 .x0 (h + 552#64)).writeReg64 .x1 h).writeReg64 .x2 16#64
  (r.setMem (listHeader s.mem (h + 528#64) 536#64 (s.readReg64 .x26 + 39#64))).setPC (s.pc + 40#64)

theorem associated_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 312 associatedOps = true := rfl

def associatedSetupTrace (pc sp header : Addr) : List InstructionObservation :=
  [sequential pc sp, sequential (pc + 4#64) sp,
   ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, header + 544#64, 8⟩]⟩,
   sequential (pc + 12#64) sp,
   ⟨pc + 16#64, pc + 20#64, sp, sp, [⟨true, header + 528#64, 8⟩]⟩,
   sequential (pc + 20#64) sp,
   ⟨pc + 24#64, pc + 28#64, sp, sp, [⟨true, header + 536#64, 8⟩]⟩,
   sequential (pc + 28#64) sp, sequential (pc + 32#64) sp, sequential (pc + 36#64) sp]

set_option linter.unusedSimpArgs false in
theorem associated_effect (s : State)
    (w0 : s.mem.canWrite (s.readReg64 .x21 + 528#64) 8 = true)
    (w8 : s.mem.canWrite (s.readReg64 .x21 + 536#64) 8 = true)
    (w16 : s.mem.canWrite (s.readReg64 .x21 + 544#64) 8 = true) :
    runDecoded associatedOps s = associatedArgs s ∧
      decodedEvents associatedOps s = associatedSetupTrace s.pc s.sp (s.readReg64 .x21) := by
  let h := s.readReg64 .x21
  let count := s.readReg64 .x26 + 39#64
  let m1 := s.mem.write64 (h + 544#64) count
  let m2 := m1.write64 (h + 528#64) 536#64
  let m3 := m2.write64 (h + 536#64) 24#64
  let stage (mem : Memory) (r offset : Addr) :=
    ((((s.writeReg64 .x9 count).writeReg64 .x10 (h + 528#64)).writeReg64 .x17 r).setMem mem).setPC (s.pc + offset)
  let u := ((s.writeReg64 .x9 count).writeReg64 .x10 (h + 528#64)).setPC (s.pc + 8#64)
  have head : execute (addImmediate .x10 .x21 528) (execute (addImmediate .x9 .x26 39) s) = u := by
    simp [u, h, count, addImmediate, execute, execInstWithSvc, execAddSubImm, evalAddSub, State.writeReg,
      State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]
  have first : execute (storeWord .x9 .x10 16#64) u = (u.setMem m1).advancePC := by
    rw [store_word_effect _ _ _ _ (by decide) (by
      simpa [u, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read, BitVec.add_assoc, h] using w16)]
    simp [m1, u, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have imm (s : State) (r : Reg) (v : BitVec 16) :
      execute (moveImmediate r v) s = (s.writeReg64 r (v.zeroExtend 64)).advancePC := by
    change (s.writeReg .W64 r ((v.zeroExtend 64) <<< (0 : Nat))).advancePC = _
    rw [BitVec.shiftLeft_zero]
    rfl
  have loadSize : execute (moveImmediate .x17 536) (u.setMem m1).advancePC = stage m1 536#64 16#64 := by
    rw [imm]
    simp [u, stage, State.setMem, State.setPC, State.writeReg64, State.advancePC, BitVec.add_assoc]
  have middle : execute (storeWord .x17 .x10 0#64) (stage m1 536#64 16#64) = stage m2 536#64 20#64 := by
    rw [store_word_effect _ _ _ _ (by decide) (by
      simpa [stage, State.setMem, State.setPC, State.writeReg64, State.readReg64, RegFile.write,
        RegFile.read, m1, h, canWrite_write64] using w0)]
    simp [stage, m2, State.setMem, State.setPC, State.writeReg64, State.readReg64, State.advancePC,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  have loadOffset : execute (moveImmediate .x17 24) (stage m2 536#64 20#64) = stage m2 24#64 24#64 := by
    rw [imm]
    simp [stage, State.writeReg64, State.setMem, State.setPC, State.advancePC, RegFile.write, BitVec.add_assoc]
    funext i
    by_cases h : i = 17#5 <;> simp [h]
  have last : execute (storeWord .x17 .x10 8#64) (stage m2 24#64 24#64) = stage m3 24#64 28#64 := by
    rw [store_word_effect _ _ _ _ (by decide) (by
      simpa [stage, State.setMem, State.setPC, State.writeReg64, State.readReg64, RegFile.write,
        RegFile.read, m2, m1, h, BitVec.add_assoc, canWrite_write64] using w8)]
    simp [stage, m3, State.setMem, State.setPC, State.writeReg64, State.readReg64, State.advancePC,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  constructor
  · simp only [associatedOps, runDecoded, show execInstWithSvc noSyscalls = execute from rfl,
      head, first, loadSize, middle, loadOffset, last]
    simp [associatedArgs, listHeader, stage, m3, m2, m1, h, count, addImmediate, moveImmediate, execute,
      execInstWithSvc, execAddSubImm, execMoveWide, evalAddSub, State.writeReg, State.writeReg64, State.readReg,
      State.readReg64, State.setMem, State.setPC, State.advancePC, RegFile.read, RegFile.write, addWithCarry64_add,
      BitVec.add_assoc]
  · simp only [associatedOps, decodedEvents, instructionObservation, show execInstWithSvc noSyscalls = execute from rfl,
      head, first, loadSize, middle, loadOffset, last]
    simp [associatedSetupTrace, sequential, dataAccesses, evalAddrMode, MemWidth.bytes, storeWord,
      h, u, stage, m3, execute, execInstWithSvc, execMoveWide, execAddSubImm, addImmediate, moveImmediate,
      evalAddSub, State.setPC, State.setMem, State.advancePC, State.writeReg, State.readReg,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]

theorem associated_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 312#64) (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (w0 : s.mem.canWrite (s.readReg64 .x21 + 528#64) 8 = true)
    (w8 : s.mem.canWrite (s.readReg64 .x21 + 536#64) 8 = true)
    (w16 : s.mem.canWrite (s.readReg64 .x21 + 544#64) 8 = true) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events (associatedArgs s) ∧
      events.length = 10 ∧ (associatedArgs s).pc = base + 352#64 ∧
      events = associatedSetupTrace (base + 312#64) s.sp (s.readReg64 .x21) := by
  obtain ⟨effect, trace⟩ := associated_effect s w0 w8 w16
  have run := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (associated_checked calls) pc code
    (show (runDecoded associatedOps s).status = .Running by rw [effect]; exact live)
  rw [effect] at run
  refine ⟨_, run, rfl, ?_, pc ▸ trace⟩
  change s.pc + 40#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem associated_args (s : State) :
    let t := associatedArgs s
    t.readReg64 .x0 = s.readReg64 .x21 + 552#64 ∧ t.readReg64 .x1 = s.readReg64 .x21 ∧
    t.readReg64 .x2 = 16#64 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧ t.readReg64 .x26 = s.readReg64 .x26 ∧ t.sp = s.sp ∧
    t.mem = listHeader s.mem (s.readReg64 .x21 + 528#64) 536#64 (s.readReg64 .x26 + 39#64) := by
  simp [associatedArgs, State.readReg64, State.writeReg64, State.setMem, State.setPC, RegFile.read, RegFile.write]

end Discv5.PacketDecode.ARM64
