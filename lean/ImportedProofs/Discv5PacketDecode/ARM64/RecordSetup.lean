import ImportedProofs.Discv5PacketDecode.ARM64.AssociatedCopies

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def recordOps : List Instr :=
  [addImmediate .x10 .x21 200, storeWord .xzr .x10 16#64, moveImmediate .x17 324, storeWord .x17 .x10 0#64,
   moveImmediate .x17 24, storeWord .x17 .x10 8#64, moveImmediate .x0 6, addImmediate .x24 .x24 23]

def recordSetup (s : State) : State :=
  let h := s.readReg64 .x21 + 200#64
  let r := (((s.writeReg64 .x10 h).writeReg64 .x17 24#64).writeReg64 .x0 6#64).writeReg64 .x24
    (s.readReg64 .x24 + 23#64)
  (r.setMem (listHeader s.mem h 324#64 0#64)).setPC (s.pc + 32#64)

theorem record_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 368 recordOps = true := rfl

def recordSetupTrace (pc sp header : Addr) : List InstructionObservation :=
  [sequential pc sp,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨true, header + 216#64, 8⟩]⟩,
   sequential (pc + 8#64) sp,
   ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨true, header + 200#64, 8⟩]⟩,
   sequential (pc + 16#64) sp,
   ⟨pc + 20#64, pc + 24#64, sp, sp, [⟨true, header + 208#64, 8⟩]⟩,
   sequential (pc + 24#64) sp, sequential (pc + 28#64) sp]

set_option linter.unusedSimpArgs false in
theorem record_effect (s : State)
    (w0 : s.mem.canWrite (s.readReg64 .x21 + 200#64) 8 = true)
    (w8 : s.mem.canWrite (s.readReg64 .x21 + 208#64) 8 = true)
    (w16 : s.mem.canWrite (s.readReg64 .x21 + 216#64) 8 = true) :
    runDecoded recordOps s = recordSetup s ∧
      decodedEvents recordOps s = recordSetupTrace s.pc s.sp (s.readReg64 .x21) := by
  let h := s.readReg64 .x21 + 200#64
  let m1 := s.mem.write64 (h + 16#64) 0#64
  let m2 := m1.write64 h 324#64
  let m3 := m2.write64 (h + 8#64) 24#64
  let u := (s.writeReg64 .x10 h).advancePC
  let stage (mem : Memory) (r off : Addr) := (((s.writeReg64 .x10 h).writeReg64 .x17 r).setMem mem).setPC (s.pc + off)
  have start : execute (addImmediate .x10 .x21 200) s = u := by
    simp [execute, execInstWithSvc, execAddSubImm, addImmediate, evalAddSub, State.readReg, State.writeReg,
      addWithCarry64_add, u, h]
  have first : execute (storeWord .xzr .x10 16#64) u = (u.setMem m1).advancePC := by
    rw [store_word_effect _ _ _ _ (by decide) (by simpa [u, h, State.advancePC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc] using w16)]
    simp [m1, u, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have size : execute (moveImmediate .x17 324) (u.setMem m1).advancePC = stage m1 324#64 12#64 := by
    simp [moveImmediate, execute, execInstWithSvc, execMoveWide, u, stage, State.advancePC,
      State.setPC, State.setMem, State.writeReg, State.writeReg64, BitVec.add_assoc]
  have writeSize : execute (storeWord .x17 .x10 0#64) (stage m1 324#64 12#64) = stage m2 324#64 16#64 := by
    rw [store_word_effect _ _ _ _ (by decide) (by simpa [stage, h, m1, State.setPC, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, canWrite_write64] using w0)]
    simp [stage, m2, State.setPC, State.setMem, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  have offs : execute (moveImmediate .x17 24) (stage m2 324#64 16#64) = stage m2 24#64 20#64 := by
    simp [moveImmediate, execute, execInstWithSvc, execMoveWide, stage, State.advancePC, State.setPC, State.setMem,
      State.writeReg, State.writeReg64, RegFile.write, BitVec.add_assoc]
    funext i
    by_cases h : i = 17#5 <;> simp [h]
  have writeOffset : execute (storeWord .x17 .x10 8#64) (stage m2 24#64 20#64) = stage m3 24#64 24#64 := by
    rw [store_word_effect _ _ _ _ (by decide) (by simpa [stage, h, m2, m1, State.setPC, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc, canWrite_write64] using w8)]
    simp [stage, m3, State.setPC, State.setMem, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  constructor
  · simp only [recordOps, runDecoded, show execInstWithSvc noSyscalls = execute from rfl,
      start, first, size, writeSize, offs, writeOffset]
    simp [recordSetup, listHeader, h, stage, m3, m2, m1, execute, execInstWithSvc, execMoveWide, execAddSubImm,
      addImmediate, moveImmediate, evalAddSub, State.setPC, State.setMem, State.advancePC, State.writeReg,
      State.readReg, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]
  · simp only [recordOps, decodedEvents, instructionObservation, show execInstWithSvc noSyscalls = execute from rfl,
      start, first, size, writeSize, offs, writeOffset]
    simp [recordSetupTrace, sequential, dataAccesses, evalAddrMode, MemWidth.bytes, storeWord,
      h, u, stage, m3, execute, execInstWithSvc, execMoveWide, execAddSubImm, addImmediate, moveImmediate,
      evalAddSub, State.setPC, State.setMem, State.advancePC, State.writeReg, State.readReg,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]

theorem record_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 368#64) (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (w0 : s.mem.canWrite (s.readReg64 .x21 + 200#64) 8 = true)
    (w8 : s.mem.canWrite (s.readReg64 .x21 + 208#64) 8 = true)
    (w16 : s.mem.canWrite (s.readReg64 .x21 + 216#64) 8 = true) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events (recordSetup s) ∧
      events.length = 8 ∧ (recordSetup s).pc = base + 400#64 ∧
      events = recordSetupTrace (base + 368#64) s.sp (s.readReg64 .x21) := by
  obtain ⟨effect, trace⟩ := record_effect s w0 w8 w16
  have run := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (record_checked calls) pc code
    (show (runDecoded recordOps s).status = .Running by rw [effect]; exact live)
  rw [effect] at run
  refine ⟨_, run, rfl, ?_, pc ▸ trace⟩
  change s.pc + 32#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem record_setup (s : State) :
    let t := recordSetup s
    t.readReg64 .x0 = 6#64 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x24 = s.readReg64 .x24 + 23#64 ∧ t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.mem = listHeader s.mem (s.readReg64 .x21 + 200#64) 324#64 0#64 := by
  simp [recordSetup, State.readReg64, State.writeReg64, State.setMem, State.setPC, RegFile.read, RegFile.write]

end Discv5.PacketDecode.ARM64
