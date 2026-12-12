import ImportedProofs.Discv5PacketDecode.ARM64.MaskStart

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def listHeader (m : Memory) (base size count : Addr) : Memory :=
  (((m.write64 (base + 16#64) count).write64 base size).write64 (base + 8#64) 24#64)

private def loadImm (r : Reg) (value : BitVec 16) : Instr := .moveWide .W64 .MOVZ r value 0
private def store64 (r base : Reg) (offset : Addr) : Instr := .str .X64 r (.Offset base offset)
private def addImm (r base : Reg) (imm : BitVec 12) : Instr := .addSubImm .W64 .ADD r base imm false
private def move (r source : Reg) : Instr := .logicalShift .W64 .ORR r .xzr source .LSL 0

def listOps : List Instr :=
  [store64 .x9 .sp 16#64, loadImm .x17 520, store64 .x17 .sp 0#64, loadImm .x17 24, store64 .x17 .sp 8#64,
   store64 .xzr .sp 536#64, loadImm .x17 520, store64 .x17 .sp 520#64, loadImm .x17 24, store64 .x17 .sp 528#64,
   addImm .x0 .sp 24, addImm .x1 .x22 16, move .x2 .x9]

def maskedCopyArgs (s : State) : State :=
  let m := listHeader (listHeader s.mem s.sp 520#64 (s.readReg64 .x9)) (s.sp + 520#64) 520#64 0#64
  let r := (((s.writeReg64 .x17 24#64).writeReg64 .x0 (s.sp + 24#64)).writeReg64 .x1 (s.readReg64 .x22 + 16#64))
    |>.writeReg64 .x2 (s.readReg64 .x9)
  (r.setMem m).setPC (s.pc + 52#64)

theorem list_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 100 listOps = true := rfl

private theorem stackStore (s : State) (reg : Reg) (offset : Addr)
    (aligned : s.spAligned = true) (writable : s.mem.canWrite (s.sp + offset) 8 = true) :
    execute (store64 reg .sp offset) s =
      (s.setMem (s.mem.write64 (s.sp + offset) (s.readReg64 reg))).advancePC := by
  change (if !s.spAligned then _ else if !s.mem.canWrite (s.sp + offset) 8 then _ else _) = _
  rw [aligned, writable]
  rfl

def maskListTrace (pc sp : Addr) : List InstructionObservation :=
  [sequential pc sp [⟨true, sp + 16#64, 8⟩],
   sequential (pc + 4#64) sp,
   sequential (pc + 8#64) sp [⟨true, sp, 8⟩],
   sequential (pc + 12#64) sp,
   sequential (pc + 16#64) sp [⟨true, sp + 8#64, 8⟩],
   sequential (pc + 20#64) sp [⟨true, sp + 536#64, 8⟩],
   sequential (pc + 24#64) sp,
   sequential (pc + 28#64) sp [⟨true, sp + 520#64, 8⟩],
   sequential (pc + 32#64) sp,
   sequential (pc + 36#64) sp [⟨true, sp + 528#64, 8⟩],
   sequential (pc + 40#64) sp,
   sequential (pc + 44#64) sp,
   sequential (pc + 48#64) sp]

set_option linter.unusedSimpArgs false in
theorem lists_effects (s : State) (aligned : s.spAligned = true)
    (writes : ∀ n : Nat, n = 0 ∨ n = 8 ∨ n = 16 ∨ n = 520 ∨ n = 528 ∨ n = 536 →
      s.mem.canWrite (s.sp + BitVec.ofNat 64 n) 8 = true) :
    runDecoded listOps s = maskedCopyArgs s ∧ decodedEvents listOps s = maskListTrace s.pc s.sp := by
  let m₁ := s.mem.write64 (s.sp + 16#64) (s.readReg64 .x9)
  let m₂ := m₁.write64 s.sp 520#64
  let m₃ := m₂.write64 (s.sp + 8#64) 24#64
  let m₄ := m₃.write64 (s.sp + 536#64) 0#64
  let m₅ := m₄.write64 (s.sp + 520#64) 520#64
  let m₆ := m₅.write64 (s.sp + 528#64) 24#64
  let staged (m : Memory) (r : Addr) (off : Addr) := ((s.writeReg64 .x17 r).setMem m).setPC (s.pc + off)
  have storeOne : execute listOps[0]! s = (s.setMem m₁).advancePC :=
    stackStore s .x9 16#64 aligned (writes 16 (by decide))
  have immOne : execute listOps[1]! (s.setMem m₁).advancePC = staged m₁ 520#64 8#64 := by
    simp [listOps, loadImm, execute, execInstWithSvc, execMoveWide, staged, State.writeReg, State.advancePC, State.setPC, State.setMem, State.writeReg64, BitVec.add_assoc]
  have write0 : m₁.canWrite (s.sp + 0#64) 8 = true := by
    simpa only [m₁, canWrite_write64] using writes 0 (by decide)
  have write8 : m₂.canWrite (s.sp + 8#64) 8 = true := by
    simpa only [m₂, m₁, canWrite_write64] using writes 8 (by decide)
  have write536 : m₃.canWrite (s.sp + 536#64) 8 = true := by
    simpa only [m₃, m₂, m₁, canWrite_write64] using writes 536 (by decide)
  have write520 : m₄.canWrite (s.sp + 520#64) 8 = true := by
    simpa only [m₄, m₃, m₂, m₁, canWrite_write64] using writes 520 (by decide)
  have write528 : m₅.canWrite (s.sp + 528#64) 8 = true := by
    simpa only [m₅, m₄, m₃, m₂, m₁, canWrite_write64] using writes 528 (by decide)
  have reg (m : Memory) (r n : Addr) : (staged m r n).readReg64 .x17 = r := by
    simp [staged, State.setMem, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have immediate (t : State) (v : BitVec 16) :
      execute (loadImm .x17 v) t = (t.writeReg64 .x17 (v.zeroExtend 64)).advancePC := by
    change (t.writeReg .W64 .x17 ((v.zeroExtend 64) <<< (0 : Nat))).advancePC = _
    rw [BitVec.shiftLeft_zero]
    rfl
  have updateImm (m : Memory) (r : Addr) (off : Addr) (v : BitVec 16) :
      execute (loadImm .x17 v) (staged m r off) = staged m (v.zeroExtend 64) (off + 4#64) := by
    rw [immediate]
    simp [staged, State.advancePC, State.setPC, State.setMem, State.writeReg64, RegFile.write, BitVec.add_assoc]
    funext i; by_cases h : i = 17#5 <;> simp [h]
  have store (m : Memory) (r off address : Addr) (writable : m.canWrite (s.sp + address) 8 = true) :
      execute (store64 .x17 .sp address) (staged m r off) =
        staged (m.write64 (s.sp + address) r) r (off + 4#64) := by
    rw [stackStore (staged m r off) .x17 address aligned writable, reg]
    simp [staged, State.advancePC, State.setPC, State.setMem, BitVec.add_assoc]
  have next2 : execute (store64 .x17 .sp 0#64) (staged m₁ 520#64 8#64) = staged m₂ 520#64 12#64 := by
    simpa only [BitVec.add_zero] using store m₁ 520#64 8#64 0#64 write0
  have next3 : execute (loadImm .x17 24) (staged m₂ 520#64 12#64) = staged m₂ 24#64 16#64 :=
    updateImm m₂ _ _ _
  have next4 : execute (store64 .x17 .sp 8#64) (staged m₂ 24#64 16#64) = staged m₃ 24#64 20#64 :=
    store m₂ _ _ _ write8
  have next5 : execute (store64 .xzr .sp 536#64) (staged m₃ 24#64 20#64) = staged m₄ 24#64 24#64 := by
    rw [stackStore (staged m₃ 24#64 20#64) .xzr 536#64 aligned write536]
    simp [staged, m₄, State.setMem, State.advancePC, State.setPC, State.readReg64, BitVec.add_assoc]
  have next6 : execute (loadImm .x17 520) (staged m₄ 24#64 24#64) = staged m₄ 520#64 28#64 :=
    updateImm m₄ _ _ _
  have next7 : execute (store64 .x17 .sp 520#64) (staged m₄ 520#64 28#64) = staged m₅ 520#64 32#64 :=
    store m₄ _ _ _ write520
  have next8 : execute (loadImm .x17 24) (staged m₅ 520#64 32#64) = staged m₅ 24#64 36#64 :=
    updateImm m₅ _ _ _
  have next9 : execute (store64 .x17 .sp 528#64) (staged m₅ 24#64 36#64) = staged m₆ 24#64 40#64 :=
    store m₅ _ _ _ write528
  have head0 : execute (store64 .x9 .sp 16#64) s = (s.setMem m₁).advancePC := storeOne
  have head1 : execute (loadImm .x17 520) (s.setMem m₁).advancePC = staged m₁ 520#64 8#64 := immOne
  constructor
  · simp only [listOps, runDecoded, show execInstWithSvc noSyscalls = execute from rfl, head0, head1, next2, next3, next4, next5, next6, next7, next8, next9]
    simp [execute, execInstWithSvc, addImm, move, execAddSubImm, evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64,
      maskedCopyArgs, listHeader, staged, State.advancePC, State.setPC, State.setMem, State.readReg64,
      State.writeReg64, State.readReg, State.writeReg, RegFile.read, RegFile.write, addWithCarry64_add,
      m₆, m₅, m₄, m₃, m₂, m₁, BitVec.add_assoc]
  · simp only [listOps, decodedEvents, instructionObservation, show execInstWithSvc noSyscalls = execute from rfl,
      head0, head1, next2, next3, next4, next5, next6, next7, next8, next9]
    simp [execute, execInstWithSvc, addImm, move, execAddSubImm, evalAddSub, execLogicalShift,
      evalLogical, shiftVal, shift64, dataAccesses, store64, loadImm, evalAddrMode, MemWidth.bytes,
      maskListTrace, sequential, staged, State.advancePC, State.setPC, State.setMem,
      State.readReg64, State.writeReg64, State.readReg, State.writeReg, RegFile.read, RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]

theorem lists_effect (s : State) (aligned : s.spAligned = true)
    (writes : ∀ n : Nat, n = 0 ∨ n = 8 ∨ n = 16 ∨ n = 520 ∨ n = 528 ∨ n = 536 →
      s.mem.canWrite (s.sp + BitVec.ofNat 64 n) 8 = true) : runDecoded listOps s = maskedCopyArgs s :=
  (lists_effects s aligned writes).1

end Discv5.PacketDecode.ARM64
