import ImportedProofs.Discv5ChallengeNew.ARM64.Memory
import Proofs.Poly1305.ARM64Replay
import Proofs.Discv5CloserARM64

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (saveCode enteredState frameMem enter_code
  writeWords_outside writeWords_perm sp_mask_of_mod stack_address)

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def fragment (first length : Nat) : List Instr :=
  ((Image.arm64.drop first).take length).filterMap decode

def mov (d s : Reg) : Instr := .logicalShift .W64 .ORR d .xzr s .LSL 0

def add (d s : Reg) (imm : BitVec 12) : Instr := .addSubImm .W64 .ADD d s imm false

def literal (d : Reg) (value : BitVec 16) : Instr := .moveWide .W64 .MOVZ d value 0

def setupArguments : List Instr :=
  [mov .x28 .x0, mov .x19 .x1, .ldr .W64 .X64 false .x21 (.Offset .x28 8),
   add .x22 .x28 136, mov .x0 .x19, add .x1 .x22 40, literal .x2 32]

def setupCode : List Instr := fragment 0 14

theorem setup_verify :
    Crypto.Poly1305.ARM64.checkStraightLine program 0 setupCode = true := by decide +kernel

theorem setup_prefix : setupCode = saveCode 96#64 ++ setupArguments := by decide +kernel

theorem frame_mem {s : State} {sha calls} (entry : Entry s sha calls) :
    Frame s (frameMem s 96#64) := by
  refine ⟨?_, fun p => writeWords_perm _ _ _ _ p⟩
  intro p outside
  apply writeWords_outside
  change 96 ≤ (p - (frameLoan s).base).toNat
  apply caller_outside_delta (frameLoan s)
  · exact Crypto.HMACSHA256.stackRegion_valid s.sp 96 (by have := entry.frameAvailable; omega)
  · intro hit
    exact outside ⟨stackBytes s, by simp, frame_inside entry hit⟩

theorem entered_run {s : State} {sha calls} (entry : Entry s sha calls) :
    runDecoded (saveCode 96#64) s = enteredState s 96#64 := by
  apply enter_code
  · exact beq_iff_eq.mpr (sp_mask_of_mod s entry.stackAligned)
  · apply sp_mask_of_mod (s.writeReg64 .sp (s.sp - 96#64))
    change (s.sp - 96#64).toNat % 16 = 0
    rw [stack_address s 96 (by have := entry.frameAvailable; omega)]
    have := entry.stackAligned
    omega
  · exact saved_writable entry

/-- The first BL passes the source ID from the decoded packet header.
The parent preserves the context state pointer across all child calls. -/
structure Setup (s t : State) : Prop where
  pc : t.pc = site s.pc 56
  sp : t.sp = s.sp - 96#64
  live : t.status = .Running
  mem : t.mem = frameMem s 96#64
  x0 : t.readReg64 .x0 = challenge s
  x1 : t.readReg64 .x1 = senderAddress s
  x2 : t.readReg64 .x2 = 32#64
  x19 : t.readReg64 .x19 = challenge s
  x21 : t.readReg64 .x21 = root s
  x22 : t.readReg64 .x22 = scratch s + 136#64
  x28 : t.readReg64 .x28 = scratch s

theorem carry_add (a b : Word) : (AddWithCarry64 a b false).1 = a + b :=
  Discv5.Model.Closer.ARM64.add_exact a b

theorem setup_effect {s : State} {sha calls} (entry : Entry s sha calls) :
    Setup s (runDecoded setupCode s) := by
  rw [setup_prefix, Crypto.Poly1305.ARM64.run_append, entered_run entry]
  have rootRead := (frame_mem entry).keepsSharedRead entry
    (r := rootBytes s) (by simp [dataRegions]) (n := 8) (by change 8 ≤ 8; decide)
  have rootStable := (frame_mem entry).keepsRead64 entry
    (r := rootBytes s) (by simp [dataRegions]) (by change 8 ≤ 8; decide)
  change (frameMem s 96#64).canRead (rootAddress s) 8 = true at rootRead
  change (frameMem s 96#64).read64 (rootAddress s) = root s at rootStable
  simp (config := {decide := true}) [rootAddress, scratch, State.readReg64, State.readReg, RegFile.read] at rootRead rootStable
  constructor <;>
    simp (config := {decide := true}) [setupArguments, mov, add, literal, runDecoded, Crypto.ChaCha20.ARM64.execute,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, execAddSubImm, evalAddSub,
      execLdr, execMoveWide, checkRegSPAligned, checkAddrSPAligned, evalAddrMode, AddrMode.baseReg,
      Memory.readSized, MemWidth.bytes, State.readReg64, State.readReg, State.writeReg64,
      State.writeReg, State.setPC, State.advancePC, RegFile.read, RegFile.write, State.setMem,
      enteredState, entry.live, carry_add, site, scratch, challenge, senderAddress, rootRead, rootStable,
      BitVec.add_assoc, Reg.x19, Reg.x21, Reg.x22, Reg.x28]

end Discv5.ChallengeNew.ARM64
