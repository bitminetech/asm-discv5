import ImportedProofs.Discv5HashARM64.Prepare
import Proofs.HMACSHA256.ARM64Frame

namespace Discv5.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add addWithCarry64_sub)
open Crypto.Keccak256.ARM64 (runRoundCode)

def prologue : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x19 .x20 (.Offset .sp 16),
   .stp .W64 .x21 .x22 (.Offset .sp 32),
   .stp .W64 .x23 .x24 (.Offset .sp 48),
   .stp .W64 .x25 .x26 (.Offset .sp 64),
   .stp .W64 .x27 .x28 (.Offset .sp 80),
   .addSubImm .W64 .SUB .sp .sp 336 false]

theorem prologue_decoded (calls : CallWords) :
    ((words calls).take 8).map decode = prologue.map some := by
  exact (show [decode 0xa9ba7bfd, decode 0x910003fd, decode 0xa90153f3, decode 0xa9025bf5,
    decode 0xa90363f7, decode 0xa9046bf9, decode 0xa90573fb, decode 0xd10543ff] =
    prologue.map some from by decide +kernel)

def spill (s : State) : Memory :=
  Crypto.HMACSHA256.ARM64.frameMem s 96#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem prologue_effect (s : State) (aligned : s.spAligned = true)
    (savedAligned : (savedArea s &&& 15#64) = 0#64)
    (writable : ∀ i < 12, s.mem.canWrite (savedArea s + BitVec.ofNat 64 (8*i)) 8 = true) :
    let frame := s.writeReg64 .x29 (savedArea s)
    let stack := frame.writeReg64 .sp (stackInputAddress s)
    runRoundCode prologue s = (stack.setMem (spill s)).setPC (s.pc + 32#64) := by
  let saved := Crypto.HMACSHA256.ARM64.enteredState s 96#64
  have enter : runRoundCode (Crypto.HMACSHA256.ARM64.saveCode 96#64) s = saved :=
    Crypto.HMACSHA256.ARM64.enter_code s 96#64 aligned savedAligned (fun i => writable i.val i.isLt)
  have split : prologue = Crypto.HMACSHA256.ARM64.saveCode 96#64 ++
      [.addSubImm .W64 .SUB .sp .sp 336 false] := rfl
  rw [split, runRoundCode, List.foldl_append]
  change runRoundCode [.addSubImm .W64 .SUB .sp .sp 336 false]
    (runRoundCode (Crypto.HMACSHA256.ARM64.saveCode 96#64) s) = _
  rw [enter]
  have alloc : (AddWithCarry64 (s.sp - 96#64) (~~~336#64) true).1 = stackInputAddress s := by
    rw [addWithCarry64_sub, stackInputAddress, BitVec.sub_sub]
    congr 1
  change (AddWithCarry64 (s.sp - 96#64) 18446744073709551279#64 true).1 = stackInputAddress s at alloc
  simp (config := { decide := true }) [saved, Crypto.HMACSHA256.ARM64.enteredState, runRoundCode,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.writeReg64,
    Arm64.State.setMem, spill, savedArea, alloc, BitVec.add_assoc]

end Discv5.Hash.ARM64
