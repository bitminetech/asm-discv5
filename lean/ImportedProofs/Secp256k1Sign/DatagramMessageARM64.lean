import ImportedProofs.Secp256k1Sign.DatagramStatusARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open private imm from ImportedProofs.Secp256k1Sign.DatagramOpenARM64

def resetArgs : List Instr :=
  [.moveWide .W64 .MOVZ .x9 5472 0,
   .addSubShift .W64 .ADD .x9 (.gpr 28) .x9 .LSL 0,
   .str .X64 .xzr (.Offset (.gpr 9) 16),
   .moveWide .W64 .MOVZ (.gpr 17) 1304 0,
   .str .X64 (.gpr 17) (.Offset (.gpr 9) 0),
   .moveWide .W64 .MOVZ (.gpr 17) 24 0,
   .str .X64 (.gpr 17) (.Offset (.gpr 9) 8),
   .ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 28) 168),
   mov .x0 (.gpr 28)]

def testFlag (challenge : Bool) : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x21 (if challenge then 1 else 0) false,.bCond .NE 12]

theorem message_decoded (l : LinkLayout) : block l .message = resetArgs ++ testFlag false := rfl
theorem challenge_decoded (l : LinkLayout) : block l .challenge = testFlag true := rfl

def emptyMessage (s : State) :=
  let p := incoming s
  ((s.mem.write64 (p+5488) 0).write64 (p+5472) 1304).write64 (p+5480) 24

def flag (s : State) := (emptyMessage s).read64 (incoming s + 168)

structure MessageAccess (s : State) : Prop where
  count : s.mem.canWrite (incoming s + 5488) 8 = true
  size : (s.mem.write64 (incoming s + 5488) 0).canWrite (incoming s + 5472) 8 = true
  offset : ((s.mem.write64 (incoming s + 5488) 0).write64 (incoming s + 5472) 1304).canWrite
    (incoming s + 5480) 8 = true
  flag : (emptyMessage s).canRead (incoming s + 168) 8 = true

theorem reset_effect (s : State) (ok : MessageAccess s) :
    let t := runDecoded resetArgs s
    t.pc = s.pc + 36 ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.mem = emptyMessage s ∧
    t.readReg64 (.gpr 28) = incoming s ∧ t.readReg64 .x0 = incoming s ∧ t.readReg64 .x21 = flag s := by
  rw [resetArgs,run_cons,imm,run_cons,add_offset,run_cons,put_word _ .xzr 9 16 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        RegFile.read,RegFile.write,BitVec.add_assoc,incoming] using ok.count),
    run_cons,imm,run_cons,put_word _ (.gpr 17) 9 0 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming] using ok.size),
    run_cons,imm,run_cons,put_word _ (.gpr 17) 9 8 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming] using ok.offset),
    run_cons,read_word _ 21 28 168 (by decide) (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming,emptyMessage] using ok.flag),
    move_effect]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming,emptyMessage,flag]

theorem flag_effect (s : State) (challenge : Bool) :
    runDecoded (testFlag challenge) s =
      let v := s.readReg64 .x21
      let n : Word := if challenge then 1 else 0
      let t := s.setPState (AddWithCarry64 v (~~~n) true).2
      if v = n then t.advancePC.advancePC else t.setPC (s.pc + 16) := by
  let n : Word := if challenge then 1 else 0
  let v := s.readReg64 .x21
  let t := s.setPState (AddWithCarry64 v (~~~n) true).2
  have cond : ConditionHolds .NE (AddWithCarry64 v (~~~n) true).2 = decide (v ≠ n) := by
    change (!((AddWithCarry64 v (~~~n) true).1 == 0#64)) = _
    rw [addWithCarry64_sub]
    have eq : v - n = 0#64 ↔ v = n := by
      constructor
      · intro h
        simpa [h] using (BitVec.sub_add_cancel v n).symm
      · intro h
        simp [h]
    apply Bool.eq_iff_iff.mpr
    simp [eq]
  have branch : runDecoded (testFlag challenge) s = (if ConditionHolds .NE (AddWithCarry64 v (~~~n) true).2 then
    t.advancePC.setPC (t.advancePC.pc + 12) else t.advancePC.advancePC) := by
    cases challenge <;> rfl
  rw [branch,cond]
  by_cases h : v = n
  · rw [if_neg (by simp [h]),if_pos h]
  · rw [if_pos (decide_eq_true h),if_neg h]
    change t.setPC (s.pc + 4#64 + 12#64) = _
    rw [BitVec.add_assoc]; rfl

end Discv5.OnDatagram.ARM64
