import ImportedProofs.Secp256k1Sign.RecordChangeOpenARM64

namespace Discv5.RecordChange.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (restoreCode return_code savedRegister restored_register)
open Discv5.IDVerify.ARM64 (run_cons address_effect move_effect)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

def leave := restoreCode 96

theorem leave_effect (s : State) (aligned : s.sp &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := runDecoded leave s
    t.sp = s.sp + 96 ∧ t.pc = s.mem.read64 (s.sp + 8) ∧
    t.status = s.status ∧ t.mem = s.mem ∧
    ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) := by
  rw [leave,return_code s 96 (beq_iff_eq.mpr aligned) readable]
  exact ⟨rfl,rfl,rfl,rfl,fun i => restored_register s 96 i⟩

theorem skip (s : State) (off : BitVec 64) :
    runDecoded [.b off] s = s.setPC (s.pc + off) := rfl

theorem restore_args (s : State) :
    let t := runDecoded restoreArgs s
    t.pc = s.pc + 12 ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = s.readReg64 .x20 + 496 ∧ t.readReg64 .x1 = s.readReg64 .x21 ∧
    t.readReg64 .x2 = 1544 := by
  have len (q : State) : runDecoded [.moveWide .W64 .MOVZ .x2 1544 0] q =
      (q.writeReg64 .x2 1544).advancePC := rfl
  dsimp only [restoreArgs]
  rw [run_cons,address_effect,run_cons,move_effect,len]
  simp [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,BitVec.add_assoc]

end Discv5.RecordChange.ARM64
