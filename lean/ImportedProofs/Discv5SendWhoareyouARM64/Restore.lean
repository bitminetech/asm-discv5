import ImportedProofs.Discv5ReseedARM64.WrapperRestore
import ImportedProofs.Discv5SendWhoareyouARM64.Branches

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (savedRegister restored_register)
open Crypto.Poly1305.ARM64 (Replay)

set_option maxRecDepth 8192

theorem restore_decoded : Fragment.restore.operations = Discv5.Reseed.ARM64.restoreCode 96#64 := by
  decide +kernel

theorem restore_effect (s : State) (aligned : s.spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded Fragment.restore.operations s = Discv5.Reseed.ARM64.restoreState s 96#64 := by
  rw [restore_decoded, Discv5.Reseed.ARM64.return_code _ _ aligned canRead]

def returned (s : State) : State := Crypto.HMACSHA256.ARM64.restoreState s 96#64

theorem restoredABI (before s : State) (sp : s.sp + 96#64 = before.sp)
    (saved : ∀ i : Fin 12, s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
      before.readReg64 (savedRegister i.val)) :
    (returned s).pc = before.readReg64 .lr ∧ (returned s).sp = before.sp ∧
      (returned s).mem = s.mem ∧ (returned s).status = s.status ∧
      ∀ i : Fin 12, (returned s).readReg64 (savedRegister i.val) = before.readReg64 (savedRegister i.val) := by
  exact ⟨saved 1, sp, rfl, rfl, fun i => (restored_register s 96#64 i).trans (saved i)⟩

theorem returned_eq (s : State) :
    let loaded := Discv5.Reseed.ARM64.restoreState s 96#64
    loaded.setPC (loaded.readReg64 .lr) = returned s := by
  simp [returned, Discv5.Reseed.ARM64.restoreState, Discv5.Reseed.ARM64.restoreRegs,
    Crypto.HMACSHA256.ARM64.restoreState, Crypto.HMACSHA256.ARM64.restoreRegs,
    State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

end Discv5.SendWhoareyou.ARM64
