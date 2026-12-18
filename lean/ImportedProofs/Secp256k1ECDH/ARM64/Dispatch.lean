import ImportedProofs.Secp256k1ECDH.ARM64.Replay

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation)
open Crypto.ChaCha20.ARM64 (execute)

def rejectGate : Instr := .cbz .W64 true .x0 0xb4

theorem rejectGate_checked :
    Crypto.Poly1305.ARM64.decodeAt program peerBranch = some rejectGate := by decide +kernel

theorem reject_step (s : State) :
    execute rejectGate s =
      if s.readReg64 .x0 = 0#64 then s.advancePC else s.setPC (s.pc + 0xb4#64) := by
  simp [rejectGate, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.readReg]

theorem rejectGate_pure : PureOperation rejectGate where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rw [reject_step]; split <;> rfl
  projects := by
    intro s
    rw [reject_step, reject_step, projection_read64, projection_pc]
    split <;> cases s <;> rfl
  keepsPlatform := by intro s; rw [reject_step]; split <;> cases s <;> rfl

theorem rejectGate_replay {base : BitVec 64} {s : State}
    (pc : s.pc = base + 0x38#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation rejectGate s] (execute rejectGate s) := by
  apply wrapper_one pc (by decide) rejectGate_checked loaded (.pure rejectGate_pure) live
  rw [reject_step]
  split <;> exact live

end Discv5.Imported.Secp256k1ECDH.ARM64
