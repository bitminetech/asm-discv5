import ImportedProofs.Secp256k1Sign.DatagramPacketARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

theorem status_check (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base + 140) :
    runDecoded (block l .status) s =
      s.setPC (base + if s.readReg64 .x0 = 0#64 then 144 else 216) := by
  rw [show block l .status = [.cbz .W64 true .x0 76] from rfl]
  by_cases h : s.readReg64 .x0 = 0#64 <;>
    simp [runDecoded,execInstWithSvc,State.readReg,h,State.advancePC,State.setPC,pc,BitVec.add_assoc]

theorem afterMessage (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base + 192) :
    runDecoded (block l .afterMessage) s = s.setPC (base + 216) := by
  rw [show block l .afterMessage = [.b 24] from rfl]
  simp [runDecoded,execInstWithSvc,pc,BitVec.add_assoc]

theorem afterChallenge (l : LinkLayout) (s : State) (base : Word) (pc : s.pc = base + 208) :
    runDecoded (block l .afterChallenge) s = s.setPC (base + 216) := by
  rw [show block l .afterChallenge = [.b 8] from rfl]
  simp [runDecoded,execInstWithSvc,pc,BitVec.add_assoc]

end Discv5.OnDatagram.ARM64
