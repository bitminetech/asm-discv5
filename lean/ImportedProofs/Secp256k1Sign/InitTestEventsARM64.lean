import ImportedProofs.Secp256k1Sign.InitMemoryEventsARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events restore_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.RecordChange.ARM64 (linear event_cons)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 41000
set_option maxHeartbeats 3500000


def keyTrace (base sp rc : Address) :=
  let pc := base + 68
  [observation pc (pc+4) sp sp, observation (pc+4) (pc+4+4) sp sp,
    observation (pc+4+4) (base + if rc = 0 then 80 else 328) sp sp]

theorem key_events (s : State) (base : Address) (pc : s.pc = base + 68) :
    decodedEvents keyTest s = keyTrace base s.sp (s.readReg64 .x0) := by
  change [observation s.pc (s.pc+4) s.sp s.sp,
    observation (s.pc+4) (s.pc+4+4) s.sp s.sp,
    observation (s.pc+4+4) (runDecoded keyTest s).pc s.sp (runDecoded keyTest s).sp] = _
  rw [key_check s base pc,pc]
  rfl

def statusTrace (base sp rc : Address) :=
  [observation (base+292) (base + if rc = 0 then 296 else 328) sp sp]

theorem status_events (s : State) (base : Address) (pc : s.pc = base + 292) :
    decodedEvents status s = statusTrace base s.sp (s.readReg64 .x0) := by
  change [observation s.pc (runDecoded status s).pc s.sp (runDecoded status s).sp] = _
  rw [status_check s base pc,pc]
  rfl

end Discv5.Init.ARM64
