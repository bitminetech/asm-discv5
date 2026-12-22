import ImportedProofs.Secp256k1Sign.DatagramStartARM64
import ImportedProofs.Secp256k1Sign.RecordChangeObserveARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation Returned)
open Discv5.RecordChange.ARM64 (event_cons leave_events)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {s u : State}

theorem call_events (l : LinkLayout) (e : Edge) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (site e)) :
    decodedEvents (block l (.call e)) s =
      [observation s.pc (target l base e) s.sp s.sp] := by
  change decodedEvents [branch l e] s = _
  rw [event_cons,call_effect l e base s pc]
  rfl

open private imm from ImportedProofs.Secp256k1Sign.DatagramOpenARM64

theorem prepare_events (l : LinkLayout) (a : SaveAccess s) :
    decodedEvents (block l .entry) s =
      frameEnterEvents s.pc s.sp 96 ++
      [observation (s.pc + 28) (s.pc + 28 + 4) (s.sp - 96) (s.sp - 96),
       observation (s.pc + 28 + 4) (s.pc + 28 + 4 + 4) (s.sp - 96) (s.sp - 96),
       observation (s.pc + 28 + 4 + 4) (s.pc + 28 + 4 + 4 + 4) (s.sp - 96) (s.sp - 96),
       observation (s.pc + 28 + 4 + 4 + 4) (s.pc + 28 + 4 + 4 + 4 + 4) (s.sp - 96) (s.sp - 96),
       observation (s.pc + 28 + 4 + 4 + 4 + 4) (s.pc + 28 + 4 + 4 + 4 + 4 + 4) (s.sp - 96) (s.sp - 96)] := by
  rw [open_decoded,prepare,decodedEvents_append,save_code_events s 96 a.aligned a.frameAligned a.saved,
    enter_code s 96 a.aligned a.frameAligned a.saved,event_cons,move_effect,event_cons,move_effect,
    event_cons,address_effect,event_cons,address_effect,event_cons,imm]
  rfl

end Discv5.OnDatagram.ARM64
