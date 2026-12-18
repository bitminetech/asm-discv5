import ImportedProofs.Discv5OnMessagePacket.RISCV64Shield
import ImportedProofs.Discv5OnMessagePacket.Retained

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}

open OnMessagePacket (callSP retained_outside saves_inside)
open PacketEncode (SameBytes)

theorem dispatch_saved {es v} (valid : l.Valid d) (env : Boundary c plaintext offset)
    (run : Execution c plaintext offset es v)
    (held : ∀ q, (OnMessagePacket.saves l).Contains q → code q)
    (ptr : (stackPointer initial) = callSP l) :
    SameBytes (ramView p initial) (ramView p v) (OnMessagePacket.saves l) :=
  ⟨(saves_inside valid).1,fun q h => outer_bytes env run (held q h)
    (retained_outside valid (depth := 112) (by decide) ptr (.inr h))⟩

end Discv5.HandleMessage.RISCV64
