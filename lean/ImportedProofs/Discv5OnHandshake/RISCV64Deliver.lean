import ImportedProofs.Discv5OnHandshake.RISCV64Dispatch
import ImportedProofs.Discv5OnHandshake.Delivery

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
variable {i : OnHandshake.Input} {k : EthLibIdentity.Networking.Discv5.SessionKeys}
variable {c : Driver p base l code (OnHandshake.updated d i k) b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


open OnMessagePacket (HandlerState handler_needs)
open OnMessagePacket.RISCV64 (Arguments)

open OnHandshake.RISCV64 (AtChild Resume Back)
open OnMessagePacket (callSP)

theorem deliver {parent : Address} {q : OnHandshake.Pointers}
    (work : q.work = l.scratch.base)
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (arrival : OnHandshake.Delivery l d i k (ramView p initial))
    (call : AtChild parent l q .dispatch initial)
    (target : OnHandshake.RISCV64.childPC parent (OnHandshake.RISCV64.targetChild .dispatch) = base)
    (held : ∀ q, (OnMessagePacket.saves l).Contains q → code q)
    (host : PacketHost p base l code initial)
    (reply : l.origin = .reply)
    (dir : OnHandshake.DirectoryAt l d i k (ramView p initial) b)
    (env : RunHost c (OnHandshake.plaintext i k) 24) :
    Boundary c (OnHandshake.plaintext i k) 24 ∧
    ∃ es v, Execution c (OnHandshake.plaintext i k) 24 es v ∧
      Result c (messageBody (OnHandshake.plaintext i k)) (reference (OnHandshake.plaintext i k).data.toList) v ∧
      OnPing.RISCV64.Returned initial v ∧ Protected c (OnHandshake.plaintext i k) 24 es v ∧
      es.length ≤ 15 ∧ (es.flatMap Event.localOps).length ≤ 110 ∧
      Budget c (parts base initial l 24 (messageBody (OnHandshake.plaintext i k)) (reference (OnHandshake.plaintext i k).data.toList))
        (es.map Event.steps).sum ∧ Settlement c (OnHandshake.plaintext i k) 24 es v ∧
      Resume parent l q .dispatch v ∧
      PacketEncode.SameBytes (ramView p initial) (ramView p v) (OnMessagePacket.saves l) ∧
      fixedRegs v = fixedRegs initial := by
  have ptr : stackPointer initial = callSP l := by
    rw [stackPointer,call.sp]
    rfl
  have sp : stackPointer initial = l.sp - 112#64 := by
    rw [ptr]
    simp [callSP,OnMessagePacket.saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  exact handshake_handled work (OnHandshake.updated_valid valid i k) arch arrival.input call
    target held host reply (arrival.handler dir c.child) env

end Discv5.HandleMessage.RISCV64
