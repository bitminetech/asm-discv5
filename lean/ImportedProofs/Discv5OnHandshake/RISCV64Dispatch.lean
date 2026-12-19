import ImportedProofs.Discv5OnHandshake.RISCV64Back
import ImportedProofs.Discv5OnMessagePacket.RISCV64Handled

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


open OnMessagePacket (HandlerState handler_needs)
open OnMessagePacket.RISCV64 (Arguments)

open OnHandshake.RISCV64 (AtChild Resume Back)
open OnMessagePacket (callSP)

theorem handshake_back {addr : Address} (ret : s.regs.get? .x1 = some addr)
    (abi : OnPing.RISCV64.Returned s t) : Back s t := by
  refine ⟨?_,abi.sp,abi.saved 11 (by decide),abi.saved 4 (by decide),abi.saved 2 (by decide),
    abi.saved 3 (by decide),abi.saved 6 (by decide),abi.saved 5 (by decide)⟩
  rw [abi.pc,link,ret]
  rfl

theorem handshake_handled {parent : Address} {q : OnHandshake.Pointers}
    (work : q.work = l.scratch.base)
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (input : Incoming l (ramView p initial) plaintext 24)
    (call : AtChild parent l q .dispatch initial)
    (target : OnHandshake.RISCV64.childPC parent (OnHandshake.RISCV64.targetChild .dispatch) = base)
    (held : ∀ q, (OnMessagePacket.saves l).Contains q → code q)
    (host : PacketHost p base l code initial)
    (reply : l.origin = .reply)
    (data : HandlerState l d b (ramView p initial) (reference plaintext.data.toList) c.child)
    (env : RunHost c plaintext 24) :
    Boundary c plaintext 24 ∧
    ∃ es v, Execution c plaintext 24 es v ∧
      Result c (messageBody plaintext) (reference plaintext.data.toList) v ∧
      OnPing.RISCV64.Returned initial v ∧ Protected c plaintext 24 es v ∧
      es.length ≤ 15 ∧ (es.flatMap Event.localOps).length ≤ 110 ∧
      Budget c (parts base initial l 24 (messageBody plaintext) (reference plaintext.data.toList))
        (es.map Event.steps).sum ∧ Settlement c plaintext 24 es v ∧
      Resume parent l q .dispatch v ∧
      PacketEncode.SameBytes (ramView p initial) (ramView p v) (OnMessagePacket.saves l) ∧
      fixedRegs v = fixedRegs initial := by
  have ptr : stackPointer initial = callSP l := by
    rw [stackPointer,call.sp]
    rfl
  have sp : stackPointer initial = l.sp - 112#64 := by
    rw [ptr]
    simp [callSP,OnMessagePacket.saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  have arguments : Arguments l.scratch.base q.slot initial .dispatch := by
    rw [← work]
    exact call.args.2
  obtain ⟨entry,es,v,run,result,abi,safe,count,localBound,budget,settled⟩ :=
    packet_handle valid arch input arguments (call.pc.trans (congrArg some target))
      (by rw [ptr]; exact call.sp) sp (by rw [ptr]; exact call.aligned) host reply data env
  exact ⟨entry,es,v,run,result,abi,safe,count,localBound,budget,settled,
    (handshake_back call.link abi).resume arch call,
    dispatch_saved valid entry run held ptr,abi.fixed⟩

end Discv5.HandleMessage.RISCV64
