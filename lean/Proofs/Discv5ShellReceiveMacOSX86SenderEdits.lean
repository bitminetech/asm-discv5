import Proofs.Discv5ShellReceiveMacOSX86SenderEndpointStage

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellEndpoint.X86_64 (readEndpoint)
open Discv5.ShellReceive (packetCapacity eventCapacity)
open Discv5.ShellReceive.X86_64.Linux (PayloadBytes)
open Discv5.Bucket.X86_64 (read_word_unchanged)

theorem exit_fields (u : Cpu) (edits : ByteEdits) :
    let v := changeBytes edits u
    v.rip = u.rip ∧ v.regs = u.regs ∧ v.ms = u.ms ∧ v.flags = u.flags := by
  refine ByteEdits.preserve (P := fun v : Cpu => v.rip = u.rip ∧ v.regs = u.regs ∧
    v.ms = u.ms ∧ v.flags = u.flags) ⟨rfl,rfl,rfl,rfl⟩ ?_
  intro v same _ _
  exact ⟨same.1,same.2.1,same.2.2.1,same.2.2.2⟩

theorem LoadedAt.sender (h : LoadedAt s u exports l) (output : ReceiveArea watch s p) :
    readEndpoint (changeBytes l.writes u).mem (s.regs.rdx+16) = readEndpoint u.mem (s.regs.rdx+16) := by
  have same (n : Nat) (small : n+8 ≤ 32) :
      (changeBytes l.writes u).mem.readSize .q (s.regs.rdx+16+BitVec.ofNat 64 n) =
        u.mem.readSize .q (s.regs.rdx+16+BitVec.ofNat 64 n) := by
    apply read_word_unchanged
    intro i hi
    apply h.support.outside
    exact fun m => part_frame (part_frame (output.data _ (.inl m)) 16 32 (by decide)) n 8 small i hi rfl
  have first := same 0 (by decide)
  rw [BitVec.add_zero] at first
  unfold readEndpoint
  rw [first,same 8 (by decide),same 16 (by decide),same 24 (by decide)]

theorem LoadedAt.payload {bs : List UInt8} (h : LoadedAt s u exports l) (output : ReceiveArea watch s p)
    (fit : bs.length ≤ packetCapacity) (data : PayloadBytes u.mem s.regs.rdx bs) :
    PayloadBytes (changeBytes l.writes u).mem s.regs.rdx bs := by
  intro i hi
  have bound : 56+i < eventCapacity := by unfold packetCapacity at fit;unfold eventCapacity;omega
  exact (h.support.outside u (fun m => output.data _ (.inl m) _ bound rfl)).trans (data i hi)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
