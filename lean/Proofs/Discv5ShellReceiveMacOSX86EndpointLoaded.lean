import Proofs.Discv5ShellReceiveMacOSX86SenderChildStage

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


open Discv5.ShellEndpoint.X86_64 (input output outputRegion)
open Discv5.ShellReceive (eventCapacity)
open Discv5.Baseline (Region)

theorem LoadedAt.event_write (h : LoadedAt s u exports l) (a : ReceiveArea watch s p)
    (mem : ∀ z, ApartBytes s.regs.rdx z eventCapacity → v.mem.read z = u.mem.read z) :
    LoadedAt s v exports l := by
  refine ⟨h.table.frame (keep := receiveOutside s p)
    (fun j m => a.keep j m _ (fun lazy => ((h.table j m).mapping lazy).lazySlot)) ?_,h.support⟩
  exact fun z away => mem z away.2

theorem apart_region {q z : Val} {n : Nat} (away : ApartBytes q z n) :
    ¬ (Region.mk q n).Contains z := by
  intro m
  change q.toNat ≤ z.toNat ∧ z.toNat < q.toNat + n at m
  apply away (z.toNat-q.toNat) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem LoadedAt.endpoint (h : LoadedAt s u exports l) (a : ReceiveArea watch s p)
    (args : Action.endpoint (input u) (output u) u.regs.rsp = endpointAction s)
    (frame : Discv5.ShellEndpoint.X86_64.Frame u v.mem) : LoadedAt s v exports l := by
  have addr : output u = s.regs.rdx+16 := (Action.endpoint.inj args).2.1
  apply h.event_write a
  intro z away
  apply frame
  rw [outputRegion,addr]
  exact apart_region (part_frame away 16 32 (by decide))

end Timer

end Discv5.ShellReceive.MacOS.X86_64
