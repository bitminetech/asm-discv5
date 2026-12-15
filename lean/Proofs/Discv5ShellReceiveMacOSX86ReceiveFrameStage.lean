import Proofs.Discv5ShellReceiveMacOSX86ReceiveOverlay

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


open Discv5.ShellReceive (ReceiveRequest packetCapacity senderCapacity eventCapacity)
variable {req : ReceiveRequest}

def receiveOutside (s : Cpu) (p : ProcessView) (a : Val) :=
  Outside s p a ∧ ApartBytes s.regs.rdx a eventCapacity

structure ReceiveArea (watch : Val → Prop) (s : Cpu) (p : ProcessView) : Prop where
  data : PayloadArea watch s
  keep : ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint s.rip j pending (receiveOutside s p)

theorem receive_changes (args : request .receive u = receiveArg s req)
    (cap : req.capacity = packetCapacity) (reply : NativeReceive req)
    {a : Val} (outside : receiveOutside s p a) :
    (receiveReturn p u reply).memory.read a = u.mem.read a := by
  obtain ⟨x,y,z⟩ := receive_addresses args
  have free : BuffersApart u p a := by
    refine ⟨?_,?_,?_,outside.1.tls⟩
    · rw [x];exact part_frame outside.2 56 _ (by decide)
    · rw [y];exact part_frame outside.1.localFrame 16 _ (by decide)
    · rw [z];exact part_frame outside.1.localFrame 144 _ (by decide)
  cases h : reply.reply with
  | transferred packet =>
    simp only [receiveReturn,h,ordinaryReturn,Option.elim_none]
    exact native_transfer_outside reply packet h cap p free
  | failed _ _ => exact native_failed_outside free reply h
  | oversized packet =>
    have valid := reply.accepted
    rw [h] at valid
    have impossible : Discv5.ShellSockaddr.SockaddrABI.macos = .windows := valid.1
    cases impossible

theorem loaded_receive (current : LoadedAt s u exports l) (area : LoadArea watch s p)
    (output : ReceiveArea watch s p) (args : request .receive (atReceive exports u) = receiveArg s req)
    (mem : (atReceive exports u).mem = pushed s 783 u.mem)
    (cap : req.capacity = packetCapacity) (reply : NativeReceive req) (abi : NativeVolatile) :
    LoadedAt s (completedReceive exports p u abi reply) exports (l.advance s exports receiveImport) := by
  refine ⟨current.table.after_call (Binding.table_space _ _ area.stack) receiveSite.member
    output.keep ?_,current.support_after receiveSite⟩
  intro a away
  refine (receive_changes args cap reply away).trans ?_
  rw [mem]
  exact pushed_frame s 783 u.mem p a away.1

end Timer

end Discv5.ShellReceive.MacOS.X86_64
