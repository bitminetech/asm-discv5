import Proofs.Discv5ShellReceiveMacOSX86SocketPhysical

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


open Discv5.ShellReceive (ReceiveRequest)

theorem datagram_data {a : Val} (live : u.ms = none)
    (frame : ApartBytes u.regs.rsp a 216) (socket : WordApart u.regs.rbx a)
    (i : Fin prepareDatagram.length) :
    DataApart a (observe (prefixState u prepareDatagram i.val) prepareDatagram[i.val]) := by
  rcases i with ⟨n,hn⟩
  change n < 7 at hn
  have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases slots with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change DataApart a (observe u ⟨.mov .d (.mem (atStack 144)) (.imm 128),11⟩)
    simp [observe,atStack,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    exact DataApart.store (part_frame frame 144 4 (by decide))
  · simp [prefixState,prepareDatagram,observe,step,Cpu.stopped,live,wellFormed2,Operand.isMem,
      Cpu.setRip,Cpu.writeOperand,Cpu.writeMem,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    exact DataApart.load socket
  all_goals exact DataApart.quiet

theorem datagram_stage {req : ReceiveRequest} (e : DatagramEntry s u p exports req)
    (stack : u.regs.rsp = sp s) (fd : u.regs.rbx = s.regs.rdi)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s) :
    Stage watch s exports u (datagramCall u) l l 7 [] := by
  have delta : Preserves s p u.mem (datagramLength u) := by
    unfold datagramLength
    rw [stack]
    exact (Preserves.refl _ _ _).write .d 128 (fun _ a => part_frame a.localFrame 144 4 (by decide))
  have same : (datagramCall u).mem = datagramLength u := (receive_arguments u e.live).2.1
  have mapped := e.loans.stable.preserved e.loans.buffers
    (fun _ free => Discv5.Bucket.X86_64.writeN_outside _ _ _ 128 _ free.length)
  have block := datagram_block e.live e.pc e.loans.stable.image mapped.image
  have finish : LoadedAt s (datagramCall u) exports l := current.frame area (by rw [same];exact delta)
  refine Stage.block block e.loans.outside area current finish rfl ?_
  intro a m
  apply datagram_data e.live
  · rw [stack];exact (area.data _ m).2.1
  · rw [fd];exact socket _ m

end Timer

end Discv5.ShellReceive.MacOS.X86_64
