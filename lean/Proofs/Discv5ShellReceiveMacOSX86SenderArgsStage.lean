import Proofs.Discv5ShellReceiveMacOSX86EndpointStage
import Proofs.Discv5ShellReceiveMacOSX86ReceiveSignStage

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


theorem sender_args_stage (h : At s exports u 793) (b : ReceiveSpace s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Stage watch s exports u (senderArguments.foldl (fun t ins => step ins t) u) l l 3 [] := by
  have live := h.live
  have pc : u.rip = pcAt s.rip 156 := h.site
  obtain ⟨xs,n,run⟩ := sender_arguments_segment live h.stable.image pc
    (b.outside 156) (b.outside 157) (b.outside 158)
  apply Stage.silent run current area (sender_arguments_execution u live).2.1 n
  let mid := step (instruction 156) u
  let last := step (instruction 157) mid
  have move := show instruction 156 = senderArguments[0] by decide +kernel
  have lea₁ := show instruction 157 = senderArguments[1] by decide +kernel
  have lea₂ := show instruction 158 = senderArguments[2] by decide +kernel
  have moveResult : mid = (u.setReg .q .r14 (u.getReg .q .rax)).setRip (u.rip + 3) := by
    unfold mid
    rw [move]
    simp [senderArguments, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
      wellFormed2, Operand.isMem]
  have midPC : mid.rip = pcAt s.rip 157 := by
    rw [moveResult]
    change u.rip + 3 = _
    rw [pc]
    change s.rip + 793#64 + 3#64 = s.rip + 796#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  have midLive : mid.ms = none := by rw [moveResult]; exact live
  have leaResult : last = (mid.setReg .q .rdi (mid.regs.rsp + 16)).setRip (mid.rip + 5) := by
    unfold last
    rw [lea₁]
    simp [senderArguments, step, Cpu.stopped, midLive, atStack, Ea.offset, Regs.get]
  have lastPC : last.rip = pcAt s.rip 158 := by
    rw [leaResult]
    change mid.rip + 5 = _
    rw [midPC]
    change s.rip + 796#64 + 5#64 = s.rip + 801#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨_,rfl,k,back⟩ := run.uncons 156 pc (n := 2) n
  rw [back.two 157 158 midPC lastPC k,move,lea₁,lea₂]
  intro o mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
