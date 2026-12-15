import Proofs.Discv5ShellReceiveMacOSX86PollStage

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


variable {process : ProcessView}

def lookupCheck (s : Cpu) (p : ProcessView) (pc : Nat) (abi : NativeVolatile) : Contract :=
  expects .errnoPointer .errno (sp s-8) (s.rip+BitVec.ofNat 64 (pc+5)) abi
    (fun dest reply => reply.value = p.errnoAddress ∧ Binding.SameBytes reply.memory dest.mem)

theorem lookup_stage (h : At s exports u pc) (a : Layout s process) (b : ReceiveSpace s process)
    (site : Site pc .errnoPointer) (slot : Slot) (atPC : offset slot = pc+5)
    (ins : instruction slot = loadErrno)
    (code : UInt32) (read : u.mem.readSize .d process.errnoAddress = code.toBitVec.zeroExtend 64)
    (abi : NativeVolatile) (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, LookupRun s u exports process site abi tr v ∧ tr.length = 3 ∧
      At s exports v (pc+8) ∧ v.mem = pushed s pc u.mem ∧
      v.regs.r13 = code.toBitVec.zeroExtend 64 ∧ v.regs.r14 = u.regs.r14 ∧
      Stage watch s exports u v l (l.advance s exports site.image) 8 [lookupCheck s process pc abi] := by
  obtain ⟨front,w,call,k,post⟩ := invoke h a site .errno rfl abi (lookupReply s u pc process)
    (pushed_frame s pc u.mem process)
  have actual : w.mem.readSize .d w.regs.rax = code.toBitVec.zeroExtend 64 := by
    rw [post.memory,post.value]
    exact (b.link.preserves h.stable.image h.stable.saved
      (s.rip + BitVec.ofNat 64 (pc+5))).2.2.trans read
  have load := post.active.retire a.outside slot atPC loadErrno ins
  rw [load_errno_execution w post.active.live code actual] at load
  let v := {w with rip := w.rip + 3,regs := {w.regs with r13 := code.toBitVec.zeroExtend 64}}
  have f : Pure w v 3 {w.regs with r13 := code.toBitVec.zeroExtend 64} :=
    ⟨post.active.live,rfl,rfl,rfl,rfl⟩
  have first := (call.lookup_visit h a current area).stage
  have last : Stage watch s exports w v (l.advance s exports site.image) (l.advance s exports site.image) 1 [] := by
    apply Stage.segment load first.loaded (first.loaded.same rfl) area
    intro addr allowed o m
    obtain rfl := List.mem_singleton.mp m
    change DataApart addr _
    simp [loadErrno,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    have value : w.regs.rax = process.errnoAddress := post.value
    rw [value]
    exact DataApart.load (area.data _ allowed).2.2
  exact ⟨_,v,⟨front,w,_,rfl,call,load⟩,by simp [k],f.advance post.active rfl rfl rfl,
    post.memory,rfl,post.ready,first.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
