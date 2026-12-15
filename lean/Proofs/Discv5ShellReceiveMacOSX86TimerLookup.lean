import Proofs.Discv5ShellReceiveMacOSX86Acquire

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


def lookupReply (s u : Cpu) (pc : Nat) (p : ProcessView) : Return :=
  ⟨p.errnoAddress,pushed s pc u.mem⟩

def LookupRun (s u : Cpu) (exports : String → Val) (p : ProcessView) (site : Site pc .errnoPointer)
    (abi : NativeVolatile) (trace : List Access) (v : Cpu) :=
  ∃ front w tail, trace = front ++ tail ∧
    Invocation s exports site u .errno abi (lookupReply s u pc p) front w ∧
    Segment s.rip (continuation s) w tail v

theorem lookup (h : At s exports u pc) (a : Layout s process) (b : ReceiveSpace s process)
    (site : Site pc .errnoPointer) (slot : Slot) (atPC : offset slot = pc+5)
    (ins : instruction slot = loadErrno)
    (code : UInt32) (read : u.mem.readSize .d process.errnoAddress = code.toBitVec.zeroExtend 64)
    (abi : NativeVolatile) :
    ∃ tr v, LookupRun s u exports process site abi tr v ∧ tr.length = 3 ∧
      At s exports v (pc+8) ∧ v.mem = pushed s pc u.mem ∧
      v.regs.r13 = code.toBitVec.zeroExtend 64 ∧ v.regs.r14 = u.regs.r14 := by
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
  exact ⟨_,v,⟨front,w,_,rfl,call,load⟩,by simp [k],f.advance post.active rfl rfl rfl,
    post.memory,rfl,post.ready⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
