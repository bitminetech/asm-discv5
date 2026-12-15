import Proofs.Discv5ShellReceiveMacOSX86Receipt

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


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}


def checkReceipt (s : Cpu) (p : ProcessView) (v : Cpu) : Registration origin due → Prop
  | .systemError err _ => errorBit v = true ∧
      v.mem.readSize .d p.errnoAddress = err.toBitVec.zeroExtend 64
  | .receiptError err _ => errorBit v = false ∧
      v.mem.readSize .q (sp s+80) = err.toBitVec.zeroExtend 64
  | .queued .. | .active .. => errorBit v = false ∧ v.mem.readSize .q (sp s+80) = 0

theorem check_receipt (a : Layout s process) (result : RegisterOutput reg)
    (value : v.regs.rax = result.value) (mem : v.mem = registerMemory s process m reg) :
    checkReceipt s process v reg := by
  have sign : errorBit v = (result.value.truncate 32).getLsbD 31 := by
    rw [errorBit,value,BitVec.truncate,BitVec.getLsbD_setWidth]; rfl
  have word := result.low
  cases reg with
  | systemError err valid =>
    exact ⟨by rw [sign,← Option.some.inj word];rfl,by rw [mem];exact read_errno _ _ err⟩
  | receiptError err valid =>
    refine ⟨by rw [sign,← Option.some.inj word];rfl,?_⟩
    rw [mem]
    exact (receipt_frame a (registrationReceipt (err.toBitVec.zeroExtend 64)) m).2
  | queued | active =>
    refine ⟨by rw [sign,← Option.some.inj word];rfl,?_⟩
    rw [mem]
    exact (receipt_frame a (registrationReceipt 0) m).2

def registerInput (s u : Cpu) :=
  noTimeout s (timerRecord u.mem (sp s) u.regs.r15)

def RegisterRun (s u : Cpu) (exports : String → Val) (p : ProcessView) (q : Queue)
    (result : RegisterOutput reg) (abi : NativeVolatile) (tr : List Access) (v : Cpu) :=
  ∃ pre w tail, tr = pre ++ tail ∧ Segment s.rip (continuation s) u pre w ∧
    w.mem = registerInput s u ∧ Invocation s exports Site.arm w (armRequest s q)
      abi (registerReply s p w.mem result) tail v

theorem register_run (a : Layout s process) (h : At s exports u 199)
    (held : Held s process old q 0 u.mem) (result : RegisterOutput reg) (abi : NativeVolatile) :
    ∃ tr v, RegisterRun s u exports process q result abi tr v ∧ tr.length = 17 ∧
      At s exports v 309 ∧ Held s process old q 0 v.mem ∧ checkReceipt s process v reg ∧
      v.mem = registerMemory s process (pushed s 304 (registerInput s u)) reg := by
  obtain ⟨pre,x,n,run,point,init,kept⟩ := write_timer a h held
  obtain ⟨args,w,k,prep,site,mem,keep,arg⟩ := arguments a point kept
  have delta := register_delta a w.mem reg
  obtain ⟨tail,v,call,j,post⟩ := invoke site a Site.arm _ arg abi (registerReply s process w.mem result)
    delta.outside
  have memory : w.mem = registerInput s u := by rw [mem,init];rfl
  have final : v.mem = registerMemory s process (pushed s 304 w.mem) reg := post.memory
  refine ⟨_,v,⟨_,w,tail,rfl,run.append prep,memory,call⟩,by simp [n,k,j],post.active,
    ?_,check_receipt a result post.value final,?_⟩
  · rw [final]; exact keep.keep delta.queue
  · rw [final,memory]

end Timer

end Discv5.ShellReceive.MacOS.X86_64
