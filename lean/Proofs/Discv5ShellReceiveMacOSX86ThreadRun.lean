import Proofs.Discv5ShellReceiveMacOSX86InstallRun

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


theorem acquired_head (a : Layout s process) (d : Decision s exports c u)
    (sep : Unmodified s (process.thread+8)) (old : CancelState) (r : QueueOutput) :
    (queueMemory s u process old r).readSize .q (process.thread+8) =
      s.mem.readSize .q (process.thread+8) := by
  unfold queueMemory
  refine Eq.trans (read_word_unchanged _ fun i hi =>
    writeN_outside _ _ _ _ 4 (a.threadTLS i hi)) ?_
  rw [head_push a]
  refine Eq.trans (head_local a _ 168 .d _ (by decide)) ?_
  rw [head_push a,d.unchanged _ sep]

def fdStore (s : Cpu) (m : Mem) (q : Queue) :=
  m.writeSize .d (sp s+160) q.fd.toBitVec

theorem store_queue (h : At s exports u 98) (a : Layout s process)
    (fd : Value.trunc .d u.regs.rax = q.fd.toBitVec) :
    ∃ tr v, tr.length = 1 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 105 ∧
      v.mem = fdStore s u.mem q ∧ v.regs.r15 = u.regs.r15 := by
  have run := h.retire a.outside 24 (by decide +kernel)
    ⟨.mov .d (.mem (atStack 160)) (.reg .rax),7⟩ (by decide +kernel)
  rw [stack_register _ _ _ _ _ h.live] at run
  let v := {u with rip := u.rip+7,mem := fdStore s u.mem q}
  have frame : Preserves s process u.mem v.mem :=
    (Preserves.refl s process _).localWrite 160 .d q.fd.toBitVec (by decide)
  have ctx := preserved_context a h.toContext frame h.live rfl rfl rfl rfl
  have dest : v.rip = s.rip + BitVec.ofNat 64 105 := by
    change u.rip + 7 = _
    rw [h.site,BitVec.add_assoc];rfl
  simp only [Regs.get,fd,show u.regs.rsp = sp s from h.stack] at run
  exact ⟨_,v,rfl,run,⟨ctx,dest⟩,rfl,rfl⟩

def threadReply (s w : Cpu) (p : ProcessView) : Return :=
  ⟨p.thread,pushed s 105 w.mem⟩

def ThreadRun (s u : Cpu) (exports : String → Val) (p : ProcessView)
    (abi : NativeVolatile) (tr : List Access) (v : Cpu) :=
  ∃ pre w tail, tr = pre ++ tail ∧ Segment s.rip (continuation s) u pre w ∧
    Invocation s exports Site.thread w .self abi (threadReply s w p) tail v

theorem thread_run (h : At s exports u 98) (a : Layout s process)
    (fd : Value.trunc .d u.regs.rax = q.fd.toBitVec) (abi : NativeVolatile) :
    ∃ tr v, ThreadRun s u exports process abi tr v ∧ tr.length = 3 ∧ At s exports v 110 ∧
      v.mem = pushed s 105 (fdStore s u.mem q) ∧ v.regs.rax = process.thread ∧
      v.regs.r15 = u.regs.r15 := by
  obtain ⟨pre,w,k,store,point,mem,tick⟩ := store_queue h a fd
  obtain ⟨tail,v,call,n,post⟩ := invoke point a Site.thread .self rfl abi (threadReply s w process)
    (pushed_frame s 105 w.mem process)
  exact ⟨_,v,⟨pre,w,tail,rfl,store,call⟩,by simp [k,n],post.active,
    post.memory.trans (congrArg (pushed s 105) mem),post.value,post.tick.trans tick⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
