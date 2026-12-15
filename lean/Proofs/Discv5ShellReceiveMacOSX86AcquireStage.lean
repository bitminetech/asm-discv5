import Proofs.Discv5ShellReceiveMacOSX86DisableStage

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

def Loader.acquire (l : Loader) (s : Cpu) (exports : String → Val) :=
  (l.advance s exports Site.disable.image).advance s exports Site.openQueue.image

def queueCheck (s : Cpu) (p : ProcessView) (out : QueueOutput) (abi : NativeVolatile) : Contract :=
  expects .openQueue .queue (sp s-8) (s.rip+90) abi
    (fun dest reply => Binding.SameReply reply ⟨out.value,setErrno p dest.mem out.errno⟩)

def queueChecks (s : Cpu) (p : ProcessView) (old : CancelState) (abi : AcquireABI) (out : QueueOutput) :=
  [disableCheck s p old abi.disable,queueCheck s p out abi.queue]

theorem queue_silent (h : At s exports u 90) (run : Segment s.rip (continuation s) u xs v)
    (len : xs.length = 2) : Silent xs := by
  have test : instruction 22 = ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩ := by decide +kernel
  have jump : instruction 23 = ⟨.jcc .s 566,6⟩ := by decide +kernel
  have next : (step (instruction 22) u).rip = pcAt s.rip 23 := by
    rw [test,test_retired _ _ _ _ h.live]
    change u.rip + 2 = s.rip + 92
    rw [h.site,BitVec.add_assoc];rfl
  rw [run.two 22 23 h.site next len,test,jump]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem acquire_stage {c : ClockReply} {due : Nat} (a : Layout s process)
    (d : Decision s exports c u) (mode : waitPlan s c = .timer due)
    (valid : canonical (s.rip+664) = true) (old : CancelState) (abi : AcquireABI) (r : QueueOutput)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, AcquireRun s u exports process old abi r tr v ∧ tr.length = 9 ∧
      At s exports v r.dest ∧ v.regs.r15.toNat = due ∧ v.regs.rax = r.value ∧
      v.mem = queueMemory s u process old r ∧
      Stage watch s exports u v l (l.acquire s exports) 19 (queueChecks s process old abi r) := by
  obtain ⟨start,x,setup,k,h,tick,mem,save⟩ := disable_stage a d mode old abi.disable current area
  obtain ⟨call,y,openRun,j,post⟩ := invoke h a Site.openQueue .queue rfl abi.queue
    (queueReturn s x process r) ((pushed_frame s 85 x.mem process).errno r.errno)
  obtain ⟨tail,v,n,run,point,writes,regs⟩ := post.active.sign a.outside 22 23
    (by decide +kernel) (by decide +kernel) 566 6 664 98 (by decide +kernel)
    (by decide +kernel) (by decide) rfl valid
  have value : y.regs.rax = r.value := post.value
  unfold errorBit at point
  rw [value] at point
  have opened := (Invocation.open_visit (out := r) openRun h a save.loaded area).stage
  have branch := Stage.silent run opened.loaded area writes n (queue_silent post.active run n)
  exact ⟨_,v,⟨start,x,call,y,tail,rfl,setup,openRun,run⟩,by simp [k,j,n],point,
    by rw [regs,post.tick,tick],by rw [regs,value],by rw [writes,post.memory,queueReturn,mem];rfl,
    (save.append opened).append branch⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
