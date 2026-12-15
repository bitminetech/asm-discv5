import Proofs.Discv5ShellReceiveMacOSX86Held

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


structure SetupABI where
  acquire : AcquireABI
  thread : NativeVolatile
  enable : NativeVolatile

structure Location (s : Cpu) (p : ProcessView) (q : Queue) : Prop where
  initial : Unmodified s (p.thread+8)
  pos : sp s+176 = q.handler.toBitVec
  prev : s.mem.readSize .q (p.thread+8) = q.previousHandler.toBitVec

def InstalledRun (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val)
    (c : ClockReply) (old : CancelState) (abi : SetupABI) (r : QueueOutput) (tr : Trace) (v : Cpu) :=
  ∃ start get link x y z, tr.timed = start ++ get ++ link ∧
    StartRun s exports p api c old abi.acquire r {tr with timed := start} x y ∧
    ThreadRun s y exports p abi.thread get z ∧ Segment s.rip (continuation s) z link v

theorem installed_run (e : Entry s exports process api rights req) (mode : waitPlan s c = .timer due)
    (old : CancelState) (abi : SetupABI) (opened : r.opened q) (loc : Location s process q) :
    ∃ tr v, InstalledRun s exports process api c old abi r tr v ∧ tr.length ≤ 48 ∧
      ClockGranted s api rights tr.clock ∧ At s exports v 185 ∧ v.regs.r15.toNat = due ∧
      Held s process old q 0 v.mem := by
  obtain ⟨start,x,y,run,n,grant,d,point,tick,value,mem,saved⟩ := timer_start e mode old abi.acquire r
  rw [QueueOutput.ok opened] at point
  have fd : Value.trunc .d y.regs.rax = q.fd.toBitVec := by rw [value,opened.1]
  obtain ⟨get,z,call,k,thread,store,self,t⟩ := thread_run point e.layout fd abi.thread
  obtain ⟨link,v,l,path,post,write,t'⟩ := install thread e.layout self
  have prev : y.mem.readSize .q (process.thread+8) = q.previousHandler.toBitVec := by
    rw [mem,acquired_head e.layout d loc.initial,loc.prev]
  refine ⟨{start with timed := start.timed ++ get ++ link},v,
    ⟨start.timed,get,link,x,y,z,rfl,run,call,path⟩,?_,grant,post,?_,?_⟩
  · simp only [Trace.length,List.length_append] at *;omega
  · rw [t',t,tick]
  · rw [write,store]; exact held_installed e.layout opened saved loc.pos prev

def SetupRun (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val)
    (c : ClockReply) (old : CancelState) (abi : SetupABI) (r : QueueOutput) (tr : Trace) (v : Cpu) :=
  ∃ start tail w, tr.timed = start ++ tail ∧
    InstalledRun s exports p api c old abi r {tr with timed := start} w ∧
    RestoreRun s w exports p afterInstall old abi.enable tail v

structure OwnsQueue (old : CancelState) (table : DescriptorTable) (q : Queue) : Prop where
  disable : Ownership old ⟨.start,table,old,q.previousHandler⟩
    ⟨.disabledForAcquire,table,.disabled,q.previousHandler⟩
  allocate : Ownership old ⟨.disabledForAcquire,table,.disabled,q.previousHandler⟩
    ⟨.allocated q,reserve table q,.disabled,q.previousHandler⟩
  install : Ownership old ⟨.allocated q,reserve table q,.disabled,q.previousHandler⟩
    ⟨.handlerInstalled q,reserve table q,.disabled,q.handler⟩
  enable : Ownership old ⟨.handlerInstalled q,reserve table q,.disabled,q.handler⟩
    ⟨.callable q,reserve table q,old,q.handler⟩

theorem owns_queue (old : CancelState) {table : DescriptorTable} {q : Queue}
    (fresh : Fresh table q) : OwnsQueue old table q :=
  ⟨.disable _ _,.allocate _ _ fresh,.install _ _,.enable _ _⟩


theorem setup (e : Entry s exports process api rights req) (mode : waitPlan s c = .timer due)
    (old : CancelState) (abi : SetupABI) (opened : r.opened q) (loc : Location s process q)
    {table : DescriptorTable} (fresh : Fresh table q) :
    ∃ tr v, SetupRun s exports process api c old abi r tr v ∧ tr.length ≤ 52 ∧
      ClockGranted s api rights tr.clock ∧ At s exports v 199 ∧ v.regs.r15.toNat = due ∧
      Held s process old q 0 v.mem ∧ OwnsQueue old table q := by
  obtain ⟨start,w,run,n,grant,point,tick,held⟩ := installed_run e mode old abi opened loc
  obtain ⟨tail,v,call,k,post,mem,_,_,t⟩ := restore point e.layout afterInstall held.saved abi.enable
  refine ⟨{start with timed := start.timed ++ tail},v,⟨start.timed,tail,w,rfl,run,call⟩,?_,
    grant,post,by rw [t,tick],?_,owns_queue old fresh⟩
  · simp only [Trace.length,List.length_append] at *;omega
  · rw [mem]; exact held.keep ((QueueFrame.refl _ _ _).push e.layout 194)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
