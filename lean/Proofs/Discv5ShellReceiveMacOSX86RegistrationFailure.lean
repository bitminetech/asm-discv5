import Proofs.Discv5ShellReceiveMacOSX86Release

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

variable {bitmap : Val}


variable {errno : UInt32}

inductive Failure : Registration origin due → UInt32 → Prop where
  | syscall (err : UInt32) (ok : validError .macos err) : Failure (.systemError err ok) err
  | receipt (err : UInt32) (ok : validError .macos err) : Failure (.receiptError err ok) err

theorem Failure.valid (h : Failure reg errno) : validError .macos errno := by
  cases h <;> assumption

inductive IdleExit (s u : Cpu) (exports : String → Val) (p : ProcessView)
    (old : CancelState) (q : Queue) (lookupABI : NativeVolatile) (abi : ReleaseABI) :
    List Access → Cpu → Prop where
  | syscall {front tail : List Access} {v out : Cpu}
      (read : LookupRun s u exports p Site.timerErrno lookupABI front v)
      (last : ReleaseIdle s v exports p old q abi tail out) :
      IdleExit s u exports p old q lookupABI abi (front ++ tail) out
  | direct {tr : List Access} {out : Cpu}
      (last : ReleaseIdle s u exports p old q abi tr out) :
      IdleExit s u exports p old q lookupABI abi tr out

theorem lookup_idle (e : Entry s exports process api rights req) (t : CleanupTargets s)
    (held : Held s process old q 0 u.mem) (clear : u.regs.r14 = 0) (site : At s exports u 590)
    (read : u.mem.readSize .d process.errnoAddress = errno.toBitVec.zeroExtend 64)
    (lookupABI : NativeVolatile) (abi : ReleaseABI) :
    ∃ tr v, IdleExit s u exports process old q lookupABI abi tr v ∧ tr.length ≤ 37 ∧
      Restored s v ∧ EventImage s v (nativeIdle errno) := by
  obtain ⟨front,w,call,k,point,mem,value,ready⟩ :=
    lookup site e.layout e.start.setup.receive Site.timerErrno 114 (by decide +kernel)
      (by decide +kernel) errno read lookupABI
  have keep : Held s process old q 0 w.mem := by
    rw [mem]; exact held.keep ((QueueFrame.refl _ _ _).push e.layout 590)
  obtain ⟨tail,v,last,n,back,event⟩ := release_idle e t point keep abi (ready.trans clear) errno value
  exact ⟨_,v,.syscall call last,by simp [k,n],back,event⟩

theorem error_exit (e : Entry s exports process api rights req) (t : CleanupTargets s)
    (held : Held s process old q 0 u.mem) (clear : u.regs.r14 = 0) (failed : Failure reg errno)
    (dest : RegistrationRoute s exports process u reg) (lookupABI : NativeVolatile) (abi : ReleaseABI) :
    ∃ tr v, IdleExit s u exports process old q lookupABI abi tr v ∧ tr.length ≤ 37 ∧
      Restored s v ∧ EventImage s v (nativeIdle errno) := by
  cases failed with
  | syscall err valid =>
    obtain ⟨site,read⟩ := dest
    exact lookup_idle e t held clear site read lookupABI abi
  | receipt err valid =>
    obtain ⟨site,value⟩ := dest
    obtain ⟨tr,v,last,n,back,event⟩ := release_idle e t site held abi clear errno value
    exact ⟨tr,v,.direct last,by omega,back,event⟩

structure Released (old : CancelState) (table : DescriptorTable) (q : Queue) : Prop where
  pop : Ownership old ⟨.disabledForClose q,reserve table q,.disabled,q.handler⟩
    ⟨.handlerRemoved q,reserve table q,.disabled,q.previousHandler⟩
  close : Ownership old ⟨.handlerRemoved q,reserve table q,.disabled,q.previousHandler⟩
    ⟨.detached q,table,.disabled,q.previousHandler⟩
  restore : Ownership old ⟨.detached q,table,.disabled,q.previousHandler⟩
    ⟨.returned,table,old,q.previousHandler⟩

theorem released (old : CancelState) {table : DescriptorTable} (fresh : Fresh table q) :
    Released old table q := by
  have owner : reserve table q q.fd = some q.identity := by simp [reserve]
  have close := Ownership.detach (entryCancellation := old) (reserve table q) q owner
  rw [MacOSQueue.release_reserved table q fresh] at close
  exact ⟨.unlink _ _,close,.restore _ _ (by rw [fresh.free];simp)⟩


structure RegisterABI where
  timer : TimerABI
  lookup : NativeVolatile
  release : ReleaseABI

def RegisterFailure (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val) (c : ClockReply)
    (old : CancelState) (abi : RegisterABI) (r : QueueOutput) (q : Queue)
    (response : RegisterOutput reg) (tr : Trace) (v : Cpu) :=
  ∃ front tail x w, tr.timed = front ++ tail ∧
    RegistrationRun s exports p api c old abi.timer r q response {tr with timed := front} x w ∧
    IdleExit s w exports p old q abi.lookup abi.release tail v

def Abort (old : CancelState) (table : DescriptorTable) (q : Queue) :=
  Ownership old ⟨.callable q,reserve table q,old,q.handler⟩
    ⟨.disabledForClose q,reserve table q,.disabled,q.handler⟩

theorem registration_failure (e : Entry s exports process api rights req) (t : Targets s)
    (back : CleanupTargets s) (mode : waitPlan s c = .timer due) (old : CancelState)
    (abi : RegisterABI) (opened : r.opened q) (loc : Location s process q)
    {table : DescriptorTable} (fresh : Fresh table q) (owner : Owns table req.socket)
    {reg : Registration c.value.toNat due} (response : RegisterOutput reg) (failed : Failure reg errno) :
    ∃ tr v, RegisterFailure s exports process api c old abi r q response tr v ∧ tr.length ≤ 112 ∧
      ClockGranted s api rights tr.clock ∧ Restored s v ∧ EventImage s v (nativeIdle errno) ∧
      Completion req (waitPlan s c) c.value.toNat (nativeIdle errno) ∧ nativeIdle errno ≠ .idle 0 ∧
      OwnsQueue old table q ∧ Owns (reserve table q) req.socket ∧ Abort old table q ∧
      Released old table q ∧ Owns table req.socket := by
  obtain ⟨start,x,w,run,n,grant,_,held,owns,kept,zero,dest,_⟩ :=
    registration e t mode old abi.timer opened loc fresh owner response
  obtain ⟨tail,v,last,k,restored,image⟩ :=
    error_exit e back held zero failed dest abi.lookup abi.release
  refine ⟨{start with timed := start.timed ++ tail},v,⟨start.timed,tail,x,w,rfl,run,last⟩,?_,
    grant,restored,image,.registrationError due mode errno failed.valid,native_idle_nonzero _ failed.valid,
    owns,kept,Ownership.abortRegistration _ _ errno failed.valid,released old fresh,owner⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
