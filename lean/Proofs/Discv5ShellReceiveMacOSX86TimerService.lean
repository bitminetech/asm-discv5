import Proofs.Discv5ShellReceiveMacOSX86TimerSites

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


def pushed (s : Cpu) (pc : Nat) (m : Mem) :=
  m.writeSize .q (sp s - 8) (s.rip + BitVec.ofNat 64 (pc + 5))

theorem pushed_frame (s : Cpu) (pc : Nat) (m : Mem) (process : ProcessView) :
    Preserves s process m (pushed s pc m) := (Preserves.refl s process m).call _

def path (site : Site pc op) (u : Cpu) :=
  [observe u (importedCall site.image)] ++ stubTrace (beforeService site.image u) site.image

structure Call (s : Cpu) (exports : String → Val) (site : Site pc op) (u : Cpu)
    (arg : NativeRequest) (tr : List Access) (api : Cpu) : Prop where
  start : u.rip = s.rip + BitVec.ofNat 64 pc
  trace : tr = path site u
  steps : ServiceRun s u exports site.image api
  entry : api = serviceState site.image exports u
  symbol : api.rip = exports op.symbol
  arguments : request op api = arg
  stack : api.regs.rsp = sp s - 8
  value : api.mem.readSize .q api.regs.rsp = s.rip + BitVec.ofNat 64 (pc + 5)
  memory : api.mem = pushed s pc u.mem
  live : api.ms = none

theorem Site.link (site : Site pc op) (s : Cpu) :
    importLink s.rip site.image = s.rip + BitVec.ofNat 64 (pc + 5) := by
  rw [importLink,site.offsetPC,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem enter (h : At s exports u pc) (a : Layout s process) (site : Site pc op)
    (arg : NativeRequest) (args : stackRequest op u = arg) :
    Call s exports site u arg (path site u) (serviceState site.image exports u) := by
  have grant := h.loans a site
  obtain ⟨run,_,mem,regs,_,ret,live⟩ := service_call site.member site.normal grant
  refine ⟨h.site,rfl,run,rfl,?_,(stack_request (site := site) grant).trans args,?_,
    ret.trans (site.link s),?_,live⟩
  · exact run.2.2.trans (congrArg exports site.symbol)
  · rw [regs]; dsimp only; exact congrArg (fun x => x-8) h.stack
  · rw [mem,h.stack,site.link];rfl

structure Invocation (s : Cpu) (exports : String → Val) (site : Site pc op) (u : Cpu)
    (arg : NativeRequest) (abi : NativeVolatile) (reply : Return) (tr : List Access) (v : Cpu) : Prop where
  call : Call s exports site u arg tr (serviceState site.image exports u)
  finish : v = resume (serviceState site.image exports u) abi reply

structure Returned (s : Cpu) (exports : String → Val) (u v : Cpu) (pc : Nat) (reply : Return) : Prop where
  active : At s exports v (pc+5)
  value : v.regs.rax = reply.value
  memory : v.mem = reply.memory
  bp : v.regs.rbp = u.regs.rbp
  error : v.regs.r13 = u.regs.r13
  ready : v.regs.r14 = u.regs.r14
  tick : v.regs.r15 = u.regs.r15

theorem invoke (h : At s exports u pc) (a : Layout s process) (site : Site pc op)
    (arg : NativeRequest) (args : stackRequest op u = arg) (abi : NativeVolatile)
    (reply : Return) (frame : Preserves s process u.mem reply.memory) :
    ∃ tr v, Invocation s exports site u arg abi reply tr v ∧ tr.length = 2 ∧ Returned s exports u v pc reply := by
  obtain ⟨dest,stack,live,val,mem,bx,bp,event,err,count,tick,df⟩ :=
    service_return site.member site.normal (h.loans a site) abi reply
  have d : Preserves s process u.mem (resume (serviceState site.image exports u) abi reply).mem := by
    rw [mem]; exact frame
  have kept := preserved_context a h.toContext d live df stack bx event
  exact ⟨_,_,⟨enter h a site arg args,rfl⟩,rfl,⟨⟨kept,dest.trans (site.link s)⟩,val,mem,bp,err,count,tick⟩⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
