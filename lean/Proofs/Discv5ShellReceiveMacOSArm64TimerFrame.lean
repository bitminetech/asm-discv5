import Proofs.Discv5ShellReceiveMacOSArm64TimerSites

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

structure Context where
  base : Address
  stop : Address
  exports : String → Address
  process : ProcessView
  sp : Address
  event : Address

structure Active (c : Context) (s : State) : Prop where
  loans : ErrorLoans c.base c.stop c.exports c.process c.sp c.event s.mem
  live : s.status = .Running
  stack : s.sp = c.sp
  event : s.readReg64 (.gpr 21) = c.event
  aligned : s.spAligned = true
  slide : (c.base - Linked.base) &&& 0xfff#64 = 0

structure Frame (s t : State) : Prop where
  stack : t.sp = s.sp
  args : Kept s t
  memory : t.mem = s.mem

variable {c : Context} {s t u : State} {n : Nat} {op : NativeService}

theorem Frame.refl (s : State) : Frame s s := ⟨rfl,Kept.of_regs rfl,rfl⟩

theorem Frame.trans (h : Frame s t) (k : Frame t u) : Frame s u :=
  ⟨k.stack.trans h.stack,h.args.trans k.args,k.memory.trans h.memory⟩

theorem Active.replace (h : Active c s) (sp : t.sp = s.sp) (args : Kept s t)
    (live : t.status = .Running)
    (loans : ErrorLoans c.base c.stop c.exports c.process c.sp c.event t.mem) :
    Active c t := by
  refine ⟨loans,live,sp.trans h.stack,args.event.trans h.event,?_,h.slide⟩
  unfold State.spAligned
  rw [sp]; exact h.aligned

theorem Active.keep (h : Active c s) (f : Frame s t) (live : t.status = .Running) : Active c t :=
  h.replace f.stack f.args live (by rw [f.memory]; exact h.loans)

theorem Active.step (h : Active c s) (pc : s.pc = sitePC c.base n)
    (ins : Instr) (fit : n < Linked.words.length)
    (decoded : decode (Linked.words[n]'fit) = some ins) :
    Segment c.base c.stop s [observe ins s] ((linkedProgram c.base).evalInst ins s) :=
  linked_step h.loans.idle.image h.live (pc ▸ h.loans.idle.outside ⟨n,fit⟩)
    ⟨n,fit⟩ pc decoded

def next (c : Context) (i : Service.Site n op) (s : State) (abi : ABICompletion)
    (r : ServiceReturn) := Service.returned i c.base c.exports s abi r

theorem Active.invoke (h : Active c s) (pc : s.pc = sitePC c.base n)
    (i : Service.Site n op) (abi : ABICompletion) (r : ServiceReturn) :
    ∃ trace, trace.length = 3 ∧ Service.Call i c.base c.stop c.exports s trace ∧
      Service.Post c.base n s (next c i s abi r) r :=
  Service.invoke i abi r h.loans.idle.image h.loans.idle.outside h.loans.imports h.slide pc h.live

theorem Active.post {r : ServiceReturn} (h : Active c s) (p : Service.Post c.base n s t r)
    (grants : ErrorLoans c.base c.stop c.exports c.process c.sp c.event r.memory) :
    Active c t :=
  h.replace p.sp p.args p.active (by rw [p.memory]; exact grants)

theorem Active.unchanged {r : ServiceReturn} (h : Active c s) (p : Service.Post c.base n s t r)
    (mem : r.memory = s.mem) : Active c t ∧ Frame s t :=
  ⟨h.post p (by rw [mem]; exact h.loans),p.sp,p.args,p.memory.trans mem⟩

theorem Frame.saved (h : Frame s t) : SavedFrame s t :=
  ⟨h.stack,fun _ _ => by rw [h.memory]⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
