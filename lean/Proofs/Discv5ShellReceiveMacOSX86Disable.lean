import Proofs.Discv5ShellReceiveMacOSX86TimerStart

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


def clearReg (u : Cpu) (r : GPR) (len : Nat) :=
  step ⟨.bin .xor .d (.reg r) (.reg r),len⟩ u

theorem clear_reg (live : u.ms = none) (r : GPR) (len : Nat) :
    Pure u (clearReg u r len) len (u.regs.set r 0) := by
  constructor <;> simp [clearReg,step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,Flags.logic,
    Flags.fromResult] <;> rfl

def cancelWord : CancelState → UInt32
  | .disabled => 0
  | .enabled => 1

def disableReturn (s u : Cpu) (process : ProcessView) (old : CancelState) :=
  setCancelReturn process (pushed s 80 u.mem) (sp s+168) (cancelWord old)

theorem disable_memory (a : Layout s process) (u : Cpu) (old : CancelState) :
    (disableReturn s u process old).memory =
      (pushed s 80 u.mem).writeSize .d (sp s+168) ((cancelWord old).toBitVec.zeroExtend 64) := by
  unfold disableReturn setCancelReturn
  rw [if_neg a.cancel];rfl

theorem disable_setup {c : ClockReply} {due : Nat} (a : Layout s process)
    (d : Decision s exports c u) (mode : waitPlan s c = .timer due) :
    ∃ tr v, Segment s.rip (continuation s) u tr v ∧ tr.length = 3 ∧ At s exports v 80 ∧
      v.mem = u.mem ∧ v.regs.r15.toNat = due ∧
      stackRequest .cancellationState v = .cancelState 0 (sp s+168) := by
  have h : At s exports u 63 := ⟨d.toContext,by rw [d.next,mode]; rfl⟩
  have first := h.retire a.outside 17 (by decide +kernel)
    ⟨.imulr .q .r15 (.reg .rdx) (some 1000000),7⟩ (by decide +kernel)
  let v := scaleTick u
  have f := scale_tick h.live (reachable_deadline d mode)
  have x : At s exports v 70 := f.advance h rfl rfl rfl
  have second := x.retire a.outside 18 (by decide +kernel)
    ⟨.bin .xor .d (.reg .rdi) (.reg .rdi),2⟩ (by decide +kernel)
  let w := clearReg v .rdi 2
  have g := clear_reg x.live .rdi 2
  have y : At s exports w 72 := g.advance x rfl rfl rfl
  have third := y.retire a.outside 19 (by decide +kernel)
    ⟨.lea .q .rsi (atStack 168),8⟩ (by decide +kernel)
  rw [stack_address _ _ _ _ y.live] at third
  let t := {w with rip := w.rip + 8,regs := w.regs.set .rsi (w.regs.rsp+168)}
  have endState : Pure w t 8 (w.regs.set .rsi (w.regs.rsp+168)) := ⟨y.live,rfl,rfl,rfl,rfl⟩
  have dx : w.regs.rdi = 0 := by rw [show w.regs = _ from g.result];rfl
  have tick : w.regs.r15 = u.regs.rdx * 1000000 := by
    rw [show w.regs = _ from g.result,show v.regs = _ from f.result];rfl
  refine ⟨_,t,(first.append second).append third,rfl,endState.advance y rfl rfl rfl,
    (endState.mem.trans g.mem).trans f.mem,?_,?_⟩
  · exact (congrArg BitVec.toNat tick).trans (d.target due mode)
  · change NativeRequest.cancelState (UInt32.ofBitVec (w.regs.rdi.truncate 32)) (w.regs.rsp+168) = _
    rw [dx,y.stack];rfl

def DisableRun (s u : Cpu) (exports : String → Val) (process : ProcessView)
    (old : CancelState) (abi : NativeVolatile) (tr : List Access) (v : Cpu) :=
  ∃ start w tail, tr = start ++ tail ∧ Segment s.rip (continuation s) u start w ∧
    Invocation s exports Site.disable w (.cancelState 0 (sp s+168)) abi
      (disableReturn s w process old) tail v

theorem disable {c : ClockReply} {due : Nat} (a : Layout s process)
    (d : Decision s exports c u) (mode : waitPlan s c = .timer due) (old : CancelState)
    (abi : NativeVolatile) :
    ∃ tr v, DisableRun s u exports process old abi tr v ∧ tr.length = 5 ∧ At s exports v 85 ∧
      v.regs.r15.toNat = due ∧
      v.mem = (pushed s 80 u.mem).writeSize .d (sp s+168) ((cancelWord old).toBitVec.zeroExtend 64) := by
  obtain ⟨start,w,run,n,h,mem,tick,args⟩ := disable_setup a d mode
  have delta : Preserves s process w.mem (disableReturn s w process old).memory := by
    rw [disable_memory a]
    exact (pushed_frame s _ w.mem process).localWrite 168 .d _ (by decide)
  obtain ⟨tail,v,call,k,post⟩ := invoke h a Site.disable _ args abi _ delta
  exact ⟨_,v,⟨start,w,tail,rfl,run,call⟩,by simp [n,k],post.active,
    by rw [post.tick,tick],by rw [post.memory,disable_memory a,mem]⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
