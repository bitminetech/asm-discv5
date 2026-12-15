import Proofs.Discv5ShellReceiveMacOSX86TimerFields
import Proofs.Discv5ShellReceiveMacOSX86TimerLookup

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


structure RestoreAt (pc : Nat) where
  first : Slot
  second : Slot
  firstPC : offset first = pc
  secondPC : offset second = pc+7
  load : instruction first = ⟨.mov .d (.reg .rdi) (.mem (atStack 168)),7⟩
  clear : instruction second = ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩
  site : Site (pc+9) .cancellationState

def afterInstall : RestoreAt 185 :=
  ⟨36,37,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,Site.enable⟩

def afterBitmap : RestoreAt 514 :=
  ⟨94,95,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,Site.enableSelect⟩

def afterRelease : RestoreAt 640 :=
  ⟨123,124,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,Site.restore⟩

variable {old : CancelState}

theorem restore_setup (h : At s exports u pc) (a : Layout s process)
    (r : RestoreAt pc) (saved : SavedMode s old u.mem) :
    ∃ tr v, tr.length = 2 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v (pc+9) ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = u.regs.r15 ∧
      stackRequest .cancellationState v = .cancelState (cancelWord old) 0 := by
  have load := h.retire a.outside r.first r.firstPC _ r.load
  rw [stack_load32 _ _ _ _ h.live] at load
  let val := Value.trunc .d (u.mem.readSize .d (u.regs.rsp + 168))
  let w := {u with rip := u.rip + 7,regs := u.regs.set .rdi val}
  have f : Pure u w 7 (u.regs.set .rdi val) := ⟨h.live,rfl,rfl,rfl,rfl⟩
  have point := f.advance h rfl rfl rfl
  have clear := point.retire a.outside r.second r.secondPC _ r.clear
  have g := clear_reg point.live .rsi 2
  have args : stackRequest .cancellationState (clearReg w .rsi 2) = .cancelState (cancelWord old) 0 := by
    simp only [stackRequest,request,g.result]
    change NativeRequest.cancelState (UInt32.ofBitVec (val.truncate 32)) 0 = _
    unfold val
    rw [show u.regs.rsp = sp s from h.stack,saved]
    cases old <;> rfl
  refine ⟨_,clearReg w .rsi 2,rfl,load.append clear,g.advance point rfl rfl rfl,g.mem.trans f.mem,?_,?_,?_,args⟩
  all_goals rw [g.result];rfl

def modeReply (s u : Cpu) (pc : Nat) (p : ProcessView) :=
  setCancelReturn p (pushed s (pc+9) u.mem) 0 (cancelWord .disabled)

def RestoreRun (s u : Cpu) (exports : String → Val) (p : ProcessView) (r : RestoreAt pc)
    (old : CancelState) (abi : NativeVolatile) (trace : List Access) (v : Cpu) :=
  ∃ front w tail, trace = front ++ tail ∧ Segment s.rip (continuation s) u front w ∧
    Invocation s exports r.site w (.cancelState (cancelWord old) 0) abi (modeReply s w pc p) tail v

theorem restore (h : At s exports u pc) (a : Layout s process)
    (r : RestoreAt pc) (saved : SavedMode s old u.mem) (abi : NativeVolatile) :
    ∃ tr v, RestoreRun s u exports process r old abi tr v ∧ tr.length = 4 ∧ At s exports v (pc+14) ∧
      v.mem = pushed s (pc+9) u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      v.regs.r15 = u.regs.r15 := by
  obtain ⟨front,w,k,init,point,mem,err,ready,tick,args⟩ := restore_setup h a r saved
  obtain ⟨tail,v,call,n,post⟩ := invoke point a r.site _ args abi (modeReply s w pc process)
    (pushed_frame s (pc+9) w.mem process)
  exact ⟨_,v,⟨front,w,tail,rfl,init,call⟩,by simp [k,n],post.active,
    post.memory.trans (congrArg (pushed s (pc+9)) mem),post.error.trans err,
    post.ready.trans ready,post.tick.trans tick⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
