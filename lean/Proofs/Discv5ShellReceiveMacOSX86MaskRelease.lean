import Proofs.Discv5ShellReceiveMacOSX86Registration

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


def MaskRun (s u : Cpu) (exports : String → Val) (p : ProcessView) (old : CancelState)
    (abi : NativeVolatile) (tr : List Access) (v : Cpu) :=
  ∃ pre w tail, tr = pre ++ tail ∧ Segment s.rip (continuation s) u pre w ∧
    Invocation s exports Site.disableRelease w (.cancelState 0 0) abi
      (setCancelReturn p (pushed s 602 w.mem) 0 (cancelWord old)) tail v

theorem mask (a : Layout s process) (h : At s exports u 598)
    (held : Held s process old q bitmap u.mem) (abi : NativeVolatile) :
    ∃ tr v, MaskRun s u exports process old abi tr v ∧ tr.length = 4 ∧ At s exports v 607 ∧
      Held s process old q bitmap v.mem ∧ v.mem = pushed s 602 u.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  have first := h.retire a.outside 115 (by decide +kernel)
    ⟨.bin .xor .d (.reg .rdi) (.reg .rdi),2⟩ (by decide +kernel)
  have f := clear_reg h.live .rdi 2
  have x : At s exports (clearReg u .rdi 2) 600 := f.advance h rfl rfl rfl
  have second := x.retire a.outside 116 (by decide +kernel)
    ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩ (by decide +kernel)
  let w := clearReg (clearReg u .rdi 2) .rsi 2
  have g := clear_reg x.live .rsi 2
  have point : At s exports w 602 := g.advance x rfl rfl rfl
  have args : stackRequest .cancellationState w = .cancelState 0 0 := by
    simp only [w,stackRequest,request,g.result,f.result];rfl
  obtain ⟨tail,v,call,k,post⟩ := invoke point a Site.disableRelease _ args abi
    (setCancelReturn process (pushed s 602 w.mem) 0 (cancelWord old)) (pushed_frame s 602 w.mem process)
  have mem : v.mem = pushed s 602 u.mem :=
    post.memory.trans (congrArg (pushed s 602) (g.mem.trans f.mem))
  refine ⟨_,v,⟨_,w,tail,rfl,first.append second,call⟩,by simp [k],post.active,?_,mem,?_,?_⟩
  · rw [mem];exact held.keep ((QueueFrame.refl _ _ _).push a 602)
  · rw [post.error,show w.regs = _ from g.result,f.result];rfl
  · rw [post.ready,show w.regs = _ from g.result,f.result];rfl

def detached (p : ProcessView) (q : Queue) (m : Mem) :=
  m.writeSize .q (p.thread+8) q.previousHandler.toBitVec

theorem detach_frame (s : Cpu) (p : ProcessView) (q : Queue) (m : Mem) :
    Preserves s p m (detached p q m) :=
  (Preserves.refl _ _ _).write .q _ fun _ h => h.head

structure Detached (s : Cpu) (p : ProcessView) (old : CancelState) (q : Queue)
    (bitmap : Val) (m : Mem) : Prop where
  head : m.readSize .q (p.thread+8) = q.previousHandler.toBitVec
  fd : m.readSize .d (sp s+160) = q.fd.toBitVec
  pointer : m.readSize .q (sp s+208) = bitmap
  saved : SavedMode s old m

theorem detach (a : Layout s process) (h : Held s process old q bitmap m) :
    Detached s process old q bitmap (detached process q m) := by
  have d (off len : Nat) (fit : off+len ≤ 216) :
      Field s off len m (detached process q m) := (Field.refl _ _ _ _).thread a _ fit
  exact ⟨Discv5.Bucket.X86_64.read_write_word _ _ _,
    (d 160 4 (by decide)).dword.trans h.fd,(d 208 8 (by decide)).word.trans h.handler.pointer,
    h.saved.keep (d 168 4 (by decide))⟩

theorem Detached.keep (h : Detached s process old q bitmap m) (d : QueueFrame s process m n) :
    Detached s process old q bitmap n :=
  ⟨d.thread.trans h.head,(d.localArea 160 4 (by decide) (by decide)).dword.trans h.fd,
    (d.localArea 208 8 (by decide) (by decide)).word.trans h.pointer,
    h.saved.keep (d.localArea 168 4 (by decide) (by decide))⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
