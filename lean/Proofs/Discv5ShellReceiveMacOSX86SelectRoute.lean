import Proofs.Discv5ShellReceiveMacOSX86SelectBit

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

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}

variable {fd : Val} {bytes : Nat → BitVec 8}

variable {result : SelectCompletion due origin} {fdReady timerReady : Bool}


theorem socket_bit (a : Layout s process) (t : Targets s) (h : At s exports u 571)
    (b : PairBounds x y size) (space : SetSpace s process p x y)
    (ptr : u.regs.rax = p) (word : u.regs.rcx = x)
    (mem : u.mem = selected m p x y fdReady timerReady) (zero : u.regs.r14 = 0) :
    ∃ tr v, tr.length = 3 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 598 ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = if fdReady then 1 else 0 := by
  have test := h.retire a.outside 107 (by decide +kernel) (bitsetAccess .bt) (by decide +kernel)
  obtain ⟨grant,cf⟩ := selected_bit b space h.live ptr word mem
  obtain ⟨kept,regs,pc,_⟩ := bt_effect u h.live grant
  obtain ⟨live,df⟩ := bt_live u h.live grant
  let w := step (bitsetAccess .bt) u
  have f : Pure u w 3 u.regs := ⟨live,df,kept,pc,regs⟩
  have point : At s exports w 574 := f.advance h rfl rfl rfl
  have next := point.retire a.outside 108 (by decide +kernel)
    ⟨.setcc .b (.reg .r14),4⟩ (by decide +kernel)
  have g := set_ready point.live (by rw [f.result,zero]) cf
  obtain ⟨tail,k,branch,post⟩ := (g.advance point rfl rfl rfl).branch a.outside 109
    (by decide +kernel) 18 2 598 (by decide +kernel) (by decide) t.release
  refine ⟨_,_,by simp [k],(test.append next).append branch,post,g.mem.trans f.mem,?_,?_⟩
  · change (setReady w).regs.r13 = _
    rw [g.result,f.result];rfl
  · change (setReady w).regs.r14 = _
    rw [g.result];rfl

theorem read_set (a : Layout s process) (t : Targets s) (h : At s exports u 552)
    (after : AfterSet s process old q p x u.mem) (b : PairBounds x q.fd.toBitVec size)
    (space : SetSpace s process p x q.fd.toBitVec)
    (sign : errorBit u = false) (zero : u.regs.r14 = 0)
    (mem : u.mem = selected m p x q.fd.toBitVec fdReady timerReady) :
    ∃ tr v, tr.length = 7 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 598 ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = if fdReady then 1 else 0 := by
  obtain ⟨pre,w,k,run,point,same,regs⟩ := h.sign a.outside 103 104 (by decide +kernel)
    (by decide +kernel) 34 2 590 556 (by decide +kernel) (by decide +kernel) (by decide) rfl t.lookup
  rw [sign] at point
  have keep : AfterSet s process old q p x w.mem := by rw [same];exact after
  obtain ⟨mid,z,n,body,site,write,e,f,ptr,word⟩ := load_bits point a keep b
  obtain ⟨tail,v,l,branch,post,d,err,ready⟩ := socket_bit a t site b space ptr word
    (write.trans (same.trans mem)) (by rw [f,regs,zero])
  exact ⟨_,v,by simp [k,n,l],(run.append body).append branch,post,
    d.trans (write.trans same),by rw [err,e,regs],ready⟩

def SelectRoute (s : Cpu) (exports : String → Val) (p : ProcessView) (v : Cpu) :
    SelectCompletion due origin → Prop
  | .error err _ => At s exports v 590 ∧ v.regs.r14 = 0 ∧
      v.mem.readSize .d p.errnoAddress = err.toBitVec.zeroExtend 64
  | .socket .. => At s exports v 598 ∧ v.regs.r14 = 1
  | .queue .. => At s exports v 598 ∧ v.regs.r14 = 0
  | .allocationError .. | .pending | .canceled => False

theorem select_route (a : Layout s process) (t : Targets s) (h : At s exports u 552)
    (after : AfterSet s process old q p x u.mem) (b : PairBounds x q.fd.toBitVec size)
    (space : SetSpace s process p x q.fd.toBitVec) (zero : u.regs.r14 = 0)
    (out : SelectOutput result) (value : u.regs.rax = out.value)
    (mem : u.mem = selectedMem process m p x q.fd.toBitVec result) :
    ∃ tr v, tr.length ≤ 7 ∧ Segment s.rip (continuation s) u tr v ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ SelectRoute s exports process v result := by
  have low : errorBit u = (out.value.truncate 32).getLsbD 31 := by
    rw [errorBit,value,BitVec.truncate,BitVec.getLsbD_setWidth];rfl
  have word := out.low
  cases result with
  | allocationError | pending | canceled => cases word
  | error err _ =>
    have sign : errorBit u = true := by rw [low,← Option.some.inj word];rfl
    obtain ⟨tr,v,n,run,point,same,regs⟩ := h.sign a.outside 103 104 (by decide +kernel)
      (by decide +kernel) 34 2 590 556 (by decide +kernel) (by decide +kernel) (by decide) rfl t.lookup
    rw [sign] at point
    exact ⟨_,v,by omega,run,same,by rw [regs],point,by rw [regs,zero],
      by rw [same,mem];exact read_errno _ _ err⟩
  | socket timer =>
    have sign : errorBit u = false := by rw [low,← Option.some.inj word];cases timer <;> rfl
    obtain ⟨tr,v,n,run,post,same,e,f⟩ := read_set (m := m) (fdReady := true) (timerReady := timer)
      a t h after b space sign zero mem
    exact ⟨tr,v,by omega,run,same,e,post,f⟩
  | queue =>
    have sign : errorBit u = false := by rw [low,← Option.some.inj word];rfl
    obtain ⟨tr,v,n,run,post,same,e,f⟩ := read_set (m := m) (fdReady := false) (timerReady := true)
      a t h after b space sign zero mem
    exact ⟨tr,v,by omega,run,same,e,post,f⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
