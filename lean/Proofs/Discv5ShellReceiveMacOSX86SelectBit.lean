import Proofs.Discv5ShellReceiveMacOSX86SelectReply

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


theorem selected_bit (b : PairBounds x y size) (space : SetSpace s process p x y)
    (live : u.ms = none) (ptr : u.regs.rax = p) (word : u.regs.rcx = x)
    (mem : u.mem = selected m p x y fdReady timerReady) :
    canonical (byteAddress u) = true ∧ (step (bitsetAccess .bt) u).flags.cf = fdReady := by
  have bound := Nat.lt_trans b.socket b.limit
  obtain ⟨addr,idx⟩ := index_effect ptr word bound
  have inside := (bound_bytes b).1
  have grant : canonical (byteAddress u) = true := by
    rw [addr];exact space.canonicalByte _ inside
  refine ⟨grant,?_⟩
  rw [(bt_effect u live grant).2.2.2,idx,addr,mem]
  simp only [selected,Mem.readSize,Size.bytes,Mem.readN]
  rw [copy_byte _ _ _ _ _ inside (bitmap_fit space)]
  simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
    show x.toNat % 8 < 64 by omega]
  simp
  exact select_socket_bit x.toNat y.toNat fdReady timerReady b.distinct

theorem bt_live (u : Cpu) (live : u.ms = none) (granted : canonical (byteAddress u) = true) :
    (step (bitsetAccess .bt) u).ms = none ∧
      (step (bitsetAccess .bt) u).flags.df = u.flags.df := by
  change canonical (bitStringByte u .d bitsetBase .rcx false (u.rip + BitVec.ofNat 64 3)) = true at granted
  unfold bitsetAccess
  rw [step_bt_mem_reg .d bitsetBase .rcx false live rfl granted]
  exact ⟨live,rfl⟩

def setReady (u : Cpu) := step ⟨.setcc .b (.reg .r14),4⟩ u

theorem set_ready (h : u.ms = none) (empty : u.regs.r14 = 0) (flag : u.flags.cf = fdReady) :
    Pure u (setReady u) 4 (u.regs.set .r14 (if fdReady then 1 else 0)) := by
  cases fdReady <;> constructor <;>
    simp [setReady,step,Cpu.stopped,h,Cpu.setRip,Cpu.writeOperand,Cpu.setReg,
      Cc.eval,flag,Value.writeView,Regs.set,Regs.get,empty] <;> rfl

theorem load_bits (h : At s exports u 556) (a : Layout s process)
    (after : AfterSet s process old q p x u.mem) (b : PairBounds x q.fd.toBitVec size) :
    ∃ tr v, tr.length = 2 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 571 ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      v.regs.rax = p ∧ v.regs.rcx = x := by
  have first := h.retire a.outside 105 (by decide +kernel)
    ⟨.mov .q (.reg .rax) (.mem (atStack 208)),8⟩ (by decide +kernel)
  rw [stack_load64 _ _ _ _ h.live,show u.regs.rsp = sp s from h.stack,after.queue.handler.pointer] at first
  let w := {u with rip := u.rip+8,regs := u.regs.set .rax p}
  have f : Pure u w 8 (u.regs.set .rax p) := ⟨h.live,rfl,rfl,rfl,rfl⟩
  have point : At s exports w 564 := f.advance h rfl rfl rfl
  have second := point.retire a.outside 106 (by decide +kernel)
    ⟨.mov .d (.reg .rcx) (.mem (atStack 152)),7⟩ (by decide +kernel)
  rw [stack_load32 _ _ _ _ point.live,show w.regs.rsp = sp s from point.stack,
    show w.mem = u.mem from rfl,after.socket,trunc_fd (Nat.lt_trans b.socket b.limit)] at second
  let v := {w with rip := w.rip+7,regs := w.regs.set .rcx x}
  have g : Pure w v 7 (w.regs.set .rcx x) := ⟨point.live,rfl,rfl,rfl,rfl⟩
  exact ⟨_,v,rfl,first.append second,g.advance point rfl rfl rfl,rfl,rfl,rfl,rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
