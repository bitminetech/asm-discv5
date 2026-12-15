import Proofs.Discv5ShellReceiveMacOSX86FreeSpace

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

open Discv5.Bucket.X86_64 (read_write_word)
variable {q : Queue} {old : CancelState} {p : Val}

/-- Pthread invokes the handler and its argument from the current head.
The callback has its own stack and may follow private runtime writes. -/
structure Dispatch (s : Cpu) (exports : String → Val) (process : ProcessView) (m : Mem)
    (u : Cpu) : Prop where
  pc : u.rip = m.readSize .q (m.readSize .q (process.thread+8))
  arg : u.regs.rdi = m.readSize .q (m.readSize .q (process.thread+8)+8)
  live : u.ms = none
  image : loaded u.mem s.rip linkedBody
  imports : ResolvedImports s.rip exports u.mem
  effect : QueueFrame s process m u.mem
  scratch : Cleanup.Scratch s.rip process u.regs.rsp
  frame : ∀ i < 216, Cleanup.OutsideFrame process u.regs.rsp (sp s + BitVec.ofNat 64 i)
  thread : ∀ i < 8, Cleanup.OutsideFrame process u.regs.rsp (process.thread+8+BitVec.ofNat 64 i)

theorem Dispatch.enter (d : Dispatch s exports process m u) (h : Held s process old q p m)
    (loc : Location s process q) :
    Cleanup.Point s.rip exports u 916 ∧ u.regs.rdi = sp s+160 ∧
      u.mem.readSize .q (u.regs.rdi+48) = p ∧ u.mem.readSize .d u.regs.rdi = q.fd.toBitVec := by
  have target : u.rip = s.rip+916 := by
    rw [d.pc,h.handler.head,← loc.pos,h.handler.callback]
  have arg : u.regs.rdi = sp s+160 := by
    rw [d.arg,h.handler.head,← loc.pos,BitVec.add_assoc]
    exact h.handler.argument
  have kept := h.keep d.effect
  refine ⟨⟨d.live,d.image,d.imports,target⟩,arg,?_,?_⟩
  · rw [arg,BitVec.add_assoc]; exact kept.handler.pointer
  · rw [arg]; exact kept.fd

def unlinked (s : Cpu) (process : ProcessView) (m : Mem) :=
  m.writeSize .q (process.thread+8) (m.readSize .q (sp s+192))

structure CallbackExit (s : Cpu) (process : ProcessView) (u v : Cpu) (q : Queue) : Prop where
  restored : Cleanup.Back u v
  writes : Cleanup.Changes process u.regs.rsp u.mem v.mem
  head : v.mem.readSize .q (process.thread+8) = q.handler.toBitVec
  previous : v.mem.readSize .q (sp s+192) = q.previousHandler.toBitVec
  removed : (unlinked s process v.mem).readSize .q (process.thread+8) = q.previousHandler.toBitVec

theorem Dispatch.finish (d : Dispatch s exports process m u) (h : Held s process old q p m)
    (back : Cleanup.Back u v) (writes : Cleanup.Changes process u.regs.rsp u.mem v.mem) :
    CallbackExit s process u v q := by
  have kept := h.keep d.effect
  have head := read_word_unchanged (process.thread+8) fun i hi => writes _ (d.thread i hi)
  have previous : v.mem.readSize .q (sp s+192) = q.previousHandler.toBitVec := by
    refine Eq.trans (read_word_unchanged _ ?_) kept.handler.previous
    intro i hi
    apply writes
    rw [BitVec.add_assoc]
    have outside := d.frame (192+i) (by omega)
    rw [BitVec.ofNat_add] at outside
    exact outside
  exact ⟨back,writes,head.trans kept.handler.head,previous,(read_write_word _ _ _).trans previous⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
