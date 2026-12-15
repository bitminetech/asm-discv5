import Proofs.Discv5ShellReceiveMacOSX86ThreadRun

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


open Discv5.Bucket.X86_64 (read_write_word)

structure Handler (s : Cpu) (p : ProcessView) (q : Queue) (bitmap : Val) (m : Mem) : Prop where
  head : m.readSize .q (p.thread+8) = q.handler.toBitVec
  thread : m.readSize .q (sp s+200) = p.thread
  callback : m.readSize .q (sp s+176) = s.rip+916
  pointer : m.readSize .q (sp s+208) = bitmap
  argument : m.readSize .q (sp s+184) = sp s+160
  previous : m.readSize .q (sp s+192) = q.previousHandler.toBitVec

theorem handler_link (a : Layout s process) (pos : sp s+176 = q.handler.toBitVec)
    (prev : m.readSize .q (process.thread+8) = q.previousHandler.toBitVec) :
    Handler s process q 0 (linked s m process.thread) := by
  let saved := m.writeSize .q (sp s+200) process.thread
  let callback := saved.writeSize .q (sp s+176) (s.rip+916)
  let empty := callback.writeSize .q (sp s+208) 0
  refine ⟨(read_write_word _ _ _).trans pos,?_,?_,?_,?_,?_⟩
  · have h₀ := Field.refl s 200 8 ((m).writeSize .q (sp s+200) (process.thread))
    have h₁ := h₀.store 176 .q (s.rip+916) (by decide) (by decide) (by decide)
    have h₂ := h₁.store 208 .q (0) (by decide) (by decide) (by decide)
    have h₃ := h₂.store 184 .q (sp s+160) (by decide) (by decide) (by decide)
    have h₄ := h₃.store 192 .q ((beforeHead s m process.thread).readSize .q (process.thread+8)) (by decide) (by decide) (by decide)
    exact (h₄.thread a (sp s+176) (by decide)).word.trans (read_write_word _ _ _)
  · have h₀ := Field.refl s 176 8 ((saved).writeSize .q (sp s+176) (s.rip+916))
    have h₁ := h₀.store 208 .q (0) (by decide) (by decide) (by decide)
    have h₂ := h₁.store 184 .q (sp s+160) (by decide) (by decide) (by decide)
    have h₃ := h₂.store 192 .q ((beforeHead s m process.thread).readSize .q (process.thread+8)) (by decide) (by decide) (by decide)
    exact (h₃.thread a (sp s+176) (by decide)).word.trans (read_write_word _ _ _)
  · have h₀ := Field.refl s 208 8 ((callback).writeSize .q (sp s+208) (0))
    have h₁ := h₀.store 184 .q (sp s+160) (by decide) (by decide) (by decide)
    have h₂ := h₁.store 192 .q ((beforeHead s m process.thread).readSize .q (process.thread+8)) (by decide) (by decide) (by decide)
    exact (h₂.thread a (sp s+176) (by decide)).word.trans (read_write_word _ _ _)
  · have h₀ := Field.refl s 184 8 ((empty).writeSize .q (sp s+184) (sp s+160))
    have h₁ := h₀.store 192 .q ((beforeHead s m process.thread).readSize .q (process.thread+8)) (by decide) (by decide) (by decide)
    exact (h₁.thread a (sp s+176) (by decide)).word.trans (read_write_word _ _ _)
  · have h₀ := Field.refl s 192 8 ((beforeHead s m process.thread).writeSize .q (sp s+192) ((beforeHead s m process.thread).readSize .q (process.thread+8)))
    exact ((h₀.thread a (sp s+176) (by decide)).word.trans (read_write_word _ _ _)).trans (initial_head a m |>.trans prev)

structure Held (s : Cpu) (p : ProcessView) (old : CancelState) (q : Queue) (bitmap : Val)
    (m : Mem) : Prop where
  fd : m.readSize .d (sp s+160) = q.fd.toBitVec
  saved : SavedMode s old m
  handler : Handler s p q bitmap m

theorem read_fd (opened : r.opened q) (s : Cpu) (m : Mem) :
    (fdStore s m q).readSize .d (sp s+160) = q.fd.toBitVec := by
  have width : (q.fd.toBitVec.truncate 32).zeroExtend 64 = q.fd.toBitVec := by
    have bound : q.fd.toBitVec.toNat < 2^31 := opened.2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.truncate,BitVec.toNat_setWidth]
    omega
  have h := read_errno m ⟨0,sp s+160⟩ (UInt32.ofBitVec (q.fd.toBitVec.truncate 32))
  change (m.writeSize .d (sp s+160) ((q.fd.toBitVec.truncate 32).zeroExtend 64)).readSize .d
    (sp s+160) = (q.fd.toBitVec.truncate 32).zeroExtend 64 at h
  rw [width] at h
  exact h

end Timer

end Discv5.ShellReceive.MacOS.X86_64
