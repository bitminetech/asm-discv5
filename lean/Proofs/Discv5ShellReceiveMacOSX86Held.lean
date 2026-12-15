import Proofs.Discv5ShellReceiveMacOSX86Handler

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


structure QueueFrame (s : Cpu) (p : ProcessView) (m n : Mem) : Prop where
  localArea : ∀ off len, 160 ≤ off → off+len ≤ 216 → Field s off len m n
  thread : n.readSize .q (p.thread+8) = m.readSize .q (p.thread+8)

theorem QueueFrame.refl (s : Cpu) (p : ProcessView) (m : Mem) : QueueFrame s p m m :=
  ⟨fun _ _ _ _ => Field.refl s _ _ m,rfl⟩

theorem QueueFrame.push (h : QueueFrame s process m n) (a : Layout s process) (pc : Nat) :
    QueueFrame s process m (pushed s pc n) :=
  ⟨fun i j lo hi => (h.localArea i j lo hi).push pc hi,(head_push a _ pc).trans h.thread⟩

theorem QueueFrame.localWrite (h : QueueFrame s process m n) (a : Layout s process)
    (off : Nat) (sz : Size) (v : Val) (fit : off+sz.bytes ≤ 160) :
    QueueFrame s process m (n.writeSize sz (sp s + BitVec.ofNat 64 off) v) :=
  ⟨fun i j lo hi => (h.localArea i j lo hi).store off sz v hi (by omega) (Or.inl (by omega)),
    (head_local a _ off sz v (by omega)).trans h.thread⟩

theorem QueueFrame.errno (h : QueueFrame s process m n) (a : Layout s process) (err : UInt32) :
    QueueFrame s process m (setErrno process n err) :=
  ⟨fun i j lo hi => (h.localArea i j lo hi).errno a err hi,
    (read_word_unchanged _ fun i hi => writeN_outside _ _ _ _ 4 (a.threadTLS i hi)).trans h.thread⟩

theorem Held.keep {bitmap : Val} (h : Held s process old q bitmap m) (d : QueueFrame s process m n) :
    Held s process old q bitmap n :=
  ⟨(d.localArea 160 4 (by decide) (by decide)).dword.trans h.fd,
    h.saved.keep (d.localArea 168 4 (by decide) (by decide)),d.thread.trans h.handler.head,
    (d.localArea 200 8 (by decide) (by decide)).word.trans h.handler.thread,
    (d.localArea 176 8 (by decide) (by decide)).word.trans h.handler.callback,
    (d.localArea 208 8 (by decide) (by decide)).word.trans h.handler.pointer,
    (d.localArea 184 8 (by decide) (by decide)).word.trans h.handler.argument,
    (d.localArea 192 8 (by decide) (by decide)).word.trans h.handler.previous⟩

def installed (s : Cpu) (p : ProcessView) (q : Queue) (m : Mem) :=
  linked s (pushed s 105 (fdStore s m q)) p.thread

theorem held_installed (a : Layout s process) (opened : r.opened q) (saved : SavedMode s old m)
    (pos : sp s+176 = q.handler.toBitVec) (prev : m.readSize .q (process.thread+8) = q.previousHandler.toBitVec) :
    Held s process old q 0 (installed s process q m) := by
  have d := ((Field.refl s 160 4 (fdStore s m q)).push 105 (by decide)).link a (by decide)
  have mode := (Field.refl s 168 4 m).store 160 .d q.fd.toBitVec (by decide) (by decide) (by decide)
  refine ⟨d.dword.trans (read_fd opened s m),saved.keep ((mode.push 105 (by decide)).link a (by decide)),
    handler_link a pos ?_⟩
  rw [head_push a]
  exact (head_local a m 160 .d q.fd.toBitVec (by decide)).trans prev

end Timer

end Discv5.ShellReceive.MacOS.X86_64
