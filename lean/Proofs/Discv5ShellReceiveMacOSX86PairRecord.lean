import Proofs.Discv5ShellReceiveMacOSX86RegistrationFailure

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


theorem Held.gap (h : Held s process old q bitmap m) (a : Layout s process)
    (pos : Nat) (sz : Size) (v : Val) (lo : 164 ≤ pos) (hi : pos+sz.bytes ≤ 168) :
    Held s process old q bitmap (m.writeSize sz (sp s+BitVec.ofNat 64 pos) v) := by
  have fd := (Field.refl s 160 4 m).store pos sz v (by decide) (by omega) (Or.inr lo)
  have f (off len : Nat) (start : 168 ≤ off) (fit : off+len ≤ 216) :=
    (Field.refl s off len m).store pos sz v fit (by omega) (Or.inl (by omega))
  exact ⟨fd.dword.trans h.fd,h.saved.keep (f 168 4 (by decide) (by decide)),
    (head_local a m pos sz v (by omega)).trans h.handler.head,
    (f 200 8 (by decide) (by decide)).word.trans h.handler.thread,
    (f 176 8 (by decide) (by decide)).word.trans h.handler.callback,
    (f 208 8 (by decide) (by decide)).word.trans h.handler.pointer,
    (f 184 8 (by decide) (by decide)).word.trans h.handler.argument,
    (f 192 8 (by decide) (by decide)).word.trans h.handler.previous⟩

def socketRecord (s : Cpu) (m : Mem) :=
  (m.writeSize .d (sp s+152) (socketWord s)).writeSize .d (sp s+156) 1

def pairRecord (s : Cpu) (m : Mem) := (socketRecord s m).writeSize .d (sp s+164) 1

structure PairInput (s : Cpu) (q : Queue) (m : Mem) : Prop where
  socket : SingleRecord s (sp s) m
  queue : m.readSize .d (sp s+160) = q.fd.toBitVec
  events : m.readSize .d (sp s+164) = 1

theorem pair_frame (a : Layout s process) (held : Held s process old q 0 m) :
    Preserves s process m (pairRecord s m) ∧ Held s process old q 0 (pairRecord s m) ∧
      PairInput s q (pairRecord s m) := by
  let first := m.writeSize .d (sp s+152) (socketWord s)
  let second := socketRecord s m
  have d := (Delta.refl s process m).store a 152 .d (socketWord s) (by decide)
  have e := d.store a 156 .d 1 (by decide)
  have keep : Held s process old q 0 (pairRecord s m) :=
    (held.keep e.queue).gap a 164 .d 1 (by decide) (by decide)
  have read : first.readSize .d (sp s+152) = socketWord s :=
    read_errno m ⟨0,sp s+152⟩ (UInt32.ofBitVec ((s.mem.readSize .q s.regs.rdi).truncate 32))
  have x := (Field.refl s 152 4 first).store 156 .d 1 (by decide) (by decide) (by decide)
  have y := x.store 164 .d 1 (by decide) (by decide) (by decide)
  have z := (Field.refl s 156 4 second).store 164 .d 1 (by decide) (by decide) (by decide)
  exact ⟨e.outside.localWrite 164 .d 1 (by decide),keep,⟨y.dword.trans read,
    z.dword.trans (read_errno first ⟨0,sp s+156⟩ 1)⟩,keep.fd,read_errno second ⟨0,sp s+164⟩ 1⟩

theorem PairInput.push (data : PairInput s q m) (pc : Nat) : PairInput s q (pushed s pc m) :=
  ⟨⟨((Field.refl s 152 4 m).push pc (by decide)).dword.trans data.socket.1,
    ((Field.refl s 156 4 m).push pc (by decide)).dword.trans data.socket.2⟩,
    ((Field.refl s 160 4 m).push pc (by decide)).dword.trans data.queue,
    ((Field.refl s 164 4 m).push pc (by decide)).dword.trans data.events⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
