import Proofs.Discv5ShellReceiveMacOSX86MarkBit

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


open Discv5.Bucket.X86_64 (read_write_word)

def zeroSet (s : Cpu) (p x y : Val) (m : Mem) :=
  copyOut p (fun _ => 0) (bitmapBytes x y) (allocMem s m)

theorem got_set (a : Layout s process) (t : SetTargets s) (h : At s exports u 429)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (space : SetSpace s process p x q.fd.toBitVec)
    (abi : SetABI) :
    ∃ tr v, AllocateRun s u exports process old x q.fd.toBitVec abi
        (setReply s process x q.fd.toBitVec u.mem (some p) 0) tr v ∧ tr.length = 15 ∧
      At s exports v 486 ∧ Held s process old q 0 v.mem ∧ v.mem = zeroSet s p x q.fd.toBitVec u.mem ∧
      v.mem.readSize .d (sp s+152) = x ∧ v.regs.rax = p ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = high x q.fd.toBitVec ∧
      ContainsBytes p x q.fd.toBitVec v.mem (fun _ => 0) := by
  let reply := setReply s process x q.fd.toBitVec u.mem (some p) 0
  have d : OnSet p x q.fd.toBitVec (allocMem s u.mem) reply.memory := OnSet.copy p x q.fd.toBitVec (fun _ => 0) (allocMem s u.mem)
  obtain ⟨tr,v,run,k,site,mem,ptr,err,ready,tick⟩ :=
    allocate a h held fd b t.failure abi reply (space.protect d)
  rw [if_neg (show reply.value ≠ 0 from space.nonnull)] at site
  have keep := (held.keep (alloc_kept a _)).keep (space.queue d)
  refine ⟨tr,v,run,k,site,by rw [mem];exact keep,mem,?_,ptr,err,ready,tick,?_⟩
  · rw [mem]; exact (space.field d 152 4 (by decide)).dword.trans ((alloc_read _ _).trans fd)
  · rw [mem]; exact fun i hi => copy_byte (allocMem s u.mem) p (fun _ => 0) (bitmapBytes x q.fd.toBitVec) i hi (bitmap_fit space)

def saveSet (s : Cpu) (m : Mem) (p : Val) := m.writeSize .q (sp s+208) p

theorem saved_pointer (a : Layout s process) (held : Held s process old q 0 m) (p : Val) :
    Held s process old q p (saveSet s m p) := by
  have kept (off len : Nat) (bound : off+len ≤ 208) :=
    (Field.refl s off len m).store 208 .q p (by omega) (by decide) (Or.inr bound)
  exact ⟨(kept 160 4 (by decide)).dword.trans held.fd,held.saved.keep (kept 168 4 (by decide)),
    (head_local a _ 208 .q p (by decide)).trans held.handler.head,
    (kept 200 8 (by decide)).word.trans held.handler.thread,
    (kept 176 8 (by decide)).word.trans held.handler.callback,read_write_word _ _ _,
    (kept 184 8 (by decide)).word.trans held.handler.argument,
    (kept 192 8 (by decide)).word.trans held.handler.previous⟩

theorem save_bytes (space : SetSpace s process p x y) (data : ContainsBytes p x y m bytes) :
    ContainsBytes p x y (saveSet s m p) bytes := by
  intro i hi
  have sep : WordApart (sp s+208) (p+BitVec.ofNat 64 i) := by
    intro j hj eq
    apply space.frame (208+j) (by omega) i hi
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    exact eq.symm
  exact (sep.read m p).trans (data i hi)

theorem save_pointer (a : Layout s process) (h : At s exports u 486) (ptr : u.regs.rax = p) :
    ∃ tr v, tr.length = 1 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 494 ∧
      v.mem = saveSet s u.mem p ∧ v.regs = u.regs := by
  have run := h.retire a.outside 89 (by decide +kernel)
    ⟨.mov .q (.mem (atStack 208)) (.reg .rax),8⟩ (by decide +kernel)
  have full (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes
  rw [stack_register _ _ _ _ _ h.live,full,show u.regs.rsp = sp s from h.stack,
    show u.regs.get .rax = p from ptr] at run
  let v := {u with rip := u.rip+8,mem := saveSet s u.mem p}
  have d : Preserves s process u.mem v.mem :=
    (Preserves.refl s process _).localWrite 208 .q p (by decide)
  have ctx := preserved_context a h.toContext d h.live rfl rfl rfl rfl
  refine ⟨_,v,rfl,run,⟨ctx,?_⟩,rfl,rfl⟩
  change u.rip+8 = _
  rw [h.site,BitVec.add_assoc];rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
