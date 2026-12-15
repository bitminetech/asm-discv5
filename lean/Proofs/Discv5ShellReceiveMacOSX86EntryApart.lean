import Proofs.Discv5ShellReceiveMacOSX86EntryAccess

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

theorem EntryAccess.apart {o : Access} {a : Val} (h : EntryAccess s o)
    (code : ∀ i < o.width, o.pc + BitVec.ofNat 64 i ≠ a)
    (saves : SpillApart s a) (link : WordApart (s.regs.rsp - 272) a) : Independent a o := by
  refine ⟨code, ?_, ?_⟩
  · intro p n r
    rw [h.1] at r
    contradiction
  · intro p n w
    rcases h.2 with none | top | ⟨i, spill⟩
    · rw [none] at w
      contradiction
    · rw [top] at w
      cases w
      exact link
    · rw [spill] at w
      cases w
      exact saves i.val i.isLt

theorem Segment.fetch_apart {a : Val} (run : Segment base stop s xs t)
    (code : ∀ i < linkedBody.length, base + BitVec.ofNat 64 i ≠ a) :
    ∀ o ∈ xs, ∀ i < o.width, o.pc + BitVec.ofNat 64 i ≠ a := by
  intro o h n hn
  obtain ⟨i,pc,width⟩ := run.fetch_sites o h
  rw [width] at hn
  rw [pc, pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact code _ (by have := (slot_geometry i).2.1; omega)

namespace Timer

theorem Execution.entry_apart {tr : Trace} {a : Val}
    (r : Execution s exports api c tr actions t) (e : EntryLoans s exports)
    (code : ∀ i < linkedBody.length, s.rip + BitVec.ofNat 64 i ≠ a)
    (saves : SpillApart s a) (link : WordApart (s.regs.rsp - 272) a) :
    ∀ o ∈ tr.entry, Independent a o :=
  fun o h => (r.entry_access e o h).apart (r.choose_spec.1.fetch_apart code o h) saves link

end Timer

end Discv5.ShellReceive.MacOS.X86_64
