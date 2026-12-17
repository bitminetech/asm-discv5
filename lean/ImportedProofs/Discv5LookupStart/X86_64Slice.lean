import ImportedProofs.Discv5LookupStart.X86_64Zero
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open SendMessage (Word)
variable {dst fromAddr : Word}

structure Slice (l : Layout) (dst fromAddr : Word) (n : Nat) (s : Cpu) : Prop where
  aligned : s.regs.rsp.toNat % 16 = 8
  slot : SendMessage.Within ⟨s.regs.rsp,8⟩ (LookupAdvance.outer l)
  live : s.ms = none
  direction : s.flags.df = false
  ptr : s.regs.rdi = dst
  src : s.regs.rsi = fromAddr
  length : s.regs.rdx.toNat = n

private theorem copy_view (s : Cpu) (q : Address) (n : Nat) :
    Copy.X86_64.readBytes s.mem q n = Copy.ARM64.readBytes (byteView s.mem) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Copy.X86_64.readBytes,Copy.ARM64.readBytes,ih]
    rfl

namespace Slice
variable (h : Slice l dst fromAddr n s) (move : Transfer l dst fromAddr n) (g : Space l d (reserve l code))
include h

theorem output : Copy.X86_64.destination s = ⟨dst,n⟩ := by
  rw [Copy.X86_64.destination,h.length,h.ptr]

theorem input : Copy.X86_64.source s = ⟨fromAddr,n⟩ := by
  rw [Copy.X86_64.source,h.length,h.src]

include g move in
theorem enter (m : CopyMapping auth s (reserve l code)) :
    Copy.X86_64.Entry (copyAuthority auth) s := by
  have slot := h.slot
  refine ⟨m.loaded,h.live,h.direction,m.valid,?_,?_,slot.1,?_,?_,?_,h.aligned,m.canonicalBack,
    m.external,m.resume,m.fetch,m.read,m.stack,m.write⟩
  · rw [h.input]; exact move.input
  · rw [h.output]; exact move.output.1
  · rw [h.input,h.output]; exact fun q a b => move.apart q ⟨a,b⟩
  · rw [h.output]; exact move.text g m.text
  · rw [h.output,Copy.X86_64.stack]
    intro q hit put
    exact (LookupAdvance.data_region g (.inl (move.output.2 q put))).2.1 (slot.2 q hit)

theorem effect {xs} (entry : Copy.X86_64.Entry (copyAuthority auth) s)
    (run : Copy.X86_64.Completed s t xs) :
    Copied l code dst fromAddr n (byteView s.mem) (byteView t.mem) := by
  have safe := X86_64.discv5_copy.equal.memorySafety (copyAuthority auth) s t xs entry run
  have written := X86_64.discv5_copy.equal.reference (copyAuthority auth) s t xs entry run
  rw [h.ptr,h.src,h.length,copy_view,copy_view] at written
  refine ⟨written.1,?_⟩
  intro q _ miss
  exact safe.2 q (by rw [h.output]; exact miss)

end Slice

end Discv5.LookupStart.X86_64
