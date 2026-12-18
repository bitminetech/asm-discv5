import ImportedProofs.Discv5HandleMessage.Ranges
import ImportedProofs.Discv5HandleMessage.X86_64ParserResult
import ImportedProofs.Discv5OnPong.X86_64CopyPost

namespace Discv5.HandleMessage.X86_64
open OnPong.X86_64 (CopyArgs CopyMapping)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {code : Address → Prop} {dst fromAddr : Word} {n : Nat}
variable {u t : Cpu} {g : Copy.X86_64.Grants}

private theorem copy_view (s : Cpu) (q : Address) (n : Nat) :
    Copy.X86_64.readBytes s.mem q n = Copy.ARM64.readBytes (byteView s.mem) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Copy.X86_64.readBytes,Copy.ARM64.readBytes,ih]
    rfl

variable (h : CopyArgs dst fromAddr n u) (mv : Ranges l dst fromAddr n)
    (free : ∀ q, code q → ¬l.scratch.Contains q)
include h

theorem copy_output : Copy.X86_64.destination u = ⟨dst,n⟩ := by
  rw [Copy.X86_64.destination,h.length,h.ptr]

theorem copy_input : Copy.X86_64.source u = ⟨fromAddr,n⟩ := by
  rw [Copy.X86_64.source,h.length,h.src]

include mv free in
theorem copy_entry (live : u.ms = none) (direction : u.flags.df = false)
    (aligned : u.regs.rsp.toNat % 16 = 8) (slot : (Copy.X86_64.stack u).Valid)
    (separate : ∀ q, (Copy.X86_64.stack u).Contains q → ¬l.scratch.Contains q)
    (m : CopyMapping g u code) :
    Copy.X86_64.Entry g u := by
  refine ⟨m.loaded,live,direction,m.valid,?_,?_,slot,?_,?_,?_,aligned,m.canonicalBack,
    m.external,m.resume,m.fetch,m.read,m.stack,m.write⟩
  · rw [copy_input h]; exact mv.input.1
  · rw [copy_output h]; exact mv.output.1
  · rw [copy_input h,copy_output h]; exact fun q a b => mv.separate q ⟨a,b⟩
  · rw [copy_output h]; exact mv.text free m.text
  · rw [copy_output h]
    exact fun q hit put => separate q hit (mv.output.2 q put)

theorem copy_progress (entry : Copy.X86_64.Entry g u) :
    ∃ t xs, Copy.X86_64.Completed u t xs ∧ xs.length ≤ 7 * n + 4 := by
  obtain ⟨t,xs,run,_,limit⟩ := (links.copy.termination g u entry).1
  rw [h.length] at limit
  exact ⟨t,xs,run,by omega⟩

theorem copy_effect {xs} (entry : Copy.X86_64.Entry g u)
    (run : Copy.X86_64.Completed u t xs) :
    Copied l code dst fromAddr n (byteView u.mem) (byteView t.mem) := by
  have safe := links.copy.memorySafety g u t xs entry run
  have written := links.copy.reference g u t xs entry run
  rw [h.ptr,h.src,h.length,copy_view,copy_view] at written
  refine ⟨written.1,?_⟩
  intro q _ miss
  exact safe.2 q (by rw [copy_output h]; exact miss)

end Discv5.HandleMessage.X86_64
