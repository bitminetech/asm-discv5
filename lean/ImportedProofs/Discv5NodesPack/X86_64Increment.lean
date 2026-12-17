import ImportedProofs.Discv5NodesPack.X86_64Measure

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

theorem Group.advance (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 23 s)
    (sum : s.regs.rdx = bytes r (k+1)) :
    Replay initial.rip (continuation initial) s (nextTrace initial.rip (stack initial).base) (nextLoop initial.rip s) ∧
    Group l code initial flag r i (k+1) n 15 (nextLoop initial.rip s) ∧
    Unchanged l (byteView s.mem) (byteView (nextLoop initial.rip s).mem) := by
  have h := w.here.regs
  have path := next_loop o.entry (w.here.cursor o) h.sp (o.canonicalSite 15)
  obtain ⟨memory,same⟩ := w.here.mem.local_write o h.sp 8 (by decide) s.regs.rdx (sitePC initial.rip 24)
  have before := path.1
  rw [h.sp] at before
  have start := (keep_start s.mem s.regs.rsp s.regs.rdx).trans w.start
  have used := (Discv5.Bucket.X86_64.read_write_word s.mem (s.regs.rsp+8) s.regs.rdx).trans sum
  have index := (congrArg (· + 1) h.idx).trans (ix_succ r k)
  exact ⟨before,⟨⟨path.2.pc,⟨h.work,
    index,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    h.sp,
    h.live,
    h.df⟩,
    memory.copy rfl⟩,start,used⟩,same⟩

end Discv5.NodesPack.X86_64
