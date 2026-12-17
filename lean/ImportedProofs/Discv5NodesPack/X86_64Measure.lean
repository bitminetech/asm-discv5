import ImportedProofs.Discv5NodesPack.X86_64Inspect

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

theorem Group.measure {rec : Record} (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 20 s)
    (len : s.regs.rdx = rec.size) :
    Replay initial.rip (continuation initial) s (limitTrace initial.rip (stack initial).base) (checked initial.rip (bytes r k + rec.size) s) ∧
    Group l code initial flag r i k n (limitTarget (bytes r k + rec.size)) (checked initial.rip (bytes r k + rec.size) s) ∧
    (checked initial.rip (bytes r k + rec.size) s).regs.rdx = (bytes r k + rec.size) := by
  have h := w.here.regs
  have path := limit_run o.entry (w.here.cursor o) (o.canonicalSite 26)
  have sum : s.regs.rdx + s.mem.readSize .q (s.regs.rsp+8) = bytes r k + rec.size := by
    rw [len,w.used,BitVec.add_comm]
  rw [sum] at path
  have before := path.1
  rw [h.sp] at before
  exact ⟨before,⟨⟨path.2.pc,⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    h.sp,
    h.live,
    h.df⟩,
    w.here.mem.copy rfl⟩,w.start,w.used⟩,rfl⟩

end Discv5.NodesPack.X86_64
