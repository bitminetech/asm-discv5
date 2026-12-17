import ImportedProofs.Discv5NodesPack.ARM64Inspect

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

theorem Group.measure {rec : Record} (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 22 s)
    (len : s.readReg64 (.gpr 1) = rec.size)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) :
    Replay initial.pc (continuation initial) s (limitTrace initial.pc) (checked initial.pc (bytes r k + rec.size) s) ∧
    Group l code initial flag r i k n (limitTarget (bytes r k + rec.size)) (checked initial.pc (bytes r k + rec.size) s) ∧
    (checked initial.pc (bytes r k + rec.size) s).readReg64 (.gpr 9) = (bytes r k + rec.size) := by
  have h := w.here.regs
  have add := congrArg₂ (· + ·) w.used len
  have path := limit_run o.entry (w.here.cursor o g) add
  exact ⟨path.1,⟨⟨path.2.pc,⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    h.sp,
    h.live⟩,
    w.here.mem.copy rfl⟩,w.start,w.used⟩,rfl⟩

end Discv5.NodesPack.ARM64
