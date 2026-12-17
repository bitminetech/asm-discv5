import ImportedProofs.Discv5NodesPack.ARM64Measure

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

theorem Group.advance (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 25 s)
    (sum : s.readReg64 (.gpr 9) = bytes r (k+1))
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) :
    Replay initial.pc (continuation initial) s (nextTrace initial.pc) (nextLoop initial.pc s) ∧
    Group l code initial flag r i (k+1) n 15 (nextLoop initial.pc s) ∧
    Unchanged l s.mem (nextLoop initial.pc s).mem := by
  have h := w.here.regs
  have path := next_loop o.entry (w.here.cursor o g)
  have index := (congrArg (· + 1) h.idx).trans (ix_succ r k)
  exact ⟨path.1,⟨⟨path.2.pc,⟨h.work,
    index,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    h.sp,
    h.live⟩,
    w.here.mem.copy rfl⟩,w.start,sum⟩,fun _ _ => rfl⟩

end Discv5.NodesPack.ARM64
