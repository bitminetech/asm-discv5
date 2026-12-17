import ImportedProofs.Discv5NodesPack.ARM64Test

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

def countTrace (base : Address) := countGroupTrace base ++ dispatchTrace base

theorem Group.count (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) n 28 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) :
    Replay initial.pc (continuation initial) s (countTrace initial.pc) (dispatch initial.pc flag (countGroup initial.pc s)) ∧
    Group l code initial flag r i (width r) (n+1) (dispatchTarget flag) (dispatch initial.pc flag (countGroup initial.pc s)) := by
  have h := w.here.regs
  have a := countGroup_run o.entry (w.here.cursor o g)
  have b := dispatch_run o.entry a.2 h.mode
  let t := (dispatch initial.pc flag (countGroup initial.pc s))
  have np : t.readReg64 (.gpr 23) = num (n+1) :=
    (congrArg (· + 1) h.packets).trans (number_succ n)
  exact ⟨a.1.append b.1,⟨b.2.pc,⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    np,
    h.fixed,
    h.sp,
    h.live⟩,
    w.here.mem.copy rfl⟩,w.start,w.used⟩

end Discv5.NodesPack.ARM64
