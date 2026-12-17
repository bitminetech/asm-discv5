import ImportedProofs.Discv5NodesPack.X86_64Test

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

def countTrace (base : Address) := countGroupTrace base ++ dispatchTrace base

theorem Group.count (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) n 26 s) :
    Replay initial.rip (continuation initial) s (countTrace initial.rip) (dispatch initial.rip flag (countGroup initial.rip s)) ∧
    Group l code initial flag r i (width r) (n+1) (dispatchTarget flag) (dispatch initial.rip flag (countGroup initial.rip s)) := by
  have h := w.here.regs
  have a := countGroup_run o.entry (w.here.cursor o)
  have b := dispatch_run o.entry a.2 h.mode (o.canonicalSite 35)
  let t := (dispatch initial.rip flag (countGroup initial.rip s))
  have np : t.regs.r14 = num (n+1) :=
    (congrArg (· + 1) h.packets).trans (number_succ n)
  exact ⟨a.1.append b.1,⟨b.2.pc,⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    np,
    h.fixed,
    h.sp,
    h.live,
    h.df⟩,
    w.here.mem.copy rfl⟩,w.start,w.used⟩

end Discv5.NodesPack.X86_64
