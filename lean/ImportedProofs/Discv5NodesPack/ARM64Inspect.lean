import ImportedProofs.Discv5NodesPack.ARM64Visit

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

def inspectCall (base : Address) (l : Layout) (_r : Request) (_k : Nat) (rec : Record) (s : State) :=
  (recordCall base (picked base l.scratch.base rec.selector s))

theorem Group.inspect {rec : Record} (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 17 s)
    (fit : k < r.records.length) (id : r.records[k] = rec)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) (read : s.mem.canRead (cell l.scratch.base (ix r k)) 8 = true) :
    Replay initial.pc (continuation initial) s (readTrace initial.pc l.scratch.base (ix r k) ++ recordEvents initial.pc) (inspectCall initial.pc l r k rec s) ∧
    Visit l code initial flag r i k n rec s (inspectCall initial.pc l r k rec s) := by
  have h := w.here.regs
  have data := w.here.mem.inputs
  have sel : s.mem.read64 (cell l.scratch.base (ix r k)) = rec.selector := by
    exact (data.data.source.selected _ fit).trans (congrArg Record.selector id)
  have d : NodesSend.Lease l s.mem rec := id ▸ data.lease fit
  obtain ⟨load,c⟩ := read_run o.entry (w.here.cursor o g) h.work h.idx read sel
  have path := record_call o.entry c
  refine ⟨load.append path,⟨⟨o.arch,h.sp,h.live⟩,h.work,rfl,d⟩,rfl,rfl,⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    h.sp,
    h.live⟩,
    w.here.mem.copy rfl,w.start,w.used,fun _ _ => rfl⟩

end Discv5.NodesPack.ARM64
