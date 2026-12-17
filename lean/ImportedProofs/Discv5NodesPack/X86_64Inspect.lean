import ImportedProofs.Discv5NodesPack.X86_64Visit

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

def inspectCall (base : Address) (_l : Layout) (_r : Request) (_k : Nat) (rec : Record) (s : Cpu) :=
  (recordCall base (picked base rec.selector s))

theorem Group.inspect {rec : Record} (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 17 s)
    (fit : k < r.records.length) (id : r.records[k] = rec) :
    Replay initial.rip (continuation initial) s (readTrace initial.rip l.scratch.base (ix r k) ++ recordEvents initial.rip (stack initial).base) (inspectCall initial.rip l r k rec s) ∧
    Visit l code initial flag r i k n rec s (inspectCall initial.rip l r k rec s) := by
  have h := w.here.regs
  have data := w.here.mem.inputs
  have sel : s.mem.readSize .q (cell l.scratch.base (ix r k)) = rec.selector := by
    rw [byteView_read64]
    exact (data.data.source.selected _ fit).trans (congrArg Record.selector id)
  obtain ⟨load,c⟩ := read_run o.entry (w.here.cursor o) h.work h.idx sel
  have path := record_call o.entry c (o.child .record)
  have top : (picked initial.rip rec.selector s).regs.rsp = (stack initial).base := h.sp
  rw [top] at path
  let u := inspectCall initial.rip l r k rec s
  have stacked := (congrArg (fun z => z-8#64) h.sp).trans o.sp
  obtain ⟨memory,stable,all⟩ := w.here.mem.push (t := u) o (s.regs.rsp-8) (sitePC initial.rip 20) stacked rfl
  have lease : NodesSend.Lease l (byteView u.mem) rec := id ▸ memory.inputs.lease fit
  have slot := (o.locals all h.sp 0 (by decide)).trans w.start
  have used := (o.locals all h.sp 8 (by decide)).trans w.used
  rw [h.sp] at slot used
  exact ⟨load.append path,⟨⟨o.arch,stacked,h.live,h.df⟩,h.work,rfl,lease⟩,rfl,
    Bucket.X86_64.read_write_word _ _ _,⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    rfl,
    h.live,
    h.df⟩,memory,slot,used,stable⟩

end Discv5.NodesPack.X86_64
