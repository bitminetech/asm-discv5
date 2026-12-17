import ImportedProofs.Discv5RequestStart.X86_64Dispatch
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem clear_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.free j) s) (guard : Guard initial s)
    (host : ClearMapping auth (clearCall initial.rip s) code) :
    Total (Step c) (Audit auth c) (.clear j) s (Inv l i a code initial (.clear j)) := by
  obtain ⟨h,hit,mem⟩ := w
  have hold := h.holds o
  have en := clear_entry o.space hold host
  apply invoke_clear o h guard en
  intro t ys run
  obtain ⟨back,saved,zero⟩ := cleared o.space hold en run
  have loan := zero.changed.text o.space (record_inside o.space.valid j.isLt)
  have same := (zero.changed.protected o.space (inside_table o.space.valid j.isLt)).queue
  refine ⟨same,h.resume back saved loan,hit,?_⟩
  rw [← mem]; exact zero

theorem copy_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.clear j) s) (guard : Guard initial s)
    (host : CopyMapping auth (nodeCall initial.rip s) code) :
    Total (Step c) (Audit auth c) (.node j) s (Inv l i a code initial (.copied j)) := by
  obtain ⟨h,hit,zero⟩ := w
  have hold := h.holds o
  have src := o.data.source
  obtain ⟨en,args⟩ := node_entry o.space hold (src.transfer o.space.valid j) h.peer host
  apply invoke_node o h guard en
  intro t ys run
  obtain ⟨back,saved,out⟩ := node_written o.space hold src zero args en run
  have sub := record_inside o.space.valid j.isLt
  have table := inside_table o.space.valid j.isLt
  have old := (zero.changed.protected o.space table).queue
  have new := (out.changed.protected o.space table).queue
  refine ⟨⟨old.valid,fun q hit => (new.byte q hit).trans (old.byte q hit).symm⟩,
    h.resume back saved ?_,hit,out⟩
  exact fun q z => (out.changed.text o.space sub q z).trans (zero.changed.text o.space sub q z).symm


end Discv5.RequestStart.X86_64
