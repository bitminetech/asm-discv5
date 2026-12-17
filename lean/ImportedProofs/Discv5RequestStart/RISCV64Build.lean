import ImportedProofs.Discv5RequestStart.RISCV64Dispatch
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

theorem clear_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.free j) s) (guard : Guard p base initial s)
    (host : ClearMapping p (childPC base .zero) (clearCall s base (record l j.val).base) code) :
    Total (Step c) (Audit c) (.clear j) s (Inv p base l i a code initial (.clear j)) := by
  obtain ⟨h,hit,mem⟩ := w
  have hold := h.holds o
  have en := clear_entry o.space hold host
  apply invoke_clear o h guard en
  intro t ys run
  obtain ⟨back,saved,zero⟩ := cleared o.space hold o.linear.unique en run
  have loan := zero.changed.text o.space (record_inside o.space.valid j.isLt)
  have same := (zero.changed.protected o.space (inside_table o.space.valid j.isLt)).queue
  refine ⟨same,h.resume back saved loan,hit,?_⟩
  rw [← mem]; exact zero

theorem copy_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.clear j) s) (guard : Guard p base initial s)
    (host : CopyMapping p (childPC base .copy) (nodeCall s base (record l j.val).base a.node) code) :
    Total (Step c) (Audit c) (.node j) s (Inv p base l i a code initial (.copied j)) := by
  obtain ⟨h,hit,zero⟩ := w
  have hold := h.holds o
  have src := o.data.source
  obtain ⟨en,args⟩ := node_entry o.space hold (src.transfer o.space.valid j) host
  apply invoke_node o h guard en
  intro t ys run
  obtain ⟨back,saved,out⟩ := node_written o.space hold src zero o.linear.unique args en run
  have sub := record_inside o.space.valid j.isLt
  have table := inside_table o.space.valid j.isLt
  have old := (zero.changed.protected o.space table).queue
  have new := (out.changed.protected o.space table).queue
  refine ⟨⟨old.valid,fun q hit => (new.byte q hit).trans (old.byte q hit).symm⟩,
    h.resume back saved ?_,hit,out⟩
  exact fun q z => (out.changed.text o.space sub q z).trans (zero.changed.text o.space sub q z).symm


end Discv5.RequestStart.RISCV64
