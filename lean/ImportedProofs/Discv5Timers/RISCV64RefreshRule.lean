import ImportedProofs.Discv5Timers.RISCV64RefreshEntry

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

theorem start_step (o : Start p base l i b allocated code initial)
    (h : Pinned p base l i code initial .start s) (args : Args l i allocated s .start)
    (ready : Available l code b i allocated .start (ramView p s))
    (guard : Guard p base initial s)
    (host : LookupStart.RISCV64.TimerHost (c.start (lookup_startCall s base l.scratch.base (l.state)))) :
    Pass c .start s (some .lookups) := by
  let u := lookup_startCall s base l.scratch.base (l.state)
  obtain ⟨path,call,arg⟩ := start_handoff o h guard
  have data := ready (ramView p u) call.setup.same
  have env : LookupStart.RISCV64.Boundary (c.start u) :=
    start_entry o call arg data host
  have checked := RISCV64.discv5_lookup_start.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ _ _ _ (c.start u) env).1
  refine ⟨⟨_,t,.start path rfl run⟩,?_⟩
  intro event v other
  cases other with
  | body inside _ _ => exact False.elim inside
  | start alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ _ _ _ (c.start u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ _ _ _ (c.start u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ _ _ _ (c.start u) env _ _ child).text
    obtain ⟨pins,_⟩ := Handoff.resume (next := .lookups) o h call ret save
    exact ⟨⟨.start h args rfl data env child,⟨_,call.setup.same,.refresh result⟩⟩,
      pins,trivial⟩

end Discv5.Timers.RISCV64
