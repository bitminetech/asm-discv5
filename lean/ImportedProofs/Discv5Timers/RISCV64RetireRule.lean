import ImportedProofs.Discv5Timers.RISCV64RetireEntry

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

theorem retire_step (r : Fin 32) (o : Start p base l i b allocated code initial)
    (h : Pinned p base l i code initial (.retire r.val) s) (args : Args l i allocated s (.retire r.val))
    (due : (i.request r.val).expired i.now)
    (ready : Available l code b i allocated (.retire r.val) (ramView p s))
    (guard : Guard p base initial s)
    (host : RequestEnd.RISCV64.TimerHost (c.retire r (request_endCall s base l.scratch.base (request l r.val)))) :
    Pass c (.retire r.val) s (some (.nextRequest r.val)) := by
  let u := request_endCall s base l.scratch.base (request l r.val)
  obtain ⟨path,call,arg⟩ := retire_handoff r o h args guard
  have data := ready (ramView p u) call.setup.same
  have env : RequestEnd.RISCV64.Boundary (c.retire r u) :=
    retire_entry r o call arg due data host
  have checked := RISCV64.discv5_request_end.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ _ _ _ (c.retire r u) env).1
  refine ⟨⟨_,t,.retire r path rfl run⟩,?_⟩
  intro event v other
  generalize e : r.val = w at other
  cases other with
  | body inside _ _ => exact False.elim inside
  | retire otherIdx alt count child =>
    have eq : r = otherIdx := Fin.ext e
    subst otherIdx
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ _ _ _ (c.retire r u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ _ _ _ (c.retire r u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ _ _ _ (c.retire r u) env _ _ child).text
    obtain ⟨pins,kept⟩ := Handoff.resume (next := (.nextRequest r.val)) o h call ret save
    exact ⟨⟨.retire r h args rfl data env child,retire_effect call.setup.same (data r rfl) due result⟩,
      pins,kept.slot.trans args.1.1,kept.count.trans args.1.2⟩

end Discv5.Timers.RISCV64
