import ImportedProofs.Discv5Timers.RISCV64AdvanceEntry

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

theorem advance_step (k : Fin 4) (o : Start p base l i b allocated code initial)
    (h : Pinned p base l i code initial (.advance k.val) s) (args : Args l i allocated s (.advance k.val))
    (ready : Available l code b i allocated (.advance k.val) (ramView p s))
    (guard : Guard p base initial s)
    (host : LookupAdvance.RISCV64.SeedHost (c.advance k (lookup_advanceCall s base l.scratch.base (lookup l k.val)))) :
    Pass c (.advance k.val) s (some (.nextLookup k.val)) := by
  let u := lookup_advanceCall s base l.scratch.base (lookup l k.val)
  obtain ⟨path,call,arg⟩ := advance_handoff k o h args guard
  have data := ready (ramView p u) call.setup.same
  have env : LookupAdvance.RISCV64.Boundary (c.advance k u) :=
    advance_entry k o call arg data host
  have checked := RISCV64.discv5_lookup_advance.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ _ _ _ (c.advance k u) env).1
  refine ⟨⟨_,t,.advance k path rfl run⟩,?_⟩
  intro event v other
  generalize e : k.val = w at other
  cases other with
  | body inside _ _ => exact False.elim inside
  | advance otherIdx alt count child =>
    have eq : k = otherIdx := Fin.ext e
    subst otherIdx
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ _ _ _ (c.advance k u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ _ _ _ (c.advance k u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ _ _ _ (c.advance k u) env _ _ child).text
    obtain ⟨pins,kept⟩ := Handoff.resume (next := (.nextLookup k.val)) o h call ret save
    exact ⟨⟨.advance k h args rfl data env child,⟨_,call.setup.same,.advance k result⟩⟩,
      pins,kept.slot.trans args.1,kept.count.trans args.2⟩

end Discv5.Timers.RISCV64
