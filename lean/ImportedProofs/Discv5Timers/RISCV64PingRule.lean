import ImportedProofs.Discv5Timers.RISCV64PingEntry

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

theorem ping_step (j : Nat) (o : Start p base l i b allocated code initial)
    (h : Pinned p base l i code initial (.ping j) s) (args : Args l i allocated s (.ping j))
    (hit : oldest i NodeFind.slotCount = some j)
    (ready : Available l code b i allocated (.ping j) (ramView p s))
    (guard : Guard p base initial s)
    (host : RequestStart.RISCV64.LookupHost (c.ping j (request_startCall s base l.scratch.base (node l j)))) :
    Pass c (.ping j) s (some (.allocation j)) := by
  let u := request_startCall s base l.scratch.base (node l j)
  obtain ⟨path,call,arg⟩ := ping_handoff j o h args guard
  have data := ready (ramView p u) call.setup.same
  have env : RequestStart.RISCV64.Boundary (c.ping j u) :=
    ping_entry j o call arg hit data host
  have checked := RISCV64.discv5_request_start.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ _ _ (c.ping j u) env).1
  refine ⟨⟨_,t,.ping j path rfl run⟩,?_⟩
  intro event v other
  cases other with
  | body inside _ _ => exact False.elim inside
  | ping _ alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ _ _ (c.ping j u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ _ _ (c.ping j u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ _ _ (c.ping j u) env _ _ child).text
    obtain ⟨pins,kept⟩ := Handoff.resume (next := (.allocation j)) o h call ⟨ret.pc,ret.sp,ret.saved,ret.fixed⟩ save
    exact ⟨⟨.ping j h args rfl data env child,⟨_,call.setup.same,.ping j result.effect⟩⟩,
      pins,kept.winner.trans args,(selected_first hit).1,_,result.value,(Ping.dispatch data hit).2⟩

end Discv5.Timers.RISCV64
