import ImportedProofs.Discv5Timers.ARM64RefreshEntry

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

theorem start_step (o : Start l i b allocated code initial)
    (h : Pinned l i code initial .start s) (args : Args l i allocated s .start)
    (ready : Available l code b i allocated .start s.mem)
    (host : LookupStart.ARM64.TimerHost (c.start (lookup_startCall initial.pc s)))
    (exec : ∀ ys t, LookupStart.ARM64.Execution (c.start (lookup_startCall initial.pc s)) ys t →
      ∀ z : Site, t.mem.canExec (sitePC initial.pc z) 4 = true) :
    Pass c .start s (some .lookups) := by
  let u := lookup_startCall initial.pc s
  obtain ⟨path,call,arg⟩ := start_handoff o h
  have data := ready u.mem call.setup.same
  have env : LookupStart.ARM64.Boundary (c.start u) :=
    start_entry o call arg data host
  have checked := ARM64.discv5_lookup_start.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ _ (c.start u) env).1
  refine ⟨⟨_,t,.start path rfl run⟩,?_⟩
  intro event v other
  cases other with
  | body inside _ _ => exact False.elim inside
  | start alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ _ (c.start u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ _ (c.start u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ _ (c.start u) env _ _ child).text
    obtain ⟨pins,_⟩ := Handoff.resume (next := .lookups) o h call ret save (exec _ _ child)
    exact ⟨⟨.start h args rfl data env child,⟨_,call.setup.same,.refresh result⟩⟩,
      pins,trivial⟩

end Discv5.Timers.ARM64
