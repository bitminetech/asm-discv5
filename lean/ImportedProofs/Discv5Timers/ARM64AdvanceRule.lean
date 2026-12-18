import ImportedProofs.Discv5Timers.ARM64AdvanceEntry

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

theorem advance_step (k : Fin 4) (o : Start l i b allocated code initial)
    (h : Pinned l i code initial (.advance k.val) s) (args : Args l i allocated s (.advance k.val))
    (ready : Available l code b i allocated (.advance k.val) s.mem)
    (host : LookupAdvance.ARM64.SeedHost (c.advance k (lookup_advanceCall initial.pc s)))
    (exec : ∀ ys t, LookupAdvance.ARM64.Execution (c.advance k (lookup_advanceCall initial.pc s)) ys t →
      ∀ z : Site, t.mem.canExec (sitePC initial.pc z) 4 = true) :
    Pass c (.advance k.val) s (some (.nextLookup k.val)) := by
  let u := lookup_advanceCall initial.pc s
  obtain ⟨path,call,arg⟩ := advance_handoff k o h args
  have data := ready u.mem call.setup.same
  have env : LookupAdvance.ARM64.Boundary (c.advance k u) :=
    advance_entry k o call arg data host
  have checked := ARM64.discv5_lookup_advance.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ _ (c.advance k u) env).1
  refine ⟨⟨_,t,.advance k path rfl run⟩,?_⟩
  intro event v other
  generalize e : k.val = w at other
  cases other with
  | body inside _ _ => exact False.elim inside
  | advance otherIdx alt count child =>
    have eq : k = otherIdx := Fin.ext e
    subst otherIdx
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ _ (c.advance k u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ _ (c.advance k u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ _ (c.advance k u) env _ _ child).text
    obtain ⟨pins,kept⟩ := Handoff.resume (next := (.nextLookup k.val)) o h call ret save (exec _ _ child)
    exact ⟨⟨.advance k h args rfl data env child,⟨_,call.setup.same,.advance k result⟩⟩,
      pins,kept.slot.trans args.1,kept.count.trans args.2⟩

end Discv5.Timers.ARM64
