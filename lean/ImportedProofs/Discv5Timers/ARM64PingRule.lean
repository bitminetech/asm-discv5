import ImportedProofs.Discv5Timers.ARM64PingEntry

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

theorem ping_step (j : Nat) (o : Start l i b allocated code initial)
    (h : Pinned l i code initial (.ping j) s) (args : Args l i allocated s (.ping j))
    (hit : oldest i NodeFind.slotCount = some j)
    (ready : Available l code b i allocated (.ping j) s.mem)
    (host : RequestStart.ARM64.LookupHost (c.ping j (request_startCall initial.pc s)))
    (exec : ∀ ys t, RequestStart.ARM64.Execution (c.ping j (request_startCall initial.pc s)) ys t →
      ∀ z : Site, t.mem.canExec (sitePC initial.pc z) 4 = true) :
    Pass c (.ping j) s (some (.allocation j)) := by
  let u := request_startCall initial.pc s
  obtain ⟨path,call,arg⟩ := ping_handoff j o h args
  have data := ready u.mem call.setup.same
  have env : RequestStart.ARM64.Boundary (c.ping j u) :=
    ping_entry j o call arg hit data host
  have checked := ARM64.discv5_request_start.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ (c.ping j u) env).1
  refine ⟨⟨_,t,.ping j path rfl run⟩,?_⟩
  intro event v other
  cases other with
  | body inside _ _ => exact False.elim inside
  | ping _ alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ (c.ping j u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ (c.ping j u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ (c.ping j u) env _ _ child).text
    obtain ⟨pins,kept⟩ := Handoff.resume (next := (.allocation j)) o h call ⟨ret.pc,ret.sp,ret.running,ret.saved,ret.fixed⟩ save (exec _ _ child)
    exact ⟨⟨.ping j h args rfl data env child,⟨_,call.setup.same,.ping j result.effect⟩⟩,
      pins,kept.winner.trans args,(selected_first hit).1,_,result.value,(Ping.dispatch data hit).2⟩

end Discv5.Timers.ARM64
