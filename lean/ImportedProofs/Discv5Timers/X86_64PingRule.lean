import ImportedProofs.Discv5Timers.X86_64PingEntry

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



theorem ping_step (j : Nat) (o : Start l i b allocated code initial)
    (h : Pinned l i code initial (.ping j) s) (args : Args l i allocated s (.ping j))
    (hit : oldest i NodeFind.slotCount = some j)
    (ready : Available l code b i allocated (.ping j) (byteView s.mem))
    (host : RequestStart.X86_64.LookupHost auth (c.ping j (request_startCall initial.rip s))) :
    Pass auth c (.ping j) s (some (.allocation j)) := by
  let u := request_startCall initial.rip s
  obtain ⟨path,call,arg⟩ := ping_handoff j o h args
  have data := ready (byteView u.mem) call.setup.same
  have env : RequestStart.X86_64.Boundary auth (c.ping j u) :=
    ping_entry j o call arg hit data host
  have checked := X86_64.discv5_request_start.equal
  obtain ⟨ys,t,run⟩ := (checked.termination _ _ _ _ _ auth (c.ping j u) env).1
  refine ⟨⟨_,t,.ping j path rfl run⟩,?_⟩
  intro event v other
  cases other with
  | body inside _ _ => exact False.elim inside
  | ping _ alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have result := (checked.reference _ _ _ _ _ auth (c.ping j u) env _ _ child).1
    have ret := checked.abi _ _ _ _ _ auth (c.ping j u) env _ _ child
    have save := (checked.concurrency _ _ _ _ _ auth (c.ping j u) env _ _ child).text
    obtain ⟨pins,kept⟩ := Handoff.resume (next := (.allocation j)) o h call ⟨ret.pc,ret.sp,ret.running,ret.saved,ret.fixed⟩ save
    exact ⟨⟨.ping j h args rfl data env child,⟨_,call.setup.same,.ping j result.effect⟩⟩,
      pins,kept.winner.trans args,(selected_first hit).1,_,result.value,(Ping.dispatch data hit).2⟩

end Discv5.Timers.X86_64
