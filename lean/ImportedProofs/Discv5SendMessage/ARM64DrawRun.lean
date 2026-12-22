import ImportedProofs.Discv5SendMessage.ARM64Labels

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.ARM64 (pushed stack Access)
open PacketEncode.ARM64 (fixedRegs)

structure DrawGrants (c : Context l i code) (initial : State) : Prop where
  host : ∀ {s child d next}, Reach c initial s → Reach c initial child →
    DrawCall s child l d initial.pc next code →
    DrawPlatform (childPC initial.pc .random) c.bind.sha c.bind.copy c.bind.draw l code child

variable {c : Context l i code} {initial child : State}

open Discv5.Random.ARM64

theorem draw_permissions {d : DrawSite} {next : Site} {tr}
    (o : Origin c initial) (call : DrawCall s child l d initial.pc next code)
    (entry : Random.ARM64.Entry (childPC initial.pc .random) c.bind.sha c.bind.copy c.bind.draw child)
    (run : Random.ARM64.Completed (childPC initial.pc .random) c.bind.sha c.bind.copy c.bind.draw child t tr)
    (q : Address) (hit : code q) : t.mem.perm q = child.mem.perm q := by
  have fits : 608 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,o.a]
  have keep := (_root_.ARM64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ entry run).1
  have outside : ¬(callerStackRegion child).Contains q := by
    unfold callerStackRegion
    rw [call.sp]
    exact fun z => (o.sep.text q hit).1 ((Layout.frame_stack o.v).2 q ((draw_stack o.v fits).2 q z))
  have pos : callerCounterRegion child = l.cursor := by unfold callerCounterRegion; rw [call.arg]; rfl
  have count : ¬(callerCounterRegion child).Contains q := by
    rw [pos]
    exact fun z => o.sep q hit (.inr (.inl ((Layout.cursor_inside o.v).2 q z)))
  have buffer : ¬(callerOutputRegion child).Contains q := by
    rw [call.dest]
    exact fun z => (o.sep.text q hit).2 ((draw_area o.v d).2 q z)
  unfold Memory.perm
  rw [keep q outside count buffer]

theorem draw_segment {d : DrawSite} {start : Word} {next : Site} {n : Nat} {trace : List Access}
    (o : Origin c initial) (g : DrawGrants c initial) (atSite : Arrived c initial s)
    (gen : Generator s.mem l i start)
    (prefixRun : Replay initial.pc (continuation initial) s trace child) (len : trace.length = n)
    (call : DrawCall s child l d initial.pc next code)
    (same : child.mem = s.mem) (held : fixedRegs child = fixedRegs s) :
    ∃ t events, Chain (Step c) [.body n,.random] s [.body trace,.random events] t ∧
      Observed c initial (.draw d next) (.random events) ∧
      Arrived c initial t ∧ Resumed l s t initial.pc next ∧
      DrawEffect l i code s.mem t.mem d start := by
  have head := o.body prefixRun len
  have reach := atSite.reach.extend (Chain.single head)
  have external := g.host atSite.reach reach call
  obtain ⟨entry,t,events,run,abi,back,effect,kept⟩ :=
    execute_draw o.v o.sep o.a gen call external
  have step : Step c .random child (.random events) t := by
    apply Step.random <;> rw [o.base]
    · exact entry.1
    · exact run
  have path' := Chain.next head (Chain.single step)
  have fixed := draw_fixed abi.2.1
  exact ⟨t,events,path',.draw call entry.2 step,⟨atSite.reach.extend path',
    atSite.resident.advance (fixed.trans held) kept (by rw [← same]; exact draw_permissions o call entry.1 run)⟩,back,effect⟩

theorem iv_segment (o : Origin c initial) (g : DrawGrants c initial) :
    let s := (firstState initial l)
    ∃ t es, Chain (Step c) [.body 15,.body 4,.random] initial es t ∧
      Recorded c initial (ivLabels initial.pc l initial) es ∧
      Arrived c initial t ∧ Resumed l s t initial.pc 19 ∧
      Opening l i code initial.mem (pushed initial 6).mem s.mem ∧
      DrawEffect l i code s.mem t.mem .iv i.start := by
  obtain ⟨head,atSite,cur,live,opened⟩ := begin_run o
  obtain ⟨run,call⟩ := prepare_iv o.entry cur live code
  obtain ⟨t,events,path,obs,arrived,back,effect⟩ := draw_segment (n := 4) o g atSite opened.random
    run rfl call rfl (sendIv_platform _ _)
  exact ⟨t,_,.next head path,.cons (.body rfl) (.cons (.body rfl) (.cons obs .nil)),
    arrived,back,opened,effect⟩

end Discv5.SendMessage.ARM64
