import ImportedProofs.Discv5SendMessage.X86_64Labels

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


open Discv5.NodeAdd.X86_64 (Access)
open PacketEncode.X86_64 (fixedRegs)

structure DrawGrants (c : Context l i code) (initial : Cpu) : Prop where
  host : ∀ {s child d next}, Reach c initial s → Reach c initial child →
    DrawCall s child l d initial.rip next code →
    DrawPlatform (childPC initial.rip .random) c.bind.sha c.bind.disp c.bind.auth l code child

variable {c : Context l i code} {initial child : Cpu}

theorem draw_segment {d : DrawSite} {start : Word} {next : Site} {n : Nat} {trace : List Access}
    (o : Origin c initial) (g : DrawGrants c initial) (atSite : Arrived c initial s)
    (gen : Generator (byteView s.mem) l i start)
    (prefixRun : Replay initial.rip (continuation initial) s trace child) (len : trace.length = n)
    (call : DrawCall s child l d initial.rip next code)
    (held : fixedRegs child = fixedRegs s) :
    ∃ t events, Chain (Step c) [.body n,.random] s [.body trace,.random events] t ∧
      Observed c initial (.draw d next) (.random events) ∧
      Arrived c initial t ∧ Resumed l s t initial.rip next ∧
      DrawEffect l i code (byteView s.mem) (byteView t.mem) d start := by
  have head := o.body prefixRun len
  have reach := atSite.reach.extend (Chain.single head)
  have external := g.host atSite.reach reach call
  obtain ⟨entry,t,events,run,abi,back,effect,kept⟩ :=
    execute_draw o.v o.sep o.a gen call (direction atSite.resident.fields o.df) (o.returns next) external
  have step : Step c .random child (.random events) t := by
    apply Step.random <;> rw [o.base]
    · exact entry.1
    · exact run
  have path' := Chain.next head (Chain.single step)
  have fixed := draw_fixed entry.1 run
  exact ⟨t,events,path',.draw call entry.2 step,⟨atSite.reach.extend path',
    atSite.resident.advance (fixed.trans held) kept⟩,back,effect⟩

theorem iv_segment (o : Origin c initial) (g : DrawGrants c initial) :
    let s := (firstState initial l)
    ∃ t es, Chain (Step c) [.body 13,.body 4,.random] initial es t ∧
      Recorded c initial (ivLabels initial.rip l initial) es ∧
      Arrived c initial t ∧ Resumed l s t initial.rip 17 ∧
      Opening l i code (byteView initial.mem) (byteView (frameState initial).mem) (byteView s.mem) ∧
      DrawEffect l i code (byteView s.mem) (byteView t.mem) .iv i.start := by
  obtain ⟨head,atSite,cur,live,opened⟩ := begin_run o
  obtain ⟨run,call⟩ := prepare_iv o.entry cur o.v o.a (o.canonical .random) live code
  obtain ⟨t,events,path,obs,arrived,back,effect⟩ := draw_segment (n := 4) o g atSite opened.random
    run rfl call (sendIv_platform _ _)
  exact ⟨t,_,.next head path,.cons (.body rfl) (.cons (.body (congrArg (ivTrace initial.rip) live.sp.symm)) (.cons obs .nil)),
    arrived,back,opened,effect⟩

end Discv5.SendMessage.X86_64
