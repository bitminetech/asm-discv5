import ImportedProofs.Discv5SendMessage.RISCV64Labels

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)
open PacketEncode.RISCV64 (fixedRegs)

structure DrawGrants (c : Context p l i code) (initial : Machine) : Prop where
  target : childPC c.base .random = Random.RISCV64.wrappedAddress c.bind.linked
  host : ∀ {s child d next}, Reach c initial s → Reach c initial child →
    DrawCall p s child l d c.base next code →
    ∃ cpu, DrawPlatform p c.bind.copy l code c.bind.linked cpu child

variable {c : Context p l i code} {initial child : Machine}

theorem draw_segment {d : DrawSite} {start : Word} {next : SiteIndex} {n : Nat} {trace : List Access}
    (o : Origin c initial) (g : DrawGrants c initial) (atSite : Arrived c initial s)
    (gen : Generator (ramView p s) l i start)
    (prefixRun : BodyReplay c.base (link initial) s trace child) (len : trace.length = n)
    (call : DrawCall p s child l d c.base next code)
    (held : fixedRegs child = fixedRegs s) (localState : PacketEncode.RISCV64.Ambient p s child) :
    ∃ t count events, Chain (Step c) [.body n,.random] s [.body trace,.random count events] t ∧
      Observed c initial (.draw d next) (.random count events) ∧
      Arrived c initial t ∧ Resumed l s t c.base next ∧
      DrawEffect l i code (ramView p s) (ramView p t) d start := by
  have head := o.body prefixRun len
  have reach := atSite.reach.extend (Chain.single head)
  obtain ⟨cpu,external⟩ := g.host atSite.reach reach call
  obtain ⟨entry,t,events,run,path,_,fixed,back,effect,kept⟩ :=
    execute_draw o.v o.sep o.a gen call g.target (o.even next) external
  have native : PacketEncode.RISCV64.Ambient p child t := by
    obtain ⟨u,out,_,_,_,view,sys,ram,eff,stages,_⟩ :=
      Random.RISCV64.run_wrapper_fixed entry.1.entry
        (List.replicate (Random.RISCV64.ticks c.bind.linked cpu) none) (List.length_replicate ..)
    have eq := path.unique (scheduled_steps stages)
    subst u
    exact ⟨sys,congrArg Prod.fst fixed,congrArg Prod.snd fixed,
      fun _ => Reseed.RISCV64.present_of_view view.regs,ram,eff.tags,eff.output,eff.counter,eff.choice⟩
  let count := Random.RISCV64.ticks c.bind.linked cpu
  have step : Step c .random child (.random count events) t := by
    exact .random entry.1 run path
  have path' := Chain.next head (Chain.single step)
  exact ⟨t,count,events,path',.draw call ⟨cpu,entry⟩ step,⟨atSite.reach.extend path',
    atSite.resident.advance (fixed.trans held) kept (fun _ => localState.trans native)⟩,back,effect⟩

theorem iv_segment (o : Origin c initial) (g : DrawGrants c initial) :
    let s := (firstState p c.base initial l)
    ∃ t es, Chain (Step c) [.body 20,.body 4,.random] initial es t ∧
      Recorded c initial (ivLabels c.base l initial) es ∧
      Arrived c initial t ∧ Resumed l s t c.base 24 ∧
      Opening l i code (ramView p initial) (ramView p (pushState p initial c.base 13)) (ramView p s) ∧
      DrawEffect l i code (ramView p s) (ramView p t) .iv i.start := by
  obtain ⟨head,atSite,cur,live,opened⟩ := begin_run o
  obtain ⟨run,call⟩ := prepare_iv (atSite.region o) cur (o.align .random) live code
  obtain ⟨t,_,events,path,obs,arrived,back,effect⟩ := draw_segment (n := 4) o g atSite opened.random
    run rfl call (sendIv_platform _ _ _ _) (sendIv_ambient _ _ _ _)
  exact ⟨t,_,.next head path,.cons (.body rfl) (.cons (.body rfl) (.cons obs .nil)),
    arrived,back,opened,effect⟩

end Discv5.SendMessage.RISCV64
