import Proofs.Discv5StoreBERISCV64Presence
import ImportedProofs.Discv5SendMessage.RISCV64FrontRun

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

structure SessionGrants (c : Context p l i code) (initial : Machine) : Prop where
  access : ∀ {s j}, Reach c initial s → selected i = some j →
    WordRead p (put s .nextPC (fallPC c.base 34)) ((l.slot j).base+104) ∧
    OrdinaryWordWrite (put (sequenceRaised c.base (i.sessions j).counter s)
      .nextPC (fallPC c.base 36)) ((l.slot j).base+104) (p.physical ((l.slot j).base+104)) ∧
    Mapping p (scope l code).protected ((l.slot j).base+104) ∧
    Mapping p (scope l code).protected ((l.slot j).base+64) ∧
    let mid := sequenceUpdate p c.base (l.slot j).base (i.sessions j).counter s
    (∀ u, Kept mid u → u.mem = mid.mem → Ready p u c.base (link initial)) ∧
      WordRead p (put mid .nextPC (fallPC c.base 37)) (l.scratch.base+24) ∧
      OrdinaryWordWrite (put (stampRaised c.base i.now mid) .nextPC (fallPC c.base 39))
        ((l.slot j).base+64) (p.physical ((l.slot j).base+64))
  store : ∀ {s child}, Reach c initial child →
    FieldCall p s child l .storeBE c.base 44 code →
    PrefixHost p code (childPC c.base .storeBE) child

variable {c : Context p l i code} {initial : Machine}

theorem prefix_ambient {t : Machine} {base events}
    (done : PrefixEffect (PacketEncode.RISCV64.seqPlacement p) base s t events) :
    PacketEncode.RISCV64.Ambient p s t := by
  have k := done.keep
  refine ⟨?_,k.protectedRegisters _ rfl,k.protectedRegisters _ rfl,
    populated_slots (fun r _ => Discv5.RISCV64.RegistersPresent.store done.entry done.run r),
    done.ram,k.tags,k.effects,k.counter,k.choice⟩
  intro r outside
  apply k.protectedRegisters
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

theorem stamp_segment (o : Origin c initial) (g : SessionGrants c initial)
    (atSlot : Located c initial s) (hit : selected i = some j) :
    let t := updated p c.base l i j s
    ∃ ev, Step c (.body 6) s ev t ∧ Arrived c initial t ∧
      Observed c initial (.body (sequenceTrace c.base (l.slot j).base ++
        stampTrace c.base (l.slot j).base l.scratch.base)) ev ∧
      t.regs.get? .PC = some (sitePC c.base 40) ∧ Live t l ∧ t.regs.get? .x19 = some (l.slot j).base ∧
      t.regs.get? .x5 = some ((i.sessions j).counter+1) ∧ Stamped l i j code (ramView p s) (ramView p t) := by
  have slot := atSlot.slot
  have cur := atSlot.cur
  rw [chosen,hit] at slot
  rw [lookupPC,hit] at cur
  have now := (atSlot.front.borrowed.inputs o.v o.input).2.2.2
  have count := atSlot.front.counter o.v o.input hit
  obtain ⟨read,write,seqMap,timeMap,mid⟩ := g.access atSlot.arrived.reach hit
  obtain ⟨run,pc,value,done⟩ := session_updates (code := code) o.v hit cur slot atSlot.live.work
    count now (atSlot.arrived.region o) read write seqMap timeMap mid
  obtain ⟨live,ptr⟩ := update_live (j := j) c.base p atSlot.live slot i
  have step := o.body (n := 6) run rfl
  have reach := atSlot.arrived.reach.extend (Chain.single step)
  have resident := atSlot.arrived.resident.advance (updated_platform p c.base l i j s)
    (done.preserves o.v o.sep (selected_bound hit))
    (fun ram => updated_ambient _ _ _ _ _ _ ram (selected_bound hit))
  exact ⟨_,step,⟨reach,resident⟩,.body rfl,pc,live,ptr,value,done⟩

theorem count_segment (o : Origin c initial) (g : SessionGrants c initial)
    (atSlot : Located c initial s) (hit : selected i = some j) :
    let u := updated p c.base l i j s
    ∃ t es, Chain (Step c) [.body 6,.body 4,.storeBE] s es t ∧
      Recorded c initial (countLabels c.base l j) es ∧
      Arrived c initial t ∧ Resumed l u t c.base 44 ∧ t.regs.get? .x19 = some (l.slot j).base ∧
      Stamped l i j code (ramView p s) (ramView p u) ∧
      ScratchOnly l (ramView p u) (ramView p t) 1216 4 ∧ CountBytes l i j (ramView p t) ∧
      Generator (ramView p t) l i (i.start+1) := by
  obtain ⟨_,update,arrived,logged,cur,live,ptr,value,wrote⟩ := stamp_segment o g atSlot hit
  obtain ⟨run,call,args⟩ := stage_count (arrived.region o) cur (o.align .storeBE) live value code
  have head := o.body (n := 4) run rfl
  have host := g.store (arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,trace,done,back,bytes,frame,protectedBytes⟩ :=
    execute_prefix (j := j) o.v o.sep o.a call args o.unique host
  let u := updated p c.base l i j s
  have step : Step c .storeBE (sendCount u c.base l.header.base ((i.sessions j).counter+1)) (.storeBE trace) t := by
    exact .storeBE entry done.run
  have fields := (prefix_fixed done).trans (sendCount_platform _ _ _ _)
  have path := Chain.next head (Chain.single step)
  have gen := wrote.session.generator o.v (selected_bound hit) atSlot.front.next
  exact ⟨t,_,.next update path,.cons logged (.cons (.body rfl) (.cons (.storeBE call args step) .nil)),
    ⟨arrived.reach.extend path,arrived.resident.advance fields protectedBytes
      (fun _ => (sendCount_ambient _ _ _ _).trans (prefix_ambient done))⟩,
    back,back.slot.trans ptr,wrote,frame,bytes,generator_preserved o.v gen frame.state⟩

end Discv5.SendMessage.RISCV64
