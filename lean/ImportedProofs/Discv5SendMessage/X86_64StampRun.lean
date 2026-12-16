import ImportedProofs.Discv5SendMessage.X86_64FrontRun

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

structure SessionGrants (c : Context l i code) (initial : Cpu) : Prop where
  store : ∀ {s child}, Reach c initial child →
    FieldCall s child l .storeBE initial.rip 37 code →
    PrefixHost code (childPC initial.rip .storeBE) child

variable {c : Context l i code} {initial : Cpu}

theorem stamp_segment (o : Origin c initial) (_g : SessionGrants c initial)
    (atSlot : Located c initial s) (hit : selected i = some j) :
    let t := updated initial.rip l i j s
    ∃ ev, Step c (.body 6) s ev t ∧ Arrived c initial t ∧
      Observed c initial (.body (sequenceTrace initial.rip (l.slot j).base ++
        stampTrace initial.rip (l.slot j).base l.scratch.base)) ev ∧
      Cursor initial 34 t ∧ Live t l ∧ t.regs.r12 = (l.slot j).base ∧
      t.regs.rsi = ((i.sessions j).counter+1) ∧ Stamped l i j code (byteView s.mem) (byteView t.mem) := by
  have slot := atSlot.slot
  have cur := atSlot.cur
  rw [chosen,hit] at slot
  rw [lookupPC,hit] at cur
  have now := (atSlot.front.borrowed.inputs o.v o.input).2.2.2
  have count := atSlot.front.counter o.v o.input hit
  obtain ⟨run,pc,value,done⟩ := session_updates (code := code) o.v hit o.entry cur slot atSlot.live.work
    count now (fun a inside h => o.sep a (o.image a h) (.inr (.inl inside)))
  obtain ⟨live,ptr⟩ := update_live (j := j) initial.rip atSlot.live slot i
  have step := o.body (n := 6) run rfl
  have reach := atSlot.arrived.reach.extend (Chain.single step)
  have resident := atSlot.arrived.resident.advance (updated_platform initial.rip l i j s)
    (done.preserves o.v o.sep (selected_bound hit))
  exact ⟨_,step,⟨reach,resident⟩,.body rfl,pc,live,ptr,value,done⟩

theorem count_segment (o : Origin c initial) (g : SessionGrants c initial)
    (atSlot : Located c initial s) (hit : selected i = some j) :
    let u := updated initial.rip l i j s
    ∃ t es, Chain (Step c) [.body 6,.body 3,.storeBE] s es t ∧
      Recorded c initial (countLabels initial.rip l j) es ∧
      Arrived c initial t ∧ Resumed l u t initial.rip 37 ∧ t.regs.r12 = (l.slot j).base ∧
      Stamped l i j code (byteView s.mem) (byteView u.mem) ∧
      ScratchOnly l (byteView u.mem) (byteView t.mem) 1216 4 ∧ CountBytes l i j (byteView t.mem) ∧
      Generator (byteView t.mem) l i (i.start+1) := by
  obtain ⟨_,update,arrived,logged,cur,live,ptr,value,wrote⟩ := stamp_segment o g atSlot hit
  obtain ⟨run,call,args⟩ := stage_count o.entry cur o.v o.a (o.canonical .storeBE) live value code
  have head := o.body (n := 3) run rfl
  have host := g.store (arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,trace,done,back,bytes,frame,protectedBytes⟩ :=
    execute_prefix (j := j) o.v o.sep o.a call args host
  let u := updated initial.rip l i j s
  have step : Step c .storeBE (sendCount initial.rip u) (.storeBE trace) t := by
    apply Step.storeBE <;> rw [o.base]
    · exact entry
    · exact done.run
  have fields := (prefix_fixed done).trans (sendCount_platform _ _)
  have path := Chain.next head (Chain.single step)
  have gen := wrote.session.generator o.v (selected_bound hit) atSlot.front.next
  exact ⟨t,_,.next update path,.cons logged (.cons (.body (congrArg (countTrace initial.rip) live.sp.symm)) (.cons (.storeBE call args step) .nil)),
    ⟨arrived.reach.extend path,arrived.resident.advance fields protectedBytes⟩,
    back,back.slot.trans ptr,wrote,frame,bytes,generator_preserved o.v gen frame.state⟩

end Discv5.SendMessage.X86_64
