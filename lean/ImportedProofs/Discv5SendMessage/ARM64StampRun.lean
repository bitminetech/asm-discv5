import ImportedProofs.Discv5SendMessage.ARM64FrontRun

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.ARM64 (pushed stack Access)

structure SessionGrants (c : Context l i code) (initial : State) : Prop where
  access : ∀ {s j}, Reach c initial s → selected i = some j →
    s.mem.canRead ((l.slot j).base+104) 8 = true ∧ s.mem.canRead (l.scratch.base+24) 8 = true ∧
    s.mem.canWrite ((l.slot j).base+104) 8 = true ∧ s.mem.canWrite ((l.slot j).base+64) 8 = true
  store : ∀ {s child}, Reach c initial child →
    FieldCall s child l .storeBE initial.pc 39 code →
    PrefixHost l code (childPC initial.pc .storeBE) child

variable {c : Context l i code} {initial : State}

theorem stamp_segment (o : Origin c initial) (g : SessionGrants c initial)
    (atSlot : Located c initial s) (hit : selected i = some j) :
    let t := updated initial.pc l i j s
    ∃ ev, Step c (.body 6) s ev t ∧ Arrived c initial t ∧
      Observed c initial (.body (sequenceTrace initial.pc (l.slot j).base ++
        stampTrace initial.pc (l.slot j).base l.scratch.base)) ev ∧
      Cursor initial 35 t ∧ Live t l ∧ t.readReg64 (.gpr 21) = (l.slot j).base ∧
      t.readReg64 (.gpr 9) = ((i.sessions j).counter+1) ∧ Stamped l i j code s.mem t.mem := by
  have slot := atSlot.slot
  have cur := atSlot.cur
  rw [chosen,hit] at slot
  rw [lookupPC,hit] at cur
  have now := (atSlot.front.borrowed.inputs o.v o.input).2.2.2
  have count := atSlot.front.counter o.v o.input hit
  obtain ⟨read,clock,write,stamp⟩ := g.access atSlot.arrived.reach hit
  obtain ⟨run,pc,value,done⟩ := session_updates (code := code) o.v hit o.entry cur slot atSlot.live.work
    count now read clock write stamp
    (fun a inside h => o.sep a (o.image a h) (.inr (.inl inside)))
  obtain ⟨live,ptr⟩ := update_live (j := j) initial.pc atSlot.live slot i
  have step := o.body (n := 6) run rfl
  have reach := atSlot.arrived.reach.extend (Chain.single step)
  have resident := atSlot.arrived.resident.advance (updated_platform initial.pc l i j s)
    (done.preserves o.v o.sep (selected_bound hit))
    (by intro q _; simp only [updated,stampUpdate,sequenceUpdate,put_perm,update_perm])
  exact ⟨_,step,⟨reach,resident⟩,.body rfl,pc,live,ptr,value,done⟩

theorem count_segment (o : Origin c initial) (g : SessionGrants c initial)
    (atSlot : Located c initial s) (hit : selected i = some j) :
    let u := updated initial.pc l i j s
    ∃ t es, Chain (Step c) [.body 6,.body 4,.storeBE] s es t ∧
      Recorded c initial (countLabels initial.pc l j) es ∧
      Arrived c initial t ∧ Resumed l u t initial.pc 39 ∧ t.readReg64 (.gpr 21) = (l.slot j).base ∧
      Stamped l i j code s.mem u.mem ∧
      ScratchOnly l u.mem t.mem 1216 4 ∧ CountBytes l i j t.mem ∧
      Generator t.mem l i (i.start+1) := by
  obtain ⟨_,update,arrived,logged,cur,live,ptr,value,wrote⟩ := stamp_segment o g atSlot hit
  obtain ⟨run,call,args⟩ := stage_count o.entry cur live value code
  have head := o.body (n := 4) run rfl
  have host := g.store (arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,trace,done,back,bytes,frame,protectedBytes⟩ :=
    execute_prefix (j := j) o.v o.sep o.a call args host
  let u := updated initial.pc l i j s
  have step : Step c .storeBE (sendCount initial.pc u) (.storeBE trace) t := by
    apply Step.storeBE <;> rw [o.base]
    · exact entry
    · exact done.run
  have fields := (prefix_fixed done).trans (sendCount_platform _ _)
  have path := Chain.next head (Chain.single step)
  have gen := wrote.session.generator o.v (selected_bound hit) atSlot.front.next
  exact ⟨t,_,.next update path,.cons logged (.cons (.body rfl) (.cons (.storeBE call args step) .nil)),
    ⟨arrived.reach.extend path,arrived.resident.advance fields protectedBytes (fun q _ => done.perm q)⟩,
    back,back.slot.trans ptr,wrote,frame,bytes,generator_preserved o.v gen frame.state⟩

end Discv5.SendMessage.ARM64
