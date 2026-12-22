import ImportedProofs.Discv5SendMessage.ARM64DrawRun

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


structure FrontGrants (c : Context l i code) (initial : State) : Prop extends DrawGrants c initial where
  copy : ∀ {s child}, Reach c initial child →
    FieldCall s child l .copy initial.pc 23 code →
    CopyHost l code child
  lookup : ∀ {s child}, Reach c initial child →
    FieldCall s child l .find initial.pc 27 code →
    FindHost l code child

variable {c : Context l i code} {initial : State}

theorem copy_segment (o : Origin c initial) (g : FrontGrants c initial) :
    ∃ s t es, Chain (Step c) [.body 15,.body 4,.random,.body 4,.copy] initial es t ∧
      Recorded c initial (ivLabels initial.pc l initial ++ copyLabels initial.pc) es ∧
      Arrived c initial t ∧ Resumed l s t initial.pc 23 ∧ Front l i initial.mem t.mem := by
  obtain ⟨s,_,earlier,record,arrived,back,opened,iv⟩ := iv_segment o g.toDrawGrants
  obtain ⟨run,call,args⟩ := stage_source o.entry (arrived.cursor o back.pc back.running) back.live code
  have head := o.body (n := 4) run rfl
  have grant := g.copy (arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,events,done,ret,front,keep⟩ :=
    execute_copy o.v o.sep o.a o.input opened iv call args grant
  have step : Step c .copy _ (.copy events) t := .copy entry done.run
  have path := earlier.append (.next head (Chain.single step))
  have fields := (copy_fixed done).trans ((sendSource_platform _ _).trans arrived.resident.fields)
  exact ⟨s,t,_,path,record.append (.cons (.body rfl) (.cons (.copy call args step) .nil)),
    ⟨⟨_,_,path⟩,fields,keep,fun q hit => (done.perm q).trans (arrived.resident.perm q hit)⟩,ret,front⟩

theorem find_segment (o : Origin c initial) (g : FrontGrants c initial) :
    ∃ s t es, Chain (Step c) [.body 15,.body 4,.random,.body 4,.copy,.body 4,.find] initial es t ∧
      Recorded c initial (ivLabels initial.pc l initial ++ copyLabels initial.pc ++ findLabels initial.pc) es ∧
      Arrived c initial t ∧ Resumed l s t initial.pc 27 ∧
      t.readReg64 .x0 = chosen l i ∧ Front l i initial.mem t.mem := by
  obtain ⟨_,s,_,earlier,record,arrived,back,front⟩ := copy_segment o g
  obtain ⟨run,call,args⟩ := stage_find o.entry (arrived.cursor o back.pc back.running) back.live code
  have head := o.body (n := 4) run rfl
  have grant := g.lookup (arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,events,done,_,_,fixed,ret,value,after,keep⟩ :=
    execute_find o.v o.sep o.a o.input front call args grant
  have step : Step c .find _ (.find events) t := .find entry done
  have path := earlier.append (.next head (Chain.single step))
  have fields := fixed.trans (sendFind_platform _ _)
  refine ⟨s,t,_,path,record.append (.cons (.body rfl) (.cons (.find call args front step) .nil)),
    ⟨⟨_,_,path⟩,arrived.resident.advance fields keep ?_⟩,ret,value,after⟩
  intro q hit
  have frame := (_root_.ARM64.discv5_session_find.equal.memorySafety _ _ _ entry done).2.1
  have away := fun z => (o.sep.text q hit).1 ((Layout.frame_stack o.v).2 q
    (find_stack o.v o.a call.sp q z))
  unfold Memory.perm
  rw [frame q away]
  rfl

structure Located (c : Context l i code) (initial s : State) : Prop where
  arrived : Arrived c initial s
  cur : Cursor initial (lookupPC i) s
  live : Live s l
  slot : s.readReg64 (.gpr 21#5) = chosen l i
  front : Front l i initial.mem s.mem

theorem start_segment (o : Origin c initial) (g : FrontGrants c initial) :
    ∃ t es, Chain (Step c) (startBlocks l.isa) initial es t ∧
      Recorded c initial (frontLabels initial.pc l initial) es ∧ Located c initial t := by
  obtain ⟨_,s,_,earlier,record,arrived,back,value,front⟩ := find_segment o g
  have loaded := arrived.resident.loaded o.entry o.image (o.exec s arrived.reach)
  obtain ⟨run,cur,live,slot,after⟩ := select_slot o.entry loaded o.v back value front
  have step := o.body (n := 2) run rfl
  have path := earlier.append (Chain.single step)
  rw [o.a]
  exact ⟨_,_,path,record.append (.cons (.body rfl) .nil),
    ⟨⟨_,_,path⟩,arrived.resident.unchanged (selectSlot_platform _ _) rfl⟩,
    cur,live,slot,after⟩

end Discv5.SendMessage.ARM64
