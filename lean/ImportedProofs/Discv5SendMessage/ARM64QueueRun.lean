import ImportedProofs.Discv5SendMessage.ARM64EncoderRun

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


structure QueueGrants (c : Context l i code) (initial : State) : Prop where
  host : ∀ {s child}, Reach c initial child →
    FieldCall s child l .send initial.pc 85 code →
    QueueHost l code child

structure AtReturn (c : Context l i code) (initial s : State) : Prop where
  arrived : Arrived c initial s
  cur : Cursor initial 85 s
  live : Live s l
  result : Functional l i initial.mem s.mem

variable {c : Context l i code} {initial : State}

theorem queued (o : Origin c initial) (g : QueueGrants c initial) (h : Checked c initial s 0) :
    ∃ t es, Chain (Step c) [.body 3,.send] s es t ∧
      Recorded c initial (sendLabels initial.pc) es ∧ AtReturn c initial t := by
  obtain ⟨m,input,encoded⟩ := h.result
  obtain ⟨run,call,args⟩ := stage_send o.entry h.cur h.live code
  have head := o.body (n := 3) run rfl
  have grant := g.host (h.arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,trace,done,_,back,result,kept,sent⟩ :=
    execute_queue o.v o.sep o.a o.udp input encoded call args grant
  have step : Step c .send _ (.send trace) t := .send entry done
  have path := Chain.next head (Chain.single step)
  have fixed := (queue_fixed entry done).trans (sendSend_platform _ _)
  have permissions (q : Address) (hit : code q) : t.mem.perm q = s.mem.perm q := by
    have after := encoded.extend o.v (call_stack o.v o.sep call.memory).1
    have ok := after.ready rfl
    have shape := queue_args o.v o.udp after.queue ok args.1 args.2
    have away := fun z => (o.sep.text q hit).1 ((Layout.frame_stack o.v).2 q
      (queue_stack o.v o.a call.sp q z).1)
    unfold Memory.perm
    rw [queue_cell o.v shape ok sent q away (fun z => o.sep q hit (.inr (.inr (.inr z))))]
    rfl
  have arrived : Arrived c initial t :=
    ⟨h.arrived.reach.extend path,h.arrived.resident.advance fixed kept permissions⟩
  exact ⟨t,_,path,.cons (.body rfl) (.cons (.send call args encoded step) .nil),
    arrived,arrived.cursor o back.pc back.running,back.live,result⟩

theorem queue_segment {status : Address} (o : Origin c initial) (g : QueueGrants c initial)
    (h : Checked c initial s status) :
    ∃ t es, Chain (Step c) (queueBlocks i) s es t ∧
      Recorded c initial (queueLabels initial.pc i) es ∧ AtReturn c initial t := by
  obtain ⟨_,input,encoded⟩ := h.result
  have branch := encoded.branch
  unfold queueBlocks queueLabels
  split
  next fit =>
    rw [if_pos fit] at branch
    subst status
    exact queued o g h
  next tooLarge =>
    rw [if_neg tooLarge] at branch
    subst status
    exact ⟨s,[],.done s,.nil,h.arrived,h.cur,h.live,encode_failed o.v input encoded (by decide)⟩

theorem before_return (o : Origin c initial) (material : MaterialGrants c initial)
    (encoder : EncoderGrants c initial) (queue : QueueGrants c initial) :
    ∃ t es, Chain (Step c) (startBlocks l.isa ++ materialBlocks l.isa i ++
      encoderBlocks l.isa ++ queueBlocks i) initial es t ∧
      Recorded c initial (frontLabels initial.pc l initial ++ branchLabels initial.pc l (selected i) ++
        encodeLabels initial.pc l ++ queueLabels initial.pc i) es ∧ AtReturn c initial t := by
  obtain ⟨_,_,first,left,h⟩ := material_segment o material
  obtain ⟨_,_,_,second,middle,ok⟩ := encoder_segment o encoder h
  obtain ⟨_,_,last,right,ready⟩ := queue_segment o queue ok
  exact ⟨_,_,(first.append second).append last,(left.append middle).append right,ready⟩

end Discv5.SendMessage.ARM64
