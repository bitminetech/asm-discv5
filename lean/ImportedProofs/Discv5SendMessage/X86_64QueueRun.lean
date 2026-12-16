import ImportedProofs.Discv5SendMessage.X86_64EncoderRun

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


structure QueueGrants (c : Context l i code) (initial : Cpu) : Prop where
  host : ∀ {s child}, Reach c initial child →
    FieldCall s child l .send initial.rip 79 code →
    QueueHost l code c.bind.send child

structure AtReturn (c : Context l i code) (initial s : Cpu) : Prop where
  arrived : Arrived c initial s
  cur : Cursor initial 79 s
  live : Live s l
  result : Functional l i (byteView initial.mem) (byteView s.mem)

variable {c : Context l i code} {initial : Cpu}

theorem queued (o : Origin c initial) (g : QueueGrants c initial) (h : Checked c initial s 0) :
    ∃ t es, Chain (Step c) [.body 3,.send] s es t ∧
      Recorded c initial (sendLabels initial.rip l) es ∧ AtReturn c initial t := by
  obtain ⟨m,input,encoded⟩ := h.result
  obtain ⟨run,call,args⟩ := stage_send o.entry h.cur o.v o.a (o.canonical .send) h.live code
  have head := o.body (n := 3) run rfl
  have grant := g.host (h.arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,trace,done,_,back,result,kept,_⟩ :=
    execute_queue o.v o.sep o.a o.udp input encoded call args (direction h.arrived.resident.fields o.df) grant
  have step : Step c .send _ (.send trace) t := .send entry done
  have path := Chain.next head (Chain.single step)
  have fixed := (queue_fixed entry done).trans (sendSend_platform _ _)
  have arrived : Arrived c initial t :=
    ⟨h.arrived.reach.extend path,h.arrived.resident.advance fixed kept⟩
  exact ⟨t,_,path,.cons (.body (congrArg (sendTrace initial.rip) h.live.sp.symm)) (.cons (.send call args encoded step) .nil),
    arrived,arrived.cursor o back.pc back.running,back.live,result⟩

theorem queue_segment {status : Address} (o : Origin c initial) (g : QueueGrants c initial)
    (h : Checked c initial s status) :
    ∃ t es, Chain (Step c) (queueBlocks i) s es t ∧
      Recorded c initial (queueLabels initial.rip l i) es ∧ AtReturn c initial t := by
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
      Recorded c initial (frontLabels initial.rip l initial ++ branchLabels initial.rip l (selected i) ++
        encodeLabels initial.rip l ++ queueLabels initial.rip l i) es ∧ AtReturn c initial t := by
  obtain ⟨_,_,first,left,h⟩ := material_segment o material
  obtain ⟨_,_,_,second,middle,ok⟩ := encoder_segment o encoder h
  obtain ⟨_,_,last,right,ready⟩ := queue_segment o queue ok
  exact ⟨_,_,(first.append second).append last,(left.append middle).append right,ready⟩

end Discv5.SendMessage.X86_64
