import ImportedProofs.Discv5SendMessage.RISCV64EncoderRun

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


structure QueueGrants (c : Context p l i code) (initial : Machine) : Prop where
  host : ∀ {s child}, Reach c initial child →
    FieldCall p s child l .send c.base 97 code →
    QueueHost l code p (childPC c.base .send) child

structure AtReturn (c : Context p l i code) (initial s : Machine) : Prop where
  arrived : Arrived c initial s
  cur : s.regs.get? .PC = some (sitePC c.base 97)
  live : Live s l
  result : Functional l i (ramView p initial) (ramView p s)

variable {c : Context p l i code} {initial : Machine}

theorem queued_ambient {t : Machine} {base actual trace}
    (entry : SendPacket.RISCV64.Entry p actual s base)
    (done : SendPacket.RISCV64.Completed base s t trace) :
    PacketEncode.RISCV64.Ambient p s t := by
  have frame := (SendPacket.RISCV64.execution_facts _root_.RISCV64.discv5_action.equal
    _root_.RISCV64.discv5_copy.equal entry done).1.frame
  have k := frame.stable.1
  refine ⟨?_,k.registers _ rfl,k.registers _ rfl,populated_slots frame.present,
    frame.stable.2,k.tags,k.effects,k.cycles,k.choices⟩
  intro r outside
  apply k.registers
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

theorem queued (o : Origin c initial) (g : QueueGrants c initial) (h : Checked c initial s 0) :
    ∃ t es, Chain (Step c) [.body 3,.send] s es t ∧
      Recorded c initial (sendLabels c.base) es ∧ AtReturn c initial t := by
  obtain ⟨m,input,encoded⟩ := h.result
  obtain ⟨run,call,args⟩ := stage_send (h.arrived.region o) h.cur (o.align .send) h.live code
  have head := o.body (n := 3) run rfl
  have grant := g.host (h.arrived.reach.extend (Chain.single head)) call
  obtain ⟨entry,t,trace,done,_,back,result,kept,_⟩ :=
    execute_queue o.v o.sep o.a o.udp input encoded call args grant
  have step : Step c .send _ (.send trace) t := .send entry done
  have path := Chain.next head (Chain.single step)
  have fixed := (queue_fixed entry done).trans (sendSend_platform _ _ _ _)
  have arrived : Arrived c initial t :=
    ⟨h.arrived.reach.extend path,h.arrived.resident.advance fixed kept
      (fun _ => (sendSend_ambient _ _ _ _).trans (queued_ambient entry done))⟩
  exact ⟨t,_,path,.cons (.body rfl) (.cons (.send call args encoded step) .nil),
    arrived,back.pc,back.live,result⟩

theorem queue_segment {status : Address} (o : Origin c initial) (g : QueueGrants c initial)
    (h : Checked c initial s status) :
    ∃ t es, Chain (Step c) (queueBlocks i) s es t ∧
      Recorded c initial (queueLabels c.base i) es ∧ AtReturn c initial t := by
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
      Recorded c initial (frontLabels c.base l initial ++ branchLabels c.base l (selected i) ++
        encodeLabels c.base l ++ queueLabels c.base i) es ∧ AtReturn c initial t := by
  obtain ⟨_,_,first,left,h⟩ := material_segment o material
  obtain ⟨_,_,_,second,middle,ok⟩ := encoder_segment o encoder h
  obtain ⟨_,_,last,right,ready⟩ := queue_segment o queue ok
  exact ⟨_,_,(first.append second).append last,(left.append middle).append right,ready⟩

end Discv5.SendMessage.RISCV64
