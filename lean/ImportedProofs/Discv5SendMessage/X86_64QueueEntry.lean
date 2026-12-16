import ImportedProofs.Discv5SendMessage.X86_64QueueHost

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.SendPacket.X86_64
variable {base : Address} {prior : Cpu}

theorem queue_entry {g} (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .x86_64)
    (call : FieldCall prior s l .send base 79 code)
    (args : SendArgs s l) (ok : PacketReady (byteView s.mem) l i)
    (q : QueueArgs s l i)
    (df : prior.flags.df = false) (host : QueueHost l code g s) :
    SendPacket.X86_64.Entry g i.capacity s := by
  have shape := queue_shape v args ok q
  have ptr : s.regs.rsp = l.childSP := call.sp
  have sub := queue_stack v a ptr
  have stack (b) (h : LocalWrite s b) := (Layout.frame_stack v).2 b (sub b h).1
  have act (b) (h : (Action.X86_64.loan s).Contains b) : l.actions.Contains b := by
    rw [shape.buffer] at h
    exact h
  have fits : 128 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have lower : 128 ≤ (s.regs.rsp).toNat := by rw [ptr]; exact child_lower v fits
  have align : (s.regs.rsp).toNat % 16 = 8 := by
    rw [ptr,child_alignment v,Layout.linkBytes,a]
    rfl
  have room := (send_bounds v ok).1
  have size : l.scratch.base.toNat + 24 ≤ 2^64 := by omega
  have cap : (Region.mk (Action.X86_64.buffer s) i.capacity).Valid := by
    rw [q.buffer,← v.queue]
    exact v.actions.1
  have used : Action.bufferHeader + Action.X86_64.used s ≤ i.capacity := by
    rw [q.used]
    exact v.capacity
  have aligned : Action.X86_64.used s % 8 = 0 := by rw [q.used]; exact v.aligned.2
  have limit : packetLength s ≤ 1280 := by rw [q.packet]; exact ok.limit
  obtain ⟨away,free⟩ := queue_apart v a sep ptr shape host
  have ret := (return_area (s := s) v a ptr).1
  refine ⟨call.running,call.forward.trans df,host.image,host.actionImage,host.zeroImage,host.copyImage,
    host.codeValid,host.codeBelow,lower,align,host.resumedSPCanonical,host.returnCanonical,host.returnExec,
    ?_,host.codeGrant,?_,?_,?_,limit,?_,cap,q.capacity,used,aligned,?_,away,free⟩
  · intro r h
    have clear := sep _ host.resume
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|rfl|text
    · exact fun w => clear (.inl (stack _ (.inl w)))
    · exact fun w => clear (.inl (stack _ (.inr w)))
    · exact fun w => clear (.inr (.inr (.inr (act _ w))))
    · exact host.returnOutside r text
  · intro b h
    have st := stack b h
    have grant := host.read b (.inl st)
    exact ⟨grant.1,host.write b (.inl st),grant.2⟩
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact shape.validEP
    · exact shape.validWord
    · exact shape.validPayload
    · exact ret.1
  · intro r h b inside
    apply host.read
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact (shape.target b inside).private
    · exact (shape.header b inside).private
    · exact (shape.payload b inside).private
    · exact .inl (ret.2 b inside)
    · exact (shape.slot b inside).private
  · rw [shape.work]
    exact size
  · intro b h
    have seen := host.read b (.inr (.inr (.inr (act b h))))
    exact ⟨seen.1,host.write b (.inr (act b h)),seen.2⟩

end Discv5.SendMessage.X86_64
