import ImportedProofs.Discv5SendMessage.ARM64Select
import ImportedProofs.Discv5SendMessage.SendScope

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.SendPacket.ARM64

theorem queue_stack (v : l.Valid i) (a : l.isa = .arm64)
    (ptr : s.sp = l.childSP) :
    ∀ q, LocalWrite s q → l.frame.stack.Contains q ∧ ¬(Crypto.Baseline.Region.mk l.childSP 8).Contains q := by
  have fit : 96+96 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  intro q h
  unfold LocalWrite actionStack SendPacket.ARM64.stack at h
  rw [ptr] at h
  exact send_stack v fit h

structure QueueShape (s : State) (l : Layout) : Prop where
  work : s.readReg64 .x0 = l.scratch.base
  ep : s.readReg64 .x1 = l.endpoint.base
  validEP : (endpoint s).Valid
  validWord : (SendPacket.ARM64.headerLoan s).Valid
  validPayload : (input s).Valid
  target : ∀ q, (endpoint s).Contains q → inputByte l q
  header : ∀ q, (SendPacket.ARM64.headerLoan s).Contains q → inputByte l q
  payload : ∀ q, (input s).Contains q → inputByte l q
  slot : ∀ q, (Action.ARM64.scratchLoan s).Contains q → inputByte l q
  buffer : Action.ARM64.loan s = ⟨l.actions.base,l.actions.bytes⟩

theorem queue_shape (v : l.Valid i) (args : SendArgs s l)
    (ok : PacketReady s.mem l i) (q : QueueArgs s l i) : QueueShape s l := by
  obtain ⟨r0,r1⟩ := args
  have work : s.readReg64 .x0 = l.scratch.base := r0
  have ep : s.readReg64 .x1 = l.endpoint.base := r1
  obtain ⟨_,slot,_,hdr,body⟩ := send_bounds v ok
  have extent := (lookup_areas v).2.2.2.2.2.2
  have target : endpoint s = ⟨l.endpoint.base,l.endpoint.bytes⟩ := by
    unfold endpoint
    rw [ep,extent]
  have packet : byteList s = l.output.base := by
    unfold byteList scratch
    rw [work]
    rfl
  have head : SendPacket.ARM64.headerLoan s = ⟨l.output.base+16#64,8⟩ := by
    unfold SendPacket.ARM64.headerLoan lengthField
    rw [packet]
  have bytes : input s = ⟨l.output.base+24#64,(wire i (material i)).size⟩ := by
    unfold input
    rw [packet,q.packet]
  have action : Action.ARM64.scratchLoan s = ⟨l.scratch.base+16#64,8⟩ := by
    unfold Action.ARM64.scratchLoan Action.ARM64.scratchField
    rw [work]
  refine ⟨work,ep,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [target]
    exact (Layout.endpoint_read v).well.1
  · rw [head]
    exact hdr.1
  · rw [bytes]
    exact body.1
  · rw [target]
    exact fun _ h => endpoint_input v h
  · rw [head]
    exact fun q h => .inr (hdr.2 q h)
  · rw [bytes]
    exact fun q h => .inr (body.2 q h)
  · rw [action]
    exact fun q h => .inr (slot.2 q h)
  · unfold Action.ARM64.loan
    rw [q.buffer,q.capacity,v.queue]

end Discv5.SendMessage.ARM64
