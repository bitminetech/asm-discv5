import ImportedProofs.Discv5SendMessage.RISCV64Select
import ImportedProofs.Discv5SendMessage.SendScope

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

open Discv5.SendPacket.RISCV64

theorem queue_stack (v : l.Valid i) (a : l.isa = .riscv64)
    (ptr : stackPointer s = l.childSP) :
    ∀ q, PrivateStack s q → l.frame.stack.Contains q ∧ ¬(Crypto.Baseline.Region.mk l.childSP 8).Contains q := by
  have fit : 112+112 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  intro q h
  unfold PrivateStack nestedStack SendPacket.RISCV64.stack at h
  dsimp only at h
  rw [ptr,BitVec.sub_sub] at h
  exact send_stack v fit h

structure QueueShape (p : Placement) (s : Machine) (l : Layout) : Prop where
  work : Action.RISCV64.argScratch s = l.scratch.base
  ep : targetPointer s = l.endpoint.base
  validEP : (targetRegion s).Valid
  validWord : (SendPacket.RISCV64.headerLoan s).Valid
  validPayload : (recordLoan p s).Valid
  target : ∀ q, (targetRegion s).Contains q → inputByte l q
  header : ∀ q, (SendPacket.RISCV64.headerLoan s).Contains q → inputByte l q
  payload : ∀ q, (recordLoan p s).Contains q → inputByte l q
  slot : ∀ q, (Action.RISCV64.scratchLoan s).Contains q → inputByte l q
  buffer : Action.RISCV64.bufferLoan p s = ⟨l.actions.base,l.actions.bytes⟩

theorem queue_shape (v : l.Valid i) (args : SendArgs s l)
    (ok : PacketReady (ramView p s) l i) (q : QueueArgs s p l i) : QueueShape p s l := by
  obtain ⟨r0,r1⟩ := args
  have work : Action.RISCV64.argScratch s = l.scratch.base := by unfold Action.RISCV64.argScratch; rw [r0]; rfl
  have ep : targetPointer s = l.endpoint.base := by unfold targetPointer; rw [r1]; rfl
  obtain ⟨_,slot,_,hdr,body⟩ := send_bounds v ok
  have extent := (lookup_areas v).2.2.2.2.2.2
  have target : targetRegion s = ⟨l.endpoint.base,l.endpoint.bytes⟩ := by
    unfold targetRegion
    rw [ep,extent]
  have packet : byteList s = l.output.base := by
    unfold byteList
    rw [work]
    rfl
  have head : SendPacket.RISCV64.headerLoan s = ⟨l.output.base+16#64,8⟩ := by
    unfold SendPacket.RISCV64.headerLoan lengthField
    rw [packet]
  have bytes : recordLoan p s = ⟨l.output.base+24#64,(wire i (material i)).size⟩ := by
    unfold recordLoan
    rw [packet,q.packet]
  have action : Action.RISCV64.scratchLoan s = ⟨l.scratch.base+16#64,8⟩ := by
    unfold Action.RISCV64.scratchLoan Action.RISCV64.scratchField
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
  · unfold Action.RISCV64.bufferLoan
    rw [q.buffer,q.capacity,v.queue]

end Discv5.SendMessage.RISCV64
