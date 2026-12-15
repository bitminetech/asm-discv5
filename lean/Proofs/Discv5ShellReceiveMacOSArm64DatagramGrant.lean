import Proofs.Discv5ShellReceiveMacOSArm64PollChanges

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity senderCapacity)
open Now (childState savedBase stackBase afterSaves)

structure Buffers (s : State) (process : ProcessView) (req : ReceiveRequest) : Prop where
  fd : UInt32.ofBitVec ((s.mem.read64 (s.readReg64 .x0)).truncate 32) =
    req.socket.descriptor.toUInt32
  size : req.capacity = packetCapacity
  addressSize : req.addressCapacity = senderCapacity
  context : ∀ i < 8, ¬mutableByte s process (s.readReg64 .x0 + BitVec.ofNat 64 i)
  output : s.mem.canWrite (s.readReg64 .x2) eventCapacity = true
  room : (s.readReg64 .x2).toNat + eventCapacity < 2^64
  space : WritableSpan s.pc (s.readReg64 .x2) eventCapacity
  code : ∀ a, Within s.pc (4 * Linked.words.length) a → ¬Within (s.readReg64 .x2) eventCapacity a
  apart : ∀ a, Within (savedBase s) 272 a → ¬Within (s.readReg64 .x2) eventCapacity a

variable {s t : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest}

theorem Buffers.payload (b : Buffers s process req) : PayloadApart (savedBase s) (s.readReg64 .x2) := by
  intro i hi
  dsimp only
  have free : ¬Within (savedBase s) 272 (s.readReg64 .x2 + BitVec.ofNat 64 (56+i)) := fun w => b.apart _ w ⟨56+i,by unfold packetCapacity at hi; unfold eventCapacity; omega,rfl⟩
  constructor
  · intro j hj eq
    apply free
    rw [← eq, BitVec.add_assoc]
    exact ⟨64+j,by unfold senderCapacity at hj; omega,by rw [BitVec.ofNat_add]; rfl⟩
  · intro j hj eq
    apply free
    rw [← eq, BitVec.add_assoc]
    exact ⟨192+j,by omega,by rw [BitVec.ofNat_add]; rfl⟩

theorem Buffers.separate (b : Buffers s process req) : SavedSeparate (savedBase s) (s.readReg64 .x2) := by
  rintro i j hj ⟨k,hk,eq⟩
  apply b.apart (savedBase s + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨8*i.val+j,by have := i.isLt; omega,rfl⟩
  · rw [eq, BitVec.add_assoc]
    exact ⟨16+k,by unfold eventCapacity; omega,by rw [BitVec.ofNat_add]; rfl⟩

theorem datagram_grant {allowed : Address → Prop} (e : WaitLoans s api exports process) (b : Buffers s process req)
    (f : ReadyFrameFor s t exports process allowed)
    (fixed : ∀ i < 8, ¬allowed (s.readReg64 .x0 + BitVec.ofNat 64 i)) :
    DatagramEntry s.pc (s.readReg64 .lr) t exports process req := by
  have fd : t.mem.read64 (s.readReg64 .x0) = s.mem.read64 (s.readReg64 .x0) := by
    apply same_word
    exact fun i hi => f.memory.cells _ (fixed i hi)
  refine ⟨⟨f.exit,f.aligned,?_,?_,?_,?_,?_,?_,e.err⟩,⟨?_,?_,?_,?_,f.aligned⟩,
    ?_,⟨?_,?_⟩,f.active,f.pc,e.slide,?_,b.size,b.addressSize⟩
  · rw [f.stack,f.memory.writable]
    exact Discv5.Action.ARM64.slice_write _ _ 272 192 4 e.frame (by decide)
  · rw [f.context]; exact f.memory.readable _ _ e.socket
  · rw [f.stack,f.context]
    intro i hi j hj eq
    apply b.context j hj
    rw [eq]
    exact (stack_allowed s process).part 192 4 (by decide) i hi
  · rw [f.event]; exact b.space.subspan 56 packetCapacity (by decide)
  · rw [f.stack]; exact e.space.subspan 64 senderCapacity (by decide)
  · rw [f.stack]; exact e.space.subspan 192 4 (by decide)
  · rw [f.event]; exact b.code
  · rw [f.event,f.memory.writable]; exact b.output
  · rw [f.event]; exact b.room
  · rw [f.stack,f.event]; exact b.separate
  · rw [f.stack,f.event]; exact b.payload
  · rw [f.stack,f.event]
    intro j hj i hi eq
    exact b.apart _ ⟨j,by omega,rfl⟩ ⟨i,hi,eq.symm⟩
  · rw [f.stack]; exact e.errSaved
  · rw [receiveFD,f.context,fd]; exact b.fd

end Discv5.ShellReceive.MacOS.ARM64
