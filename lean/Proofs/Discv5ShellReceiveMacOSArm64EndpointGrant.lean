import Proofs.Discv5ShellReceiveMacOSArm64DatagramGrant

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity senderCapacity)
open Now (childState savedBase stackBase afterSaves)

open Discv5.ShellEndpoint.ARM64 (ImageLoaded)

structure EndpointLayout (s : State) (process : ProcessView) : Prop where
  image : ImageLoaded .macos (LocalCall.endpoint.target s.pc) s.mem
  code : Region.Valid ⟨LocalCall.endpoint.target s.pc, 136⟩
  source : Region.Valid ⟨savedBase s + 64, 24⟩
  dest : Region.Valid ⟨s.readReg64 .x2 + 16, 32⟩
  readable : s.mem.canRead (savedBase s + 64) 24 = true
  stable : ∀ a, Within (LocalCall.endpoint.target s.pc) 136 a → ¬mutableByte s process a
  link : ¬Within (LocalCall.endpoint.target s.pc) 136 (LocalCall.endpoint.link s.pc)
  alignment : (LocalCall.endpoint.link s.pc).toNat % 4 = 0
  execute : s.mem.canExec (LocalCall.endpoint.link s.pc) 4 = true
  stack : (savedBase s).toNat % 16 = 0

variable {s t : State} {exports : String → Address} {process : ProcessView} {req : ReceiveRequest}

theorem endpoint_grant {allowed : Address → Prop} (e : EndpointLayout s process) (b : Buffers s process req)
    (stable : ∀ a, Within (LocalCall.endpoint.target s.pc) 136 a → ¬allowed a)
    (writes : Changes allowed s.mem t.mem)
    (sp : t.sp = savedBase s) (event : t.readReg64 (.gpr 21) = s.readReg64 .x2) :
    SenderLoans s.pc t := by
  have sub (a : Address) (h : Within (s.readReg64 .x2 + 16) 32 a) :
      Within (s.readReg64 .x2) eventCapacity a := by
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨16+i,by unfold eventCapacity; omega,by rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl⟩
  refine ⟨?_,e.code,?_,?_,?_,?_,?_,?_,e.link,e.alignment,?_,?_⟩
  · intro site
    obtain ⟨align,exec,word⟩ := e.image site
    refine ⟨align,(writes.executable _ _).trans exec,Eq.trans ?_ word⟩
    apply Discv5.ENREndpoint.ARM64.read32_same
    intro j hj
    apply writes.cells
    apply stable
    exact ⟨4*site.val+j,by have := site.isLt; omega,by
      rw [Discv5.ShellEndpoint.ARM64.sitePC, BitVec.add_assoc, BitVec.ofNat_add]⟩
  · rw [sp]; exact e.source
  · rw [event]; exact e.dest
  · rw [sp]; exact writes.readable _ _ e.readable
  · rw [event,writes.writable]
    exact Discv5.Action.ARM64.slice_write _ _ eventCapacity 16 32 b.output (by decide)
  · rw [sp,event]
    rintro a ⟨j,hj,rfl⟩ hit
    apply b.apart _ _ (sub _ hit)
    exact ⟨64+j,by omega,by rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl⟩
  · rw [event]
    exact fun a h hit => e.stable a h (.inr (.inr (.inr (sub a hit))))
  · rw [writes.executable]; exact e.execute
  · rw [sp]; exact e.stack

theorem transferred_changes {allowed : Address → Prop} (f : ReadyFrameFor s t exports process allowed)
    (includes : ∀ a, mutableByte s process a → allowed a)
    (b : Buffers s process req) (reply : NativeReceive req)
    {packet : Datagram} (transfer : reply.reply = .transferred packet) :
    Changes allowed s.mem
      (receiveReturn process (datagramState t 8) reply).memory := by
  let v := datagramState t 8
  have slot : Changes.Allows allowed (savedBase s) 272 :=
    fun i hi => includes _ (stack_allowed s process i hi)
  have event : Changes.Allows allowed (s.readReg64 .x2) eventCapacity :=
    fun i hi => includes _ (event_allowed s process i hi)
  have len : v.readReg64 (.gpr 5) = savedBase s + 192 := congrArg (· + 192#64) f.stack
  have fromAddr : v.readReg64 (.gpr 4) = savedBase s + 64 := congrArg (· + 64#64) f.stack
  have toAddr : v.readReg64 .x1 = s.readReg64 .x2 + 56 := congrArg (· + 56#64) f.event
  have prepared : Changes allowed s.mem v.mem := by
    change Changes _ _ (t.mem.write32 (t.sp + 192) 128)
    rw [f.stack]; exact f.memory.word _ (slot.part 192 4 (by decide))
  let data := (packet.bytes.take req.capacity).map UInt8.toBitVec
  have payload : Changes allowed s.mem (v.mem.writeBytes (v.readReg64 .x1) data) := by
    apply prepared.bytes
    rw [toAddr]
    apply event.part 56
    simp only [data, List.length_map, List.length_take,b.size,packetCapacity,eventCapacity]
    omega
  have source : Changes.Allows allowed (v.readReg64 (.gpr 4)) senderCapacity := by
    rw [fromAddr]; exact slot.part 64 senderCapacity (by decide)
  have received := payload.sparse reply.senderBytes source
  have size : Changes.Allows allowed (v.readReg64 (.gpr 5)) 4 := by
    rw [len]; exact slot.part 192 4 (by decide)
  simp only [receiveReturn, transfer, ordinaryReturn, Option.elim_none]
  cases reply.returnedLength with
  | none => exact received
  | some n => exact received.word _ size

end Discv5.ShellReceive.MacOS.ARM64
