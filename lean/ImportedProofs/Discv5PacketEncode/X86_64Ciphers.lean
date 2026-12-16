import ImportedProofs.Discv5PacketEncode.X86_64Stack
import ImportedProofs.Discv5PacketEncode.AuthFields

namespace Discv5.PacketEncode.X86_64
open Crypto.HMACSHA256 (EncodedByteList BorrowedNative)
open Crypto.Baseline (CallAccess)
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64}

section Masking
open Crypto.AES128CTR.X86_64

structure MaskArguments (call : WrapperInvocation base) (i : Input) (a : Authdata) : Prop where
  key : call.key = maskingKey i.destination
  counter : call.counter = i.iv
  input : call.input = plainList i a
  capacity : call.capacity = 520

theorem mask_run (call : WrapperInvocation base)
    (env : wrapperSpecification.Environment call)
    (args : MaskArguments call i a) (sizes : Buffers l i a) :
    ∃ (out : X86.Cpu) (events : List wrapperSpecification.Event), wrapperSpecification.scheduled call env events out ∧
      events.length ≤ wrapperSpecification.stepBound call ∧
      wrapperSpecification.result call out ∧
      (∀ event ∈ events, ∀ access ∈ wrapperSpecification.accesses event, CallAccess call.scope access) ∧
      out.regs.get .rax = 0#64 ∧ EncodedByteList (Crypto.X86_64.byteView out.mem) (call.cpu.regs.get .rcx) (maskList i a) := by
  have complete : BorrowedNative.Complete wrapperSpecification := aes128_ctr.equal.referenceAndSafety
  obtain ⟨out,events,run,bound,result,access⟩ := complete call env
  have ref : call.reference = (0,some (maskList i a)) := by
    rw [WrapperInvocation.reference,args.key,args.counter,args.input,args.capacity,sizes.ctrCall]
  have status := result.status
  have output := result.output (maskList i a)
  rw [ref] at status output
  exact ⟨out,events,run,bound,result,access,status,(output rfl).2.2⟩

end Masking

section Encryption
open Crypto.AES128GCMAE.X86_64

structure SealArguments (call : Invocation base) (l : Layout) (i : Input) (a : Authdata) : Prop where
  key : call.key = i.key
  nonce : call.iv = i.nonce
  input : call.plaintext = l.messageList i
  aad : call.associated = aadList i a
  capacity : (wrapperOutputCapacity call.cpu).toNat = 1304

theorem seal_run (call : Invocation base)
    (env : specification.Environment call)
    (args : SealArguments call l i a) (sizes : Buffers l i a) (payloadPresent : i.flag ≠ 1) :
    ∃ (out : X86.Cpu) (events : List specification.Event), specification.scheduled call env events out ∧
      events.length ≤ specification.stepBound call ∧
      specification.result call out ∧
      (∀ event ∈ events, ∀ access ∈ specification.accesses event, CallAccess call.scope access) ∧
      out.regs.get .rax = 0#64 ∧
      EncodedByteList (Crypto.X86_64.byteView out.mem) (outputBuffer call.cpu call.outputExtent).base (cipherList i a) := by
  have complete : BorrowedNative.Complete specification := Crypto.AES128GCMAE.X86_64.equal.referenceAndSafety
  obtain ⟨out,events,run,bound,result,access⟩ := complete call env
  have ref : call.reference = (0,some (cipherList i a)) := by
    rw [Invocation.reference,args.key,args.nonce,args.input,args.aad,args.capacity,sizes.gcmCall payloadPresent]
  have status := result.status
  have output := result.output (cipherList i a)
  rw [ref] at status output
  exact ⟨out,events,run,bound,result,access,status,(output rfl).2.2⟩

end Encryption

end Discv5.PacketEncode.X86_64
