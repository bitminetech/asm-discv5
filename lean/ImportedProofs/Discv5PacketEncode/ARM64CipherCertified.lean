import ImportedProofs.Discv5PacketEncode.ARM64CipherTrace

namespace Discv5.PacketEncode.ARM64

open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (CallAccess Region)
open Crypto.Reference (gcmRequired)
open Crypto.AES128CTR.ARM64 (expandBudget encrypt4Budget ctrXorBudget)
open EthLibPacket.Networking.Discv5
open Crypto.AES128CTR.ARM64 (RegisterFrame NativeReturn platformReserved)
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}

section
open Crypto.AES128CTR.ARM64

noncomputable def maskBound (i : Input) (a : Authdata) : Nat :=
  wrapperSuccessBudget (plainHeader i a).size

theorem mask_certified (call : WrapperInvocation base) (env : wrapperSpecification.Environment call)
    (args : MaskArguments call i a) (sizes : Buffers l i a)
    {link : BitVec 64} (site : MaskSite l f link call.cpu)
    (input : call.inputExtent = 520)
    (v : f.Valid) (arch : f.isa = .arm64)
    (extent : call.outputExtent = 520)
    (held : BitVec 64 → Prop)
    (stable : ∀ j t p, held p → (env.advance j t).mem.cells p = t.mem.cells p) :
    ∃ (out : Arm64.State) (events : List wrapperSpecification.Event),
      wrapperSpecification.scheduled call env events out ∧ events.length ≤ maskBound i a ∧
      MaskTrace base link l f i a events ∧
      (∀ event ∈ events, ∀ access ∈ wrapperSpecification.accesses event, CallAccess call.scope access) ∧
      CipherReturn held f.ctr f.masked call.cpu out ∧
      EncodedByteList out.mem f.masked.base (maskList i a) := by
  obtain ⟨out,run,bound,result,allowed⟩ := mask_success call env args sizes
  let events := wrapperSuccessEvents call.cpu
  rw [WrapperInvocation.bound,args.input] at bound
  have witnessed : MaskTrace base link l f i a events := ⟨call,site,args,input,extent,rfl⟩
  have access : ∀ e ∈ events, ∀ act ∈ wrapperSpecification.accesses e, CallAccess call.scope act :=
    fun e he act h => (List.mem_singleton.mp h).symm ▸ allowed e he
  have ref : call.reference = (0,some (maskList i a)) := by
    rw [WrapperInvocation.reference,args.key,args.counter,args.input,args.capacity,sizes.ctrCall]
  have status := result.status
  have encoded := result.output (maskList i a)
  rw [ref] at status encoded
  have data := (encoded rfl).2.2
  have allocation := (crypto_stack v arch call.cpu site.stack).2.1
  have output : wrapperOutputRegion call.cpu call.outputExtent = f.masked := by
    change (⟨call.cpu.readReg64 .x3,call.outputExtent⟩ : Region) = _
    rw [site.arg3,extent]
    rfl
  rw [site.arg3] at data
  refine ⟨out,events,run,bound,witnessed,access,⟨result.abi,mask_platform run,status,?_⟩,data⟩
  intro p hp deep other
  apply mask_frame run p (fun j t => stable j t p hp)
  intro e present write
  have hit := (access e present _ (List.mem_singleton_self _)).2.1 p write
  change (wrapperStackRegion call.cpu).Contains p ∨ (wrapperOutputRegion call.cpu call.outputExtent).Contains p at hit
  rw [allocation,output] at hit
  exact hit.elim deep other

end

section
open Crypto.AES128GCMAE.ARM64

noncomputable def sealBound (i : Input) (a : Authdata) : Nat :=
  99 + expandBudget + encrypt4Budget + ctrXorBudget i.message.size +
    AES128GHASH.ARM64.budget (clear i a).size + AES128GHASH.ARM64.budget i.message.size +
    AES128GHASH.ARM64.budget 16

theorem seal_certified (call : Invocation base) (env : specification.Environment call)
    (args : SealArguments call l i a) (sizes : Buffers l i a) (payloadPresent : i.flag ≠ 1)
    {link : BitVec 64} (site : SealSite l f link call.cpu)
    (v : f.Valid) (arch : f.isa = .arm64)
    (extent : call.outputExtent = 1304)
    (held : BitVec 64 → Prop)
    (stable : ∀ j t p, held p → (env.advance j t).mem.cells p = t.mem.cells p) :
    ∃ (out : Arm64.State) (events : List specification.Event),
      specification.scheduled call env events out ∧ events.length ≤ sealBound i a ∧
      SealTrace base link l f i a events ∧
      (∀ event ∈ events, ∀ access ∈ specification.accesses event, CallAccess call.scope access) ∧
      CipherReturn held f.gcm f.ciphertext call.cpu out ∧
      EncodedByteList out.mem f.ciphertext.base (cipherList i a) := by
  have room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat := by
    rw [args.input,args.capacity]
    exact sizes.gcmRoom payloadPresent
  obtain ⟨out,events,run,bound,result,trace,allowed⟩ := seal_success call env room
  rw [budget,args.input,args.aad] at bound
  have witnessed : SealTrace base link l f i a events := ⟨call,site,args,room,trace⟩
  have access : ∀ e ∈ events, ∀ act ∈ specification.accesses e, CallAccess call.scope act :=
    fun e he act h => (List.mem_singleton.mp h).symm ▸ allowed e he
  have ref : call.reference = (0,some (cipherList i a)) := by
    rw [Invocation.reference,args.key,args.nonce,args.input,args.aad,args.capacity,sizes.gcmCall payloadPresent]
  have status := result.1.status
  have encoded := result.1.output (cipherList i a)
  rw [ref] at status encoded
  have data := (encoded rfl).2.2
  have allocation := (crypto_stack v arch call.cpu site.stack).1
  have output : outputBuffer call.cpu call.outputExtent = f.ciphertext := by
    change (⟨call.cpu.readReg64 .x4,call.outputExtent⟩ : Region) = _
    rw [site.arg4,extent]
    rfl
  rw [output] at data
  refine ⟨out,events,run,bound,witnessed,access,⟨result.1.abi,result.2,status,?_⟩,data⟩
  intro p hp deep other
  apply seal_frame run p (fun j t => stable j t p hp)
  intro e present write
  have hit := (access e present _ (List.mem_singleton_self _)).2.1 p write
  change (callStack call.cpu).Contains p ∨ (outputBuffer call.cpu call.outputExtent).Contains p at hit
  rw [allocation,output] at hit
  exact hit.elim deep other

end

end Discv5.PacketEncode.ARM64
