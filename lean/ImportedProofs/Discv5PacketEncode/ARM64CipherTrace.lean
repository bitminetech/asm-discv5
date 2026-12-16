import ImportedProofs.Discv5PacketEncode.ARM64CipherGrant

namespace Discv5.PacketEncode.ARM64

open Crypto.Baseline
open Crypto.Reference (ByteList aes128CtrRequired gcmRequired)
open EthLibPacket.Networking.Discv5
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 30000
set_option maxHeartbeats 3900000

variable {base link : BitVec 64} {l : Layout} {f : Discv5.PacketEncode.Frame}
    {i j : Input} {a b : Authdata}

section
open Crypto.AES128CTR.ARM64

private theorem count_of_input {base : BitVec 64} (call : WrapperInvocation base) :
    (inputCount call.cpu).toNat = call.input.bytes.size := by
  have valid := call.regions.inputValid
  have accessible := call.inputSize
  have layout := call.inputLayout
  unfold Region.Valid at valid
  unfold ByteList.WellFormed at layout
  change ((wrapperInputRegion call.cpu call.inputExtent).base).toNat + call.inputExtent ≤ 2 ^ 64 at valid
  have length : call.input.bytes.size < 2 ^ 64 := by omega
  change (call.cpu.mem.read64 (call.cpu.readReg64 .x2 + 16#64)).toNat = _
  rw [call.inputEncoding.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt length]

structure MaskTrace (base link : BitVec 64) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i : Input) (a : Authdata) (events : List wrapperSpecification.Event) : Prop where
  run : ∃ call : WrapperInvocation base, MaskSite l f link call.cpu ∧ MaskArguments call i a ∧
    call.inputExtent = 520 ∧ call.outputExtent = 520 ∧ events = wrapperSuccessEvents call.cpu

private theorem mask_room (call : WrapperInvocation base) (args : MaskArguments call i a)
    (sizes : Buffers l i a) :
    24 + (inputCount call.cpu).toNat ≤ (outputCapacity call.cpu).toNat := by
  rw [count_of_input call,args.input]
  change 24 + (plainList i a).bytes.size ≤ call.capacity
  rw [args.capacity]
  exact sizes.ctrRoom

theorem MaskTrace.public_events {left right : List wrapperSpecification.Event}
    (one : MaskTrace base link l f i a left) (two : MaskTrace base link l f j b right)
    (sizes : Buffers l i a) (other : Buffers l j b)
    (header : (clear i a).size = (clear j b).size) : left = right := by
  obtain ⟨u,first,x,n,k,rfl⟩ := one.run
  obtain ⟨v,second,y,m,h,rfl⟩ := two.run
  have same := mask_public first second x y ⟨n.trans m.symm,k.trans h.symm⟩ sizes other header
  have enough := mask_room u x sizes
  have regions : WrapperSuccessRegions v.cpu u.inputExtent u.outputExtent := by
    rw [n.trans m.symm,k.trans h.symm]
    exact v.regions
  exact wrapper_success_public_of_regions u.regions regions u.key v.key same.native u.pc enough
    u.keyEncoding v.keyEncoding u.live v.live u.code v.code u.literals v.literals

theorem mask_success (call : WrapperInvocation base) (env : call.Environment)
    (args : MaskArguments call i a) (sizes : Buffers l i a) :
    let events := wrapperSuccessEvents call.cpu
    ∃ out, wrapperSpecification.scheduled call env events out ∧ events.length ≤ call.bound ∧
      wrapperSpecification.result call out ∧ ∀ e ∈ events, CallAccess call.scope (observedAccessEvent e) := by
  have enough : ¬ call.capacity < aes128CtrRequired call.input := by
    rw [args.capacity,args.input]
    exact Nat.not_lt.mpr sizes.ctrRoom
  have checked :
      let events := if call.capacity < aes128CtrRequired call.input then
        wrapperRejectionEvents call.cpu else wrapperSuccessEvents call.cpu
      ∃ out, wrapperSpecification.scheduled call env events out ∧ events.length ≤ call.bound ∧
        wrapperSpecification.result call out ∧ ∀ e ∈ events, CallAccess call.scope (observedAccessEvent e) :=
    wrapper_scheduled call env
  dsimp only at checked
  rw [if_neg enough] at checked
  exact checked

end

section
open Crypto.AES128GCMAE.ARM64

structure SealTrace (base link : BitVec 64) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i : Input) (a : Authdata) (events : List specification.Event) : Prop where
  run : ∃ call : Invocation base, SealSite l f link call.cpu ∧ SealArguments call l i a ∧
    gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat ∧ AcceptedTrace call events

theorem SealTrace.public_events {left right : List specification.Event}
    (one : SealTrace base link l f i a left) (two : SealTrace base link l f j b right)
    (body : i.message.size = j.message.size)
    (header : (clear i a).size = (clear j b).size) : left = right := by
  obtain ⟨u,first,x,room,trace⟩ := one.run
  obtain ⟨v,second,y,space,other⟩ := two.run
  exact trace.same_observations (seal_public first second x y body header) other

theorem seal_success (call : Invocation base) (env : call.Environment)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    ∃ out events, specification.scheduled call env events out ∧ events.length ≤ budget call ∧
      specification.result call out ∧ AcceptedTrace call events ∧
      ∀ e ∈ events, CallAccess call.scope (observedAccessEvent e) := by
  obtain ⟨events,serial,run,result,bound,trace⟩ := accepted_native call room
  obtain ⟨out,scheduled,cpu,cells⟩ := run.scheduled env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  exact ⟨out,events,scheduled,bound,⟨result.of_scheduled cpu cells,
    (platform_frame run).of_projection cpu⟩,trace,run.borrowed_accesses call.permissions⟩

end

end Discv5.PacketEncode.ARM64
