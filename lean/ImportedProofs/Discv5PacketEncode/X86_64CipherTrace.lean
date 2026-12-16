import ImportedProofs.Discv5PacketEncode.X86_64CipherGrant

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline
open Crypto.Reference (ByteList aes128CtrRequired gcmRequired)
open EthLibPacket.Networking.Discv5
open X86
open Crypto.X86_64 (Event ReportedAccess byteView_read64)
open Crypto.ChaCha20 (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 3900000

variable {base link : BitVec 64} {l : Layout} {f : Discv5.PacketEncode.Frame}
    {i j : Input} {a b : Authdata}

section
open Crypto.AES128CTR.X86_64

private theorem count_of_input {base : Val} (c : WrapperInvocation base) :
    (wrapperInputCount c.cpu).toNat = c.input.bytes.size := by
  have valid := c.regions.grants.entry.inputValid
  have extent := c.inputSize
  have layout := c.inputLayout
  change (wrapperInputRegion c.cpu c.inputExtent).base.toNat + c.inputExtent ≤ 2 ^ 64 at valid
  unfold ByteList.WellFormed at layout
  have bounded : c.input.bytes.size < 2 ^ 64 := by omega
  change (c.cpu.mem.readSize .q (c.cpu.regs.get .rdx + 16#64)).toNat = _
  rw [byteView_read64, c.inputEncoding.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]

private theorem bytes_of_input {base : Val} (c : WrapperInvocation base) (i : Nat) (fit : i < c.input.bytes.size) :
    c.cpu.mem.read (atByte (wrapperSource c.cpu) i) = c.input.bytes[i].toBitVec := by
  unfold wrapperSource atByte
  rw [byteView_read64, c.inputEncoding.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  have bytes := c.inputEncoding.bytes ⟨i, fit⟩
  change c.cpu.mem.read (c.cpu.regs.get .rdx + BitVec.ofNat 64 (c.input.offset + i)) = c.input.bytes[i]!.toBitVec at bytes
  rw [getElem!_pos c.input.bytes i fit] at bytes
  exact bytes

structure MaskTrace (base link : BitVec 64) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i : Input) (a : Authdata) (events : List wrapperSpecification.Event) : Prop where
  run : ∃ call : WrapperInvocation base, MaskSite l f link call.cpu ∧ MaskArguments call i a ∧
    call.inputExtent = 520 ∧ call.outputExtent = 520 ∧ events = wrapperSuccessEvents call.cpu

private theorem mask_room (call : WrapperInvocation base) (args : MaskArguments call i a)
    (sizes : Buffers l i a) :
    24 + (wrapperInputCount call.cpu).toNat ≤ (wrapperOutputCapacity call.cpu).toNat := by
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
  have same := mask_public first second x y sizes other header
  have enough := mask_room u x sizes
  have space := mask_room v y other
  have accessA := wrapper_success_access_of_regions base u.authority u.cpu u.regions u.key
    u.live u.pc enough u.keyEncoding u.image u.literals
  have accessB := wrapper_success_access_of_regions base v.authority v.cpu v.regions v.key
    v.live v.pc space v.keyEncoding v.image v.literals
  exact wrapper_success_public_trace base same.1 u.pc u.live v.live enough u.key v.key
    u.input.bytes v.input.bytes (count_of_input u).symm (count_of_input v).symm
    u.keyEncoding v.keyEncoding (bytes_of_input u) (bytes_of_input v) accessA accessB

theorem mask_success (call : WrapperInvocation base) (env : call.Environment)
    (args : MaskArguments call i a) (sizes : Buffers l i a) :
    let events := wrapperSuccessEvents call.cpu
    ∃ out, wrapperSpecification.scheduled call env events out ∧ events.length ≤ call.bound ∧
      wrapperSpecification.result call out ∧ ∀ e ∈ events, CallAccess call.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  have enough : ¬ call.capacity < aes128CtrRequired call.input := by
    rw [args.capacity,args.input]
    exact Nat.not_lt.mpr sizes.ctrRoom
  have checked :
      let events := if call.capacity < aes128CtrRequired call.input then
        wrapperRejectEvents call.cpu else wrapperSuccessEvents call.cpu
      ∃ out, wrapperSpecification.scheduled call env events out ∧ events.length ≤ call.bound ∧
        wrapperSpecification.result call out ∧ ∀ e ∈ events, CallAccess call.scope (ReportedAccess e.1 e.2.1 e.2.2) :=
    wrapper_scheduled call env
  dsimp only at checked
  rw [if_neg enough] at checked
  exact checked

end

section
open Crypto.AES128GCMAE.X86_64

structure SealTrace (base link : BitVec 64) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i : Input) (a : Authdata) (events : List specification.Event) : Prop where
  run : ∃ call : Invocation base, SealSite l f link call.cpu ∧ SealArguments call l i a ∧
    gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat ∧ AcceptedTrace call events

theorem SealTrace.public_events {left right : List specification.Event}
    (one : SealTrace base link l f i a left) (two : SealTrace base link l f j b right)
    (body : i.message.size = j.message.size)
    (header : (clear i a).size = (clear j b).size) : left = right := by
  obtain ⟨u,first,x,room,trace⟩ := one.run
  obtain ⟨v,second,y,space,other⟩ := two.run
  exact trace.same_observations (seal_public first second x y body header) other room space

theorem seal_success (call : Invocation base) (env : call.Environment)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out events, specification.scheduled call env events out ∧ events.length ≤ budget call ∧
      specification.result call out ∧ AcceptedTrace call events ∧
      ∀ e ∈ events, CallAccess call.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨serial,events,run,result,bound,trace⟩ := accepted_native call room
  obtain ⟨memory,actual,same⟩ :=
    run.scheduled env call.permissions (images_protected call) 0 call.cpu.mem (fun _ _ => rfl)
  exact ⟨_,events,actual,bound,result.of_overlay same,trace,run.borrowed_accesses call.permissions⟩

end

end Discv5.PacketEncode.X86_64
