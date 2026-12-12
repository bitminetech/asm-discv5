import ImportedProofs.Discv5PacketDecode.ARM64.Layout

namespace Discv5.PacketDecode.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (NodeId maskingKey)
open EthLibPacket.Cryptography.Aes (Block)

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def maskInputList (packet : ByteArray) : ByteList := ⟨520, 24, ⟨(masked packet).toArray⟩⟩
def maskOutputList (packet : ByteArray) (localId : NodeId) (iv : Block) : ByteList :=
  ⟨520, 24, unmasked localId iv (maskInputList packet).bytes⟩

theorem mask_input_size (packet : ByteArray) :
    (maskInputList packet).bytes.size = min 496 (packet.size - 16) := by
  change (masked packet).toArray.size = _
  rw [List.size_toArray, masked_length]

theorem mask_input_wf (packet : ByteArray) : (maskInputList packet).WellFormed := by
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 520 ∧ (maskInputList packet).bytes.size ≤ 520 - 24
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mask_input_size]
  exact Nat.min_le_left _ _

structure MaskEntry (base : Addr) (s : State) (packet : ByteArray) (localId : NodeId) (iv : Block) : Prop where
  pc : s.pc = CtrRoutine.wrapper.address base
  live : s.status = .Running
  code : CtrCodeLoaded base s.mem
  literals : CtrLiteralsLoaded base s.mem
  regions : WrapperSuccessRegions s 520 520
  input : EncodedByteList s.mem (s.readReg64 .x2) (maskInputList packet)
  capacity : outputCapacity s = 520#64
  key : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = (maskingKey localId)[i].toBitVec
  counter : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x1) i.val) = iv[i].toBitVec

theorem MaskEntry.count {base : Addr} {s : State} {packet : ByteArray} {localId : NodeId} {iv : Block}
    (entry : MaskEntry base s packet localId iv) : (inputCount s).toNat = (maskInputList packet).bytes.size := by
  have bound : (maskInputList packet).bytes.size < 2^64 := by
    rw [mask_input_size]
    have := Nat.min_le_left 496 (packet.size - 16)
    omega
  have count := entry.input.count
  change inputCount s = BitVec.ofNat 64 (maskInputList packet).bytes.size at count
  rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem MaskEntry.payload {base : Addr} {s : State} {packet : ByteArray} {localId : NodeId} {iv : Block}
    (entry : MaskEntry base s packet localId iv) (i : Nat) (within : i < (maskInputList packet).bytes.size) :
    s.mem.read8 (atByte (wrapperSource s).base i) = (maskInputList packet).bytes[i].toBitVec := by
  have offset : wrapperPayloadOffset s = BitVec.ofNat 64 (maskInputList packet).offset := entry.input.offset
  have data := entry.input.bytes ⟨i, within⟩
  rw [getElem!_pos (maskInputList packet).bytes i within] at data
  change s.mem.read8 (s.readReg64 .x2 + wrapperPayloadOffset s + BitVec.ofNat 64 i) = _
  rw [offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact data

theorem MaskEntry.execute {base : Addr} {s : State} {packet : ByteArray} {localId : NodeId} {iv : Block}
    {permission : BorrowScope} (entry : MaskEntry base s packet localId iv)
    (grants : ScopedPermissions permission s.mem) :
    ∃ events, ScopedReturn base permission s (executeCtrSuccess s) events ∧
      events = wrapperSuccessEvents s ∧ events.length ≤ wrapperSuccessBudget ((maskInputList packet).bytes.size) ∧
      (executeCtrSuccess s).readReg64 .x0 = 0#64 ∧
      EncodedByteList (executeCtrSuccess s).mem (s.readReg64 .x3) (maskOutputList packet localId iv) ∧
      (∀ p, ¬(wrapperStackRegion s).Contains p → ¬(wrapperWritten s).Contains p →
        (executeCtrSuccess s).mem.cells p = s.mem.cells p) := by
  have room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat := by
    rw [entry.count, entry.capacity]
    have bound := (mask_input_wf packet).2.2.2
    change (maskInputList packet).bytes.size ≤ 496 at bound
    change 24 + (maskInputList packet).bytes.size ≤ 520
    omega
  obtain ⟨events, ran, trace, budget, status, capacity, offset, length, bytes, frame⟩ :=
    wrapper_success_of_regions base s entry.regions (maskingKey localId) iv (maskInputList packet).bytes
      room entry.key entry.count.symm entry.payload entry.counter entry.pc entry.live entry.code entry.literals grants
  rw [entry.count] at budget
  refine ⟨events, ran, trace, budget, status, ⟨capacity.trans entry.capacity, offset, ?_, ?_⟩, frame⟩
  · rw [length]
    apply BitVec.eq_of_toNat_eq
    have bound : (maskInputList packet).bytes.size < 2^64 := by
      rw [mask_input_size]
      have := Nat.min_le_left 496 (packet.size - 16)
      omega
    change (inputCount s).toNat = ((unmasked localId iv (maskInputList packet).bytes).size % 2^64)
    rw [unmasked_length, Nat.mod_eq_of_lt bound]
    exact entry.count
  · intro i
    have within : i.val < (maskInputList packet).bytes.size := by
      have h := i.isLt
      change i.val < (unmasked localId iv (maskInputList packet).bytes).size at h
      rwa [unmasked_length] at h
    have result := bytes i.val within
    change _ = ((unmasked localId iv (maskInputList packet).bytes)[i.val]'i.isLt).toBitVec at result
    change (executeCtrSuccess s).mem.read8
      (s.readReg64 .x3 + BitVec.ofNat 64 (24 + i.val)) =
      (unmasked localId iv (maskInputList packet).bytes)[i.val]!.toBitVec
    rw [getElem!_pos (unmasked localId iv (maskInputList packet).bytes) i.val i.isLt]
    simpa only [wrapperTarget, atByte, BitVec.ofNat_add, BitVec.add_assoc] using result

end Discv5.PacketDecode.ARM64
