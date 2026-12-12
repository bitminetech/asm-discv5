import ImportedProofs.Discv5SendWhoareyouX86_64.Children
import ImportedProofs.Discv5SendWhoareyouReference

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.Reference (ByteList aes128CtrRequired aes128Ctr_success)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Networking.Discv5 (maskingKey)
open Discv5.Copy.X86_64 (readBytes)

def headerList (challenge : Challenge) : ByteList :=
  ⟨72, 24, ⟨challenge.headerBytes.toArray⟩⟩

def maskedList (challenge : Challenge) : ByteList :=
  ⟨72, 24, challenge.maskedHeader⟩

theorem header_count (challenge : Challenge) : (headerList challenge).bytes.size = 47 := by
  change challenge.headerBytes.toArray.size = 47
  rw [List.size_toArray, header_size]

theorem header_layout (challenge : Challenge) : (headerList challenge).WellFormed := by
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 72 ∧ (headerList challenge).bytes.size ≤ 72 - 24
  rw [header_count]
  decide

structure MaskInput {base : Val} (call : WrapperInvocation base) (challenge : Challenge) : Prop where
  key : call.key = maskingKey challenge.peer
  counter : call.counter = challenge.iv
  input : call.input = headerList challenge
  capacity : call.capacity = 72

theorem MaskInput.reference {base : Val} {call : WrapperInvocation base} {challenge : Challenge}
    (input : MaskInput call challenge) : call.reference = (0, some (maskedList challenge)) := by
  have room : aes128CtrRequired (headerList challenge) ≤ 72 := by
    unfold aes128CtrRequired
    rw [header_count]
    decide
  obtain ⟨out, computed, _, cap, offset, bytes⟩ :=
    aes128Ctr_success (maskingKey challenge.peer) challenge.iv (headerList challenge) 72 room
  have same : out = maskedList challenge := by
    cases out
    simp only [maskedList, ByteList.mk.injEq]
    exact ⟨cap, offset, bytes⟩
  unfold WrapperInvocation.reference
  rw [input.key, input.counter, input.input, input.capacity, computed, same]

theorem MaskInput.output {base : Val} {call : WrapperInvocation base} {challenge : Challenge} {out : Cpu}
    (input : MaskInput call challenge) (result : WrapperResult call out) :
    out.regs.get .rax = 0#64 ∧
      EncodedByteList (byteView out.mem) (call.cpu.regs.get .rcx) (maskedList challenge) := by
  have status := result.status
  rw [input.reference] at status
  exact ⟨status, (result.output _ (by rw [input.reference])).2.2⟩

theorem readBytes_length (mem : Mem) (base : Val) (count : Nat) :
    (readBytes mem base count).length = count := by
  induction count generalizing base with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

theorem readBytes_get (mem : Mem) (base : Val) (count i : Nat) (inside : i < count) :
    (readBytes mem base count)[i]'(by rwa [readBytes_length]) =
      mem.read (base + BitVec.ofNat 64 i) := by
  induction count generalizing base i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      simp only [readBytes, List.getElem_cons_succ]
      rw [ih (base + 1) i (by omega), BitVec.add_assoc,
        show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]

theorem encoded_header (mem : Mem) (base : Val) (challenge : Challenge)
    (capacity : mem.readSize .q base = 72#64)
    (position : mem.readSize .q (base + 8#64) = 24#64)
    (count : mem.readSize .q (base + 16#64) = 47#64)
    (data : readBytes mem (base + 24#64) 47 = challenge.headerBytes.map UInt8.toBitVec) :
    EncodedByteList (byteView mem) base (headerList challenge) := by
  constructor
  · rw [← byteView_read64]
    exact capacity
  · rw [← byteView_read64]
    exact position
  · rw [← byteView_read64, header_count]
    exact count
  · intro i
    let index := i.val
    have fit : index < 47 := by simpa only [header_count] using i.isLt
    have fitList : index < challenge.headerBytes.length := by rwa [header_size]
    have get := congrArg (fun bytes : List (BitVec 8) => bytes[index]!) data
    dsimp only at get
    rw [getElem!_pos _ _ (by rwa [readBytes_length]), readBytes_get _ _ _ _ fit,
      getElem!_pos _ _ (by simpa only [List.length_map] using fitList), List.getElem_map] at get
    rw [byteView_read]
    change mem.read (base + BitVec.ofNat 64 (24 + index)) =
      (headerList challenge).bytes[index]!.toBitVec
    rw [getElem!_pos (headerList challenge).bytes index i.isLt]
    change mem.read (base + BitVec.ofNat 64 (24 + index)) =
      (challenge.headerBytes.toArray[index]'(by simpa only [List.size_toArray] using fitList)).toBitVec
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, List.getElem_toArray]
    exact get

theorem readBytes_append (mem : Mem) (base : Val) (first second : Nat) :
    readBytes mem base (first + second) = readBytes mem base first ++
      readBytes mem (base + BitVec.ofNat 64 first) second := by
  induction first generalizing base with
  | zero => simp [readBytes]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [readBytes, List.cons_append, List.cons.injEq]
    refine ⟨True.intro, ?_⟩
    rw [ih, BitVec.add_assoc,
      show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]

theorem readBytes_congr_range (left right : Mem) (base : Val) (count : Nat)
    (same : ∀ i < count, left.read (base + BitVec.ofNat 64 i) = right.read (base + BitVec.ofNat 64 i)) :
    readBytes left base count = readBytes right base count := by
  apply List.ext_getElem (by rw [readBytes_length, readBytes_length])
  intro i inside _
  have fit : i < count := by rwa [readBytes_length] at inside
  rw [readBytes_get _ _ _ _ fit, readBytes_get _ _ _ _ fit]
  exact same i fit

private theorem masked_count (challenge : Challenge) : challenge.maskedHeader.size = 47 := by
  unfold Challenge.maskedHeader
  rw [Crypto.Reference.aes128CtrXor_size]
  exact header_count challenge

theorem readBytes_masked (mem : Mem) (base : Val) (challenge : Challenge)
    (encoding : EncodedByteList (byteView mem) base (maskedList challenge)) :
    readBytes mem (base + 24#64) 47 = challenge.maskedHeader.data.toList.map UInt8.toBitVec := by
  have size := masked_count challenge
  apply List.ext_getElem
  · simpa only [readBytes_length, List.length_map, Array.length_toList] using size.symm
  · intro i inside target
    have fit : i < 47 := by rwa [readBytes_length] at inside
    let ix : Fin (maskedList challenge).bytes.size := ⟨i, by
      change i < challenge.maskedHeader.size
      omega⟩
    have byte := encoding.bytes ix
    have actual : mem.read (base + BitVec.ofNat 64 (24 + i)) = challenge.maskedHeader[i]!.toBitVec := byte
    rw [readBytes_get _ _ _ _ fit, BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl,
      ← BitVec.ofNat_add, actual, List.getElem_map, Array.getElem_toList,
      getElem!_pos challenge.maskedHeader i (by omega)]
    rfl

theorem readBytes_wire (mem : Mem) (base : Val) (challenge : Challenge)
    (prefixBytes : readBytes mem base 16 = challenge.iv.toList.map UInt8.toBitVec)
    (maskBytes : readBytes mem (base + 16#64) 47 = challenge.maskedHeader.data.toList.map UInt8.toBitVec) :
    readBytes mem base 63 = challenge.wireBytes.data.toList.map UInt8.toBitVec := by
  rw [show (63 : Nat) = 16 + 47 by decide, readBytes_append, prefixBytes, maskBytes]
  simp [Challenge.wireBytes, List.map_append]

theorem copied_wire {s out : Cpu} {trace : List Discv5.Copy.X86_64.Observation}
    {grants : Discv5.Copy.X86_64.Grants} {base : Val} {challenge : Challenge}
    (entry : Discv5.Copy.X86_64.Entry grants s) (run : Discv5.Copy.X86_64.Completed s out trace)
    (target : s.regs.rdi = base + 16#64) (count : s.regs.rdx.toNat = 47)
    (region : base.toNat + 63 ≤ 2 ^ 64)
    (iv : readBytes s.mem base 16 = challenge.iv.toList.map UInt8.toBitVec)
    (masked : readBytes s.mem s.regs.rsi 47 = challenge.maskedHeader.data.toList.map UInt8.toBitVec) :
    readBytes out.mem base 63 = challenge.wireBytes.data.toList.map UInt8.toBitVec := by
  let verified := _root_.X86_64.discv5_copy.equal
  have bytes := (verified.reference _ _ _ _ entry run).1
  have frame := (verified.memorySafety _ _ _ _ entry run).2
  rw [target, count, Discv5.Copy.reference, masked] at bytes
  apply readBytes_wire _ _ _
  · rw [← iv]
    apply readBytes_congr_range
    intro i within
    apply frame
    intro hit
    change s.regs.rdi.toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
      (base + BitVec.ofNat 64 i).toNat < s.regs.rdi.toNat + s.regs.rdx.toNat at hit
    rw [target, count] at hit
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hit
    rw [Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : base.toNat + i < 2^64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 16 < 2^64)] at hit
    omega
  · exact bytes

theorem enqueue_input (s : Cpu) (challenge : Challenge)
    (wellFormed : challenge.destination.wellFormed)
    (endpoint : ∀ i : Fin 32, s.mem.read
      ((Discv5.SendPacket.X86_64.endpoint s).base + BitVec.ofNat 64 i.val) =
      Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i)
    (count : Discv5.SendPacket.X86_64.packetLength s = 63)
    (wire : readBytes s.mem (Discv5.SendPacket.X86_64.input s).base 63 =
      challenge.wireBytes.data.toList.map UInt8.toBitVec) :
    Discv5.SendPacket.X86_64.Inputs s challenge.destination challenge.padding challenge.wireBytes := by
  refine ⟨wellFormed, endpoint, (wire_size challenge).trans count.symm, ?_⟩
  intro i inside
  have within : i < 63 := by rwa [wire_size] at inside
  have get := congrArg (fun bytes : List (BitVec 8) => bytes[i]!) wire
  dsimp only at get
  rw [getElem!_pos _ _ (by rwa [readBytes_length]), readBytes_get _ _ _ _ within] at get
  rw [getElem!_pos _ _ (by simpa using inside), List.getElem_map, Array.getElem_toList] at get
  rw [getElem!_pos challenge.wireBytes i inside]
  exact get

end Discv5.SendWhoareyou.X86_64
