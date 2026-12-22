import Proofs.Discv5SendPacketRISCV64PacketCopy
import Proofs.Discv5SendPacketRISCV64Return

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)
open Discv5.Model.NodeRemove.RISCV64 (mappedBytes_congr_at)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

theorem byte_at_index (p : Placement) (s : Machine) (a : Address) (n i : Nat) (inside : i < n) :
    (Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s n a)[i]? = some ((view p s).byteAt (a + BitVec.ofNat 64 i)) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Discv5.Copy.RISCV64.inputBytes, Discv5.Copy.RISCV64.virtualMemory, view, copyPlacement]
    | succ i =>
      change (Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s n (a + 1#64))[i]? = _
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem copied_byte {p : Placement} {s u v : Machine} {source output : Region} {resume : Address}
    (copied : CopyResult p s u v source output resume) {i : Nat} (src : i < source.size) (dst : i < output.size) :
    (view p v).byteAt (output.base + BitVec.ofNat 64 i) =
      (view p u).byteAt (source.base + BitVec.ofNat 64 i) := by
  have equality := congrArg (fun bytes : List (BitVec 8) => bytes[i]?) copied.bytes
  dsimp only at equality
  rw [byte_at_index p v _ _ i dst, byte_at_index p u _ _ i src] at equality
  exact Option.some.inj equality

theorem keep_copy_byte {p : Placement} {s u v : Machine} {source output : Region} {base resume a : Address} {actual : Nat}
    (entry : Entry p actual s base) (fits : Fits p s) (loans : CopyLoans p s base source output resume)
    (copied : CopyResult p s u v source output resume)
    (owned : (Discv5.Action.RISCV64.bufferLoan p s).Contains a) (outside : ¬output.Contains a) :
    (view p v).byteAt a = (view p u).byteAt a := by
  apply congrArg (fun byte : Option (BitVec 8) => byte.getD 0)
  apply copied.outside
  rintro ⟨b, inside, eq⟩
  have loan := action_in_buffer entry fits (.inl (loans.destinationWrite b inside))
  have same := entry.platform.writeDistinct a b (.inr owned) (.inr loan) eq
  exact outside (same.symm ▸ inside)

theorem let_length_unchanged {p : Placement} {s t : Machine} {actual : Nat} {base phys : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (outside : ∀ i < 8, phys ≠ p.physical (lengthAddress p s + BitVec.ofNat 64 i)) :
    (patchWord t (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem[phys.toNat]? = t.mem[phys.toNat]? := by
  obtain ⟨span, aligned⟩ := length_slot entry fits
  have contiguous := entry.platform.contiguous (lengthAddress p s)
    (fun i hi => .inr (action_in_buffer entry fits (.inl (span i hi)))) aligned
  exact patch_word_outside (s := t) (addr := phys) (fun i hi => by rw [← contiguous i hi]; exact outside i hi)

theorem store_length_byte {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (i : Nat) (hi : i < 8) :
    (view p (patchWord t (p.physical (lengthAddress p s)) (cacheLengthWord p s))).byteAt
      (lengthAddress p s + BitVec.ofNat 64 i) = ((cacheLengthWord p s >>> (8 * i)).setWidth 8) := by
  obtain ⟨span, aligned⟩ := length_slot entry fits
  have contiguous := entry.platform.contiguous (lengthAddress p s)
    (fun j hj => .inr (action_in_buffer entry fits (.inl (span j hj)))) aligned i hi
  have exactByte := Discv5.Action.RISCV64.patch_word_byte t (p.physical (lengthAddress p s)) (cacheLengthWord p s) i hi
  change ((patchWord t (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem[
    (p.physical (lengthAddress p s + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [contiguous]
  exact congrArg (fun byte : Option (BitVec 8) => byte.getD 0) exactByte

theorem let_length_unchanged_byte {p : Placement} {s t : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s)
    (owned : (Discv5.Action.RISCV64.bufferLoan p s).Contains a)
    (outside : ∀ j < 8, a ≠ lengthAddress p s + BitVec.ofNat 64 j) :
    (view p (patchWord t (p.physical (lengthAddress p s)) (cacheLengthWord p s))).byteAt a =
      (view p t).byteAt a := by
  apply congrArg (fun byte : Option (BitVec 8) => byte.getD 0)
  apply let_length_unchanged entry fits
  intro i hi eq
  exact outside i hi (entry.platform.writeDistinct a _ (.inr owned)
    (.inr (action_in_buffer entry fits (.inl ((length_slot entry fits).1 i hi)))) eq)

theorem output_address_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) :
    (outputRegion p s).base.toNat = (Discv5.Action.RISCV64.buffer p s).toNat + 24 + Discv5.Action.RISCV64.used p s := by
  have valid := entry.bufferValid
  have space := Discv5.Action.RISCV64.allocation_fits (action_entry entry) (action_fits entry fits)
  have values := action_memory_values entry
  rw [values.used, values.capacity, (original_action_values entry).1, entry.capacityHeader] at space
  change (Discv5.Action.RISCV64.buffer p s).toNat + actual ≤ 2^64 at valid
  change 24 + Discv5.Action.RISCV64.used p s + length (packetLength p s) ≤ actual at space
  have allocated := rounded_ge (packetLength p s)
  change 56 + packetLength p s ≤ length (packetLength p s) at allocated
  have offsetBound : 24 + Discv5.Action.RISCV64.used p s < 2^64 := by omega
  have sumBound : (Discv5.Action.RISCV64.buffer p s).toNat +
      (24 + Discv5.Action.RISCV64.used p s) < 2^64 := by omega
  change (Discv5.Action.RISCV64.buffer p s + BitVec.ofNat 64 (24 + Discv5.Action.RISCV64.used p s)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetBound, Nat.mod_eq_of_lt sumBound]
  omega

theorem count_address_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (countRegion p s).base.toNat = (Discv5.Action.RISCV64.buffer p s).toNat + 16 := by
  have valid := entry.bufferValid
  have used := entry.usedFits
  change (Discv5.Action.RISCV64.buffer p s).toNat + actual ≤ 2^64 at valid
  change 24 + Discv5.Action.RISCV64.used p s ≤ actual at used
  change (Discv5.Action.RISCV64.buffer p s + 16#64).toNat = _
  rw [BitVec.toNat_add]
  change ((Discv5.Action.RISCV64.buffer p s).toNat + 16) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem output_index_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) {i : Nat} (inside : i < length (packetLength p s)) :
    ((outputRegion p s).base + BitVec.ofNat 64 i).toNat = (outputRegion p s).base.toNat + i := by
  have valid := (action_output_grant entry fits).2.1
  change (outputRegion p s).base.toNat + length (packetLength p s) ≤ 2^64 at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show (outputRegion p s).base.toNat + i < 2^64 by omega)]

theorem count_index_nat {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) {i : Nat} (inside : i < 8) :
    ((countRegion p s).base + BitVec.ofNat 64 i).toNat = (countRegion p s).base.toNat + i := by
  have valid := entry.bufferValid
  have used := entry.usedFits
  change (Discv5.Action.RISCV64.buffer p s).toNat + actual ≤ 2^64 at valid
  change 24 + Discv5.Action.RISCV64.used p s ≤ actual at used
  have start := count_address_nat entry
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show (countRegion p s).base.toNat + i < 2^64 by omega)]

theorem count_inside {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) {i : Nat} (inside : i < 8) :
    (countRegion p s).Contains ((countRegion p s).base + BitVec.ofNat 64 i) := by
  change (countRegion p s).base.toNat ≤ ((countRegion p s).base + BitVec.ofNat 64 i).toNat ∧
    ((countRegion p s).base + BitVec.ofNat 64 i).toNat < (countRegion p s).base.toNat + 8
  rw [count_index_nat entry inside]
  omega

theorem output_inside {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) {i : Nat} (inside : i < length (packetLength p s)) :
    (outputRegion p s).Contains ((outputRegion p s).base + BitVec.ofNat 64 i) := by
  change (outputRegion p s).base.toNat ≤ ((outputRegion p s).base + BitVec.ofNat 64 i).toNat ∧
    ((outputRegion p s).base + BitVec.ofNat 64 i).toNat < (outputRegion p s).base.toNat + length (packetLength p s)
  rw [output_index_nat entry fits inside]
  omega

theorem length_offset_addr (p : Placement) (s : Machine) (i : Nat) :
    lengthAddress p s + BitVec.ofNat 64 i = (outputRegion p s).base + BitVec.ofNat 64 (48 + i) := by
  unfold lengthAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

theorem count_before_output {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (contains : (countRegion p s).Contains a) :
    a.toNat < (outputRegion p s).base.toNat := by
  change (countRegion p s).base.toNat ≤ a.toNat ∧ a.toNat < (countRegion p s).base.toNat + 8 at contains
  rw [output_address_nat entry fits]
  rw [count_address_nat entry] at contains
  omega

theorem avoid_slice {p : Placement} {s : Machine} {actual : Nat} {base a : Address}
    (entry : Entry p actual s base) (fits : Fits p s) {off n : Nat}
    (room : off + n ≤ length (packetLength p s))
    (away : a.toNat < (outputRegion p s).base.toNat + off ∨
      (outputRegion p s).base.toNat + off + n ≤ a.toNat) :
    ¬(Region.mk ((outputRegion p s).base + BitVec.ofNat 64 off) n).Contains a := by
  intro hit
  change ((outputRegion p s).base + BitVec.ofNat 64 off).toNat ≤ a.toNat ∧
    a.toNat < ((outputRegion p s).base + BitVec.ofNat 64 off).toNat + n at hit
  have positive : 0 < n := by omega
  rw [output_index_nat entry fits (by omega : off < length (packetLength p s))] at hit
  omega

theorem replay_publishes {p : Placement} {s v c w d x : Machine} {actual : Nat} {base : Address}
    {destination : Discv5.SendPacket.Destination} {padding : Fin 32 → UInt8} {packet : ByteArray}
    (entry : Entry p actual s base) (fits : Fits p s) (acted : ActionReturned p s v base)
    (first : Frame p s c) (second : Frame p s d)
    (endpointDone : CopyResult p s c w (targetRegion s) (destinationEndpoint p s) (endpointResume base))
    (packetDone : CopyResult p s d x (recordLoan p s) (destinationData p s) (copyResume base))
    (memC : c.mem = v.mem)
    (memD : d.mem = (patchWord w (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem)
    (inputs : Inputs p s destination padding packet) :
    Published p s ⟨reservation p s, destination, padding, packet⟩ x := by
  let out := (outputRegion p s).base
  let written := patchWord w (p.physical (lengthAddress p s)) (cacheLengthWord p s)
  have viaC : view p c = view p v := by unfold view; rw [memC]
  have viaD : view p d = view p written := by unfold view; rw [memD]
  have now := action_invocation_result entry acted
  rw [if_pos fits] at now
  have room : 56 + packetLength p s ≤ length (packetLength p s) := rounded_ge _
  have eMiss (a : Address) (outOf : a.toNat < out.toNat + 16 ∨ out.toNat + 48 ≤ a.toNat) :
      ¬(destinationEndpoint p s).Contains a := avoid_slice entry fits (off := 16) (n := 32) (by omega) outOf
  have pMiss (a : Address) (outOf : a.toNat < out.toNat + 56 ∨ out.toNat + 56 + packetLength p s ≤ a.toNat) :
      ¬(destinationData p s).Contains a := avoid_slice entry fits (off := 56) (n := packetLength p s) room outOf
  have lMiss (a : Address) (outOf : a.toNat < out.toNat + 48 ∨ out.toNat + 56 ≤ a.toNat) :
      ∀ i < 8, a ≠ lengthAddress p s + BitVec.ofNat 64 i := by
    intro i hi eq
    have bound : 48 + i < length (packetLength p s) := by omega
    have natEq := congrArg BitVec.toNat (eq.trans (length_offset_addr p s i))
    rw [output_index_nat entry fits bound] at natEq
    change a.toNat = out.toNat + (48 + i) at natEq
    omega
  have keptP (a : Address) (owned : (Discv5.Action.RISCV64.bufferLoan p s).Contains a)
      (skip : ¬(destinationData p s).Contains a) :
      (view p x).byteAt a = (view p written).byteAt a := by
    rw [← viaD]
    exact keep_copy_byte entry fits (data_loans entry fits) packetDone owned skip
  have preserved (a : Address) (owned : (Discv5.Action.RISCV64.bufferLoan p s).Contains a)
      (eSkip : ¬(destinationEndpoint p s).Contains a) (pSkip : ¬(destinationData p s).Contains a)
      (lSkip : ∀ j < 8, a ≠ lengthAddress p s + BitVec.ofNat 64 j) :
      (view p x).byteAt a = (view p v).byteAt a := by
    rw [← viaC]
    exact (keptP a owned pSkip).trans ((let_length_unchanged_byte entry fits owned lSkip).trans
      (keep_copy_byte entry fits (endpoint_loans entry fits) endpointDone owned eSkip))
  have ownedOutput (i : Nat) (hi : i < length (packetLength p s)) :
      (Discv5.Action.RISCV64.bufferLoan p s).Contains (out + BitVec.ofNat 64 i) :=
    action_in_buffer entry fits (.inl (output_inside entry fits hi))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← now.2.1]
    apply mappedBytes_congr_at
    intro i hi
    let a := (countRegion p s).base + BitVec.ofNat 64 i
    have inside := count_inside entry hi
    have below : a.toNat < out.toNat := count_before_output entry fits inside
    exact preserved a (action_in_buffer entry fits (.inr inside))
      (eMiss a (.inl (by omega))) (pMiss a (.inl (by omega))) (lMiss a (.inl (by omega)))
  · intro i hi
    change i < 16 at hi
    have inside : i < length (packetLength p s) := by omega
    let a := out + BitVec.ofNat 64 i
    have position : a.toNat = out.toNat + i := output_index_nat entry fits inside
    exact (preserved a (ownedOutput i inside) (eMiss a (.inl (by omega))) (pMiss a (.inl (by omega)))
      (lMiss a (.inl (by omega)))).trans (now.2.2.1 i inside)
  · intro i
    have hi := i.isLt
    let a := out + BitVec.ofNat 64 (16 + i.val)
    have addressEq : out + BitVec.ofNat 64 endpointOffset + BitVec.ofNat 64 i.val = a := by
      unfold a
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    have inside : 16 + i.val < length (packetLength p s) := by omega
    have position : a.toNat = out.toNat + (16 + i.val) := output_index_nat entry fits inside
    have source := Discv5.RequestMessage.RISCV64.regionSpan entry.targetValid
      (offset := 0) (width := 32) (by change 0 + 32 ≤ 32; decide) i.val hi
    rw [show (targetRegion s).base + BitVec.ofNat 64 0 = targetPointer s from BitVec.add_zero _] at source
    have byte := copied_byte endpointDone (show i.val < (targetRegion s).size from hi) (show i.val < (destinationEndpoint p s).size from hi)
    change (view p w).byteAt (out + BitVec.ofNat 64 endpointOffset + BitVec.ofNat 64 i.val) = _ at byte
    rw [addressEq] at byte ⊢
    exact (keptP a (ownedOutput _ inside) (pMiss a (.inl (by omega)))).trans
      ((let_length_unchanged_byte entry fits (ownedOutput _ inside) (lMiss a (.inl (by omega)))).trans
        (byte.trans ((read_unchanged entry first (.inr (.inr (.inl source)))).trans (inputs.endpointBytes i))))
  · have byte (j : Nat) (hj : j < 8) :
      (view p x).byteAt (lengthAddress p s + BitVec.ofNat 64 j) = ((cacheLengthWord p s >>> (8*j)).setWidth 8) := by
      let a := lengthAddress p s + BitVec.ofNat 64 j
      have pos : a.toNat = out.toNat + (48+j) := by
        unfold a
        rw [length_offset_addr, output_index_nat entry fits (by omega)]
      exact (keptP a (action_in_buffer entry fits (.inl ((length_slot entry fits).1 j hj)))
        (pMiss a (.inl (by omega)))).trans (store_length_byte entry fits j hj)
    have size : cacheLengthWord p s = BitVec.ofNat 64 packet.size := by
      rw [inputs.packetLength]
      unfold cacheLengthWord packetLength
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    change mappedBytes (view p x) (lengthAddress p s) 8 = _
    rw [← size]
    apply BitVec.eq_of_getLsbD_eq
    intro bit within
    have octet : bit / 8 < 8 := by omega
    have sub : bit % 8 < 8 := by omega
    have split : 8 * (bit / 8) + bit % 8 = bit := by omega
    have get := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
      (Discv5.IPLAN.RISCV64.mapped_octet (view p x) (lengthAddress p s) (bit / 8) octet)
    dsimp only at get
    rw [BitVec.getLsbD_extractLsb'] at get
    simp only [sub, decide_true, Bool.true_and, split] at get
    rw [get, byte _ octet]
    simp [BitVec.getLsbD_ushiftRight, sub, split]
  · intro i hi
    have within : i < packetLength p s := inputs.packetLength ▸ hi
    have byte := copied_byte packetDone (show i < (recordLoan p s).size from within)
      (show i < (destinationData p s).size from within)
    have source := Discv5.RequestMessage.RISCV64.regionSpan (record_valid entry)
      (offset := 0) (width := packetLength p s) (by simp [recordLoan]) i within
    rw [BitVec.add_zero] at source
    exact byte.trans ((read_unchanged entry second (.inr (.inr (.inr (.inr source))))).trans (inputs.packetBytes i hi))
  · intro i lo hi
    change dataOffset + packet.size ≤ i at lo
    rw [inputs.packetLength] at lo
    change 56 + packetLength p s ≤ i at lo
    let a := out + BitVec.ofNat 64 i
    have position : a.toNat = out.toNat + i := output_index_nat entry fits hi
    have zero := now.2.2.1 i hi
    unfold Action.Reservation.byte Action.actionHeader at zero
    rw [if_neg (by omega : ¬i < 8), if_neg (by omega : ¬i < 16)] at zero
    exact (preserved a (ownedOutput _ hi) (eMiss a (.inr (by omega))) (pMiss a (.inr (by omega)))
      (lMiss a (.inr (by omega)))).trans zero

end Discv5.SendPacket.RISCV64
