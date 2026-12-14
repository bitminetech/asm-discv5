import ImportedProofs.Discv5ENRDecode.ARM64LockedPairSpans
import ImportedProofs.Discv5ENRDecode.ARM64OptionalFieldOutput

namespace Discv5.ENRDecode.ARM64

open Arm64
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Copy.ARM64 (readBytes readBytes_append)
open Discv5.Bucket.ARM64 (wordBytes)
open Discv5.SessionPut.ARM64 (read_bytes_range word_bytes_read64)

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000

private theorem wordBytes_natural (n : Nat) (fits : n < 2 ^ 64) :
    wordBytes (BitVec.ofNat 64 n) = (littleEndian 8 n).map UInt8.toBitVec := by
  unfold wordBytes littleEndian
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from by decide]
  simp only [List.map_cons, List.map_nil, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits, Nat.shiftRight_eq_div_pow]
  rfl

private theorem readDigest (m : Memory) (out : BitVec 64) :
    readBytes m out 32 = (memoryBytes32 m out).toArray.toList := by
  rw [read_bytes_range]
  apply List.ext_getElem
  · simp
  · intro i first last
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, Vector.getElem_toArray,
      memoryBytes32, Vector.getElem_ofFn]

private theorem publishedAddress {width room : Nat} (addr : Option (Vector UInt8 width))
    (fits : width ≤ room) :
    (addressField room addr).map UInt8.toBitVec =
      (addr.map (fun a => a.toArray.toList.map UInt8.toBitVec)).getD (List.replicate width 0#8) ++
        List.replicate (room - width) 0#8 := by
  cases addr with
  | none =>
    simp only [addressField, Option.map_none, Option.getD_none, List.length_nil, Nat.sub_zero,
      List.nil_append, List.map_replicate]
    rw [← List.replicate_add, show width + (room - width) = room by omega]
    rfl
  | some f =>
    simp [addressField]

private theorem publishedPort (port : Option UInt16) :
    (port.map (fun x => wordBytes (BitVec.ofNat 64 x.toNat))).getD (List.replicate 8 0#8) =
      (littleEndian 8 (port.map UInt16.toNat |>.getD 0)).map UInt8.toBitVec := by
  cases port with
  | none => rfl
  | some port =>
    exact wordBytes_natural _ (by have := port.toNat_lt; omega)

private theorem publishedSpans {m : Memory} {out : BitVec 64}
    {spans : List PairSpan} {i : Nat}
    (matched : ∀ k (hk : k < spans.length), readBytes m (out + BitVec.ofNat 64 (136 + 24 * (i + k))) 24 =
      spans[k].publish.map UInt8.toBitVec) :
    readBytes m (out + BitVec.ofNat 64 (136 + 24 * i)) (24 * spans.length) =
      (spans.flatMap PairSpan.publish).map UInt8.toBitVec := by
  induction spans generalizing i with
  | nil => rfl
  | cons span tail ih =>
    simp only [List.length_cons, Nat.mul_succ, List.flatMap_cons, List.map_append]
    rw [Nat.add_comm (24 * tail.length) 24, readBytes_append, BitVec.add_assoc, ← BitVec.ofNat_add]
    have first := matched 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at first
    rw [first]
    apply congrArg (span.publish.map UInt8.toBitVec ++ ·)
    rw [show 136 + 24 * i + 24 = 136 + 24 * (i + 1) by omega]
    refine ih (fun k hi => ?_)
    have value := matched (k + 1) (by simpa using hi)
    rw [show i + (k + 1) = i + 1 + k by omega] at value
    exact value

theorem PublishedLockedPairTail.readPublished {m : Memory} {out : BitVec 64} {checked : CheckedRecord}
    (tail : PublishedLockedPairTail out m checked.record) :
    ∃ spans, recordSpans checked.record = .ok spans ∧
      spans.length = checked.record.pairs.length ∧
      readBytes m (out + 136#64) 3072 =
        ((spans.flatMap PairSpan.publish) ++ List.replicate (24 * (128 - spans.length)) 0).map UInt8.toBitVec := by
  obtain ⟨spans, calculated, size, matched⟩ := tail.used
  refine ⟨spans, calculated, size, ?_⟩
  have fit : spans.length ≤ 128 := size ▸ tail.countFits
  have total : 3072 = 24 * spans.length + 24 * (128 - spans.length) := by omega
  rw [total, readBytes_append, show 136#64 = BitVec.ofNat 64 136 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  have used := publishedSpans (i := 0) (by simpa using matched)
  change readBytes m (out + 136#64) (24 * spans.length) = _ at used
  rw [used, List.map_append, List.map_replicate]
  refine congrArg ((spans.flatMap PairSpan.publish).map UInt8.toBitVec ++ ·)
    (zero_readSlice (fun i lower upper => tail.unused i (by omega) (by omega)))

theorem checked_allBytes {out : Crypto.Baseline.Region} {final : State} {record : CheckedRecord}
    (prefixBytes : checkedPrefix out final (.checked record))
    (endpoints : ObservedEndpoints out.base final.mem (checkedEndpointBytes record))
    (gap : readBytes final.mem (out.base + 65#64) 7 = List.replicate 7 0#8)
    (tail : PublishedLockedPairTail out.base final.mem record.record) :
    ∃ bytes, record.publish = .ok bytes ∧ readBytes final.mem out.base 3208 = bytes.map UInt8.toBitVec := by
  obtain ⟨spans, spanResult, spanCount, pairBytes⟩ := tail.readPublished (checked := record)
  unfold CheckedRecord.publish
  rw [show recordSpans record.record = .ok spans from spanResult]
  simp only [bind, Except.bind, pure, Except.pure]
  refine ⟨_, rfl, ?_⟩
  obtain ⟨node, pubkey, seq, count⟩ := prefixBytes
  have nodeBytes := congrArg (fun v : Vector (BitVec 8) 32 => v.toArray.toList) node
  dsimp only at nodeBytes
  rw [← readDigest] at nodeBytes
  have nodeBytes' : readBytes final.mem out.base 32 = record.nodeId.toArray.toList.map UInt8.toBitVec := by
    simpa using nodeBytes
  have keyBytes : readBytes final.mem (out.base + 32#64) 33 = record.publicKey.data.toList.map UInt8.toBitVec := by
    have contents := congrArg (List.map UInt8.toBitVec) pubkey
    simpa [publishedKeyBytes, List.map_map, Function.comp_def] using contents
  have seqBytes : readBytes final.mem (out.base + 72#64) 8 = (littleEndian 8 record.record.seq.toNat).map UInt8.toBitVec := by
    rw [← word_bytes_read64, seq]
    have cast : record.record.seq.toBitVec = BitVec.ofNat 64 record.record.seq.toNat :=
      (BitVec.ofNat_toNat 64 record.record.seq.toBitVec).symm
    rw [cast]
    exact wordBytes_natural _ record.record.seq.toNat_lt
  have countBytes : readBytes final.mem (out.base + 128#64) 8 = (littleEndian 8 spans.length).map UInt8.toBitVec := by
    rw [← word_bytes_read64, count, spanCount, wordBytes_natural _ (by have := tail.countFits; omega)]
  have maskBytes : readBytes final.mem (out.base + 120#64) 8 = (littleEndian 8 record.presence).map UInt8.toBitVec := by
    rw [← word_bytes_read64, endpoints.presence, checkedEndpointMask, wordBytes_natural _]
    unfold CheckedRecord.presence
    have ip := Bool.toNat_le record.ipv4.isSome
    have ip6 := Bool.toNat_le record.ipv6.isSome
    have udp := Bool.toNat_le record.udp4.isSome
    have udp6 := Bool.toNat_le record.udp6.isSome
    omega
  have ip4 := endpoints.field .ipv4
  have udp4 := endpoints.field .udp4
  have ip6 := endpoints.field .ipv6
  have udp6 := endpoints.field .udp6
  change readBytes final.mem (out.base + 80#64) 4 = _ at ip4
  change readBytes final.mem (out.base + 88#64) 8 = _ at udp4
  change readBytes final.mem (out.base + 96#64) 16 = _ at ip6
  change readBytes final.mem (out.base + 112#64) 8 = _ at udp6
  rw [show 3208 = 32 + (33 + (7 + (8 + (4 + (4 + (8 + (16 + (8 + (8 + (8 + 3072)))))))))) from rfl]
  simp only [readBytes_append, BitVec.add_assoc, ← BitVec.ofNat_add, List.map_append,
    List.map_replicate]
  change readBytes final.mem out.base 32 ++ (readBytes final.mem (out.base + 32#64) 33 ++
    (readBytes final.mem (out.base + 65#64) 7 ++ (readBytes final.mem (out.base + 72#64) 8 ++
    (readBytes final.mem (out.base + 80#64) 4 ++ (readBytes final.mem (out.base + 84#64) 4 ++
    (readBytes final.mem (out.base + 88#64) 8 ++ (readBytes final.mem (out.base + 96#64) 16 ++
    (readBytes final.mem (out.base + 112#64) 8 ++ (readBytes final.mem (out.base + 120#64) 8 ++
    (readBytes final.mem (out.base + 128#64) 8 ++ readBytes final.mem (out.base + 136#64) 3072)))))))))) = _
  rw [nodeBytes', keyBytes, gap, seqBytes, ip4, endpoints.padding, udp4, ip6, udp6, maskBytes, countBytes, pairBytes]
  simp only [publishedAddress record.ipv4 (show 4 ≤ 8 by decide),
    publishedAddress record.ipv6 (show 16 ≤ 16 by decide), checkedEndpointBytes, EndpointSlot.width,
    publishedPort, Nat.sub_self, List.replicate_zero, List.append_nil, List.map_append, List.map_replicate, List.append_assoc]
  rfl

/-- The ABI publication of every byte of a successfully authenticated record. -/
def checkedPublication (out : Crypto.Baseline.Region) (final : State) : Outcome → Prop
  | .checked record =>
    ∃ bytes, record.publish = .ok bytes ∧ readBytes final.mem out.base 3208 = bytes.map UInt8.toBitVec
  | _ => True

end Discv5.ENRDecode.ARM64
