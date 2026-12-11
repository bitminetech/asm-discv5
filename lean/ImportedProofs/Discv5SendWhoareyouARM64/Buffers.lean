import ImportedProofs.Discv5SendWhoareyouARM64.Callees
import ImportedProofs.Discv5SendWhoareyouARM64.CTRActual

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.ARM64.Imported (address_delta address_reconstruct write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open Discv5.Copy.ARM64 (readBytes readBytes_length readBytes_append Within)

set_option maxRecDepth 4096

private theorem word_self (m : Memory) (ptr word : Address) :
    (m.write64 ptr word).read64 ptr = word := by
  simpa [writeWords] using writeWords_word m ptr (fun _ => word) 1 0 (by decide) (by decide)

private theorem word_separate (m : Memory) (base word : Address) {left right : Nat}
    (hl : left + 8 ≤ 2^64) (hr : right + 8 ≤ 2^64)
    (apart : left + 8 ≤ right ∨ right + 8 ≤ left) :
    (m.write64 (base + BitVec.ofNat 64 right) word).read64 (base + BitVec.ofNat 64 left) =
      m.read64 (base + BitVec.ofNat 64 left) := by
  apply read64_eq_of_cells
  intro i
  have bound := i.isLt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply write64_cells_outside
  by_contra! near
  let delta := (base + BitVec.ofNat 64 (left + i.val) - (base + BitVec.ofNat 64 right)).toNat
  have atByte := address_reconstruct (base + BitVec.ofNat 64 right) (base + BitVec.ofNat 64 (left + i.val))
  change (base + BitVec.ofNat 64 right) + BitVec.ofNat 64 delta = base + BitVec.ofNat 64 (left + i.val) at atByte
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at atByte
  have d : delta < 8 := near
  have values := congrArg BitVec.toNat atByte
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show right + delta < 2^64 by omega),
    Nat.mod_eq_of_lt (show left + i.val < 2^64 by omega)] at values
  omega

theorem listHeader_words (m : Memory) (ptr extent count : Address) :
    (listHeader m ptr extent count).read64 ptr = extent ∧
      (listHeader m ptr extent count).read64 (ptr + 8#64) = 24#64 ∧
      (listHeader m ptr extent count).read64 (ptr + 16#64) = count := by
  unfold listHeader
  constructor
  · have eq := word_separate ((m.write64 (ptr + 16#64) count).write64 ptr extent) ptr 24#64
      (left := 0) (right := 8) (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at eq
    exact eq.trans (word_self (m.write64 (ptr + 16#64) count) ptr extent)
  · refine ⟨word_self _ _ _, ?_⟩
    apply Eq.trans (word_separate _ ptr _ (left := 16) (right := 8) (by decide) (by decide) (by decide))
    have eq := word_separate (m.write64 (ptr + 16#64) count) ptr extent
      (left := 16) (right := 0) (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at eq
    exact eq.trans (word_self m (ptr + 16#64) count)

private theorem far (ptr p : Address) {width : Nat} (outside : ¬ Within ptr width p) :
    width ≤ (p - ptr).toNat := by
  by_contra! fitted
  exact outside ⟨(p - ptr).toNat, fitted, (address_reconstruct _ _).symm⟩

theorem listHeader_outside (m : Memory) (ptr extent count p : Address)
    (outside : ¬ Within ptr 24 p) : (listHeader m ptr extent count).cells p = m.cells p := by
  have separate (off : Nat) (bound : off + 8 ≤ 24) : ¬ Within (ptr + BitVec.ofNat 64 off) 8 p := by
    rintro ⟨i, small, atOffset⟩
    apply outside
    exact ⟨off + i, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact atOffset⟩
  exact (write64_cells_outside _ (ptr + 8#64) p _ (far _ _ (separate 8 (by decide)))).trans
    ((write64_cells_outside _ ptr p _ (by simpa using far _ _ (separate 0 (by decide)))).trans
      (write64_cells_outside _ (ptr + 16#64) p _ (far _ _ (separate 16 (by decide)))))

theorem readBytes_get (m : Memory) (ptr : Address) (n i : Nat) (inside : i < n) :
    (readBytes m ptr n)[i]'(by rwa [readBytes_length]) = m.read8 (ptr + BitVec.ofNat 64 i) := by
  induction n generalizing ptr i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      simp only [readBytes, List.getElem_cons_succ]
      have next := ih (ptr + 1#64) i (by omega)
      refine next.trans ?_
      rw [Nat.add_comm i 1, BitVec.ofNat_add, ← BitVec.add_assoc]

theorem readBytes_preserved {before after : Memory} (ptr : Address) (width : Nat)
    (stable : ∀ p, Within ptr width p → after.cells p = before.cells p) :
    readBytes after ptr width = readBytes before ptr width := by
  apply List.ext_get
  · simp only [readBytes_length]
  · intro i hafter hbefore
    change (readBytes after ptr width)[i] = (readBytes before ptr width)[i]

    rw [readBytes_length] at hafter hbefore
    rw [readBytes_get after ptr width i hafter, readBytes_get before ptr width i hbefore]
    unfold Memory.read8
    rw [stable _ ⟨i, hafter, rfl⟩]

theorem readBytes_bitvec (m : Memory) (ptr : Address) (value : List UInt8)
    (encoded : ∀ i (inside : i < value.length), m.read8 (ptr + BitVec.ofNat 64 i) = value[i].toBitVec) :
    readBytes m ptr value.length = value.map UInt8.toBitVec := by
  apply List.ext_get
  · rw [readBytes_length, List.length_map]
  · intro i hread hmap
    change (readBytes m ptr value.length)[i] = (value.map UInt8.toBitVec)[i]

    have within : i < value.length := by rwa [readBytes_length] at hread
    rw [readBytes_get m ptr value.length i within, List.getElem_map, encoded i within]

theorem copy_entry {s : State}
    (code : Discv5.Copy.ARM64.ImageLoaded s.pc s.mem) (running : s.status = .Running)
    (stack : s.sp.toNat % 16 = 0) (returnAligned : (s.readReg64 .lr).toNat % 4 = 0)
    (returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true)
    (returnOutside : ¬ Within s.pc 48 (s.readReg64 .lr))
    (codeValid : (⟨s.pc, 48⟩ : Discv5.Baseline.Region).Valid)
    (dstValid : (⟨s.readReg64 .x0, (s.readReg64 .x2).toNat⟩ : Discv5.Baseline.Region).Valid)
    (srcValid : (⟨s.readReg64 .x1, (s.readReg64 .x2).toNat⟩ : Discv5.Baseline.Region).Valid)
    (dst : s.mem.canWrite (s.readReg64 .x0) (s.readReg64 .x2).toNat = true)
    (src : s.mem.canRead (s.readReg64 .x1) (s.readReg64 .x2).toNat = true)
    (codeSeparate : ∀ p, Within s.pc 48 p → ¬ Within (s.readReg64 .x0) (s.readReg64 .x2).toNat p)
    (buffersSeparate : ∀ p, Within (s.readReg64 .x1) (s.readReg64 .x2).toNat p →
      ¬ Within (s.readReg64 .x0) (s.readReg64 .x2).toNat p) : Discv5.Copy.ARM64.Entry s :=
  ⟨⟨⟨code, running, returnOutside⟩, rfl, dst, src, codeSeparate, buffersSeparate⟩,
    codeValid, srcValid, dstValid, stack, returnAligned, returnExecutable⟩

theorem readBytes_value {m : Memory} {ptr : Address} {data : List UInt8} {n : Nat}
    (known : readBytes m ptr n = data.map UInt8.toBitVec) (i : Nat) (inside : i < n) :
    m.read8 (ptr + BitVec.ofNat 64 i) = data[i]!.toBitVec := by
  have sized := congrArg List.length known
  rw [readBytes_length, List.length_map] at sized
  have hi : i < data.length := sized ▸ inside
  have bounds : i < (readBytes m ptr n).length := by rwa [readBytes_length]
  have same := congrArg (fun bytes : List (BitVec 8) => bytes[i]!) known
  change (readBytes m ptr n)[i]! = (data.map UInt8.toBitVec)[i]! at same

  have mapped : i < (data.map UInt8.toBitVec).length := by rwa [List.length_map]
  rw [getElem!_pos (readBytes m ptr n) i bounds, getElem!_pos (data.map UInt8.toBitVec) i mapped,
    List.getElem_map, readBytes_get m ptr n i inside] at same
  rwa [getElem!_pos data i hi]

theorem encoded_maskInput (m : Memory) (ptr : Address) (challenge : Challenge)
    (extent : m.read64 ptr = 72#64) (offset : m.read64 (ptr + 8#64) = 24#64)
    (count : m.read64 (ptr + 16#64) = 47#64)
    (payload : readBytes m (ptr + 24#64) 47 = challenge.headerBytes.map UInt8.toBitVec) :
    Crypto.HMACSHA256.EncodedByteList m ptr (Challenge.inputList challenge) := by
  refine ⟨extent, offset, ?_, ?_⟩
  · change m.read64 (ptr + 16#64) = BitVec.ofNat 64 challenge.headerBytes.toArray.size
    rwa [List.size_toArray, header_size]
  · intro i
    have bound := i.isLt
    change i.val < challenge.headerBytes.toArray.size at bound
    rw [List.size_toArray, header_size] at bound
    have value := readBytes_value payload i.val bound
    have index : i.val < challenge.headerBytes.length := by rwa [header_size]
    rw [getElem!_pos challenge.headerBytes i.val index] at value
    change m.read8 (ptr + BitVec.ofNat 64 (24 + i.val)) =
      (ByteArray.mk challenge.headerBytes.toArray)[i.val]!.toBitVec
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [getElem!_pos (ByteArray.mk challenge.headerBytes.toArray) i.val i.isLt]
    change _ = challenge.headerBytes.toArray[i.val].toBitVec
    simpa only [List.getElem_toArray] using value

theorem encoded_maskOutput (m : Memory) (ptr : Address) (challenge : Challenge)
    (encoded : Crypto.HMACSHA256.EncodedByteList m ptr (Challenge.outputList challenge)) :
    readBytes m (ptr + 24#64) 47 = challenge.maskedHeader.data.toList.map UInt8.toBitVec := by
  have size : challenge.maskedHeader.data.toList.length = 47 := by
    rw [Array.length_toList]
    change challenge.maskedHeader.size = 47
    rw [Challenge.maskedHeader, Crypto.Reference.aes128CtrXor_size]
    change challenge.headerBytes.toArray.size = 47
    rw [List.size_toArray, header_size]
  rw [← size]
  apply readBytes_bitvec
  intro i hi
  have data := encoded.bytes ⟨i, hi⟩
  change m.read8 (ptr + BitVec.ofNat 64 (24 + i)) = challenge.maskedHeader[i]!.toBitVec at data
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at data
  rw [getElem!_pos challenge.maskedHeader i hi] at data
  change _ = challenge.maskedHeader.data[i].toBitVec at data
  simpa only [Array.getElem_toList] using data

end Discv5.SendWhoareyou.ARM64
