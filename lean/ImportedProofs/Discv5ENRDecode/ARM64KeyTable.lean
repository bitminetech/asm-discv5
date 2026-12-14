import Models.Discv5ENRDecodeARM64Image

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

def keyTableAddress (base : BitVec 64) : BitVec 64 := base + BitVec.ofNat 64 keyTableOffset

/-- Read-only image data covered by the executable map immediately after
the fetched words. The byte positions are relative to the entry. -/
def KeyTableLoaded (base : BitVec 64) (m : Memory) : Prop :=
  ∀ i, (h : i < keyTable.length) →
    let a := keyTableAddress base + BitVec.ofNat 64 i
    m.read8 a = keyTable[i].toBitVec ∧ m.perm a = some .rx ∧ m.isLazyFree a = false

theorem KeyTableLoaded.ofCells {base : BitVec 64} {m n : Memory}
    (loaded : KeyTableLoaded base m)
    (same : ∀ i < keyTable.length, n.cells (keyTableAddress base + BitVec.ofNat 64 i) =
      m.cells (keyTableAddress base + BitVec.ofNat 64 i)) :
    KeyTableLoaded base n := by
  intro i h
  simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same i h] using loaded i h

theorem KeyTableLoaded.canRead {base : BitVec 64} {m : Memory} (loaded : KeyTableLoaded base m)
    (off count : Nat) (inside : off + count ≤ keyTable.length) :
    m.canRead (keyTableAddress base + BitVec.ofNat 64 off) count = true := by
  induction count generalizing off with
  | zero => rfl
  | succ count ih =>
    have atOff := (loaded off (by omega)).2
    have tail := ih (off + 1) (by omega)
    have next : keyTableAddress base + BitVec.ofNat 64 off + 1#64 =
        keyTableAddress base + BitVec.ofNat 64 (off + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, atOff.1, atOff.2,
      Option.r, Perm.rx, Bool.not_false, Bool.true_and, next] at tail ⊢
    exact tail

private theorem KeyTableLoaded.byte {base : BitVec 64} {m : Memory} (loaded : KeyTableLoaded base m)
    (off : Nat) (inside : off < keyTable.length) :
    m.read8 (keyTableAddress base + BitVec.ofNat 64 off) = keyTable[off].toBitVec :=
  (loaded off inside).1

private theorem KeyTableLoaded.read16 {base : BitVec 64} {m : Memory} (loaded : KeyTableLoaded base m)
    (off : Nat) (inside : off + 2 ≤ keyTable.length) :
    m.read16 (keyTableAddress base + BitVec.ofNat 64 off) =
      (keyTable[off + 1]'(by omega)).toBitVec ++ (keyTable[off]'(by omega)).toBitVec := by
  have next : keyTableAddress base + BitVec.ofNat 64 off + 1#64 =
      keyTableAddress base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  simp only [Memory.read16, BitVec.add_zero, next, loaded.byte _ (by omega : off + 1 < keyTable.length),
    loaded.byte _ (by omega : off < keyTable.length)]

private theorem KeyTableLoaded.read32 {base : BitVec 64} {m : Memory} (loaded : KeyTableLoaded base m)
    (off : Nat) (inside : off + 4 ≤ keyTable.length) :
    m.read32 (keyTableAddress base + BitVec.ofNat 64 off) =
      (keyTable[off + 3]'(by omega)).toBitVec ++ (keyTable[off + 2]'(by omega)).toBitVec ++
      (keyTable[off + 1]'(by omega)).toBitVec ++ (keyTable[off]'(by omega)).toBitVec := by
  have next (i : Nat) : keyTableAddress base + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
      keyTableAddress base + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  simp only [Memory.read32, BitVec.add_zero, next 1, next 2, next 3,
    loaded.byte _ (by omega : off < keyTable.length),
    loaded.byte _ (by omega : off + 1 < keyTable.length),
    loaded.byte _ (by omega : off + 2 < keyTable.length),
    loaded.byte _ (by omega : off + 3 < keyTable.length)]

/-- Constants compared by the linked native dispatch, including the pad
byte in each of the three-character key loads. -/
theorem KeyTableLoaded.names {base : BitVec 64} {m : Memory} (loaded : KeyTableLoaded base m) :
    let table := keyTableAddress base
    m.read16 table = 0x6469 ∧
    m.read16 (table + 2#64) = 0x3476 ∧
    m.read16 (table + 4#64) = 0x7069 ∧
    m.read32 (table + 8#64) = 0x00706475 ∧
    m.read32 (table + 12#64) = 0x00367069 ∧
    m.read32 (table + 16#64) = 0x36706475 ∧
    m.read64 (table + 24#64) = 0x6b36353270636573 ∧
    m.read8 (table + 32#64) = 0x31 := by
  have id := loaded.read16 0 (by decide)
  have secp (i : Nat) : keyTableAddress base + 24#64 + BitVec.ofNat 64 i =
      keyTableAddress base + BitVec.ofNat 64 (24 + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨by simpa only [BitVec.add_zero] using id, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [loaded.read16 2 (by decide)]
    decide +kernel
  · rw [loaded.read16 4 (by decide)]
    decide +kernel
  · rw [loaded.read32 8 (by decide)]
    decide +kernel
  · rw [loaded.read32 12 (by decide)]
    decide +kernel
  · rw [loaded.read32 16 (by decide)]
    decide +kernel
  ·
    change m.read64 (keyTableAddress base + 24#64) = 0x6b36353270636573
    simp only [Memory.read64, BitVec.add_zero, secp 1, secp 2, secp 3, secp 4, secp 5, secp 6, secp 7,
    loaded.byte 24 (by decide), loaded.byte 25 (by decide), loaded.byte 26 (by decide),
    loaded.byte 27 (by decide), loaded.byte 28 (by decide), loaded.byte 29 (by decide),
    loaded.byte 30 (by decide), loaded.byte 31 (by decide)]
    rfl
  · exact loaded.byte 32 (by decide)

end Discv5.ENRDecode.ARM64
