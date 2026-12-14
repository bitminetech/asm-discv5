import ImportedProofs.Discv5ENRDecode.ARM64RequiredFieldBytes

namespace Discv5.ENRDecode.ARM64

open Arm64
open Rlp.Reference
open EthLib.Networking.Enr (KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

private theorem appendComponents {w v : Nat} {a b : BitVec w} {c d : BitVec v} :
    a ++ c = b ++ d ↔ a = b ∧ c = d := by
  constructor
  · intro same
    have high := congrArg (fun x : BitVec (w + v) => x.extractLsb' v w) same
    have low := congrArg (fun x : BitVec (w + v) => x.extractLsb' 0 v) same
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using high,
      by simpa only [BitVec.extractLsb'_append_eq_right] using low⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem nativeName2 (m : Memory) (p : BitVec 64) :
    m.read16 p = 0x7069#16 ↔ readPayload m p 0 = 0x69#8 ∧ readPayload m p 1 = 0x70#8 := by
  change m.read8 (p + 1#64) ++ m.read8 (p + 0#64) = 0x70#8 ++ 0x69#8 ↔ _
  unfold readPayload
  rw [appendComponents, and_comm]

def nativeName3 (m : Memory) (p : BitVec 64) : BitVec 32 :=
  (m.read16 p).zeroExtend 32 ||| ((m.read8 (p + 2#64)).zeroExtend 32 <<< 16)

private theorem nativeName3_eq (m : Memory) (p : BitVec 64) {a b c : BitVec 8} :
    nativeName3 m p = 0#8 ++ c ++ b ++ a ↔
      readPayload m p 0 = a ∧ readPayload m p 1 = b ∧ readPayload m p 2 = c := by
  unfold nativeName3 readPayload
  let x := m.read8 (p + 0#64)
  let y := m.read8 (p + 1#64)
  let z := m.read8 (p + 2#64)
  change (y ++ x).setWidth 32 ||| (z.setWidth 32 <<< (16 : Nat)) = _ ↔ x = a ∧ y = b ∧ z = c
  have joined : (z ++ (y ++ x)).setWidth 32 = (z.setWidth 32 <<< (16 : Nat)) ||| (y ++ x).setWidth 32 :=
    BitVec.setWidth_append_eq_shiftLeft_setWidth_or
  rw [BitVec.or_comm, ← joined, BitVec.setWidth_eq_append (by decide)]
  change 0#8 ++ (z ++ (y ++ x)) = 0#8 ++ c ++ b ++ a ↔ _
  have assoc : 0#8 ++ c ++ b ++ a = 0#8 ++ (c ++ (b ++ a)) := by
    rw [BitVec.append_assoc, BitVec.append_assoc]
    simp
  rw [assoc, BitVec.append_right_inj, appendComponents, appendComponents]
  tauto

private theorem nativeName4 (m : Memory) (p : BitVec 64) :
    m.read32 p = 0x36706475#32 ↔
      readPayload m p 0 = 0x75#8 ∧ readPayload m p 1 = 0x64#8 ∧
      readPayload m p 2 = 0x70#8 ∧ readPayload m p 3 = 0x36#8 := by
  change m.read8 (p + 3#64) ++ m.read8 (p + 2#64) ++ m.read8 (p + 1#64) ++ m.read8 (p + 0#64) =
    0x36#8 ++ 0x70#8 ++ 0x64#8 ++ 0x75#8 ↔ _
  unfold readPayload
  repeat rw [appendComponents]
  tauto

theorem fieldWordIP {m encoded off wire row}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size) :
    wireRowBytes wire row = KEY_IP ↔
      row.length = 2 ∧ m.read16 (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) =
        0x7069#16 := by
  let p := encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset
  rw [rowBytes_eq_iff input fit, nativeName2]
  change row.length = 2 ∧ (∀ i, (h : i < KEY_IP.size) → readPayload m p i = KEY_IP[i].toBitVec) ↔ _
  refine and_congr_right fun _ => ⟨fun reads => ⟨reads 0 (by decide), reads 1 (by decide)⟩, ?_⟩
  rintro ⟨a, b⟩ i h
  change i < 2 at h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact a
  · exact b

private theorem fieldWordName3 {m encoded off wire row}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size)
    (a b c : UInt8) :
    wireRowBytes wire row = ⟨#[a, b, c]⟩ ↔
      row.length = 3 ∧ nativeName3 m (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) =
        0#8 ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec := by
  let p := encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset
  rw [rowBytes_eq_iff input fit, nativeName3_eq]
  change row.length = 3 ∧
    (∀ i, (h : i < (⟨#[a,b,c]⟩ : ByteArray).size) → readPayload m p i = (⟨#[a,b,c]⟩ : ByteArray)[i].toBitVec) ↔ _
  refine and_congr_right fun _ => ⟨fun reads => ⟨reads 0 (by change 0 < 3; decide), reads 1 (by change 1 < 3; decide),
      reads 2 (by change 2 < 3; decide)⟩, ?_⟩
  rintro ⟨first, second, third⟩ i h
  change i < 3 at h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact first
  · exact second
  · exact third

theorem fieldWordIP6 {m encoded off wire row}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size) :
    wireRowBytes wire row = KEY_IP6 ↔
      row.length = 3 ∧ nativeName3 m (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) =
        0x00367069#32 :=
  fieldWordName3 input fit 0x69 0x70 0x36

theorem fieldWordUDP {m encoded off wire row}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size) :
    wireRowBytes wire row = KEY_UDP ↔
      row.length = 3 ∧ nativeName3 m (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) =
        0x00706475#32 :=
  fieldWordName3 input fit 0x75 0x64 0x70

theorem fieldWordUDP6 {m encoded off wire row}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size) :
    wireRowBytes wire row = KEY_UDP6 ↔
      row.length = 4 ∧ m.read32 (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) =
        0x36706475#32 := by
  let p := encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset
  rw [rowBytes_eq_iff input fit, nativeName4]
  change row.length = 4 ∧ (∀ i, (h : i < KEY_UDP6.size) → readPayload m p i = KEY_UDP6[i].toBitVec) ↔ _
  refine and_congr_right fun _ =>
    ⟨fun reads => ⟨reads 0 (by decide), reads 1 (by decide), reads 2 (by decide), reads 3 (by decide)⟩, ?_⟩
  rintro ⟨a, b, c, d⟩ i h
  change i < 4 at h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d

theorem optionalFieldNames {m encoded off wire row} {s : State}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size)
    (mem : s.mem = m) (ptr : s.readReg64 .x14 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset)
    (width : (s.readReg64 .x15).toNat = row.length) :
    ((fieldCase s = .ipv4 ∧ s.mem.read16 (s.readReg64 .x14) = 0x7069#16) ↔ wireRowBytes wire row = KEY_IP) ∧
    (fieldCase s = .ipv6 ↔ wireRowBytes wire row = KEY_IP6) ∧
    (fieldCase s = .udp4 ↔ wireRowBytes wire row = KEY_UDP) ∧
    (fieldCase s = .udp6 ↔ wireRowBytes wire row = KEY_UDP6) := by
  have widthTwo : s.readReg64 .x15 = 2#64 ↔ row.length = 2 := by
    rw [← BitVec.toNat_inj, width]; rfl
  have widthThree : s.readReg64 .x15 = 3#64 ↔ row.length = 3 := by
    rw [← BitVec.toNat_inj, width]; rfl
  have widthFour : s.readReg64 .x15 = 4#64 ↔ row.length = 4 := by
    rw [← BitVec.toNat_inj, width]; rfl
  have three : wireKey3 s = nativeName3 m (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) := by
    unfold wireKey3 nativeName3
    rw [mem, ptr]
  have two : s.mem.read16 (s.readReg64 .x14) =
      m.read16 (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) := by rw [mem, ptr]
  have four : s.mem.read32 (s.readReg64 .x14) =
      m.read32 (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) := by rw [mem, ptr]
  rw [fieldWordIP input fit, fieldWordIP6 input fit, fieldWordUDP input fit, fieldWordUDP6 input fit,
    ← two, ← three, ← four, ← widthTwo, ← widthThree, ← widthFour]
  clear widthFour widthThree widthTwo four three two ptr mem input fit width
  unfold fieldCase
  generalize s.readReg64 .x15 = keyWidth
  generalize s.mem.read16 (s.readReg64 .x14) = key2
  generalize wireKey3 s = key3
  generalize s.mem.read32 (s.readReg64 .x14) = key4
  split
  · split
    · split <;> simp_all
    · simp_all
  · split
    · split
      · simp_all
      · split <;> simp_all
    · split
      · split <;> simp_all
      · split
        · split <;> simp_all
        · simp_all

end Discv5.ENRDecode.ARM64
