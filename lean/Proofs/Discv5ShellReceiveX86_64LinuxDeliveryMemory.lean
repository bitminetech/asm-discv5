import Proofs.Discv5ShellReceiveX86_64LinuxDatagram

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_word_unchanged read_write_word writeN_outside)

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

def PayloadBytes (memory : Mem) (event : Val) (bytes : List UInt8) : Prop :=
  ∀ (i : Nat) (fit : i < bytes.length), memory.read (event + BitVec.ofNat 64 (56 + i)) = bytes[i].toBitVec

def PacketHeader (s u : Cpu) (sender : Discv5.ENREndpoint.Endpoint) (bytes : List UInt8) : Prop :=
  let base := s.regs.rdx
  u.mem.readSize .q base = BitVec.ofNat 64 (56 + bytes.length + tailPadding bytes.length) ∧
    u.mem.readSize .q (base + 8) = 1 ∧
    Discv5.ShellEndpoint.X86_64.readEndpoint u.mem (base + 16) = sender ∧
    u.mem.readSize .q (base + 48) = BitVec.ofNat 64 bytes.length ∧ PayloadBytes u.mem base bytes ∧
    ∀ i < tailPadding bytes.length, u.mem.read (base + BitVec.ofNat 64 (56 + bytes.length + i)) = 0

theorem padded_count_nat (length : Val) (bounded : length ≤ 1280) :
    (nativePaddingCount length).toNat = tailPadding length.toNat := by
  have fit : (length % 8 : Val) ≤ 8 := by
    change (length % 8 : Val).toNat ≤ 8
    rw [BitVec.toNat_umod]
    exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
  rw [native_padding_natural _ bounded, BitVec.toNat_umod, BitVec.toNat_sub_of_le fit, BitVec.toNat_umod]
  rfl

theorem rounded_length_nat (length : Val) (fit : length ≤ 1280) :
    (rounded length).toNat = 56 + length.toNat + tailPadding length.toNat := by
  have sum : (length + 56 : Val).toNat = length.toNat + 56 := by
    have small : length.toNat ≤ 1280 := fit
    rw [BitVec.toNat_add]
    change (length.toNat + 56) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have exact := congrArg BitVec.toNat (show nativePaddingCount length = rounded length - (length + 56) from rfl)
  rw [padded_count_nat _ fit, BitVec.toNat_sub_of_le (rounded_ge_payload _ fit), sum] at exact
  have bound := rounded_ge_payload length fit
  change (length + 56 : Val).toNat ≤ (rounded length).toNat at bound
  rw [sum] at bound
  omega

theorem read_word_disjoint (m : Mem) (base value : Val) (readOff writeOff : Nat)
    (bounded : readOff + 8 < 2^64 ∧ writeOff + 8 < 2^64)
    (away : ∀ i < 8, ∀ j < 8, readOff+i ≠ writeOff+j) :
    (m.writeSize .q (base + BitVec.ofNat 64 writeOff) value).readSize .q (base + BitVec.ofNat 64 readOff) =
      m.readSize .q (base + BitVec.ofNat 64 readOff) := by
  apply read_word_unchanged
  intro i hi
  apply writeN_outside
  intro j hj
  change j < 8 at hj
  have ⟨_, _⟩ := bounded
  exact no_slot_overlap base readOff writeOff i j (by omega) (by omega) (away i hi j hj)

theorem packet_body_projection (m : Mem) (base size : Val) :
    let n := packetMemory m base size
    n.readSize .q base = rounded size ∧
    n.readSize .q (base + 8) = 1 ∧ n.readSize .q (base + 48) = size ∧
    Discv5.ShellEndpoint.X86_64.readEndpoint n (base + 16) =
      Discv5.ShellEndpoint.X86_64.readEndpoint m (base + 16) := by
  let ml := m.writeSize .q (base+48) size
  let ms := ml.writeSize .q base (rounded size)
  let n := ms.writeSize .q (base+8) 1
  have zero (x : Mem) (off : Nat) (well : off + 8 < 2^64)
      (apart : ∀ i < 8, ∀ j < 8, off+i ≠ j) :
      (x.writeSize .q base (rounded size)).readSize .q (base + BitVec.ofNat 64 off) =
        x.readSize .q (base + BitVec.ofNat 64 off) := by
    have z := read_word_disjoint x base (rounded size) off 0 ⟨well, by decide⟩
      (fun i hi j hj => by simpa using apart i hi j hj)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using z
  have tag (off : Nat) (well : off + 8 < 2^64)
      (apart : ∀ i < 8, ∀ j < 8, off+i ≠ 8+j) :
      n.readSize .q (base + BitVec.ofNat 64 off) = ms.readSize .q (base + BitVec.ofNat 64 off) :=
    read_word_disjoint ms base 1 off 8 ⟨well, by decide⟩ apart
  have sizeWord : n.readSize .q base = rounded size := by
    have stable := tag 0 (by decide) (by omega)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at stable
    exact stable.trans (read_write_word _ _ _)
  have kindWord : n.readSize .q (base+8) = 1 := read_write_word _ _ _
  have lengthWord : n.readSize .q (base+48) = size :=
    (tag 48 (by decide) (by omega)).trans ((zero ml 48 (by decide) (by omega)).trans (read_write_word _ _ _))
  have endpointWord (off : Nat) (lo : 16 ≤ off) (hi : off ≤ 40) :
      n.readSize .q (base + BitVec.ofNat 64 off) = m.readSize .q (base + BitVec.ofNat 64 off) :=
    (tag off (by omega) (by omega)).trans ((zero ml off (by omega) (by omega)).trans
      (read_word_disjoint m base size off 48 ⟨by omega, by decide⟩ (by omega)))
  refine ⟨sizeWord, kindWord, lengthWord, ?_⟩
  change Discv5.ShellEndpoint.X86_64.readEndpoint n (base + 16) =
    Discv5.ShellEndpoint.X86_64.readEndpoint m (base + 16)
  unfold Discv5.ShellEndpoint.X86_64.readEndpoint
  simp only [BitVec.add_assoc]
  rw [show (16 : Val) + 8#64 = BitVec.ofNat 64 24 from rfl,
    show (16 : Val) + 16#64 = BitVec.ofNat 64 32 from rfl,
    show (16 : Val) + 24#64 = BitVec.ofNat 64 40 from rfl]
  have port := endpointWord 16 (by decide) (by decide)
  change n.readSize .q (base + 16) = m.readSize .q (base + 16) at port
  rw [port, endpointWord 24 (by decide) (by decide),
    endpointWord 32 (by decide) (by decide), endpointWord 40 (by decide) (by decide)]

theorem pad_zero_read (m : Mem) (ptr : Val) {n i : Nat} (small : n ≤ 7) (fit : i < n) :
    (zeroBytes m ptr n).read (ptr + BitVec.ofNat 64 i) = 0 := by
  induction n generalizing m ptr i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [zeroBytes, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [zeros_outside, Mem.read_write_same]
      intro j hj hit
      have bad : ptr + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = ptr + BitVec.ofNat 64 1 + BitVec.ofNat 64 j := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
      exact no_slot_overlap ptr 0 1 0 j (by omega) (by omega) (by omega) bad
    | succ i =>
      unfold zeroBytes
      have atByte : ptr + BitVec.ofNat 64 (i+1) = ptr + 1 + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add]
        change ptr + (BitVec.ofNat 64 i + BitVec.ofNat 64 1) = ptr + BitVec.ofNat 64 1 + BitVec.ofNat 64 i
        ac_rfl
      rw [atByte]
      exact ih _ _ (by omega) (by omega)

theorem padding_preserves_word (m : Mem) (base : Val) (payload : Nat)
    (readOff count : Nat) (room : payload ≤ 1280) (small : count ≤ 7) (below : readOff + 8 ≤ 56+payload) :
    (zeroBytes m (base + BitVec.ofNat 64 (56+payload)) count).readSize .q (base + BitVec.ofNat 64 readOff) =
      m.readSize .q (base + BitVec.ofNat 64 readOff) := by
  apply read_word_unchanged
  intro i within
  apply zeros_outside
  intro j padded
  exact no_slot_overlap base readOff (56+payload) i j (by omega) (by omega) (by omega)

theorem payload_preserved_by_header (m : Mem) (base : Val) (bytes : List UInt8)
    (bounded : bytes.length ≤ packetCapacity) (before : PayloadBytes m base bytes) :
    PayloadBytes (packetMemory m base (BitVec.ofNat 64 bytes.length)) base bytes := by
  intro i fit
  have past : 56 ≤ 56+i := by omega
  have max : 56+i < 2^64 := by change bytes.length ≤ 1280 at bounded; omega
  have together (off : Nat) (limit : off+8 ≤ 56) (data : Mem) (value : Val) :
      (data.writeSize .q (base + BitVec.ofNat 64 off) value).read (base + BitVec.ofNat 64 (56+i)) =
        data.read (base + BitVec.ofNat 64 (56+i)) := by
    apply writeN_outside
    intro j h
    change j < 8 at h
    have nope := no_slot_overlap base (56+i) off 0 j (by omega) (by omega) (by omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using nope
  let length := BitVec.ofNat 64 bytes.length
  let ml := m.writeSize .q (base+48) length
  let ms := ml.writeSize .q base (rounded length)
  have first := together 48 (by decide) m length
  have second := together 0 (by decide) ml (rounded length)
  have third := together 8 (by decide) ms 1
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at second
  exact third.trans (second.trans (first.trans (before i fit)))

theorem read_packet_image (s u : Cpu) (m : Mem) (sender : Discv5.ENREndpoint.Endpoint)
    (bytes : List UInt8) (bounded : bytes.length ≤ packetCapacity)
    (payload : PayloadBytes m s.regs.rdx bytes)
    (peer : Discv5.ShellEndpoint.X86_64.readEndpoint m (s.regs.rdx + 16) = sender)
    (memory : u.mem = zeroBytes (packetMemory m s.regs.rdx (BitVec.ofNat 64 bytes.length))
      (s.regs.rdx + BitVec.ofNat 64 (56 + bytes.length)) (tailPadding bytes.length)) :
    PacketHeader s u sender bytes := by
  let base := s.regs.rdx
  let length := BitVec.ofNat 64 bytes.length
  let mh := packetMemory m base length
  have size : bytes.length ≤ 1280 := bounded
  have small : tailPadding bytes.length ≤ 7 := by have := tailPadding_lt bytes.length; omega
  have lengthNat : length.toNat = bytes.length := Nat.mod_eq_of_lt (by omega)
  have actualFits : length ≤ 1280 := by
    change length.toNat ≤ 1280
    simpa only [lengthNat] using size
  have roundedEq : rounded length = BitVec.ofNat 64 (56 + bytes.length + tailPadding bytes.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [rounded_length_nat _ actualFits, lengthNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have w (readOff : Nat) (below : readOff + 8 ≤ 56+bytes.length) :
      u.mem.readSize .q (base + BitVec.ofNat 64 readOff) =
        mh.readSize .q (base + BitVec.ofNat 64 readOff) := by
    rw [memory]
    exact padding_preserves_word mh base bytes.length readOff (tailPadding bytes.length) size small below
  obtain ⟨hsize, tag, hlength, endpoint⟩ := packet_body_projection m base length
  have h0 := w 0 (by omega)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  have h4 : Discv5.ShellEndpoint.X86_64.readEndpoint u.mem (base + 16) =
      Discv5.ShellEndpoint.X86_64.readEndpoint mh (base + 16) := by
    unfold Discv5.ShellEndpoint.X86_64.readEndpoint
    simp only [BitVec.add_assoc]
    rw [show (16 : Val) + 8#64 = BitVec.ofNat 64 24 from rfl,
      show (16 : Val) + 16#64 = BitVec.ofNat 64 32 from rfl,
      show (16 : Val) + 24#64 = BitVec.ofNat 64 40 from rfl]
    have w16 := w 16 (by omega)
    change u.mem.readSize .q (base + 16) = mh.readSize .q (base + 16) at w16
    rw [w16, w 24 (by omega), w 32 (by omega), w 40 (by omega)]
  refine ⟨h0.trans (hsize.trans roundedEq), (w 8 (by omega)).trans tag, h4.trans (endpoint.trans peer),
    (w 48 (by omega)).trans hlength, ?_, ?_⟩
  · intro i fit
    rw [memory, zeros_outside]
    · exact payload_preserved_by_header m base bytes bounded payload i fit
    · intro j hj
      have nope := no_slot_overlap base (56+i) (56+bytes.length) 0 j (by omega) (by omega) (by omega)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using nope
  · intro i fit
    rw [memory]
    have h := pad_zero_read mh (base + BitVec.ofNat 64 (56+bytes.length)) small fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact h

end Discv5.ShellReceive.X86_64.Linux
