import Proofs.Discv5ShellReceiveARM64LinuxPayload

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)
open Discv5.ShellEndpoint.ARM64 (readEndpoint)

def headerMemory (m : Memory) (base len : Address) : Memory :=
  ((m.write64 (base + 48#64) len).write64 base (rounded len)).write64 (base + 8#64) 1

theorem datagram_header_memory (t : State) :
    (datagramHeader t).mem = headerMemory t.mem (t.readReg64 (.gpr 21)) (t.readReg64 (.gpr 22)) := by
  have field : (datagramLen t).mem =
      t.mem.write64 (t.readReg64 (.gpr 21) + 48#64) (t.readReg64 (.gpr 22)) := rfl
  have out : (datagramRound t).readReg64 (.gpr 21) = t.readReg64 (.gpr 21) := rfl
  have len : (datagramRound t).readReg64 (.gpr 9) = rounded (t.readReg64 (.gpr 22)) := rfl
  have roundMem : (datagramRound t).mem = (datagramLen t).mem := rfl
  have size : (datagramSize t).mem =
      (datagramRound t).mem.write64 ((datagramRound t).readReg64 (.gpr 21) + 0#64)
        ((datagramRound t).readReg64 (.gpr 9)) := rfl
  have tail : (datagramHeader t).mem =
      (datagramSize t).mem.write64 (t.readReg64 (.gpr 21) + 8#64) 1 := rfl
  rw [tail, size, roundMem, field, out, len, BitVec.add_zero]
  rfl

private theorem read_before_padding {table socket deadline s} (e : Entry table socket deadline s)
    (m : Memory) (off work a : Nat) (room : off + work ≤ eventCapacity) (earlier : a < off) :
    (padMemory s m off work).cells (padAddress s a) = m.cells (padAddress s a) := by
  apply pad_memory_outside
  intro i fit same
  have values := congrArg BitVec.toNat same
  rw [pad_address_nat e (by omega), pad_address_nat e (by omega)] at values
  omega

private theorem word_before_padding {table socket deadline s} (e : Entry table socket deadline s)
    (m : Memory) (off work a : Nat) (room : off + work ≤ eventCapacity) (earlier : a + 8 ≤ off) :
    (padMemory s m off work).read64 (padAddress s a) = m.read64 (padAddress s a) := by
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro i fit
  have address : padAddress s a + BitVec.ofNat 64 i = padAddress s (a + i) := by
    unfold padAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [address, read_before_padding e m off work (a+i) room (by omega)]

private theorem header_payload_unchanged (m : Memory) (base len : Address) (a : Nat)
    (lo : 56 ≤ a) (hi : a < eventCapacity) :
    (headerMemory m base len).read8 (base + BitVec.ofNat 64 a) =
      m.read8 (base + BitVec.ofNat 64 a) := by
  have outside (off : Nat) (fit : off + 8 ≤ 56) :
      ¬ Discv5.ShellSockaddr.ARM64.Within (base + BitVec.ofNat 64 off) 8
        (base + BitVec.ofNat 64 a) := by
    rintro ⟨i, inside, loc⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at loc
    have natural := congrArg BitVec.toNat loc
    unfold eventCapacity at hi
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2^64),
      Nat.mod_eq_of_lt (by omega : off + i < 2^64)] at natural
    omega
  unfold headerMemory Memory.read8
  have zero : ¬ Discv5.ShellSockaddr.ARM64.Within base 8 (base + BitVec.ofNat 64 a) := by
    simpa only [BitVec.add_zero] using outside 0 (by decide)
  rw [write64_outside _ _ _ _ (outside 8 (by decide)), write64_outside _ _ _ _ zero,
    write64_outside _ _ _ _ (outside 48 (by decide))]

private theorem size_word (m : Memory) (base len : Address) :
    (headerMemory m base len).read64 base = rounded len := by
  have side := event_words_disjoint ((m.write64 (base + 48#64) len).write64 base (rounded len)) base 1
    0 8 (by decide) (by decide) (.inl (by decide))
  simp only [BitVec.add_zero] at side
  exact side.trans (read64_write64 (m.write64 (base + 48#64) len) base (rounded len))

private theorem kind_word (m : Memory) (base len : Address) :
    (headerMemory m base len).read64 (base + 8#64) = 1 :=
  read64_write64 _ _ _

private theorem endpoint_word (m : Memory) (base len : Address) (off : Nat)
    (lo : 16 ≤ off) (hi : off + 8 ≤ 48) :
    (headerMemory m base len).read64 (base + BitVec.ofNat 64 off) =
      m.read64 (base + BitVec.ofNat 64 off) := by
  have first := event_words_disjoint ((m.write64 (base + 48#64) len).write64 base (rounded len))
    base 1 off 8 (by omega) (by decide) (.inr (by omega))
  have second := event_words_disjoint (m.write64 (base + 48#64) len)
    base (rounded len) off 0 (by omega) (by decide) (.inr (by omega))
  have third := event_words_disjoint m base len off 48 (by omega) (by decide) (.inl hi)
  simp only [BitVec.add_zero] at second
  exact first.trans (second.trans third)

theorem datagram_image {table socket deadline s t u} (e : Entry table socket deadline s)
    (addr : t.readReg64 (.gpr 21) = (eventStorage s).base)
    (bytes : List UInt8) (remote : Discv5.ENREndpoint.Endpoint)
    (size : (t.readReg64 (.gpr 22)).toNat = bytes.length)
    (fits : bytes.length ≤ packetCapacity)
    (sender : readEndpoint t.mem ((eventStorage s).base + 16#64) = remote)
    (payload : ∀ i : Fin bytes.length, t.mem.read8 (padAddress s (56 + i.val)) = bytes[i].toBitVec)
    (mem : u.mem = padMemory s (datagramHeader t).mem (56 + bytes.length) (tailPadding bytes.length)) :
    EventImage s u (.datagram remote bytes) := by
  let base := (eventStorage s).base
  let len := t.readReg64 (.gpr 22)
  let header := headerMemory t.mem base len
  let off := 56 + bytes.length
  let work := tailPadding bytes.length
  have room : off + work ≤ eventCapacity := padded_fit fits
  have written : u.mem = padMemory s header off work := by
    rw [mem, datagram_header_memory, addr]
  have hdr (k : Nat) (before : k + 8 ≤ off) :
      u.mem.read64 (padAddress s k) = header.read64 (padAddress s k) :=
    written ▸ word_before_padding e header off work k room before
  have sizeWord : u.mem.read64 base = BitVec.ofNat 64 (56 + bytes.length + tailPadding bytes.length) := by
    have first := hdr 0 (by dsimp [off]; omega)
    have value := rounded_value len ((size ▸ fits))
    have word : rounded len = BitVec.ofNat 64 (56 + bytes.length + tailPadding bytes.length) := by
      rw [show len.toNat = bytes.length from size] at value
      have shape : BitVec.ofNat 64 (rounded len).toNat = rounded len := BitVec.ofNat_toNat 64 _
      exact shape.symm.trans (congrArg (BitVec.ofNat 64) value)
    have origin : padAddress s 0 = base := BitVec.add_zero _
    rw [origin] at first
    exact first.trans ((size_word t.mem base len).trans word)
  have kindWord : u.mem.read64 (base + 8#64) = 1 :=
    (hdr 8 (by dsimp [off]; omega)).trans (kind_word t.mem base len)
  have epWord (k : Nat) (lo : 16 ≤ k) (hi : k + 8 ≤ 48) :
      u.mem.read64 (padAddress s k) = t.mem.read64 (padAddress s k) :=
    (hdr k (by dsimp [off]; omega)).trans (endpoint_word t.mem base len k lo hi)
  have ep : readEndpoint u.mem (base + 16#64) = remote := by
    unfold readEndpoint at sender ⊢
    simp only [BitVec.add_assoc] at sender ⊢
    change Discv5.ENREndpoint.Endpoint.mk (u.mem.read64 (padAddress s 16))
      (u.mem.read64 (padAddress s 24)) (u.mem.read64 (padAddress s 32)) (u.mem.read64 (padAddress s 40)) = _
    rw [epWord 16 (by decide) (by decide), epWord 24 (by decide) (by decide),
      epWord 32 (by decide) (by decide), epWord 40 (by decide) (by decide)]
    exact sender
  refine ⟨sizeWord, kindWord, ep, ?_, ?_⟩
  · intro i
    have prev := read_before_padding e header off work (56 + i.val) room (by dsimp [off]; have := i.isLt; omega)
    have same : u.mem.read8 (padAddress s (56 + i.val)) = header.read8 (padAddress s (56 + i.val)) := by
      unfold Memory.read8
      rw [written, prev]
    have bound := i.isLt
    exact same.trans ((header_payload_unchanged t.mem base len (56 + i.val) (by omega)
      (by dsimp [off] at room; omega)).trans (payload i))
  · intro i inside
    rw [written]
    exact pad_memory_zero e header off work room i inside

end Discv5.ShellReceive.ARM64.Linux
