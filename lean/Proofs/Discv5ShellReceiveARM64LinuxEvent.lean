import Proofs.Discv5ShellReceiveARM64LinuxRecvRun

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint)

def EventImage (s t : State) (expected : Event) : Prop :=
  let dest := (eventStorage s).base
  t.mem.read64 dest = BitVec.ofNat 64 expected.size ∧
  t.mem.read64 (dest + 8#64) = expected.kind.toBitVec ∧
  match expected with
  | .idle errno => t.mem.read64 (dest + 16#64) = errno.toBitVec
  | .datagram remote bytes =>
    Discv5.ShellEndpoint.ARM64.readEndpoint t.mem (dest + 16#64) = remote ∧
    (∀ i : Fin bytes.length, t.mem.read8 (padAddress s (56 + i.val)) = bytes[i].toBitVec) ∧
    ∀ i < tailPadding bytes.length, t.mem.read8 (padAddress s (56 + bytes.length + i)) = 0

theorem event_words_disjoint (m : Memory) (base : Address) (value : Address)
    (read write : Nat) (readFit : read + 8 ≤ 56) (writeFit : write + 8 ≤ 56)
    (apart : read + 8 ≤ write ∨ write + 8 ≤ read) :
    (m.write64 (base + BitVec.ofNat 64 write) value).read64 (base + BitVec.ofNat 64 read) =
      m.read64 (base + BitVec.ofNat 64 read) := by
  apply read64_write64_disjoint
  intro i fit
  rintro ⟨j, within, same⟩
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    BitVec.add_right_inj] at same
  have ns := congrArg BitVec.toNat same
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : read + i < 2^64),
    Nat.mod_eq_of_lt (by omega : write + j < 2^64)] at ns
  omega

private theorem idle_words (m : Memory) (dest errno : Address) :
    let endMem := ((m.write64 dest 24).write64 (dest + 8#64) 8).write64 (dest + 16#64) errno
    endMem.read64 dest = 24 ∧ endMem.read64 (dest + 8#64) = 8 ∧ endMem.read64 (dest + 16#64) = errno := by
  dsimp only
  have first := event_words_disjoint (m.write64 dest 24 |>.write64 (dest + 8#64) 8)
    dest errno 0 16 (by decide) (by decide) (.inl (by decide))
  have second := event_words_disjoint (m.write64 dest 24) dest 8 0 8
    (by decide) (by decide) (.inl (by decide))
  have third := event_words_disjoint (m.write64 dest 24 |>.write64 (dest + 8#64) 8)
    dest errno 8 16 (by decide) (by decide) (.inl (by decide))
  simp only [BitVec.add_zero] at first second
  exact ⟨first.trans (second.trans (read64_write64 _ _ _)),
    third.trans (read64_write64 _ _ _), read64_write64 _ _ _⟩

theorem idle_image {s t : State} (addr : t.readReg64 (.gpr 21) = (eventStorage s).base)
    (errno : UInt64) (value : t.readReg64 (.gpr 9) = errno.toBitVec) :
    EventImage s (returnState (idlePublished t)) (.idle errno) := by
  have restored : (returnState (idlePublished t)).mem = (idlePublished t).mem := rfl
  have memory : (idlePublished t).mem =
    ((t.mem.write64 (t.readReg64 (.gpr 21) + 0#64) 24).write64
      (t.readReg64 (.gpr 21) + 8#64) 8).write64 (t.readReg64 (.gpr 21) + 16#64)
      (t.readReg64 (.gpr 9)) := by
    dsimp only [idlePublished, idleKindStored, idleKind, idleSizeStored, idleSize, putEvent,
      State.advancePC, State.setMem, State.writeReg64, State.readReg64]
    rfl
  unfold EventImage
  rw [restored, memory, addr, value, BitVec.add_zero]
  exact idle_words t.mem (eventStorage s).base errno.toBitVec

end Discv5.ShellReceive.ARM64.Linux
