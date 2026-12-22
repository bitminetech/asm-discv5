import ImportedProofs.Secp256k1Sign.DatagramCopies

namespace Discv5.OnDatagram

open Arm64 (Memory)
open OnWhoareyou (Copied)
open Crypto.ARM64.Imported (read8_write64_outside_ne read8_write8)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open RecordBuild.Change (window)

set_option maxHeartbeats 3200000
set_option maxRecDepth 38000
attribute [local irreducible] Memory.read8 Memory.read64 Memory.write64

variable {b : Buffers} {i : Input} {pa : Word → Word} {m n u t : Memory}

/-- Bytes outside both copied fields, including the four-word step context. -/
def OutsideCopies (b : Buffers) (pa : Word → Word) (q : Word) :=
  ∀ p, retained b p → pa q ≠ pa p

theorem OutsideCopies.ne {q : Word} (away : OutsideCopies b pa q)
    (off j : Nat) (inside : (32 ≤ off+j ∧ off+j < 64) ∨ (8080 ≤ off+j ∧ off+j < 9384)) :
    pa q ≠ pa (b.scratch + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  apply away
  exact ⟨off+j,by rw [BitVec.ofNat_add,BitVec.add_assoc],inside⟩

theorem OutsideCopies.direct {q : Word} (away : OutsideCopies b pa q)
    (off j : Nat) (inside : (32 ≤ off+j ∧ off+j < 64) ∨ (8080 ≤ off+j ∧ off+j < 9384)) :
    q ≠ b.scratch + BitVec.ofNat 64 off + BitVec.ofNat 64 j :=
  fun eq => away.ne off j inside (congrArg pa eq)

theorem OutsideCopies.normalize_byte {q : Word} (away : OutsideCopies b pa q) (m : Memory) :
    (normalize m b.scratch).read8 q = m.read8 q := by
  unfold normalize
  split
  · unfold zeroTail
    rw [read8_write64_outside_ne]
    rotate_left
    · exact fun j => away.direct 56 j.val (by omega)
    have off (j : Nat) (hj : j < 4) : q ≠ b.scratch+52+BitVec.ofNat 64 j :=
      away.direct 52 j (by omega)
    simp only [Memory.write32,read8_write8,if_neg (off 3 (by decide)),
      if_neg (off 2 (by decide)),if_neg (off 1 (by decide))]
    exact if_neg (by simpa using off 0 (by decide))
  · rfl

theorem OutsideCopies.keep {q : Word} (away : OutsideCopies b pa q) (valid : i.Valid)
    (first : Copied pa m.read8 n.read8 (b.scratch+32) (b.event+16) 32)
    (staged : u.read8 q = (packetMemory (normalize n b.scratch) b).read8 q)
    (second : Copied pa u.read8 t.read8 (b.scratch+8104) (b.event+56) i.packet.size) :
    t.read8 q = m.read8 q := by
  have size := valid.2
  rw [second.frame q (fun j hj => away.ne 8104 j (by omega)),staged,
    packet_outside _ _ _ (fun j hj => away.direct 8080 j (by omega)),away.normalize_byte,
    first.frame q (fun j hj => away.ne 32 j (by omega))]

theorem CopySpace.outside (space : CopySpace b i pa) (j : Nat) (hj : j < 32) :
    OutsideCopies b pa (b.scratch + BitVec.ofNat 64 j) := by
  rintro _ ⟨k,rfl,inside⟩ eq
  have := space.unique j (by omega) k (by omega) eq
  omega

def ContextSame (b : Buffers) (m t : Memory) :=
  ∀ j < 32, window t.read8 b.scratch j = window m.read8 b.scratch j

theorem ContextSame.word (same : ContextSame b m t) (a : Nat) (ha : a+8 ≤ 32) :
    t.read64 (b.scratch + BitVec.ofNat 64 a) = m.read64 (b.scratch + BitVec.ofNat 64 a) := by
  apply read64_from_bytes
  intro j
  rw [Action.littleByte,read64_byte]
  simpa only [window,BitVec.ofNat_add,← BitVec.add_assoc] using same (a+j.val) (by omega)

theorem CopySpace.context (space : CopySpace b i pa) (valid : i.Valid)
    (first : Copied pa m.read8 n.read8 (b.scratch+32) (b.event+16) 32)
    (setup : ContextSame b (packetMemory (normalize n b.scratch) b) u)
    (second : Copied pa u.read8 t.read8 (b.scratch+8104) (b.event+56) i.packet.size) :
    ContextSame b m t :=
  fun j hj => (space.outside j hj).keep valid first (setup j hj) second

end Discv5.OnDatagram
