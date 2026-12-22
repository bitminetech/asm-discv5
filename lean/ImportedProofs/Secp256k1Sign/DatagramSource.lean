import ImportedProofs.Secp256k1Sign.DatagramRetain

namespace Discv5.OnDatagram

open Arm64 (Memory)
open RecordBuild.Change (window ReadByte)
open Crypto.ARM64.Imported (read8_write64_outside_ne read8_write8)
open OnWhoareyou (Copied)

set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
attribute [local irreducible] Memory.read8 Memory.read64 Memory.write64

def source (b : Buffers) (i : Input) (p : Word) :=
  (∃ j < 56 + i.packet.size, p = b.event + BitVec.ofNat 64 j) ∨
  (∃ j < 32, p = b.state + 72 + BitVec.ofNat 64 j)

structure CopySpace (b : Buffers) (i : Input) (pa : Word → Word) : Prop where
  distinct : ∀ p, source b i p → ∀ j < 65536,
    pa p ≠ pa (b.scratch + BitVec.ofNat 64 j)
  unique : ∀ x < 65536, ∀ y < 65536,
    pa (b.scratch + BitVec.ofNat 64 x) = pa (b.scratch + BitVec.ofNat 64 y) → x = y

variable {b : Buffers} {i : Input} {pa : Word → Word} {m n t : Memory}

theorem Encoded.transfer {r s : ReadByte} (data : Encoded b i r)
    (same : ∀ p, source b i p → s p = r p) : Encoded b i s := by
  constructor
  · intro k
    refine (same _ (.inl ⟨16+k.val,by omega,?_⟩)).trans (data.endpoint k)
    rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  · intro j hj
    refine (same _ (.inl ⟨48+j,by omega,?_⟩)).trans (data.count j hj)
    rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  · intro j hj
    refine (same _ (.inl ⟨56+j,by omega,?_⟩)).trans (data.bytes j hj)
    rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  · intro k
    exact (same _ (.inr ⟨k.val,k.isLt,rfl⟩)).trans (data.node k)

theorem CopySpace.away (space : CopySpace b i pa) {p} (hp : source b i p)
    (a j : Nat) (fit : a+j < 65536) :
    pa p ≠ pa (b.scratch + BitVec.ofNat 64 a + BitVec.ofNat 64 j) := by
  simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using space.distinct p hp (a+j) fit

theorem CopySpace.local_away (space : CopySpace b i pa) {p} (hp : source b i p)
    (a j : Nat) (fit : a+j < 65536) :
    p ≠ b.scratch + BitVec.ofNat 64 a + BitVec.ofNat 64 j :=
  fun eq => space.away hp a j fit (congrArg pa eq)

theorem CopySpace.normalized (space : CopySpace b i pa)
    (data : Encoded b i m.read8)
    (step : Copied pa m.read8 n.read8 (b.scratch+32) (b.event+16) 32) :
    Encoded b i (normalize n b.scratch).read8 ∧ Canonical b i (normalize n b.scratch).read8 := by
  refine ⟨data.transfer ?_,(data.copy_from step).normalized⟩
  intro p hp
  refine Eq.trans ?_ (step.frame p (fun j hj => space.away hp 32 j (by omega)))
  unfold normalize
  split
  · unfold zeroTail
    rw [read8_write64_outside_ne]
    rotate_left
    · exact fun j => space.local_away hp 56 j.val (by omega)
    have off (j : Nat) (hj : j < 4) : p ≠ b.scratch+52+BitVec.ofNat 64 j :=
      space.local_away hp 52 j (by omega)
    simp only [Memory.write32,read8_write8,if_neg (off 3 (by decide)),
      if_neg (off 2 (by decide)),if_neg (off 1 (by decide))]
    exact if_neg (by simpa using off 0 (by decide))
  · rfl

theorem CopySpace.count (space : CopySpace b i pa) :
    Apart (b.event+48) 8 (b.scratch+8080) 24 := by
  intro x hx j hj
  apply space.local_away _ 8080 j (by omega)
  exact .inl ⟨48+x,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl⟩

theorem CopySpace.packet (space : CopySpace b i pa) (data : Encoded b i m.read8) :
    Encoded b i (packetMemory m b).read8 := by
  apply data.transfer
  intro p hp
  exact packet_outside _ _ _ (fun j hj => space.local_away hp 8080 j (by omega))

theorem CopySpace.inject (space : CopySpace b i pa) (valid : i.Valid)
    (a x : Nat) (hx : a+x < 65536) (y : Nat) (hy : y < i.packet.size)
    (eq : pa (b.scratch + BitVec.ofNat 64 a + BitVec.ofNat 64 x) =
      pa (b.scratch+8104+BitVec.ofNat 64 y)) :
    b.scratch + BitVec.ofNat 64 a + BitVec.ofNat 64 x = b.scratch+8104+BitVec.ofNat 64 y := by
  have size := valid.2
  have same := space.unique (a+x) hx (8104+y) (by omega) (by
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using eq)
  simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using
    congrArg (fun j => b.scratch + BitVec.ofNat 64 j) same

theorem CopySpace.complete (space : CopySpace b i pa) (valid : i.Valid)
    (data : Encoded b i m.read8) (sender : Canonical b i m.read8)
    (pre : Prefix m (b.scratch+8080) (BitVec.ofNat 64 i.packet.size))
    (step : Copied pa m.read8 t.read8 (b.scratch+8104) (b.event+56) i.packet.size) :
    Stored b i t :=
  ⟨sender.copied valid (fun x hx => space.inject valid 32 x (by omega)) step,
   inbound_copy valid data pre (fun x hx => space.inject valid 8080 x (by omega)) step⟩

end Discv5.OnDatagram
