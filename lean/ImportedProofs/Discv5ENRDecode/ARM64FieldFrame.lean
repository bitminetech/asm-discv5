import ImportedProofs.Discv5ENRDecode.ARM64FieldPublish
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.Zero.ARM64 (Within)
open Discv5.ENREndpoint.ARM64 (slice_inside)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def FieldFrame (out : BitVec 64) (initial final : Memory) : Prop :=
  (∀ a, ¬ Within out 136 a → final.cells a = initial.cells a) ∧
    ∀ a, final.perm a = initial.perm a

def FieldWrites (out a : BitVec 64) : Prop :=
  ∃ i, (32 ≤ i ∧ i < 65 ∨ 80 ≤ i ∧ i < 128) ∧ a = out + BitVec.ofNat 64 i

def FieldWriteFrame (out : BitVec 64) (initial final : Memory) : Prop :=
  (∀ a, ¬ FieldWrites out a → final.cells a = initial.cells a) ∧
    ∀ a, final.perm a = initial.perm a

private theorem FieldWriteFrame.refl (out : BitVec 64) (m : Memory) : FieldWriteFrame out m m :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

private theorem FieldWriteFrame.trans {out : BitVec 64} {a b c : Memory}
    (first : FieldWriteFrame out a b) (second : FieldWriteFrame out b c) : FieldWriteFrame out a c :=
  ⟨fun q apart => (second.1 q apart).trans (first.1 q apart), fun q => (second.2 q).trans (first.2 q)⟩

private theorem FieldWriteFrame.writeBytes {out : BitVec 64} (m : Memory) (off : Nat) (bytes : List (BitVec 8))
    (fit : 32 ≤ off ∧ off + bytes.length ≤ 65 ∨ 80 ≤ off ∧ off + bytes.length ≤ 128) :
    FieldWriteFrame out m (m.writeBytes (out + BitVec.ofNat 64 off) bytes) := by
  refine ⟨fun p apart => Discv5.Copy.ARM64.writeBytes_outside m _ p bytes ?_,
    fun p => Discv5.Copy.ARM64.writeBytes_perm m _ p bytes⟩
  rintro ⟨i, hi, same⟩
  apply apart
  refine ⟨off + i, ?_, ?_⟩
  · rcases fit with key | optional
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
  · rwa [BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem FieldWriteFrame.write64 {out : BitVec 64} (m : Memory) (off : Nat) (v : BitVec 64)
    (fit : 80 ≤ off ∧ off + 8 ≤ 128) : FieldWriteFrame out m (m.write64 (out + BitVec.ofNat 64 off) v) := by
  rw [Discv5.Bucket.ARM64.write64_bytes]
  exact FieldWriteFrame.writeBytes m off _ (.inr (by simpa [Discv5.Bucket.ARM64.wordBytes] using fit))

private theorem FieldWriteFrame.write32 {out : BitVec 64} (m : Memory) (off : Nat) (v : BitVec 32)
    (fit : 80 ≤ off ∧ off + 4 ≤ 128) : FieldWriteFrame out m (m.write32 (out + BitVec.ofNat 64 off) v) := by
  rw [Discv5.ENREndpoint.ARM64.write32_bytes]
  exact FieldWriteFrame.writeBytes m off _ (.inr (by simpa [Discv5.ENREndpoint.ARM64.word32Bytes] using fit))

theorem stringFieldWriteFrame (s : State) :
    FieldWriteFrame (s.readReg64 .x21) s.mem (stringFieldMemory s) := by
  cases exactCase : fieldCase s with
  | ignore | id | invalidId =>
    rw [stringFieldMemory, exactCase]
    exact FieldWriteFrame.refl _ _
  | ipv4 =>
    simp only [stringFieldMemory, exactCase, ipv4FieldMemory]
    split
    · have start : (s.writeReg64 .x9 ((s.mem.read16 (s.readReg64 .x14)).zeroExtend 64)).readReg64 .x21 =
          s.readReg64 .x21 := by simp (config := {decide := true}) [Reg.x9, Reg.x21]
      rw [start]
      exact (FieldWriteFrame.write32 s.mem 80 _ (by decide)).trans (FieldWriteFrame.write64 _ 120 _ (by decide))
    · exact FieldWriteFrame.refl _ _
  | ipv6 =>
    simp only [stringFieldMemory, exactCase, ipv6FieldMemory]
    split
    · exact (FieldWriteFrame.write64 s.mem 96 _ (by decide)).trans
        ((FieldWriteFrame.write64 _ 104 _ (by decide)).trans (FieldWriteFrame.write64 _ 120 _ (by decide)))
    · exact FieldWriteFrame.refl _ _
  | udp4 | udp6 =>
    simp only [stringFieldMemory, exactCase, portFieldMemory]
    split
    · exact (FieldWriteFrame.write64 s.mem _ _ (by decide)).trans (FieldWriteFrame.write64 _ 120 _ (by decide))
    · exact FieldWriteFrame.refl _ _
  | secp =>
    simp only [stringFieldMemory, exactCase, secpFieldMemory]
    split
    · exact FieldWriteFrame.writeBytes s.mem 32 _ (by rw [Discv5.Copy.ARM64.readBytes_length]; decide)
    · exact FieldWriteFrame.refl _ _

theorem stringFieldFrame (s : State) :
    FieldFrame (s.readReg64 .x21) s.mem (stringFieldMemory s) := by
  have exactFrame := stringFieldWriteFrame s
  refine ⟨fun a outside => exactFrame.1 a ?_, exactFrame.2⟩
  rintro ⟨i, bound, eq⟩
  exact outside ⟨i, by rcases bound with h | h <;> omega, eq⟩

end Discv5.ENRDecode.ARM64
