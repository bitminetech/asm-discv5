import ImportedProofs.Discv5PacketEncode.WireAppend

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Arm64 (Memory)
open Segment (Inside)

set_option maxHeartbeats 2300000

variable {l : Layout} {f : Frame} {image : Address → Prop} {i : Input} {a : Authdata}
    {m n : Memory} {d : Region} {j : Fin 8}

/-- Writing a substring of a stack slot leaves the other slots and
    caller buffers available, including the saved output capacity. -/
theorem WriteFrame.retained (run : WriteFrame l f image m n d)
    (inside : Inside d (f.area j)) : Retained l f image j m.read8 n.read8 :=
  ⟨fun p h _ link away => run.unchanged p h link (fun hit => away (inside.2 p hit))⟩

theorem descriptor_inside (r : Region) (valid : r.Valid) (room : 24 ≤ r.bytes) :
    Inside ⟨r.base,24⟩ r := by
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
    Segment.slice (off := 0) (count := 24) valid (by omega)

theorem WriteFrame.descriptor_retained
    (run : WriteFrame l f image m n ⟨(f.area j).base,24⟩)
    (v : f.Valid) (room : 24 ≤ (f.area j).bytes) :
    Retained l f image j m.read8 n.read8 :=
  run.retained (descriptor_inside _ (v.area_address j).2.1 room)

theorem ClearBytes.preserved (fields : ClearBytes m l i a) (sizes : Buffers l i a)
    (same : SameBytes m n l.header) : ClearBytes n l i a := by
  have output : SameBytes m n l.output :=
    same.slice (off := 528) (len := 536) (by simp [Layout.header])
  have fits := sizes.shortBound
  rw [sizes.clearLen] at fits
  simp only [plainHeader,ByteArray.size,List.size_toArray,headerBytes,List.length_append,
    Vector.length_toList] at fits
  refine ⟨output.descriptor (by simp [Layout.output]) fields.descriptor,?_,?_,?_,?_,?_⟩
  · exact same.bytes 552 (by rw [Vector.length_toList]; simp [Layout.header]) fields.iv
  · exact same.bytes 568 (by simp [Layout.header]) fields.fixedFields
  · exact same.bytes 577 (by rw [Vector.length_toList]; simp [Layout.header]) fields.nonce
  · exact same.bytes 589 (by rw [Vector.length_toList]; simp [Layout.header]) fields.authSize
  · exact same.bytes 591 (by change _ ≤ 1064; omega) fields.auth

structure Staged (m : Memory) (l : Layout) (i : Input) (a : Authdata) : Prop where
  args : Arguments m l i
  clearBytes : ClearBytes m l i a

theorem Staged.retain (start : Staged m l i a) (w : Workspace l f i image)
    (sizes : Buffers l i a) (keep : Retained l f image j m.read8 n.read8) :
    Staged n l i a :=
  ⟨keep.arguments w start.args,start.clearBytes.preserved sizes (keep.ranges w).1⟩

theorem Staged.ready (start : Staged m l i a) : HeaderReady m l i a :=
  ⟨start.args.toInputBytes,start.clearBytes.encoded.1⟩

structure PlainSlots (m : Memory) (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Prop
    extends Staged m l i a where
  plain : Descriptor m f.plain.base 520 (plainHeader i a).size
  mask : Descriptor m f.masked.base 520 0

theorem Staged.slots {t : Memory} (start : Staged m l i a)
    (w : Workspace l f i image) (sizes : Buffers l i a)
    (first : WriteFrame l f image m n ⟨f.plain.base,24⟩)
    (plain : Descriptor n f.plain.base 520 (plainHeader i a).size)
    (second : WriteFrame l f image n t ⟨f.masked.base,24⟩)
    (mask : Descriptor t f.masked.base 520 0) : PlainSlots t l f i a := by
  have x := WriteFrame.descriptor_retained (j := 2) first w.stack (by change 24 ≤ 520; decide)
  have y := WriteFrame.descriptor_retained (j := 3) second w.stack (by change 24 ≤ 520; decide)
  have same : SameBytes n t f.plain := (y.ranges w).2.2 2 (by decide) (by decide)
  exact ⟨(start.retain w sizes x).retain w sizes y,same.descriptor (by change 24 ≤ 520; decide) plain,mask⟩

end Discv5.PacketEncode
