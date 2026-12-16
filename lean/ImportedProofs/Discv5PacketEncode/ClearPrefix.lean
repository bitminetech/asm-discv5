import ImportedProofs.Discv5PacketEncode.Stages

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open Segment (Inside)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

/-- The prefix is built left to right. Its length excludes the ByteList
    descriptor, which the assembly fills in only after the last field. -/
structure ClearPrefix (m : Memory) (l : Layout) (i : Input) (xs : List UInt8) : Prop where
  args : Arguments m l i
  content : Bytes m (l.head + 552#64) xs

def clearWrite (l : Layout) (off count : Nat) : Region :=
  ⟨l.head + BitVec.ofNat 64 off,count⟩

variable {m n : Memory} {l : Layout} {f : Frame} {image : Address → Prop}
    {i : Input} {a : Authdata} {xs ys : List UInt8} {off count : Nat}

theorem ClearPrefix.start (args : Arguments m l i) : ClearPrefix m l i [] :=
  ⟨args,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem WriteFrame.clear_write (run : WriteFrame l f image m n (clearWrite l off count))
    (w : Workspace l f i image) (lo : 528 ≤ off) (hi : off + count ≤ 1064)
    (args : Arguments m l i) : Arguments n l i := by
  have sub : Inside (clearWrite l off count) l.header := Segment.slice (off := off) w.valid.header.1 hi
  have input : l.inputArea.Disjoint (clearWrite l off count) := by
    have h := SameBytes.disjoint_slices (u := 0) (x := 528) (v := off) (y := count)
      w.valid.header.1 (by omega) hi
    simpa only [Layout.inputArea,Layout.header,clearWrite,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h
  have read := run.inputs w (fun p h => .inr (.inl (sub.2 p h))) input
  have same : SameBytes m n l.packet :=
    run.away w.valid.packet.1 (fun _ h => .inr (.inr (.inr h)))
      (fun p h => w.packet p ⟨(w.stack.area_address 1).2.2 p h.2,h.1⟩)
      (fun p h => w.valid.statePrivate l.packet (by simp) p ⟨sub.2 p h.2,h.1⟩)
  exact ⟨args.toInputBytes.preserved w.valid read,(same.first w.valid.packetRoom).trans args.capacity⟩

theorem WriteFrame.clear_keep (run : WriteFrame l f image m n (clearWrite l off count))
    (w : Workspace l f i image) (room : 552 + xs.length ≤ 1064)
    (apart : (clearWrite l 552 xs.length).Disjoint (clearWrite l off count))
    (data : Bytes m (l.head + 552#64) xs) : Bytes n (l.head + 552#64) xs := by
  have sub : Inside (clearWrite l 552 xs.length) l.header :=
    Segment.slice (off := 552) (count := xs.length) w.valid.header.1 room
  have same := run.away sub.1 (fun p h => .inr (.inr (.inl (sub.2 p h))))
    (fun p h => w.header p ⟨(w.stack.area_address 1).2.2 p h.2,sub.2 p h.1⟩) apart
  exact same.initial_bytes le_rfl data

theorem ClearPrefix.append (start : ClearPrefix m l i xs) (w : Workspace l f i image)
    (pos : 552 + xs.length = off) (room : off + count ≤ 1064)
    (run : WriteFrame l f image m n (clearWrite l off count))
    (next : Bytes n (l.head + BitVec.ofNat 64 off) ys) :
    ClearPrefix n l i (xs ++ ys) := by
  have apart : (clearWrite l 552 xs.length).Disjoint (clearWrite l off count) :=
    SameBytes.disjoint_slices (u := 552) (v := off) w.valid.header.1 pos.le room
  refine ⟨run.clear_write w (by omega) room start.args,
    (run.clear_keep w (by omega) apart start.content).append ?_⟩
  rw [← pos,BitVec.ofNat_add] at next
  rw [BitVec.add_assoc]
  exact next

theorem ClearPrefix.field (start : ClearPrefix m l i xs) (w : Workspace l f i image)
    (k : Field) (header : k ≠ .wireIV)
    (pos : 552 + xs.length = k.outputOffset)
    (run : WriteFrame l f image m n ⟨k.dst l,k.count.toNat⟩)
    (next : Bytes n (k.dst l) (k.bytes i)) : ClearPrefix n l i (xs ++ k.bytes i) := by
  have room := (k.bounds.2.resolve_left header).2
  simp only [Field.dst,if_neg header,Field.exact_count] at run next
  exact start.append w pos (by omega : k.outputOffset + k.size ≤ 1064) run next

theorem ClearPrefix.finish (start : ClearPrefix m l i (i.iv.toList ++ headerBytes i a))
    (w : Workspace l f i image) (sizes : Buffers l i a)
    (run : WriteFrame l f image m n ⟨l.output.base,24⟩)
    (words : Descriptor n l.output.base 536 (clear i a).size) : Staged n l i a := by
  let xs := i.iv.toList ++ headerBytes i a
  have fits : 552 + xs.length ≤ 1064 := by
    have h := sizes.shortBound
    simp only [clear,ByteArray.size,List.size_toArray] at h
    unfold xs
    omega
  have frame : WriteFrame l f image m n (clearWrite l 528 24) := run
  have apart : (clearWrite l 552 xs.length).Disjoint (clearWrite l 528 24) :=
    fun p h => SameBytes.disjoint_slices (u := 528) (v := 552) (x := 24) (y := xs.length)
      w.valid.header.1 (by decide) fits p ⟨h.2,h.1⟩
  have kept := frame.clear_keep w fits apart start.content
  obtain ⟨iv,header⟩ := Bytes.split kept
  rw [BitVec.add_assoc,Vector.length_toList] at header
  unfold headerBytes at header
  obtain ⟨before,auth⟩ := Bytes.split header
  obtain ⟨front,width⟩ := Bytes.split before
  obtain ⟨fixed,nonce⟩ := Bytes.split front
  simp only [BitVec.add_assoc,List.length_append,Vector.length_toList] at auth width nonce
  exact ⟨frame.clear_write w (by decide) (by decide) start.args,words,iv,fixed,nonce,width,auth⟩

end Discv5.PacketEncode
