import ImportedProofs.Discv5PacketDecode.X86_64.CopyBridge

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

theorem Entry.stack_avoids_header_copy {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) {off n dst len : Nat}
    (placed : off + n ≤ 2544) (aboveChild : 1432 ≤ off) (written : dst + len ≤ 1064)
    {x : Val} (held : (regionSlice (stackRegion initial) off n).Contains x) :
    ¬(headerSlice initial dst len).Contains x ∧ ¬(childSlot initial).Contains x :=
  ⟨fun h => entry.stackHeader x
      ⟨regionSlice_inside _ _ _ entry.stack_valid placed x held,
        regionSlice_inside _ _ _ entry.headerPlaced written x h⟩,
    fun h => regionSlices_disjoint _ 1424 8 off n entry.stack_valid aboveChild placed x ⟨h, held⟩⟩

theorem Entry.clear_frame_header_copy {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    {before after : Mem} {off n : Nat} (fit : off + n ≤ 1064)
    (prior : Bytes before (plaintextBase initial) (clearBytes packet node iv))
    (frame : ∀ x, ¬(headerSlice initial off n).Contains x → ¬(childSlot initial).Contains x →
      after.read x = before.read x) :
    Bytes after (plaintextBase initial) (clearBytes packet node iv) := by
  intro i hi
  have bound : i < 496 := by
    rw [clear_bytes_length] at hi
    have cap := Nat.min_le_left 496 (packet.bytes.size - 16)
    omega
  let r := clearSlice initial 0 496
  have valid : r.Valid := regionSlice_valid _ 1976 496 entry.stack_valid (by change 2472 ≤ 2544; decide)
  have base : r.base = plaintextBase initial := (clear_slice_base initial 0 496).trans (BitVec.add_zero _)
  have inside := caller_region_contains_offset r valid i bound
  rw [base] at inside
  have avoid := entry.stack_avoids_header_copy (by change 2472 ≤ 2544; decide)
    (by decide : 1432 ≤ 1976) fit inside
  exact (frame _ avoid.1 avoid.2).trans (prior i hi)

structure AssociatedReady (p : Program) (initial out : Cpu) (packet : ByteList)
    (node : NodeId) (iv : Block) : Prop extends ClearPrefix p initial out packet node iv where
  pc : out.rip = p.wrapper + 436#64
  count : out.mem.readSize .q (privateStack initial + 1048#64) =
    BitVec.ofNat 64 (authSize (clearBytes packet node iv))
  flag : FlagWords initial out.mem (clearFlag packet node iv)
  encoded : EncodedByteList (byteView out.mem) (initial.regs.rdx + 528#64)
    ⟨536, 24, ⟨(iv.toList ++ (clearBytes packet node iv).take
      (23 + authSize (clearBytes packet node iv))).toArray⟩⟩

set_option maxRecDepth 14000 in
theorem Entry.associated_scheduled {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : EnvelopeChecked p initial s packet node iv)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size
      (authSize (clearBytes packet node iv)))
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    let body := (clearBytes packet node iv).take (23 + authSize (clearBytes packet node iv))
    ∃ localIv childIv ivOut localData childData out ivEvents dataEvents,
      Schedule p.wrapper p.calls a peer tick s localIv childIv ∧
      CopySchedule.Scheduled p.copy (p.wrapper + 413#64) peer (tick + localIv.length) childIv ivEvents ivOut ∧
      Schedule p.wrapper p.calls a peer (tick + localIv.length + ivEvents.length) ivOut localData childData ∧
      CopySchedule.Scheduled p.copy (p.wrapper + 436#64) peer
        (tick + localIv.length + ivEvents.length + localData.length) childData dataEvents out ∧
      AssociatedReady p initial out packet node iv ∧
      (∀ x, (p.scope initial packet.size).protected x → ¬(headerSlice initial 528 40).Contains x →
        ¬(headerSlice initial 568 body.length).Contains x → ¬(childSlot initial).Contains x →
        out.mem.read x = s.mem.read x) ∧
      localIv = associatedIvSetupEvents p initial ∧ ivEvents = associatedIvCopyEvents p initial ∧
      localData = associatedDataSetupEvents p initial ∧
      dataEvents = associatedDataCopyEvents p initial (authSize (clearBytes packet node iv)) := by
  let body := (clearBytes packet node iv).take (23 + authSize (clearBytes packet node iv))
  obtain ⟨ivTrace, ivBefore, clearIv, ivEvents, enterIv, ivLoan, copyIv, _, haveIv, frameIv, exactIvSetup, exactIvCopy⟩ :=
    entry.associated_iv_stage ready passed
  have plainIv := entry.clear_frame_header_copy (by decide : 528 + 40 ≤ 1064) ready.plaintext frameIv
  obtain ⟨before, clearOut, dataTrace, dataEvents, enterData, dataLoan, copyData, _, result, constructed, exactDataSetup, exactDataCopy⟩ :=
    entry.associated_data_copy haveIv passed plainIv
  have args := associated_data_state clearIv haveIv.live
  obtain ⟨_, _, memArgs, _, _, _, _, head, r14, src⟩ := args
  have same : before.mem = clearIv.mem := by rw [constructed]; exact memArgs
  have bodyFits : 568 + body.length ≤ 1064 := by
    have ⟨width, count⟩ := associated_data_sizes packet node iv passed
    change 568 + _ ≤ 1064
    rw [count]
    omega
  have frame (x : Val) (ivPart : ¬(headerSlice initial 528 40).Contains x)
      (dataPart : ¬(headerSlice initial 568 body.length).Contains x) (slot : ¬(childSlot initial).Contains x) :
      clearOut.mem.read x = s.mem.read x :=
    (result.frame x dataPart slot).trans ((congrArg (fun m : Mem => m.read x) same).trans (frameIv x ivPart slot))
  have pc : clearOut.rip = p.wrapper + 436#64 := result.pc
  obtain ⟨ivChildMemory, ivMemory, runIvSetup, runIv, ivHeld⟩ :=
    entry.schedule_header_copy_from enterIv ivLoan copyIv haveIv.pc peer tick s.mem (fun _ _ => rfl)
  obtain ⟨dataChildMemory, outMemory, runDataSetup, runData, outHeld⟩ :=
    entry.schedule_header_copy_from enterData dataLoan copyData pc peer (tick + ivTrace.length + ivEvents.length) ivMemory ivHeld
  have frameOut (x : Val) (held : (p.scope initial packet.size).protected x)
      (noIv : ¬(headerSlice initial 528 40).Contains x) (noData : ¬(headerSlice initial 568 body.length).Contains x)
      (noSlot : ¬(childSlot initial).Contains x) : outMemory.read x = s.mem.read x :=
    (outHeld x held).trans (frame x noIv noData noSlot)
  have headOut : clearOut.regs.get .r12 = initial.regs.rdx := by
    apply (congrArg (fun t : Cpu => t.regs.get .r12) result.kept).trans
    change before.regs.get .r12 = initial.regs.rdx
    rw [constructed, head, haveIv.header]
    rfl
  have lengthOut : clearOut.regs.get .r14 = BitVec.ofNat 64 packet.bytes.size := by
    apply (congrArg (fun t : Cpu => t.regs.get .r14) result.kept).trans
    change before.regs.get .r14 = BitVec.ofNat 64 packet.bytes.size
    rw [constructed, r14, haveIv.length]
  have sourceOut : clearOut.regs.get .r15 = plaintextBase initial := by
    apply (congrArg (fun t : Cpu => t.regs.get .r15) result.kept).trans
    change before.regs.get .r15 = plaintextBase initial
    rw [constructed, src, haveIv.source]
  have dirOut : clearOut.flags.df = false :=
    (congrArg (fun t : Cpu => t.flags.df) result.kept).trans
      ((congrArg (·.2.2.2.2.2) enterData.platform).trans haveIv.direction)
  have imagesOut : Images p {clearOut with mem := outMemory} :=
    entry.images_frame result.images (fun x h => outHeld x (.inl h))
  have sharedOut (x : Val) (held : (p.scope initial packet.size).shared x) : outMemory.read x = initial.mem.read x := by
    refine (frameOut x (.inl held) ?_ ?_ ?_).trans (ready.shared x held)
    · intro hit
      exact entry.apart x held (.inl (regionSlice_inside _ _ _ entry.headerPlaced (by change 568 ≤ 1064; decide) x hit))
    · intro hit
      exact entry.apart x held (.inl (regionSlice_inside _ _ _ entry.headerPlaced bodyFits x hit))
    · intro hit
      exact entry.apart x held (entry.child_slot_inside hit)
  have headerFrame (off n : Nat) (beforeIv : off + n ≤ 528)
      (x : Val) (held : (headerSlice initial off n).Contains x) : outMemory.read x = s.mem.read x := by
    have inHeader := regionSlice_inside (headerRegion initial) off n entry.headerPlaced
      (by change off + n ≤ 1064; omega) x held
    refine frameOut x (.inr (.inl inHeader)) ?_ ?_ ?_
    · exact fun hit => regionSlices_disjoint _ off n 528 40 entry.headerPlaced beforeIv (by change 568 ≤ 1064; decide) x ⟨held, hit⟩
    · exact fun hit => regionSlices_disjoint _ off n 568 body.length entry.headerPlaced
        (by omega) bodyFits x ⟨held, hit⟩
    · exact fun hit => entry.stackHeader x
        ⟨regionSlice_inside _ 1424 8 entry.stack_valid (by change 1432 ≤ 2544; decide) x hit, inHeader⟩
  have stackFrame (off : Nat) (afterPlain : 2472 ≤ off) (fit : off + 8 ≤ 2544)
      (x : Val) (held : (regionSlice (stackRegion initial) off 8).Contains x) :
      outMemory.read x = s.mem.read x := by
    have avoidIv := entry.stack_avoids_header_copy fit (show 1432 ≤ off by omega)
      (by decide : 528 + 40 ≤ 1064) held
    have avoidData := entry.stack_avoids_header_copy fit (show 1432 ≤ off by omega) bodyFits held
    exact frameOut x (.inr (.inr (regionSlice_inside _ _ _ entry.stack_valid fit x held)))
      avoidIv.1 avoidData.1 avoidIv.2
  have stackWord (off : Nat) (first : 2472 ≤ 1432 + off) (fit : 1432 + off + 8 ≤ 2544) :
      outMemory.readSize .q (privateStack initial + BitVec.ofNat 64 off) =
      s.mem.readSize .q (privateStack initial + BitVec.ofNat 64 off) := by
    rw [privateStack_base]
    apply read_word_congr
    intro i hi
    apply stackFrame (1432 + off) first fit
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ entry.stack_valid fit) i hi
  have flagOut : FlagWords initial outMemory (clearFlag packet node iv) := by
    constructor
    · exact (stackWord 1040 (by decide) (by decide)).trans ready.flag.stack
    · refine Eq.trans (read_word_congr s.mem outMemory _ ?_) ready.flag.header
      intro i hi
      exact headerFrame 32 8 (by decide) _ (caller_region_contains_offset _
        (regionSlice_valid _ 32 8 entry.headerPlaced (by change 40 ≤ 1064; decide)) i hi)
  have countOut : outMemory.readSize .q (privateStack initial + 1048#64) =
      BitVec.ofNat 64 (authSize (clearBytes packet node iv)) := by
    rw [stackWord 1048 (by decide) (by decide), ready.savedCount, ← ready.count]
    simp
  have plainOut := entry.clear_frame_header_copy bodyFits plainIv
    (fun x dst slot => (result.frame x dst slot).trans (congrArg (fun m : Mem => m.read x) same))
  have encoded : EncodedByteList (byteView clearOut.mem) (initial.regs.rdx + 528#64)
      ⟨536, 24, ⟨(iv.toList ++ body).toArray⟩⟩ := entry.associated_encoded haveIv passed same result
  have wf : (⟨536, 24, ⟨(iv.toList ++ body).toArray⟩⟩ : ByteList).WellFormed := by
    have ⟨width, _⟩ := associated_data_sizes packet node iv passed
    have bodyWidth : body.length ≤ 496 := (List.length_take_le _ _).trans width
    change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 536 ∧ (iv.toList ++ body).toArray.size ≤ 512
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [List.size_toArray, List.length_append, Vector.length_toList]
    omega
  have encodedOut := encoded_agree (r := headerRegion initial) entry.headerPlaced
    (fun x h => outHeld x (.inr (.inl h))) 528 wf
    (by change 528 + 536 ≤ 1064; decide) encoded
  exact ⟨ivTrace, _, _, dataTrace, _, _, ivEvents, dataEvents, runIvSetup, runIv, runDataSetup, runData,
    ⟨⟨result.live, dirOut, result.stack, headOut, lengthOut, sourceOut, imagesOut, sharedOut,
      entry.header_iv_frame ready.ivBytes (headerFrame 0 16 (by decide)),
      entry.clear_bytes_frame plainOut outHeld, fun x h =>
        ((frameOut x (entry.spill_protected h)
          (fun off => entry.spill_disjoint_header h
            (regionSlice_inside _ _ _ entry.headerPlaced (by change 568 ≤ 1064; decide) x off))
          (fun off => entry.spill_disjoint_header h (regionSlice_inside _ _ _ entry.headerPlaced bodyFits x off))
          (entry.spill_disjoint_slot h)).trans (ready.spills x h))⟩, pc, countOut, flagOut, encodedOut⟩, frameOut,
    exactIvSetup, exactIvCopy, exactDataSetup, exactDataCopy⟩

end Discv5.PacketDecode.X86_64
