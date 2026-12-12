import ImportedProofs.Discv5PacketDecode.X86_64.AssociatedDataArgs

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

theorem AssociatedWords.frame {before after : Mem} {b n : Val} (words : AssociatedWords before b n)
    (agree : ∀ off ∈ [528, 536, 544], wordAt after b off = wordAt before b off) :
    AssociatedWords after b n :=
  ⟨(agree 528 (by decide)).trans words.capacity, (agree 536 (by decide)).trans words.offset,
    (agree 544 (by decide)).trans words.length⟩

structure AssociatedIvReady (p : Program) (initial out : Cpu) (packet : ByteList)
    (node : NodeId) (iv : Block) : Prop where
  pc : out.rip = p.wrapper + 413#64
  live : out.ms = none
  direction : out.flags.df = false
  stack : out.regs.get .rsp = privateStack initial
  header : out.regs.get .r12 = initial.regs.get .rdx
  source : out.regs.get .r15 = plaintextBase initial
  length : out.regs.get .r14 = BitVec.ofNat 64 packet.bytes.size
  images : Images p out
  endPtr : out.regs.rax = initial.regs.rdx + 568#64
  count : out.mem.readSize .q (privateStack initial + 1048#64) = BitVec.ofNat 64 (authSize (clearBytes packet node iv))
  words : AssociatedWords out.mem initial.regs.rdx (BitVec.ofNat 64 (39 + authSize (clearBytes packet node iv)))
  ivData : Bytes out.mem (initial.regs.rdx + 552#64) iv.toList

def associatedIvSetupEvents (p : Program) (initial : Cpu) : List Event :=
  associatedIvEvents p initial.regs.rdx ++ [callEvent p .copyIv (privateStack initial)]

def associatedIvCopyEvents (p : Program) (initial : Cpu) : List Discv5.Copy.X86_64.Observation :=
  Discv5.Copy.X86_64.callTrace p.copy (initial.regs.rdx + 552#64) initial.regs.rdx
    (privateStack initial - 8#64) 16

theorem Entry.associated_iv_stage {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : EnvelopeChecked p initial s packet node iv)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv))) :
    ∃ (trace : List Event) (before out : Cpu) (events : List Discv5.Copy.X86_64.Observation),
      Replay p.wrapper p.calls a s trace (CallState before p.copy) ∧
      CopyLoan p initial (CallState before p.copy) packet.size ∧
      Discv5.Copy.X86_64.Completed (CallState before p.copy) out events ∧ events.length = 20 ∧
      AssociatedIvReady p initial out packet node iv ∧
      (∀ x, ¬(headerSlice initial 528 40).Contains x → ¬(childSlot initial).Contains x →
        out.mem.read x = s.mem.read x) ∧
      trace = associatedIvSetupEvents p initial ∧ events = associatedIvCopyEvents p initial := by
  have pc : s.rip = p.wrapper + 360#64 := ready.pc.trans (if_neg passed)
  obtain ⟨trace, setup, exactSetup⟩ := entry.associated_iv_replay ready.toClearPrefix pc
  let before := runLinear setAssociatedIv s
  obtain ⟨callPC, live, mem, dst, src, count, sp, header, r14, r15⟩ := associated_iv_state s ready.live
  have atCall : before.rip = Callee.copyIv.pc p := by rw [callPC, pc, BitVec.add_assoc]; rfl
  have callerSP : before.regs.get .rsp = privateStack initial := sp.trans ready.stack
  have direction := (congrArg (·.2.2.2.2.2) setup.platform).trans ready.direction
  have images := entry.replay_images ready.images setup
  have ivBefore : Bytes before.mem initial.regs.rdx iv.toList := by
    apply entry.header_iv_frame ready.ivBytes
    intro x h
    rw [mem]
    exact entry.associated_words_frame ready.header x (fun hit =>
      regionSlices_disjoint _ 0 16 528 24 entry.headerPlaced (by decide)
        (by change 552 ≤ 1064; decide) x ⟨h, hit⟩)
  have srcAddr : before.regs.rsi = initial.regs.rdx := src.trans ready.header
  have dstAddr : before.regs.rdi = initial.regs.rdx + 552#64 := by
    change before.regs.get .rdi = _
    rw [dst, ready.header]
    rfl
  have countReg : before.regs.rdx = 16#64 := count
  obtain ⟨loan, out, events, copied, steps, result⟩ :=
    entry.associated_iv_copy atCall callerSP live direction images srcAddr dstAddr countReg ivBefore
  have entered := Callee.retired .copyIv before live atCall images.wrapper entry.relocations
    (entry.call_target .copyIv) (entry.call_grants .copyIv atCall callerSP)
  have ivLen : iv.toList.length = 16 := Vector.length_toList
  have width : s.regs.get .rax = BitVec.ofNat 64 (authSize (clearBytes packet node iv)) := by
    rw [← ready.count]
    simp
  have countOut : out.mem.readSize .q (privateStack initial + 1048#64) =
      BitVec.ofNat 64 (authSize (clearBytes packet node iv)) := by
    rw [← width, ← ready.savedCount]
    apply read_word_congr
    intro i fit
    let x := privateStack initial + 1048#64 + BitVec.ofNat 64 i
    let w := regionSlice (stackRegion initial) 2480 8
    have wFit : 2480 + 8 ≤ (stackRegion initial).bytes := by change 2488 ≤ 2544; decide
    have insideW : w.Contains x := by
      dsimp only [x]
      rw [privateStack_base initial 1048]
      exact caller_region_contains_offset w (regionSlice_valid _ _ _ entry.stack_valid wFit) i fit
    have insideStack : (stackRegion initial).Contains x :=
      regionSlice_inside _ _ _ entry.stack_valid wFit x insideW
    have outside (off n : Nat) (bound : off + n ≤ 1064) : ¬(headerSlice initial off n).Contains x :=
      fun hit => entry.stackHeader x ⟨insideStack, regionSlice_inside _ _ _ entry.headerPlaced bound x hit⟩
    have keep := result.frame x (by rw [ivLen]; exact outside 552 16 (by decide))
      (fun hit => regionSlices_disjoint _ 1424 8 2480 8 entry.stack_valid (by decide) wFit x ⟨hit, insideW⟩)
    exact keep.trans ((congrArg (fun m : Mem => m.read x) mem).trans
      (entry.associated_words_frame ready.header x (outside 528 24 (by decide))))
  have wordsBefore : AssociatedWords before.mem initial.regs.rdx
      (BitVec.ofNat 64 (39 + authSize (clearBytes packet node iv))) := by
    change AssociatedWords before.mem (initial.regs.get .rdx) _
    rw [mem, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 39), ← width, ← ready.header]
    exact associated_descriptors s
  have wordsOut : AssociatedWords out.mem initial.regs.rdx
      (BitVec.ofNat 64 (39 + authSize (clearBytes packet node iv))) := by
    apply wordsBefore.frame
    intro off valid
    apply read_word_congr
    intro i fit
    let x := initial.regs.rdx + BitVec.ofNat 64 off + BitVec.ofNat 64 i
    have descFit : 528 + 24 ≤ (headerRegion initial).bytes := by change 552 ≤ 1064; decide
    have desc : (headerSlice initial 528 24).Contains x := by
      have lo : 528 ≤ off := by simp only [List.mem_cons, List.not_mem_nil, or_false] at valid; omega
      have hi : off + 8 ≤ 552 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at valid; omega
      have dx : x = (headerSlice initial 528 24).base + BitVec.ofNat 64 (off + i - 528) := by
        change initial.regs.rdx + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
          initial.regs.rdx + BitVec.ofNat 64 528 + BitVec.ofNat 64 (off + i - 528)
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [show 528 + (off + i - 528) = off + i by omega]
      rw [dx]
      exact caller_region_contains_offset _ (regionSlice_valid _ _ _ entry.headerPlaced descFit)
        _ (by change off + i - 528 < 24; omega)
    have outsideDst : ¬(headerSlice initial 552 iv.toList.length).Contains x := by
      rw [ivLen]
      exact fun hit => regionSlices_disjoint _ 528 24 552 16 entry.headerPlaced
        (by decide) (by change 568 ≤ 1064; decide) x ⟨desc, hit⟩
    exact result.frame x outsideDst (fun hit =>
      entry.stackHeader x ⟨regionSlice_inside _ _ _ entry.stack_valid (by change 1432 ≤ 2544; decide) x hit,
        regionSlice_inside _ _ _ entry.headerPlaced descFit x desc⟩)
  have endPtr : out.regs.rax = initial.regs.rdx + 568#64 := by rw [result.endPtr, ivLen]
  have preserve (x : Val) (held : ¬(headerSlice initial 528 40).Contains x) (slot : ¬(childSlot initial).Contains x) :
      out.mem.read x = s.mem.read x := by
    have narrow (off n : Nat) (first : 528 ≤ off) (last : off + n ≤ 568) : ¬(headerSlice initial off n).Contains x := by
      intro h
      apply held
      have bounds : (headerSlice initial 528 40).Valid :=
        regionSlice_valid _ _ _ entry.headerPlaced (by change 568 ≤ 1064; decide)
      have expand : headerSlice initial off n = regionSlice (headerSlice initial 528 40) (off - 528) n := by
        unfold headerSlice
        change Region.mk (initial.regs.rdx + BitVec.ofNat 64 off) n =
          Region.mk (initial.regs.rdx + BitVec.ofNat 64 528 + BitVec.ofNat 64 (off - 528)) n
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 528 + (off - 528) = off by omega]
      exact regionSlice_inside _ _ _ bounds (by change off - 528 + n ≤ 40; omega) x (expand ▸ h)
    exact (result.frame x (by rw [ivLen]; exact narrow 552 16 (by decide) (by decide)) slot).trans
      ((congrArg (fun m : Mem => m.read x) mem).trans (entry.associated_words_frame ready.header x
        (narrow 528 24 (by decide) (by decide))))
  refine ⟨_, before, out, events, setup.append entered, loan, copied, steps,
    ⟨result.pc, result.live, (congrArg (fun t : Cpu => t.flags.df) result.kept).trans direction, result.stack,
      (congrArg (fun t : Cpu => t.regs.get .r12) result.kept).trans (header.trans ready.header),
      (congrArg (fun t : Cpu => t.regs.get .r15) result.kept).trans (r15.trans ready.source),
      (congrArg (fun t : Cpu => t.regs.get .r14) result.kept).trans (r14.trans ready.length),
      result.images, endPtr, countOut, wordsOut, result.data⟩, preserve, ?_, ?_⟩
  · rw [associatedIvSetupEvents, exactSetup, callEvent, atCall, callerSP]
  · rw [copy_events_of_completed (entry.copy_entry loan) copied, associatedIvCopyEvents]
    change Discv5.Copy.X86_64.callTrace p.copy before.regs.rdi before.regs.rsi
      (before.regs.rsp - 8#64) before.regs.rdx.toNat = _
    have rsp : before.regs.rsp = privateStack initial := callerSP
    rw [dstAddr, srcAddr, rsp, countReg]
    rfl

end Discv5.PacketDecode.X86_64
