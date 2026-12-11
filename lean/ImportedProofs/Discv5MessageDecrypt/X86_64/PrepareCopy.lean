import ImportedProofs.Discv5MessageDecrypt.X86_64.CallReplay

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.AES128GCMAE.X86_64 (ReadRegion WriteRegion)

def copySource (s : Cpu) (packet : ByteList) (header : Header) : Region :=
  regionSlice (packetBuffer s packet) (packet.offset + header.associated.size) (sealed packet.bytes header).size

def copyDestination (s : Cpu) (packet : ByteList) (header : Header) : Region :=
  regionSlice (wrapperStack s) 1568 (sealed packet.bytes header).size

theorem copy_source_fit {packet : ByteList} {header : Header}
    (layout : packet.WellFormed) (matchPacket : MatchingDecode packet.bytes header) :
    packet.offset + header.associated.size + (sealed packet.bytes header).size ≤ packet.size := by
  obtain ⟨mask, iv, decoder⟩ := matchPacket
  have covered := decoder.associated_bounds.2.2
  have sealedCount := decoder.sealed_size.1
  have contained := layout.2.2.2
  have offset := layout.2.2.1
  omega

theorem copy_destination_fit {packet : ByteList} {header : Header}
    (matchPacket : MatchingDecode packet.bytes header) :
    1568 + (sealed packet.bytes header).size ≤ 2912 := by
  obtain ⟨mask, iv, decoder⟩ := matchPacket
  have limit := decoder.sealed_size.2
  omega

theorem private_stack_offset (s : Cpu) :
    privateStack s = (wrapperStack s).base + 1544#64 := by
  change s.regs.rsp - 1368#64 = s.regs.rsp - 2912#64 + 1544#64
  bv_omega

theorem child_return_address (s : Cpu) : (childReturn s).base = privateStack s - 8#64 := by
  rw [private_stack_offset]
  change s.regs.rsp - 2912#64 + 1536#64 = s.regs.rsp - 2912#64 + 1544#64 - 8#64
  bv_omega

structure CopyPrepared (original child : Cpu) (base copy : Val) (packet : ByteList)
    (header : Header) : Prop where
  pc : child.rip = copy
  sp : child.regs.get .rsp = (childReturn original).base
  live : child.ms = none
  direction : child.flags.df = false
  link : Discv5.Copy.X86_64.continuation child = base + 107#64
  size : child.regs.rdx.toNat = (sealed packet.bytes header).size
  source : child.regs.rsi = (copySource original packet header).base
  destination : child.regs.rdi = (copyDestination original packet header).base
  headerArg : child.regs.get .rbx = original.regs.rdi
  keyArg : child.regs.get .rbp = original.regs.rsi
  packetArg : child.regs.get .r12 = original.regs.rdx
  messageArg : child.regs.get .r13 = original.regs.rcx

theorem prepare_copy_call {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s guarded : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity)
    {before : List Event} (prefixRun : LinkedReplay (wrapperFamily base wc wg) a s before guarded)
    (guard : AfterGuard s guarded base packet header) (enough : 17 ≤ (sealed packet.bytes header).size) :
    ∃ events child, LinkedReplay (wrapperFamily base wc wg) a guarded events child ∧
      CopyPrepared s child base copy packet header ∧ child = enterChild (executeLinear prepareCopy guarded) copy ∧
      events = prepareCopyTrace (base + 61#64) (privateStack s) s.regs.rdx ++
        [(base + 102#64, callInstruction wc, [⟨true, privateStack s - 8#64, 8⟩])] := by
  let stage := executeLinear prepareCopy guarded
  obtain ⟨prepEvents, prepPath⟩ := copy_preparation_path h guard enough
  have resident := prefixRun.keeps_code h.codeRights (wrapper_loaded h.nativeLoaded)
  have prep := prepPath.replay h.codeRights resident
  have loaded := prep.keeps_code h.codeRights resident
  obtain ⟨pc, live, df, sp, memory, hdr, keyp, pkt, msg, hc, sealedCount, dst, src, n⟩ :=
    copy_arguments guarded guard.live
  have site : stage.rip = base + 102#64 := by
    rw [pc, guard.pc, if_neg (Nat.not_lt_of_ge enough), BitVec.add_assoc]
    rfl
  have target : canonical copy = true := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      (h.copyRights.code 0 (by decide)).1
  have delta := copy_call_delta h.relocation
  have call := native_child_call h.codeRights loaded (linked_copy_site wc wg) (by decide) site live target
    delta (call_return_slot_grants h.stackAccess (sp.trans guard.stack))
  let child := enterChild stage copy
  have readOffset : (sealedHeader guarded).readSize .q (guarded.regs.get .r12 + 8#64) =
      BitVec.ofNat 64 packet.offset := by
    have kept : stage.mem.readSize .q (s.regs.rdx + 8#64) = s.mem.readSize .q (s.regs.rdx + 8#64) := by
      apply span_read64 (r := packetBuffer s packet) (off := 8)
        (show 16 ≤ packet.size from Nat.le_trans (by decide) (Nat.le_trans h.packetLayout.1 h.packetLayout.2.2.1))
        h.packetAccess.valid
      intro p atPacket
      exact (prefixRun.append prep).keeps_unwritable p (h.packet_readonly atPacket)
    have stored := h.packetEncoding.offset
    rw [← byteView_read64] at stored
    rw [guard.packetArg, ← memory]
    exact kept.trans stored
  have headerSize : guarded.regs.get .r14 = BitVec.ofNat 64 header.associated.size :=
    by simpa only [BitVec.ofNat_toNat] using congrArg (BitVec.ofNat 64) guard.headerCount
  have childSP : child.regs.get .rsp = (childReturn s).base := by
    change stage.regs.get .rsp - 8#64 = _
    rw [sp, guard.stack, child_return_address]
  refine ⟨_, child, prep.append call, ⟨rfl, childSP, live, df.trans guard.direction, ?_, ?_, ?_, ?_,
    hdr.trans guard.headerArg, keyp.trans guard.keyArg, pkt.trans guard.packetArg, msg.trans guard.messageArg⟩, rfl, ?_⟩
  · change (stage.mem.writeSize .q (stage.regs.get .rsp - 8#64) (stage.rip + 5#64)).readSize .q
      (stage.regs.get .rsp - 8#64) = _
    rw [read64_write64, site, BitVec.add_assoc]
    rfl
  · change (stage.regs.get .rdx).toNat = _
    rw [n, guard.sealedCount]
  · change stage.regs.get .rsi = _
    rw [src, readOffset, guard.packetArg, headerSize, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  · change stage.regs.get .rdi = _
    rw [dst, guard.stack, private_stack_offset, BitVec.add_assoc]
    rfl

  · rw [prepPath.trace, prepare_copy_trace _ guard.live, guard.pc, if_neg (Nat.not_lt_of_ge enough), site,
      show stage.regs.rsp = privateStack s from sp.trans guard.stack, show guarded.regs.rsp = privateStack s from guard.stack,
      show guarded.regs.r12 = s.regs.rdx from guard.packetArg]

theorem derive_copy_entry {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s child : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity)
    {events : List Event} (ran : LinkedReplay (wrapperFamily base wc wg) a s events child)
    (staged : CopyPrepared s child base copy packet header) :
    Discv5.Copy.X86_64.Entry (copyGrants a) child ∧ CopyCanonical child := by
  have fromFit := copy_source_fit h.packetLayout h.matching
  have toFit := copy_destination_fit h.matching
  let src := copySource s packet header
  let dst := copyDestination s packet header
  have srcRights : ReadRegion a src := read_slice h.packetAccess _ _ fromFit
  have dstRights : WriteRegion a dst := write_slice h.stackAccess _ _ toFit
  have linkRights : ReadRegion a (childReturn s) :=
    read_slice h.stackAccess.toReadRegion 1536 8 (show 1544 ≤ 2912 from by decide)
  have inSource (p : Val) (one : (Discv5.Copy.X86_64.source child).Contains p) : src.Contains p := by
    change child.regs.rsi.toNat ≤ p.toNat ∧ p.toNat < child.regs.rsi.toNat + child.regs.rdx.toNat at one
    rw [staged.source, staged.size] at one
    exact one
  have inDest (p : Val) (one : (Discv5.Copy.X86_64.destination child).Contains p) : dst.Contains p := by
    change child.regs.rdi.toNat ≤ p.toNat ∧ p.toNat < child.regs.rdi.toNat + child.regs.rdx.toNat at one
    rw [staged.destination, staged.size] at one
    exact one
  have inStack (p : Val) (one : (Discv5.Copy.X86_64.stack child).Contains p) : (childReturn s).Contains p := by
    change (child.regs.get .rsp).toNat ≤ p.toNat ∧ p.toNat < (child.regs.get .rsp).toNat + 8 at one
    rw [staged.sp] at one
    exact one
  have inCode (p : Val) (one : (Discv5.Copy.X86_64.code child).Contains p) : (copyCode copy).Contains p := by
    change child.rip.toNat ≤ p.toNat ∧ p.toNat < child.rip.toNat + 9 at one
    rw [staged.pc] at one
    exact one
  have grantedCode (p : Val) (member : (copyCode copy).Contains p) : canonical p = true ∧ a.executable p := by
    obtain ⟨off, fits, rfl⟩ := offset_of_contains member
    exact h.copyRights.code off fits
  have destOwn (p : Val) (one : (Discv5.Copy.X86_64.destination child).Contains p) :
      (parentScope base copy gcm s packet capacity).exclusive p :=
    Or.inl (regionSlice_inside (wrapperStack s) 1568 _ h.stackAccess.valid toFit p (inDest p one))
  have disjoint : (childReturn s).Disjoint dst :=
    regionSlices_disjoint (wrapperStack s) 1536 8 1568 _ h.stackAccess.valid (by decide) toFit
  have codeLoaded := ran.keeps_code h.copyRights (copyLoaded h.copyLoaded)
  have codeImage : Discv5.Copy.X86_64.ImageLoaded child.rip child.mem := by
    rw [staged.pc]
    exact copyLoaded_image codeLoaded
  have linkInside : (wrapperCode base).Contains (base + 107#64) :=
    contains_at h.codeValid 107 (show 107 < extent from by decide)
  have linkCode : canonical (base + 107#64) = true ∧ a.executable (base + 107#64) :=
    h.codeRights.code 107 (by rw [chunks_length]; decide)
  have stackAligned : child.regs.rsp.toNat % 16 = 8 := by
    change (child.regs.get .rsp).toNat % 16 = 8
    rw [staged.sp, child_return_address, privateStack]
    change (s.regs.rsp - 1368#64 - 8#64).toNat % 16 = 8
    rw [BitVec.sub_sub, show 1368#64 + 8#64 = 1376#64 by rfl]
    have aligned := h.stackAligned
    have available : 1376 ≤ s.regs.rsp.toNat := Nat.le_trans (by decide) h.stackAvailable
    have out := frame_base_end s.regs.rsp 1376 available
    omega
  constructor
  · refine ⟨codeImage, staged.live, staged.direction, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      stackAligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change child.rip.toNat + 9 ≤ 2 ^ 64
      rw [staged.pc]
      exact h.copyValid
    · change child.regs.rsi.toNat + child.regs.rdx.toNat ≤ 2 ^ 64
      rw [staged.source, staged.size]
      exact srcRights.valid
    · change child.regs.rdi.toNat + child.regs.rdx.toNat ≤ 2 ^ 64
      rw [staged.destination, staged.size]
      exact dstRights.valid
    · change (child.regs.get .rsp).toNat + 8 ≤ 2 ^ 64
      rw [staged.sp]
      exact linkRights.valid
    · intro p hit1 hit2
      have fromPacket := regionSlice_inside (packetBuffer s packet) _ _ h.packetAccess.valid fromFit p
        (inSource p hit1)
      exact h.exclusive p (destOwn p hit2) (Or.inr (Or.inr (Or.inl fromPacket)))
    · intro p hit1 hit2
      exact h.exclusive p (destOwn p hit2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (inCode p hit1)))))))
    · intro p hit1 hit2
      exact disjoint p ⟨inStack p hit1, inDest p hit2⟩
    · rw [staged.link]; exact linkCode.1
    · intro hit
      have found := inCode _ hit
      rw [staged.link] at found
      exact h.copyWrapper _ ⟨found, linkInside⟩
    · rw [staged.link]; exact linkCode.2
    · exact fun p inside => (grantedCode p (inCode p inside)).2
    · exact fun p inside => (srcRights.read p (inSource p inside)).2
    · exact fun p inside => (linkRights.read p (inStack p inside)).2
    · exact fun p inside => (dstRights.write p (inDest p inside)).2
  · exact ⟨fun p inside => (grantedCode p (inCode p inside)).1,
      fun p inside => (srcRights.read p (inSource p inside)).1,
      fun p inside => (dstRights.write p (inDest p inside)).1,
      fun p inside => (linkRights.read p (inStack p inside)).1⟩

end Discv5.MessageDecrypt.X86_64
