import ImportedProofs.Discv5PacketDecode.X86_64.NonceData

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

def nonceSetupEvents (p : Program) (initial : Cpu) : List Event :=
  nonceEvents p initial ++ [callEvent p .copyNonce (privateStack initial)]

def nonceCopyEvents (p : Program) (initial : Cpu) : List Discv5.Copy.X86_64.Observation :=
  Discv5.Copy.X86_64.callTrace p.copy (initial.regs.rdx + 16#64)
    (plaintextBase initial + 9#64) (privateStack initial - 8#64) 12

theorem Entry.nonce_stage {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : VersionChecked p initial s packet node iv)
    (passed : ((clearBytes packet node iv).drop 6).take 2 ≠ [0, 0]) (size : WellSized packet) :
    ∃ (nonce : Vector UInt8 12) (setup : List Event) (before out : Cpu)
      (events : List Discv5.Copy.X86_64.Observation),
      Authdata.vectorOf 12 (((clearBytes packet node iv).drop 9).take 12) = some nonce ∧
      Replay p.wrapper p.calls a s setup (CallState before p.copy) ∧
      CopyLoan p initial (CallState before p.copy) packet.size ∧
      Discv5.Copy.X86_64.Completed (CallState before p.copy) out events ∧
      events.length = 16 ∧ out.rip = p.wrapper + 291#64 ∧ ClearPrefix p initial out packet node iv ∧
      Bytes out.mem (initial.regs.rdx + 16#64) nonce.toList ∧
      FlagWords initial out.mem (clearFlag packet node iv) ∧
      setup = nonceSetupEvents p initial ∧ events = nonceCopyEvents p initial := by
  have pc : s.rip = p.wrapper + 254#64 := ready.pc.trans (if_neg passed)
  obtain ⟨trace, ran, setupEvents⟩ := entry.nonce_replay ready.toClearPrefix pc
  let before := runLinear setNonceArguments s
  obtain ⟨nextPC, running, memory, dst, src, length, header, r14, plain, stack⟩ := nonce_args s ready.live
  have atCall : before.rip = Callee.copyNonce.pc p := by rw [nextPC, pc, BitVec.add_assoc]; rfl
  have sp : before.regs.get .rsp = privateStack initial := stack.trans ready.stack
  have df : before.flags.df = false := (congrArg (·.2.2.2.2.2) ran.platform).trans ready.direction
  have images := entry.replay_images ready.images ran
  have srcAddr : before.regs.rsi = plaintextBase initial + BitVec.ofNat 64 9 := by
    change before.regs.get .rsi = _
    rw [src, ready.source]
  have dstAddr : before.regs.rdi = initial.regs.rdx + BitVec.ofNat 64 16 := by
    change before.regs.get .rdi = _
    rw [dst, ready.header]
    rfl
  let bytes := ((clearBytes packet node iv).drop 9).take 12
  have bytesCount : bytes.length = 12 := nonce_bytes_length packet node iv size
  have count : before.regs.rdx.toNat = bytes.length := by
    change (before.regs.get .rdx).toNat = _
    rw [length, bytesCount]
    rfl
  have fitsSource : 9 + bytes.length ≤ 496 := by rw [bytesCount]; decide
  have fitsTarget : 16 + bytes.length ≤ 1064 := by rw [bytesCount]; decide
  have readable : Bytes before.mem (plaintextBase initial + BitVec.ofNat 64 9) bytes := by
    rw [memory]
    exact (entry.saved_flag_clear ready.toClearPrefix).slice 9 12
  have entered := Callee.retired .copyNonce before running atCall images.wrapper entry.relocations
    (entry.call_target .copyNonce) (entry.call_grants .copyNonce atCall sp)
  have loan := entry.plain_copy_loan .copyNonce rfl atCall sp running df images
    fitsSource fitsTarget srcAddr dstAddr count
  obtain ⟨out, copy, copied, ticks, result⟩ := entry.plain_copy_data .copyNonce rfl atCall sp running df images
    fitsSource fitsTarget srcAddr dstAddr count readable
  obtain ⟨nonce, selected, value⟩ := vectorOf_exists bytesCount
  have lengthOut : out.regs.get .r14 = BitVec.ofNat 64 packet.bytes.size :=
    (congrArg (fun t : Cpu => t.regs.get .r14) result.kept).trans (r14.trans ready.length)
  have headerOut : out.regs.get .r12 = initial.regs.get .rdx :=
    (congrArg (fun t : Cpu => t.regs.get .r12) result.kept).trans (header.trans ready.header)
  have plainOut : out.regs.get .r15 = plaintextBase initial :=
    (congrArg (fun t : Cpu => t.regs.get .r15) result.kept).trans (plain.trans ready.source)
  have dirOut : out.flags.df = false := (congrArg (fun t : Cpu => t.flags.df) result.kept).trans df
  have sharedOut (x : Val) (h : (p.scope initial packet.size).shared x) : out.mem.read x = initial.mem.read x := by
    have noDst : ¬(headerSlice initial 16 bytes.length).Contains x := fun hit =>
      entry.apart x h (.inl (Crypto.HMACSHA256.regionSlice_inside _ _ _ entry.headerPlaced fitsTarget x hit))
    have noSlot : ¬(childSlot initial).Contains x := fun hit => entry.apart x h (entry.child_slot_inside hit)
    have prior := ran.unwritten x (fun w => entry.apart x h (entry.authorityScope.write x w))
    exact (result.frame x noDst noSlot).trans (prior.trans (ready.shared x h))
  have plainData : Bytes out.mem (plaintextBase initial) (clearBytes packet node iv) := by
    intro i fits
    let x := plaintextBase initial + BitVec.ofNat 64 i
    have room : i < 496 := by
      rw [clear_bytes_length] at fits
      have := Nat.min_le_left 496 (packet.bytes.size - 16)
      omega
    let r := clearSlice initial 0 496
    have base : r.base = plaintextBase initial := (clear_slice_base initial 0 496).trans (BitVec.add_zero _)
    have sits : r.Contains x :=
      Crypto.ARM64.Imported.caller_region_contains_offset r
        (Crypto.HMACSHA256.regionSlice_valid _ _ _ entry.stack_valid (by change 1976 + 496 ≤ 2544; decide))
        i room
        |> fun h => by simpa only [base, x] using h
    have insideStack : (stackRegion initial).Contains x :=
      Crypto.HMACSHA256.regionSlice_inside _ _ _ entry.stack_valid
        (by change 1976 + 496 ≤ 2544; decide) x sits
    have noDst : ¬(headerSlice initial 16 bytes.length).Contains x := fun hit =>
      entry.stackHeader x ⟨insideStack, Crypto.HMACSHA256.regionSlice_inside _ _ _
        entry.headerPlaced fitsTarget x hit⟩
    have noSlot : ¬(childSlot initial).Contains x := fun hit =>
      Crypto.HMACSHA256.regionSlices_disjoint _ 1424 8 1976 496 entry.stack_valid
        (by decide) (by change 1976 + 496 ≤ 2544; decide) x ⟨hit, sits⟩
    exact (result.frame x noDst noSlot).trans
      (congrArg (fun m : Mem => m.read x) memory |>.trans
        (entry.saved_flag_clear ready.toClearPrefix i fits))
  have ivOut : Bytes out.mem initial.regs.rdx iv.toList := by
    apply entry.header_iv_frame ready.ivBytes
    intro x inIV
    have ivFits : 0 + 16 ≤ (headerRegion initial).bytes := by change 16 ≤ 1064; decide
    have inHeader : (headerRegion initial).Contains x :=
      regionSlice_inside _ _ _ entry.headerPlaced ivFits x inIV
    have noDst : ¬(headerSlice initial 16 bytes.length).Contains x := fun hit =>
      regionSlices_disjoint _ 0 16 16 bytes.length entry.headerPlaced (by decide) fitsTarget x ⟨inIV, hit⟩
    have noSlot : ¬(childSlot initial).Contains x := fun hit =>
      entry.stackHeader x ⟨regionSlice_inside _ _ _ entry.stack_valid (by change 1432 ≤ 2544; decide) x hit,
        inHeader⟩
    have saved := entry.saved_flag_frame ready.stack ready.header x
      (fun hit => entry.stackHeader x ⟨regionSlice_inside _ _ _ entry.stack_valid
        (by change 2480 ≤ 2544; decide) x hit, inHeader⟩)
      (fun hit => regionSlices_disjoint _ 0 16 32 8 entry.headerPlaced (by decide)
        (by change 40 ≤ 1064; decide) x ⟨inIV, hit⟩)
    exact (result.frame x noDst noSlot).trans ((congrArg (fun m : Mem => m.read x) memory).trans saved)
  have spillOut (x : Val) (held : (spillRegion initial).Contains x) :
      out.mem.read x = (savedMemory initial).read x := by
    have noHeader := entry.spill_disjoint_header held
    have saved := entry.saved_flag_frame ready.stack ready.header x
      (entry.spill_disjoint_prefix (off := 2472) (width := 8) (by decide) held)
      (fun hit => noHeader (regionSlice_inside _ _ _ entry.headerPlaced (by change 40 ≤ 1064; decide) x hit))
    have noDst : ¬(headerSlice initial 16 bytes.length).Contains x := fun h =>
      noHeader (regionSlice_inside _ _ _ entry.headerPlaced fitsTarget x h)
    exact (result.frame x noDst (entry.spill_disjoint_slot held)).trans
      ((congrArg (fun m : Mem => m.read x) memory).trans (saved.trans (ready.spills x held)))
  refine ⟨nonce, _, before, out, copy, selected, ran.append entered, loan, copied,
    ticks.trans (congrArg (· + 4) bytesCount), result.pc,
    ⟨result.live, dirOut, result.stack, headerOut, lengthOut, plainOut, result.images, sharedOut, ivOut, plainData, spillOut⟩,
    value.symm ▸ result.data, entry.flag_words_copy_frame result bytesCount
      (memory.symm ▸ entry.saved_flag_words ready.toClearPrefix size), ?_, ?_⟩
  · rw [nonceSetupEvents, setupEvents, callEvent, atCall, sp]
  · have actual := copy_events_of_completed (entry.copy_entry loan) copied
    rw [actual, nonceCopyEvents]
    change Discv5.Copy.X86_64.callTrace p.copy before.regs.rdi before.regs.rsi
      (before.regs.rsp - 8#64) before.regs.rdx.toNat = _
    have rsp : before.regs.rsp = privateStack initial := sp
    rw [srcAddr, dstAddr, rsp, count, bytesCount]


theorem Entry.nonce_scheduled {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : VersionChecked p initial s packet node iv)
    (passed : ((clearBytes packet node iv).drop 6).take 2 ≠ [0, 0]) (size : WellSized packet)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ (nonce : Vector UInt8 12) (setup : List Event) (child out : Cpu)
      (events : List Discv5.Copy.X86_64.Observation),
      Authdata.vectorOf 12 (((clearBytes packet node iv).drop 9).take 12) = some nonce ∧
      Schedule p.wrapper p.calls a peer tick s setup child ∧
      CopySchedule.Scheduled p.copy (p.wrapper + 291#64) peer (tick + setup.length) child events out ∧
      events.length = 16 ∧ out.rip = p.wrapper + 291#64 ∧ ClearPrefix p initial out packet node iv ∧
      Bytes out.mem (initial.regs.rdx + 16#64) nonce.toList ∧
      FlagWords initial out.mem (clearFlag packet node iv) ∧
      setup = nonceSetupEvents p initial ∧ events = nonceCopyEvents p initial := by
  obtain ⟨nonce, setup, before, out, copied, decoded, entered, loan, ran, ticks, pc, clear, data, flag, exactSetup, exactCopy⟩ :=
    entry.nonce_stage ready passed size
  have code (i : Nat) (fit : i < extent) :
      (p.scope initial packet.size).protected (p.wrapper + BitVec.ofNat 64 i) :=
    .inl (Program.executable_shared (.inl (Crypto.ARM64.Imported.caller_region_contains_offset
      p.code entry.wrapperPlaced i fit)))
  obtain ⟨childMem, duringSetup, childHeld⟩ :=
    entered.scheduled peer entry.authorityScope code tick s.mem (fun _ _ => rfl)
  obtain ⟨outMem, duringCopy, outHeld⟩ :=
    entry.copy_scheduled loan ran peer (tick + setup.length) childMem childHeld
  have link : Discv5.Copy.X86_64.continuation (CallState before p.copy) = p.wrapper + 291#64 := by
    have abi := _root_.X86_64.discv5_copy.equal.abi _ _ _ _ (entry.copy_entry loan) ran
    exact abi.2.2.symm.trans pc
  have images : Images p {out with mem := outMem} :=
    entry.images_frame clear.images (fun x h => outHeld x (.inl h))
  have bytes := entry.clear_bytes_frame clear.plaintext outHeld
  have nonceOut := bytes_agree (r := headerRegion initial) entry.headerPlaced (fun x h => outHeld x (.inr (.inl h)))
    16 (by rw [Vector.length_toList]; change 16 + 12 ≤ 1064; decide) data
  exact ⟨nonce, setup, _, {out with mem := outMem}, copied, decoded, duringSetup, loan.pc ▸ link ▸ duringCopy,
    ticks, pc, ⟨clear.live, clear.direction, clear.stack, clear.header, clear.length, clear.source,
      images, fun x h => (outHeld x (.inl h)).trans (clear.shared x h),
      entry.header_iv_borrowed clear.ivBytes outHeld, bytes,
      fun x h => (outHeld x (entry.spill_protected h)).trans (clear.spills x h)⟩, nonceOut, entry.flag_words_borrowed flag outHeld,
    exactSetup, exactCopy⟩

end Discv5.PacketDecode.X86_64
