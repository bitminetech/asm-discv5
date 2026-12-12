import ImportedProofs.Discv5PacketDecode.ARM64.HeaderCopy

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_aligned)
open Crypto.Poly1305.ARM64 (decodeAt)
open Discv5.Bucket.ARM64 (write64_outside)
open Discv5.Copy.ARM64 (kept size)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem Readable.after {R : Type} {img : R → Program} {s t : State} {events : List InstructionObservation}
    {r : Region} (access : Readable s.mem r) (run : LinkedExecution img s events t) : Readable t.mem r :=
  ⟨access.valid, fun p h => linked_preserves_read run p 1 (access.bytes p h)⟩

theorem Writable.after {R : Type} {img : R → Program} {s t : State} {events : List InstructionObservation}
    {r : Region} (access : Writable s.mem r) (run : LinkedExecution img s events t) : Writable t.mem r :=
  ⟨access.toReadable.after run, fun p h => linked_preserves_write run p 1 (access.writes p h)⟩

private theorem nonce_call_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 256 = decode calls.copyNonce := by
  change decode (calls.copyNonce.extractLsb' 24 8 ++ calls.copyNonce.extractLsb' 16 8 ++
    calls.copyNonce.extractLsb' 8 8 ++ calls.copyNonce.extractLsb' 0 8) = decode calls.copyNonce
  rw [unpack_word]

structure NonceResult (s t : State) (flag : Addr) (clear : List UInt8) : Prop where
  stack : t.sp = s.sp
  header : t.readReg64 .x21 = s.readReg64 .x21
  total : t.readReg64 .x23 = s.readReg64 .x23
  flagValue : t.readReg64 .x25 = flag
  clearAddress : t.readReg64 .x24 = s.readReg64 .x24
  clearBytes : Bytes t.mem (t.readReg64 .x24) clear
  flagStored : t.mem.read64 (s.readReg64 .x21 + 32#64) = flag
  nonce : Bytes t.mem (s.readReg64 .x21 + 16#64) ((clear.drop 9).take 12)
  frame : ∀ p, ¬ (⟨s.readReg64 .x21 + 32#64, 8⟩ : Region).Contains p →
    ¬ (⟨s.readReg64 .x21 + 16#64, 12⟩ : Region).Contains p →
    t.mem.cells p = s.mem.cells p

theorem Entry.nonce_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {events : List InstructionObservation}
    {clear : List UInt8} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s events t)
    (pc : t.pc = base + 236#64) (live : t.status = .Running) (sp : t.sp = localBase s)
    (header : t.readReg64 .x21 = s.readReg64 .x2) (clearPtr : t.readReg64 .x24 = localBase s + 544#64)
    (enough : 47 ≤ clear.length) (bound : clear.length ≤ 496) (plain : Bytes t.mem (t.readReg64 .x24) clear) :
    ∃ out steps, LinkedExecution (imageAt base copy ctr loadBE calls) t steps out ∧
      steps.length ≤ 70 ∧ out.pc = base + 260#64 ∧ out.status = .Running ∧
      NonceResult t out (packetFlag t) clear ∧
      steps = flagNonceTrace (base + 236#64) t.sp (t.readReg64 .x24) (t.readReg64 .x21) ++
        headerCopyTrace (base + 256#64) t.sp copy (t.readReg64 .x24 + 9#64) (t.readReg64 .x21 + 16#64) 12 := by
  have stackPtr : t.readReg64 .x24 = (stackBuffer s).base + 1968#64 := by
    rw [clearPtr, local_base_eq, BitVec.add_assoc]
    rfl
  have allStack := entry.stackAccess.after run
  have allHeader := entry.headerAccess.after run
  have read : t.mem.canRead (t.readReg64 .x24 + 8#64) 1 = true := by
    rw [stackPtr, BitVec.add_assoc]
    exact caller_region_read _ _ allStack.valid allStack.bytes 1976 1 (by change 1977 ≤ 2560; decide)
  have write : t.mem.canWrite (t.readReg64 .x21 + 32#64) 8 = true := by
    rw [header]
    exact caller_region_write _ _ allHeader.valid allHeader.writes 32 8 (by change 40 ≤ 1064; decide)
  obtain ⟨first, staged, count, callPC, flagTrace⟩ := flag_nonce_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pc (run.keeps_code entry.wrapperImage) live read write
  have args := nonce_args t
  let source := regionSlice (stackBuffer s) 1977 12
  let dest := regionSlice (headerBuffer s) 16 12
  have srcPtr : source.base = t.readReg64 .x24 + 9#64 := by
    rw [stackPtr, BitVec.add_assoc]
    rfl
  have dstPtr : dest.base = t.readReg64 .x21 + 16#64 := by rw [header]; rfl
  have srcStack (p : Addr) (inside : source.Contains p) : (stackBuffer s).Contains p :=
    regionSlice_inside _ _ _ allStack.valid (by change 1989 ≤ 2560; decide) p inside
  have dstHeader (p : Addr) (inside : dest.Contains p) : (headerBuffer s).Contains p :=
    regionSlice_inside _ _ _ allHeader.valid (by change 28 ≤ 1064; decide) p inside
  have aligned : (nonceArgs t).sp.toNat % 16 = 0 := by
    rw [args.2.2.2.2.2.2.2.2.1, sp]
    exact stackRegion_aligned _ 1136 entry.stackAligned (by decide) (by have := entry.stackAvailable; omega)
  have callInstruction := (nonce_call_decoded calls).trans entry.relocations.copyNonce
  have resume : decodeAt (fun addr => program addr calls) 260 =
      some (.moveWide .W64 .MOVZ .x0 6 0) := rfl
  have srcAccess := (allStack.toReadable.after staged).slice 1977 12 (by change 1989 ≤ 2560; decide)
  have dstAccess := (allHeader.after staged).slice 16 12 (by change 28 ≤ 1064; decide)
  have callArgs : (nonceArgs t).readReg64 .x0 = dest.base ∧ (nonceArgs t).readReg64 .x1 = source.base ∧
      size (nonceArgs t) = dest.bytes ∧ source.bytes = dest.bytes := by
    refine ⟨args.1.trans dstPtr.symm, args.2.1.trans srcPtr.symm, ?_, rfl⟩
    change ((nonceArgs t).readReg64 .x2).toNat = 12
    rw [args.2.2.1]
    rfl
  have apart : source.Disjoint dest := by
    rintro p ⟨a, b⟩
    exact entry.headerStack p ⟨dstHeader p b, srcStack p a⟩
  obtain ⟨out, tail, suffix, cost, result, _, copyTrace⟩ := entry.header_copy placed callPC (by decide) callInstruction resume
    ((run.append staged).keeps_code entry.wrapperImage) ((run.append staged).keeps_code entry.copyImage)
    (show (nonceArgs t).status = .Running from live) aligned srcAccess dstAccess callArgs apart
    (fun p h => .inr (.inr (srcStack p h))) (fun p h => .inl (dstHeader p h))
  have keep : ∀ r ∈ ([Reg.x21, .x23, .x24, .x25] : List Reg), out.readReg64 r = (nonceArgs t).readReg64 r := by
    intro r h
    have value := congrArg (fun u : State => u.readReg64 r) result.preserved
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simpa [kept, called, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write] using value
  have stack : out.sp = t.sp := by
    have h := congrArg State.sp result.preserved
    exact h
  have hdr : out.readReg64 .x21 = t.readReg64 .x21 := by rw [keep .x21 (by simp), args.2.2.2.2.2.1]
  have total : out.readReg64 .x23 = t.readReg64 .x23 := by rw [keep .x23 (by simp), args.2.2.2.2.2.2.1]
  have clearAddress : out.readReg64 .x24 = t.readReg64 .x24 := by rw [keep .x24 (by simp), args.2.2.2.2.1]
  have flag : out.readReg64 .x25 = packetFlag t := by rw [keep .x25 (by simp), args.2.2.2.1]
  have frameFirst (p : Addr) (outside : ¬(headerBuffer s).Contains p) : (nonceArgs t).mem.cells p = t.mem.cells p := by
    have untouch : ¬Discv5.Copy.ARM64.Within (t.readReg64 .x21 + 32#64) 8 p := by
      rintro ⟨i, fit, rfl⟩
      rw [header, BitVec.add_assoc, ← BitVec.ofNat_add] at outside
      exact outside (caller_region_contains_offset _ allHeader.valid (32 + i) (by change 32 + i < 1064; omega))
    exact write64_outside _ _ _ _ untouch
  have stable (p : Addr) (inside : (stackBuffer s).Contains p) : out.mem.cells p = t.mem.cells p := by
    have offHeader (h : (headerBuffer s).Contains p) := entry.headerStack p ⟨h, inside⟩
    exact (result.frame p (fun h => offHeader (dstHeader p h))).trans (frameFirst p offHeader)
  have clearStack (i : Nat) (h : i < clear.length) :
      (stackBuffer s).Contains (t.readReg64 .x24 + BitVec.ofNat 64 i) := by
    rw [stackPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ allStack.valid (1968 + i) (by change 1968 + i < 2560; omega)
  have clearBytes : Bytes out.mem (out.readReg64 .x24) clear := by
    rw [clearAddress]
    intro i hi
    rw [read8_of_cell _ (stable _ (clearStack i hi))]
    exact plain i hi
  have nonceBytes : Bytes out.mem (t.readReg64 .x21 + 16#64) ((clear.drop 9).take 12) := by
    intro i hi
    have h12 : i < 12 := by simp only [List.length_take, List.length_drop] at hi; omega
    have hClear : 9 + i < clear.length := by omega
    have destFit : i < dest.bytes := h12
    have srcFit : i < source.bytes := h12
    have eq := List.getElem_of_eq result.data (i := i) (by rw [Discv5.Copy.ARM64.readBytes_length]; exact destFit)
    rw [readBytes_nth _ _ _ _ destFit, readBytes_nth _ _ _ _ srcFit, dstPtr, srcPtr,
      BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    rw [List.getElem_take, List.getElem_drop]
    rw [show t.readReg64 .x24 + 9#64 + BitVec.ofNat 64 i =
      t.readReg64 .x24 + BitVec.ofNat 64 (9 + i) by rw [BitVec.ofNat_add, BitVec.add_assoc]] at eq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact eq.trans ((read8_of_cell _ (frameFirst _ (fun h => entry.headerStack _ ⟨h, clearStack _ hClear⟩))).trans (plain _ hClear))
  have pcOut := result.returned
  rw [callPC, BitVec.add_assoc] at pcOut
  refine ⟨out, _, staged.append suffix, ?_, pcOut, result.live,
    ⟨stack, hdr, total, flag, clearAddress, clearBytes, ?_, nonceBytes, ?_⟩, ?_⟩
  · rw [List.length_append, count]
    change 5 * 12 + 5 ≥ tail.length at cost
    omega
  · have held : out.mem.read64 (t.readReg64 .x21 + 32#64) =
        (nonceArgs t).mem.read64 (t.readReg64 .x21 + 32#64) := by
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro i
      apply result.frame
      rw [header]
      exact fun hit => outside_slots (s.readReg64 .x2) 32 8 12 16 (.inr (by decide))
        (by decide) (by decide) i.val i.isLt (region_within hit)
    rw [held, args.2.2.2.2.2.2.2.1]
    apply Discv5.Bucket.ARM64.read64_write64
  · intro p offFlag offNonce
    apply (result.frame p (fun h => offNonce (by rw [← dstPtr]; exact h))).trans
    have valid : (⟨t.readReg64 .x21 + 32#64, 8⟩ : Region).Valid := by
      rw [header]
      exact regionSlice_valid (headerBuffer s) 32 8 allHeader.valid (by change 40 ≤ 1064; decide)
    exact write64_outside _ _ _ _ (fun h => offFlag (within_region valid h))
  · rw [flagTrace, copyTrace, callPC, args.2.2.2.2.2.2.2.2.1, srcPtr, dstPtr]
    rfl

end Discv5.PacketDecode.ARM64
