import ImportedProofs.Discv5ENRDecode.ARM64RLPReplayOutput
import ImportedProofs.Discv5RLPDecode.Bridge

namespace Discv5.ENRDecode.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region Authority)
open Rlp.ARM64 Rlp.Layout Rlp.Reference
open Rlp.Baseline (Placement Event)

set_option maxRecDepth 16384

/-- The ENR ABI aligns the containing allocation. Its payload can start at
any byte offset. The fixed header words still use their natural alignment. -/
structure EncodedAt (m : Arm64.Memory) (encoded : Region) (off : Nat)
    (bytes : ByteArray) : Prop where
  sized : Sized m.read8 encoded
  lower : 24 ≤ off
  fits : off + bytes.size ≤ encoded.bytes
  offsetWord : WordAt m.read8 encoded.base 8 off
  countWord : WordAt m.read8 encoded.base 16 bytes.size
  payload : BytesAt m.read8 encoded.base off bytes

theorem EncodedAt.lane {m encoded off bytes} (layout : EncodedAt m encoded off bytes)
    {i : Nat} (fit : i < bytes.size) :
    encoded.Contains (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ layout.sized.1 _ (by have := layout.fits; omega)

theorem EncodedAt.payloadAt {m encoded off bytes} (layout : EncodedAt m encoded off bytes) :
    BytesAt m.read8 (encoded.base + BitVec.ofNat 64 off) 0 bytes := by
  intro i
  rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact layout.payload i

/-- Caller writes outside the ByteList allocation leave both its independent
extent and its possibly unaligned wire representation unchanged. -/
theorem EncodedAt.congr {m n encoded off bytes} (layout : EncodedAt m encoded off bytes)
    (keep : ∀ addr, encoded.Contains addr → n.read8 addr = m.read8 addr) :
    EncodedAt n encoded off bytes := by
  have fits := layout.fits
  have lower := layout.lower
  have contains (i : Nat) (hi : i < encoded.bytes) : encoded.Contains
      (encoded.base + BitVec.ofNat 64 i) := caller_region_contains_offset _ layout.sized.1 i hi
  have word {start value : Nat} (h : WordAt m.read8 encoded.base start value)
      (fit : start + 8 ≤ encoded.bytes) : WordAt n.read8 encoded.base start value := by
    refine ⟨h.1, fun i => ?_⟩
    have bound := i.isLt
    rw [keep _ (contains (start + i.val) (by omega))]
    exact h.2 i
  obtain ⟨region, align, extent, size⟩ := layout.sized
  refine ⟨⟨region, align, extent, word size (by omega)⟩,
    lower, fits, word layout.offsetWord (by omega), word layout.countWord (by omega), ?_⟩
  intro i
  have bound := i.isLt
  rw [keep _ (contains (off + i.val) (by omega))]
  exact layout.payload i

/-- Admission to the linked RLP entry at the call instruction inside ENR.
Only the input layout differs from the supplier's top-level entry. -/
structure RLPEntry (encoded items : Region) (off : Nat) (bytes : ByteArray)
    (p : Placement) (auth : Authority) (s : Arm64.State) : Prop where
  input : EncodedAt s.mem encoded off bytes
  output : Sized s.mem.read8 items
  place : p.valid (.decode encoded items off bytes) auth
  stack : p.stack.bytes = 0
  native : NativeEntry (.decode encoded items off bytes) p auth s

/-- Construct the adapter's entry from the linked call registers, the
stackless decoder image, and the caller's memory grants. -/
theorem RLPEntry.atCall {encoded items off bytes p auth s}
    (input : EncodedAt s.mem encoded off bytes)
    (output : Sized s.mem.read8 items)
    (placement : p.valid (.decode encoded items off bytes) auth)
    (stack : p.stack = ⟨s.sp, 0⟩)
    (callerLink : p.callerLink.bytes = 0)
    (live : s.status = .Running)
    (loaded : (Rlp.ARM64.program p.code.base).CodeLoaded s.mem)
    (imageSize : p.code.bytes = imageBytes)
    (pc : s.pc = p.code.base)
    (link : s.readReg64 .lr = p.returnAddress)
    (aligned : s.spAligned = true)
    (arg0 : s.readReg64 .x0 = encoded.base)
    (arg1 : s.readReg64 .x1 = items.base)
    (readable : ∀ addr, auth.readable addr → s.mem.canRead addr 1 = true)
    (writable : ∀ addr, auth.writable addr → s.mem.canWrite addr 1 = true) :
    RLPEntry encoded items off bytes p auth s := by
  have arguments (i : Fin (Call.decode encoded items off bytes).argumentPointers.length) :
      s.readReg64 (argumentRegister i.val) = (Call.decode encoded items off bytes).argumentPointers[i] := by
    have bound : i.val < 2 := i.isLt
    have index : i.val = 0 ∨ i.val = 1 := by omega
    obtain ⟨i, h⟩ := i
    rcases index with rfl | rfl
    · exact arg0
    · exact arg1
  exact ⟨input, output, placement, by simp [stack],
    ⟨live, loaded, imageSize, by simpa [nativeEntry, Rlp.Baseline.function, Entry.address, Entry.offset] using pc, arguments, by simp [stack], aligned, link, callerLink,
    readable, writable⟩⟩

private theorem RLPEntry.code {encoded items off bytes p auth s}
    (e : RLPEntry encoded items off bytes p auth s) :
    CodeProtected (p.footprint (.decode encoded items off bytes)) p.code.base := by
  intro i within
  exact ⟨p.code, by simp, caller_region_contains_offset _ e.place.1 i
    (by rw [e.native.codeSize]; exact within)⟩

private theorem RLPEntry.arena {encoded items off bytes p auth s}
    (e : RLPEntry encoded items off bytes p auth s) :
    DecodeArena (p.footprint (.decode encoded items off bytes)) s.mem
      (encoded.base + BitVec.ofNat 64 off) bytes items := by
  have itemLoan (x : Addr) (inside : items.Contains x) := e.place.2.2.2.2.2.2.2.2 x
    (Or.inr ⟨items, by simp [Call.mutableRegions], inside⟩)
  refine ⟨e.output, e.input.payloadAt, ?_, ?_, ?_,
    fun x h => e.native.readable x (itemLoan x h).1,
    fun x h => e.native.writable x (itemLoan x h).2,
    fun x h => ⟨items, by simp [Call.inputs, Call.mutableRegions], h⟩⟩
  · intro i hi
    obtain ⟨valid, _⟩ := Rlp.Layout.subregion e.input.sized.1
      (show off + 1 * bytes.size ≤ encoded.bytes by simpa using e.input.fits)
      (by omega : 0 < 1 * bytes.size)
    have inside := caller_region_contains_offset _ valid i (by change i < 1 * bytes.size; omega)
    have inputRead : (Call.decode encoded items off bytes).inputReadable
        (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := .inr inside
    exact e.native.readable _ (e.place.2.2.2.2.2.2.2.1 _ (.inl inputRead))
  · exact fun i hi => ⟨encoded, by simp [Call.inputs], e.input.lane hi⟩
  · intro i hi overlap
    have disjoint := e.place.2.2.2.2.2.1.2 items (by simp [Call.mutableRegions])
      encoded (by simp [Call.inputs])
    exact disjoint _ ⟨overlap, e.input.lane hi⟩

private def tableBaseInstr : Arm64.Instr := .addSubImm .W64 .ADD .x4 .x1 24 false
private def tableSizeInstr : Arm64.Instr := .ldr .W64 .X64 false .x5 (.Offset .x1 0)

private theorem tablePrefix {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x10) (loaded : (Rlp.ARM64.program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (read : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (own : ∀ i < 8, P (s.readReg64 .x1 + BitVec.ofNat 64 i)) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 2 ∧
      trace = tableStartEvents base s.sp (s.readReg64 .x1) ∧
      t.pc = base + 0x18 ∧ t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      nonvolatile t = nonvolatile s ∧ t.vregs = s.vregs ∧
      t.readReg64 .x4 = s.readReg64 .x1 + 24 ∧ t.readReg64 .x5 = s.mem.read64 (s.readReg64 .x1) ∧
      t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
      t.readReg64 .x3 = s.readReg64 .x3 := by
  let a := (s.writeReg64 .x4 (s.readReg64 .x1 + 24)).advancePC
  let t := readWordResult a 5 1 0
  have baseWord : imageInstruction 0x10 = some tableBaseInstr := by decide +kernel
  have sizeWord : imageInstruction 0x14 = some tableSizeInstr := by decide +kernel
  have first := step_loaded (state := s) (base := base) (offset := 0x10)
    (by decide) baseWord pc loaded live
  have sa : Arm64.Step (Rlp.ARM64.program base) s a := by
    simpa [a, tableBaseInstr, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, unsigned_add_result] using first
  have apc : a.pc = base + BitVec.ofNat 64 0x14 := by simp [a, pc, BitVec.add_assoc]
  have arg : a.readReg64 .x1 = s.readReg64 .x1 := by simp [a, Arm64.Reg.x1, Arm64.Reg.x4]
  have atStep : Arm64.Step (Rlp.ARM64.program base) a t := readWord_step (by decide)
    sizeWord apc loaded live (by simpa [arg] using read)
  have one := ProtectedRetirement.of_step (s := s) (t := a) (by decide) baseWord
    pc loaded live live sa rfl (fetch_protected code (by decide) pc) (by simp [ProtectedAccesses, dataAccesses, tableBaseInstr])
  have two := ProtectedRetirement.of_step (s := a) (t := t) (by decide) sizeWord
    apc loaded live live atStep rfl (fetch_protected code (by decide) apc) (by
      simpa [ProtectedAccesses, dataAccesses, tableSizeInstr, Arm64.evalAddrMode, Arm64.MemWidth.bytes, arg] using own)
  have path : ProtectedPrefix P base ret s _ t := .next one rfl (.next two rfl (.empty _))
  refine ⟨t, _, path, rfl, ?_, ?_, live, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change [measureEvent s.pc s.sp, measureEvent a.pc a.sp (measureByteRange (a.readReg64 .x1 + 0) 8)] = _
    simp [tableStartEvents, pc, a, BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [t, a, readWordResult, pc, BitVec.add_assoc,
    Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5]
  all_goals rfl

private def world {encoded items off bytes p auth s}
    (e : RLPEntry encoded items off bytes p auth s) : DecodeWorld where
  footprint := p.footprint (.decode encoded items off bytes)
  base := p.code.base
  ret := p.returnAddress
  source := encoded.base + BitVec.ofNat 64 off
  input := bytes
  output := items
  original := s
  code := e.code
  wireSize := e.input.countWord.1

private theorem scanFromEntry {encoded items off bytes p auth s}
    (e : RLPEntry encoded items off bytes p auth s) (positive : 0 < bytes.size) :
    ScanExecution (world e) s (rlp_decode bytes items.bytes) (14 + 128 * (1 + bytes.size))
      (scanWrites bytes (recordsThatFit items.bytes) 0 bytes.size (by rfl) [] 0)
      (entryEvents p.code.base s.sp encoded.base items.base ++
        scanEvents (world e).addresses bytes (recordsThatFit items.bytes) 0 bytes.size (by rfl) [] 0) := by
  let w := world e
  have arg0 : s.readReg64 .x0 = encoded.base := e.native.arguments ⟨0, by simp [Call.argumentPointers]⟩
  have arg1 : s.readReg64 .x1 = items.base := e.native.arguments ⟨1, by simp [Call.argumentPointers]⟩
  have headerValid : (Region.mk encoded.base 24).Valid := by
    have valid := e.input.sized.1
    have fits := e.input.fits
    have lower := e.input.lower
    change encoded.base.toNat + encoded.bytes ≤ 2^64 at valid
    change encoded.base.toNat + 24 ≤ 2^64
    omega
  have read (i : Nat) (member : i ∈ [8, 16]) :
      s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 i) 8 = true := by
    have fitHeader : i + 8 ≤ 24 := by simp at member; omega
    rw [arg0]
    apply caller_region_read _ (Region.mk encoded.base 24) headerValid _ i 8 fitHeader
    intro a inside
    exact e.native.readable a (e.place.2.2.2.2.2.2.2.1 a (.inl (.inl inside)))
  have owned (i : Nat) (member : i ∈ [8, 16]) (j : Nat) (hi : j < 8) :
      w.footprint ((s.readReg64 .x0 + BitVec.ofNat 64 i) + BitVec.ofNat 64 j) := by
    simp at member
    rw [arg0, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨size, lower, fits, _, _, _⟩ := e.input
    exact ⟨encoded, by simp [Call.inputs],
      caller_region_contains_offset _ size.1 _ (by omega)⟩
  have entryPC : s.pc = p.code.base := by
    simpa [nativeEntry, Rlp.Baseline.function, Entry.address, Entry.offset] using e.native.pc
  obtain ⟨a, start, pathA, lenA, shapeA, branch, A⟩ :=
    decode_start (P := w.footprint) (ret := w.ret) entryPC e.native.loaded e.native.status w.code read owned
  have count : s.mem.read64 (s.readReg64 .x0 + 16) = BitVec.ofNat 64 bytes.size := by
    rw [arg0]
    exact Rlp.ARM64.read_word_at e.input.countWord
  have nonzero : BitVec.ofNat 64 bytes.size ≠ 0 := by
    intro eq
    have equal := congrArg BitVec.toNat eq
    have fits : bytes.size < 2^64 := e.input.countWord.1
    change bytes.size % (2^64) = 0 at equal
    rw [Nat.mod_eq_of_lt fits] at equal
    omega
  rw [count, if_neg nonzero] at branch
  have itemPtr := A.items.trans arg1
  have outRead : s.mem.canRead items.base 8 = true := by
    rw [← BitVec.add_zero items.base]
    exact e.arena.readWord e.output.2.2.1
  obtain ⟨b, table, pathB, lenB, shapeB, bpc, blive, bmem, bsp, breg, bvec, btable, bcap, bi, bd, bc⟩ :=
    tablePrefix (P := w.footprint) (ret := w.ret) branch (A.memory.symm ▸ e.native.loaded)
      (A.status.trans e.native.status) w.code (by rwa [A.memory, itemPtr]) (by
        intro i hi
        rw [itemPtr]
        exact ⟨items, by simp [Call.mutableRegions, Call.inputs],
          caller_region_contains_offset _ e.output.1 _ (by have := e.output.2.2.1; omega)⟩)
  obtain ⟨t, setup, pathC, lenC, shapeC, tmem, tlive, tpc, C⟩ := decode_initialize (ret := w.ret) bpc
    ((bmem.trans A.memory).symm ▸ e.native.loaded) blive w.code
  have mem := tmem.trans (bmem.trans A.memory)
  have cap : (b.readReg64 .x5).toNat = items.bytes := by
    rw [bcap, A.memory, itemPtr, ← BitVec.add_zero items.base, Rlp.ARM64.read_word_at e.output.2.2.2,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show items.bytes < 2^64 from e.output.2.2.2.1)]
  have wire : t.readReg64 .x2 = w.source := by
    rw [C.input, bd, A.encoded, arg0]
    exact congrArg (encoded.base + ·) (Rlp.ARM64.read_word_at e.input.offsetWord)
  have slot : (t.readReg64 .x5).toNat = recordsThatFit items.bytes := by rw [C.slots, cap]
  have frame : ScanFrame w t := ⟨mem.symm ▸ e.arena, mem.symm ▸ e.native.loaded, tlive,
    C.output.trans (bi.trans itemPtr), wire, C.table.trans (btable.trans (congrArg (· + 24) itemPtr)),
    slot, C.stack.trans (bsp.trans A.stack), C.registers.trans (breg.trans A.registers),
    C.vectors.trans (bvec.trans A.vectors), fun a _ => congrArg (fun m : Arm64.Memory => m.read8 a) mem⟩
  have pos : ScanPosition w t 0 bytes.size [] #[] #[] := ⟨frame, DecoderStack.empty _, trivial,
    RecordsAt.empty _ _, Nat.zero_le _, C.records, C.cursor, C.limit.trans (bc.trans (A.size.trans count)), C.parent⟩
  have mode : ScanStart w t 0 bytes.size [] #[] := .start tpc positive (by simp [C.root])
  have run := decode_scan w t 0 bytes.size (by rfl) (Nat.zero_le _) [] #[] #[] pos mode
  rw [rlp_decode, if_neg (by omega)]
  have approach : scanApproach w.addresses t.pc = [] := by rw [tpc]; exact scanApproach_start _
  simp only [approach, List.nil_append] at run
  apply run.prepend_readonly ((pathA.append pathB).append pathC) mem
  · rw [shapeA, shapeB, shapeC, arg0, itemPtr, bsp, A.stack]
    rfl
  · simp [lenA, lenB, lenC, scanBudget, w, world]

/-- Address-level safety of the shared decoder trace for the ENR ByteList.
The payload proof uses its actual extent and never requires an aligned offset. -/
theorem RLPEntry.traceAccess {encoded items off bytes p auth s}
    (e : RLPEntry encoded items off bytes p auth s)
    (admitted : RLPDecode.Site.enr.admits bytes)
    (capacity : items.bytes = RLPDecode.Site.enr.itemsSize) :
    let a : DecodeAddresses := ⟨p.code.base, s.sp, encoded.base + BitVec.ofNat 64 off, items.base⟩
    DecodeAccess a (decodeRead (.decode encoded items off bytes)) (decodeWrite items bytes) []
      (decoderEvents p.code.base s.sp encoded items off bytes) := by
  let a : DecodeAddresses := ⟨p.code.base, s.sp, encoded.base + BitVec.ofNat 64 off, items.base⟩
  let read := decodeRead (.decode encoded items off bytes)
  let write := decodeWrite items bytes
  have encodedValid := e.input.sized.1
  have extent := e.input.fits
  have lower := e.input.lower
  have header : (Region.mk encoded.base 24).Valid := by
    unfold Region.Valid at encodedValid ⊢
    change encoded.base.toNat + 24 ≤ 2^64
    omega
  have itemsValid := e.output.1
  have room : 8 ≤ items.bytes := by rw [capacity]; decide
  have itemHeader : (Region.mk items.base 8).Valid := by
    unfold Region.Valid at itemsValid ⊢
    change items.base.toNat + 8 ≤ 2^64
    omega
  have headerRead {n : Nat} (fit : n + 8 ≤ 24)
      {x : Addr} (member : x ∈ measureByteRange (encoded.base + BitVec.ofNat 64 n) 8) :
      read x := by
    obtain ⟨j, bound, rfl⟩ := decode_range_iff.mp member
    exact .inl (.inl (caller_region_contains_offset _ header _ (by change n + j < 24; omega)))
  have itemRead {x : Addr} (member : x ∈ measureByteRange items.base 8) : read x := by
    have addr := (decode_range_iff (off := 0)).mp (by simpa using member)
    obtain ⟨j, bound, rfl⟩ := addr
    exact .inr (caller_region_contains_offset _ itemHeader _ (by change 0 + j < 8; omega))
  have initial : DecodeBlock p.code.base s.sp read write
      (entryEvents p.code.base s.sp encoded.base items.base) := by
    unfold entryEvents startEvents
    apply DecodeBlock.append
    · apply DecodeBlock.append
      · apply DecodeBlock.cons (DecodeBlock.load (by simp) (fun _ h => headerRead (n := 8) (by decide) h))
        apply DecodeBlock.cons (DecodeBlock.scalar (by simp))
        apply DecodeBlock.cons (DecodeBlock.load (by simp) (fun _ h => headerRead (n := 16) (by decide) h))
        exact DecodeBlock.scalar (by simp)
      · apply DecodeBlock.cons (DecodeBlock.scalar (by simp))
        exact DecodeBlock.load (by simp) (fun _ h => itemRead h)
    · apply DecodeBlock.straight; simp
  have empty : bytes.size ≠ 0 := by have := admitted.1; omega
  have wire : ∀ j < bytes.size, read (a.wire + BitVec.ofNat 64 j) := by
    intro j fit
    refine .inl (.inr (caller_region_contains_offset _ ?_ j (by simpa using fit)))
    obtain ⟨valid, _⟩ := Rlp.Layout.subregion e.input.sized.1
      (show off + 1 * bytes.size ≤ encoded.bytes by simpa using e.input.fits)
      (by omega : 0 < 1 * bytes.size)
    simpa using valid
  simp only [decoderEvents, if_neg empty]
  apply DecodeAccess.append
  · apply DecodeAccess.append initial.certify
    apply scan_access a bytes (recordsThatFit items.bytes) 0 bytes.size (Nat.le_refl _) (Nat.zero_le _) [] 0
      trivial (by simp) read write [] wire (by intro i hi; omega)
    have access := (scan_write_extent bytes (recordsThatFit items.bytes) 0 bytes.size (Nat.le_refl _) [] #[]
        (Nat.zero_le _) (by simp)).2
    intro op present x hit
    apply decode_write_permitted e.output.1 _ hit
    simpa only [rlp_decode, if_neg empty] using access op present
  · apply DecodeBlock.certify
    apply DecodeBlock.straight
    have fits := resultOffset_fits (rlp_decode bytes items.bytes)
    change ((p.code.base + BitVec.ofNat 64 (resultOffset _)) - p.code.base).toNat + 4*2 ≤ 0x234
    rw [decode_offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact fits

private theorem stepInCaller {base : Addr} {caller : Arm64.Program} {s t : Arm64.State}
    (hooks : ∀ pc, caller.externAt? pc = none) (svc : caller.svc = Arm64.noSyscalls)
    (retired : Arm64.Step (Rlp.ARM64.program base) s t) :
    Arm64.Step caller s t := by
  cases retired with
  | @exec inst live fetched =>
    have fetch : caller.fetchMem s.mem s.pc = some inst := by
      simpa only [Arm64.Program.fetchMem, Rlp.ARM64.program_no_hooks, hooks] using fetched
    have evaluate : caller.evalInst inst s = (Rlp.ARM64.program base).evalInst inst s := by
      simp only [Arm64.Program.evalInst, svc]
      rfl
    exact evaluate ▸ .exec live fetch
  | @halt_unmapped live fetched _ =>
    apply Arm64.Step.halt_unmapped live _ (hooks _)
    simpa only [Arm64.Program.fetchMem, Rlp.ARM64.program_no_hooks, hooks] using fetched
  | extern _ hooked _ _ => simp [Rlp.ARM64.program_no_hooks] at hooked
  | extern_fault _ hooked _ => simp [Rlp.ARM64.program_no_hooks] at hooked

private theorem serialSteps {P : Addr → Prop} {base ret : Addr} {s t : Arm64.State}
    {trace : List Event} (path : ProtectedPath P base ret s trace t)
    (caller : Arm64.Program) (hooks : ∀ pc, caller.externAt? pc = none)
    (svc : caller.svc = Arm64.noSyscalls) : Arm64.Steps caller s t := by
  induction path with
  | finish one _ => exact .step (stepInCaller hooks svc (retire_sound one.retired).2.1) (.refl _)
  | more one _ _ ih => exact .step (stepInCaller hooks svc (retire_sound one.retired).2.1) ih

private theorem putWord_keeps_cell (mem : Arm64.Memory) (base addr : Addr) (off val : Nat)
    (away : ¬ DecodeByte base off 8 addr) :
    (putWord mem base off val).cells addr = mem.cells addr := by
  have lane (j : Nat) (hj : j < 8) : addr ≠ base + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
    intro hit
    exact away ⟨j, hj, by rwa [BitVec.ofNat_add, ← BitVec.add_assoc]⟩
  have h0 : addr ≠ base + BitVec.ofNat 64 off := by simpa using lane 0 (by decide)
  have h1 : addr ≠ base + BitVec.ofNat 64 off + 1#64 := lane 1 (by decide)
  have h2 : addr ≠ base + BitVec.ofNat 64 off + 2#64 := lane 2 (by decide)
  have h3 : addr ≠ base + BitVec.ofNat 64 off + 3#64 := lane 3 (by decide)
  have h4 : addr ≠ base + BitVec.ofNat 64 off + 4#64 := lane 4 (by decide)
  have h5 : addr ≠ base + BitVec.ofNat 64 off + 5#64 := lane 5 (by decide)
  have h6 : addr ≠ base + BitVec.ofNat 64 off + 6#64 := lane 6 (by decide)
  have h7 : addr ≠ base + BitVec.ofNat 64 off + 7#64 := lane 7 (by decide)
  simp [putWord, Arm64.Memory.write64, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem op_keeps_cell (mem : Arm64.Memory) (base addr : Addr) (op : DecodeWrite)
    (away : ¬ op.touches base addr) : (op.apply base mem).cells addr = mem.cells addr := by
  have slice {off size : Nat} (apart : ¬ DecodeByte base off size addr) (delta : Nat)
      (fit : delta + 8 ≤ size) : ¬ DecodeByte base (off + delta) 8 addr :=
    fun hit => apart (hit.slice fit)
  cases op with
  | record i row =>
    change ¬ DecodeByte base (slotOffset i) 32 addr at away
    simp only [DecodeWrite.apply, storeRecord]
    rw [putWord_keeps_cell _ _ _ _ _ (slice away 24 (by decide)),
      putWord_keeps_cell _ _ _ _ _ (slice away 16 (by decide)),
      putWord_keeps_cell _ _ _ _ _ (slice away 8 (by decide)),
      putWord_keeps_cell _ _ _ _ _ (by simpa only [Nat.add_zero] using slice away 0 (by decide))]
  | close i count =>
    exact putWord_keeps_cell mem base addr _ _ away
  | publish count =>
    change ¬ DecodeByte base 8 16 addr at away
    simp only [DecodeWrite.apply]
    rw [putWord_keeps_cell _ _ _ _ _ (slice away 8 (by decide)),
      putWord_keeps_cell _ _ _ _ _ (by simpa only [Nat.add_zero] using slice away 0 (by decide))]

private theorem decodeWrites_cells (writes : List DecodeWrite) {items : Region}
    {bytes : ByteArray} (valid : items.Valid) (mem : Arm64.Memory) (addr : Addr)
    (outside : ¬ items.Contains addr)
    (bounded : ∀ op ∈ writes, op.inExtent (recordsThatFit items.bytes) (rlp_decode bytes items.bytes)) :
    (applyDecodeWrites items.base mem writes).cells addr = mem.cells addr := by
  induction writes generalizing mem with
  | nil => rfl
  | cons op tail ih =>
    change (applyDecodeWrites items.base (op.apply items.base mem) tail).cells addr = mem.cells addr
    rw [ih (op.apply items.base mem) (fun next member => bounded next (List.mem_cons_of_mem _ member))]
    exact op_keeps_cell mem items.base addr op (fun hit =>
      outside (decode_write_permitted valid (bounded op List.mem_cons_self) hit).1)

private theorem decodeWrites_readable (writes : List DecodeWrite) (base : Addr)
    (mem : Arm64.Memory) (addr : Addr) (count : Nat)
    (read : mem.canRead addr count = true) :
    (applyDecodeWrites base mem writes).canRead addr count = true := by
  induction writes generalizing mem with
  | nil => exact read
  | cons op tail ih =>
    change (applyDecodeWrites base (op.apply base mem) tail).canRead addr count = true
    apply ih
    cases op <;> simp only [DecodeWrite.apply, storeRecord, putWord] <;>
      repeat' apply canRead_write64
    all_goals exact read

/-- The unaligned payload adapter runs the same linked decoder and returns its
canonical table and EthLib parser result. The prefix uses aligned word reads
for the descriptors and the supplier loop reads the payload byte by byte. -/
theorem RLPEntry.nativeDecode {encoded items off bytes p auth s}
    (e : RLPEntry encoded items off bytes p auth s)
    (admitted : RLPDecode.Site.enr.admits bytes)
    (capacity : items.bytes = RLPDecode.Site.enr.itemsSize)
    {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (preserved : Crypto.Baseline.Preserves
      (p.footprint (.decode encoded items off bytes)) external) :
    let c := Call.decode encoded items off bytes
    ∃ out trace, target.run p auth external c.instructionBound s = some (out, trace) ∧
      trace = decoderEvents p.code.base s.sp encoded items off bytes ∧
      trace.length ≤ c.instructionBound ∧ target.timing s trace ∧
      target.returned p s out ∧
      (RLPDecode.Invocation.mk .enr encoded items off bytes admitted capacity (by simp)).resultAt
        (machineMemory out) (target.status out) ∧
      (∀ addr, p.footprint c addr → ¬ items.Contains addr → out.mem.read8 addr = s.mem.read8 addr) ∧
      (external = (fun _ m => m) →
        (∀ caller : Arm64.Program, (∀ pc, caller.externAt? pc = none) →
          caller.svc = Arm64.noSyscalls → Arm64.Steps caller s out) ∧
        (∀ addr, ¬ items.Contains addr → out.mem.cells addr = s.mem.cells addr) ∧
        (∀ addr count, s.mem.canRead addr count = true → out.mem.canRead addr count = true) ∧
        ProtectedPath (p.footprint c) p.code.base p.returnAddress s trace out) := by
  dsimp only
  let c := Call.decode encoded items off bytes
  let w := world e
  have positive := admitted.1
  obtain ⟨t, tr, path, steps, shape, actualMem, final⟩ := scanFromEntry e positive
  obtain ⟨exit, pc, status⟩ := final.exit
  obtain ⟨serial, tail, ends⟩ := exit.returns pc final.mapped final.live w.code
  have link : t.readReg64 .x30 = p.returnAddress :=
    (show t.readReg64 .x30 = s.readReg64 .x30 from congrFun final.saved ⟨12, by decide⟩).trans e.native.savedLink
  have tailPath := ends.path
  rw [link] at tailPath
  have bound : (tr ++ tail).length ≤ c.instructionBound := by
    simp [c, Call.instructionBound, ends.steps]
    omega
  have closed := path.close tailPath
  obtain ⟨out, run, cpu, cells⟩ := closed.scheduled preserved 0 _ bound s rfl (fun _ _ => rfl)
  have regs := locality_state_of_CPU serial out cpu
  have chosen : exit.offset = resultOffset (rlp_decode bytes items.bytes) := by
    cases res : rlp_decode bytes items.bytes with
    | ok rows => simp only [res] at status; rw [status.1]; rfl
    | error reason =>
      simp only [res] at status
      rw [← status]
      cases exit <;> rfl
  have actualEvents : tr ++ tail = decoderEvents p.code.base s.sp encoded items off bytes := by
    rw [shape, ends.events, final.stack, chosen]
    simp only [decoderEvents, if_neg (by omega : bytes.size ≠ 0)]
    rfl
  refine ⟨out, _, run, actualEvents, bound, closed.linked_timing e.native.loaded, ?_, ?_, ?_, ?_⟩
  · change returned p s out
    rw [regs]
    exact ⟨ends.status, ends.pc.trans link, ends.stack.trans final.stack, ends.saved.trans final.saved,
      ends.vectors.trans final.vectors⟩
  · apply RLPDecode.Invocation.result_of_supplier
    change c.resultAt (machineMemory out) (target.status out)
    have returnCode : target.status out = exit.status.code := by
      change (out.readReg64 .x0).toNat = _
      rw [regs]
      change (serial.readReg64 .x0).toNat = _
      rw [ends.code]
      cases exit <;> decide
    rw [returnCode]
    cases result : rlp_decode bytes items.bytes with
    | error error =>
      simp only [result] at status
      simp only [c, Call.resultAt, result]
      exact congrArg Status.code status
    | ok rows =>
      simp only [result] at status
      obtain ⟨rfl, layout⟩ := status
      simp only [c, Call.resultAt, result]
      refine ⟨rfl, layout.transport (fun addr inside => ?_)⟩
      have owned : p.footprint c addr := ⟨items, by simp [c, Call.inputs, Call.mutableRegions], inside⟩
      change t.mem.read8 addr = out.mem.read8 addr
      rw [← ends.memory]
      simp only [Arm64.Memory.read8, cells addr owned]
  · intro addr inside outside
    calc out.mem.read8 addr = serial.mem.read8 addr := by simp only [Arm64.Memory.read8, cells addr inside]
      _ = t.mem.read8 addr := by rw [ends.memory]
      _ = s.mem.read8 addr := final.outside addr outside
  · rintro rfl
    have same : out = serial := congrArg Prod.fst (Option.some.inj
      (run.symm.trans (closed.identity 0 _ bound)))
    rw [same]
    refine ⟨serialSteps closed, (fun addr outside => ?_), (fun addr count read => ?_), closed⟩
    · rw [ends.memory, actualMem]
      apply decodeWrites_cells (bytes := bytes) _ e.output.1 _ _ outside
      have extent := scan_write_extent bytes (recordsThatFit items.bytes) 0 bytes.size (by rfl) [] #[]
        (by simp) (by simp)
      simpa only [rlp_decode, if_neg (Nat.ne_of_gt positive)] using extent.2
    · rw [ends.memory, actualMem]
      exact decodeWrites_readable _ _ _ addr count read

/-- The exact checked supplier path supplies the schedule. Replay uses the
original mapped memory and needs initial readability only for descriptor and
wire bytes. A read of table data must follow a matching observed store. -/
theorem RLPEntry.replayDecode {encoded items off bytes p auth s} (paint : Addr → Bool)
    (e : RLPEntry encoded items off bytes p auth (s.setMem (eagerOn paint s.mem)))
    (admitted : RLPDecode.Site.enr.admits bytes) (capacity : items.bytes = RLPDecode.Site.enr.itemsSize)
    (outsidePaint : ∀ addr, ¬items.Contains addr → paint addr = false)
    (initialized : ∀ addr, decodeRead (.decode encoded items off bytes) addr → s.mem.canRead addr 1 = true) :
    ∃ out, (∀ caller : Arm64.Program, (∀ pc, caller.externAt? pc = none) →
        caller.svc = Arm64.noSyscalls → Arm64.Steps caller s out) ∧
      ProtectedPath (p.footprint (.decode encoded items off bytes)) p.code.base p.returnAddress s
        (decoderEvents p.code.base s.sp encoded items off bytes) out ∧
      returned p s out ∧
      (RLPDecode.Invocation.mk .enr encoded items off bytes admitted capacity (by simp)).resultAt
        out.mem.read8 (out.readReg64 .x0).toNat ∧
      (∀ addr, ¬ items.Contains addr → out.mem.cells addr = s.mem.cells addr) ∧
      (∀ addr count, s.mem.canRead addr count = true → out.mem.canRead addr count = true) ∧
      (∀ rows, rlp_decode bytes items.bytes = .ok rows → ItemsAt out.mem.read8 items 24 rows →
        PublishedTable out.mem items rows) := by
  have preserve : Crypto.Baseline.Preserves (p.footprint (.decode encoded items off bytes))
      (fun _ m => m) := fun _ _ _ _ => rfl
  obtain ⟨ghost, trace, _, equalTrace, _, _, returnedGhost, resultGhost, _, serial⟩ :=
    e.nativeDecode admitted capacity preserve
  obtain ⟨_, frame, reads, path⟩ := serial rfl
  have grants := (e.traceAccess admitted capacity).grants
  rw [← equalTrace] at grants
  have ready : ReplayReady paint (fun a => s.mem.isLazyFree a = false) trace := by
    apply ready_of_accessTrace grants paint
    · intro a owned _
      have hp := initialized a owned
      simp only [Arm64.Memory.canRead, Bool.and_eq_true] at hp
      have eager := hp.2
      simpa using (allEager_iff s.mem a 1).mp eager 0 (by decide)
    · simp
  obtain ⟨out, real, replayEq, eager⟩ := replayPath path paint s _ rfl (fun _ h => h) ready
  refine ⟨out, serialSteps real, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [equalTrace] using real
  · rw [replayEq] at returnedGhost
    exact returnedGhost
  · rw [replayEq] at resultGhost
    have value : machineMemory (out.setMem (eagerOn paint out.mem)) = out.mem.read8 := by
      funext a
      exact eagerOn_read8 paint out.mem a
    rw [value] at resultGhost
    exact resultGhost
  · intro addr away
    have kept := frame addr away
    rw [replayEq] at kept
    change (eagerOn paint out.mem).cells addr = (eagerOn paint s.mem).cells addr at kept
    rwa [eagerOn_cells (.inl (outsidePaint addr away)), eagerOn_cells (.inl (outsidePaint addr away))] at kept
  · intro addr count known
    have written := reads addr count (eagerOn_preserves_read paint known)
    rw [replayEq] at written
    apply eager_read paint written
    intro i fit
    have initialRead := known
    simp only [Arm64.Memory.canRead, Bool.and_eq_true] at initialRead
    have old := (allEager_iff _ _ _).mp initialRead.2 i fit
    exact eager _ (eager_after_replay old)

  · intro rows success layout addr inside
    have inTable : items.Contains addr := by
      change items.base.toNat ≤ addr.toNat ∧
        addr.toNat < items.base.toNat + (24 + 32 * rows.size) at inside
      change items.base.toNat ≤ addr.toNat ∧ addr.toNat < items.base.toNat + items.bytes
      have fit := layout.1.2.2.2.1
      omega
    have ghostReady := e.native.readable addr ((e.place.2.2.2.2.2.2.2.2 addr
      (.inr ⟨items, by simp [Call.mutableRegions], inTable⟩)).1)
    have finalReady := reads addr 1 ghostReady
    rw [replayEq] at finalReady
    apply eager_read paint finalReady
    intro i fit
    have zero : i = 0 := by omega
    subst i
    simp only [BitVec.add_zero]
    by_cases descriptor : (Region.mk items.base 8).Contains addr
    · have readable := initialized addr (.inr descriptor)
      simp only [Arm64.Memory.canRead, Bool.and_eq_true] at readable
      exact eager _ (eager_after_replay (by
        simpa using (allEager_iff _ _ _).mp readable.2 0 (by decide)))
    · have fresh := decoder_written_byte (encoded := encoded) (base := p.code.base)
        (sp := s.sp) (off := off) success admitted.1 inside descriptor
      have actualTrace : trace = decoderEvents p.code.base s.sp encoded items off bytes := equalTrace
      rw [← actualTrace] at fresh
      exact eager _ (eager_of_written fresh)

end Discv5.ENRDecode.ARM64
