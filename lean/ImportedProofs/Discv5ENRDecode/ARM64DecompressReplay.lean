import ImportedProofs.Discv5ENRDecode.ARM64CryptoObservedReplay
import ImportedProofs.Secp256k1Decompress.ARM64.Serial
import ImportedProofs.Secp256k1Decompress.ARM64.RejectAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Discv5.Imported.Secp256k1Decompress
open Discv5.Imported.Secp256k1Decompress.ARM64
open Discv5.Imported.Secp256k1LiftX (liftX)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 16384

private theorem input_eager (s : State) (paint : BitVec 64 → Bool) :
    let ghost := s.setMem (eagerOn paint s.mem)
    inputTag ghost = inputTag s ∧ inputX ghost = inputX s := by
  have regs (r : Reg) : (s.setMem (eagerOn paint s.mem)).readReg64 r = s.readReg64 r := by cases r <;> rfl
  have mem : (s.setMem (eagerOn paint s.mem)).mem = eagerOn paint s.mem := rfl
  simp only [inputTag, inputX, AES128GHASH.RV64.octets, regs, mem, eagerOn_read8, and_self]

private theorem exponent_eager (s : State) (paint : BitVec 64 → Bool) :
    (readLimbs (eagerOn paint s.mem) (s.pc + 0x1b48#64)).value =
      (readLimbs s.mem (s.pc + 0x1b48#64)).value := by
  simp [readLimbs, Memory.read64]

open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (address)

private theorem storePair_byte (s : State) (r : Reg) (offset : BitVec 64)
    (i : Nat) (fits : i < 16) :
    s.readReg64 r + offset + BitVec.ofNat 64 i ∈
      (observationAccesses (instructionObservation (.stp .W64 .x13 .x14 (.Offset r offset)) s)).writes := by
  simp only [observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
    MemWidth.bytes]
  simp only [List.filter_cons, List.filter_nil, if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
  by_cases low : i < 8
  · apply Or.inl
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr low, rfl⟩
  · have hi : i - 8 < 8 := by omega
    have index : BitVec.ofNat 64 i = 8#64 + BitVec.ofNat 64 (i - 8) := by
      rw [← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      congr 1
      omega
    rw [index, ← BitVec.add_assoc]
    apply Or.inr
    exact List.mem_map.mpr ⟨i - 8, List.mem_range.mpr hi, rfl⟩

private theorem storeCoordinate_writes (s : State) (dest : Reg) (which : dest = .x20 ∨ dest = .x15)
    (i : Nat) (fits : i < 32) :
    ∃ event ∈ decodedEvents (storeCoordinate dest) s,
      s.readReg64 dest + BitVec.ofNat 64 i ∈ (observationAccesses event).writes := by
  let reverseY (s : State) := execute (.dataProc1 .W64 .REV .x14 .x11)
    (execute (.dataProc1 .W64 .REV .x13 .x12) s)
  let first (s : State) := execute (.stp .W64 .x13 .x14 (.Offset dest 0)) (reverseY s)
  let reverseX (s : State) := execute (.dataProc1 .W64 .REV .x14 .x9)
    (execute (.dataProc1 .W64 .REV .x13 .x10) (first s))
  have beforeFirst : (reverseY s).readReg64 dest = s.readReg64 dest := by
    rcases which with rfl | rfl <;> rfl
  have beforeSecond : (reverseX s).readReg64 dest = s.readReg64 dest := by
    have saved : (first s).readReg64 dest = (reverseY s).readReg64 dest := by
      unfold first execute execInstWithSvc execStp
      dsimp only [evalAddrMode]
      repeat' split
      all_goals rfl
    have last : (reverseX s).readReg64 dest = (first s).readReg64 dest := by
      rcases which with rfl | rfl <;> rfl
    exact last.trans (saved.trans beforeFirst)
  by_cases low : i < 16
  · refine ⟨instructionObservation (.stp .W64 .x13 .x14 (.Offset dest 0)) (reverseY s), ?_, ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · simpa only [beforeFirst, show (0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] using storePair_byte (reverseY s) dest 0 i low
  · refine ⟨instructionObservation (.stp .W64 .x13 .x14 (.Offset dest 16)) (reverseX s), ?_, ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · have high := storePair_byte (reverseX s) dest 16 (i - 16) (by omega)
      rw [beforeSecond, BitVec.add_assoc, show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at high
      exact high

private theorem loadCoordinate_keeps (offset : Nat) (s : State) :
    (runDecoded (loadCoordinate offset) s).readReg64 .x20 = s.readReg64 .x20 := by
  have ldp (a : AddrMode) (r1 r2 : Reg) (prior : State)
      (address : a = .Offset .x15 0 ∨ a = .Offset .x15 16)
      (reg : (r1 = .x9 ∧ r2 = .x10) ∨ (r1 = .x11 ∧ r2 = .x12)) :
      (execLdp .W64 false r1 r2 a prior).readReg64 .x20 = prior.readReg64 .x20 := by
    rcases address with rfl | rfl <;> rcases reg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      unfold execLdp <;> simp only [evalAddrMode, Bool.false_eq_true, if_false]
    all_goals split <;> try rfl
    all_goals split <;> rfl
  change (execLdp .W64 false .x11 .x12 (.Offset .x15 16)
    (execLdp .W64 false .x9 .x10 (.Offset .x15 0)
      (execute (address .x15 .sp offset) s))).readReg64 .x20 = _
  rw [ldp _ _ _ _ (.inr rfl) (.inr ⟨rfl, rfl⟩), ldp _ _ _ _ (.inl rfl) (.inl ⟨rfl, rfl⟩)]
  rfl

private theorem coordinateWrite (s : State) (c : Coordinate) (i : Nat) (fits : i < 32) :
    ∃ event ∈ decodedEvents c.code s,
      s.readReg64 .x20 + c.offset + BitVec.ofNat 64 i ∈ (observationAccesses event).writes := by
  cases c with
  | x =>
      let loaded := runDecoded (loadCoordinate 96) s
      obtain ⟨event, present, wrote⟩ := storeCoordinate_writes loaded .x20 (.inl rfl) i fits
      refine ⟨event, ?_, ?_⟩
      · rw [Coordinate.code, decodedEvents_append]
        exact List.mem_append_right _ present
      · have ptr : loaded.readReg64 .x20 = s.readReg64 .x20 := loadCoordinate_keeps 96 s
        have zero : Coordinate.x.offset = 0#64 := rfl
        simpa only [ptr, zero, BitVec.add_zero] using wrote
  | y =>
      let body := loadCoordinate 128 ++ [address .x15 .x20 32]
      let loaded := runDecoded body s
      obtain ⟨event, present, wrote⟩ := storeCoordinate_writes loaded .x15 (.inr rfl) i fits
      refine ⟨event, ?_, ?_⟩
      · rw [show Coordinate.y.code = body ++ storeCoordinate .x15 by simp [body, Coordinate.code, List.append_assoc],
          decodedEvents_append]
        exact List.mem_append_right _ present
      · have ptr : loaded.readReg64 .x15 = s.readReg64 .x20 + 32#64 := by
          have add (u : State) : (execute (address .x15 .x20 32) u).readReg64 .x15 =
              u.readReg64 .x20 + 32#64 := by
            simp [execute, address, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
              State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
              Reg.x15, Reg.x20, addWithCarry64_add, State.advancePC]
          change (runDecoded (loadCoordinate 128 ++ [address .x15 .x20 32]) s).readReg64 .x15 = _
          rw [Crypto.Poly1305.ARM64.run_append]
          change (execute (address .x15 .x20 32) (runDecoded (loadCoordinate 128) s)).readReg64 .x15 = _
          rw [add, loadCoordinate_keeps]
        rw [ptr] at wrote
        exact wrote

set_option maxHeartbeats 4000000 in
private theorem publishedPoint_written {s out : State} {events : List InstructionObservation}
    (shape : hasAcceptedTrace s out events) (i : Nat) (fits : i < 64) :
    ∃ event ∈ events, s.readReg64 .x1 + BitVec.ofNat 64 i ∈ (observationAccesses event).writes := by
  obtain ⟨before, front, _, rfl, _, _, _, destination, access, _, _⟩ := shape
  have published (j : Nat) (c : Coordinate) (fit : j < 32) := coordinateWrite
    (if let .x := c then before else runDecoded Coordinate.x.code before) c j fit
  by_cases lo : i < 32
  · obtain ⟨event, present, wrote⟩ := published i .x lo
    refine ⟨event, List.mem_append_left _ (List.mem_append_right _ ?_), ?_⟩
    · rw [publish_pieces, decodedEvents_append, decodedEvents_append]
      exact List.mem_append_left _ (List.mem_append_left _ present)
    · change before.readReg64 .x20 + 0#64 + BitVec.ofNat 64 i ∈ _ at wrote
      simpa only [destination, BitVec.add_zero] using wrote
  · obtain ⟨event, present, wrote⟩ := published (i - 32) .y (by omega)
    refine ⟨event, List.mem_append_left _ (List.mem_append_right _ ?_), ?_⟩
    · rw [publish_pieces, decodedEvents_append, decodedEvents_append]
      exact List.mem_append_left _ (List.mem_append_right _ present)
    · have first := publish_coordinate .x before access.x
        (by simpa only [show Coordinate.x.offset = 0#64 from rfl, BitVec.add_zero] using access.low)
      change (runDecoded Coordinate.x.code before).readReg64 .x20 + 32#64 + BitVec.ofNat 64 (i - 32) ∈ _ at wrote
      rw [first.destination, destination, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl,
        ← BitVec.ofNat_add, show 32 + (i - 32) = i by omega] at wrote
      exact wrote

/-- Recover the checked public decompression result and original raw frame from
an exact linked replay. For invalid keys the checked trace supplies a stack-only
write footprint, so untouched lazy-free output bytes retain their permissions. -/
theorem replayDecompressor {s : State} (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (clean : ∀ a, known a → s.mem.isLazyFree a = false)
    (unpainted : ∀ a, ¬ (stack s).Contains a → ¬ (output s).Contains a → paint a = false)
    (entry : Entry (s.setMem (eagerOn paint s.mem)))
    (inverse : (readLimbs s.mem (s.pc + 0x1b48#64)).value =
      Discv5.Imported.Secp256k1PointAffine.inverseExponent)
    (temporal : ∀ {events final}, LinkedExecution (images s.pc) (s.setMem (eagerOn paint s.mem)) events final →
      hasSerialTrace (s.setMem (eagerOn paint s.mem)) final events →
      ReplayReady paint known (events.map observationAccesses)) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ events.length ≤ 236715 ∧ SerialResult s out ∧
      (out.readReg64 .x0 = 0 → ∀ i < 64,
        out.mem.isLazyFree (s.readReg64 .x1 + BitVec.ofNat 64 i) = false) := by
  let ghost := s.setMem (eagerOn paint s.mem)
  have exponent : (readLimbs ghost.mem (ghost.pc + 0x1b48#64)).value =
      Discv5.Imported.Secp256k1PointAffine.inverseExponent := (exponent_eager s paint).trans inverse
  obtain ⟨events, finish, path, bound, returned, shape⟩ := entry.serial exponent
  obtain ⟨out, run, same, eager⟩ := replayCryptoPath path paint s known rfl clean (temporal path shape)
  change hasSerialTrace ghost finish events at shape
  change SerialResult ghost finish at returned
  subst finish
  have tag : inputTag ghost = inputTag s := (input_eager s paint).1
  have coordinate : inputX ghost = inputX s := (input_eager s paint).2
  have rets := returned.returnedStatus
  rw [tag, coordinate] at rets
  refine ⟨events, out, run, bound, ⟨returned.running, returned.stackRestored,
    returned.continuation, returned.preserved, rets, ?_, ?_⟩, ?_⟩
  · intro a hs ho
    have raw := returned.outside a hs ho
    change (eagerOn paint out.mem).cells a = (eagerOn paint s.mem).cells a at raw
    simpa only [eagerOn_cells (.inl (unpainted a hs ho))] using raw
  · cases key : liftX (inputTag ghost) (inputX ghost) with
    | none =>
        have rejected : hasRejectedTrace ghost (out.setMem (eagerOn paint out.mem)) events := by
          simpa only [hasSerialTrace, key] using shape
        have invalid : reference (inputTag s) (inputX s) = none := by
          rw [← tag, ← coordinate]
          simp [reference, key]
        rw [invalid]
        intro a inOutput
        have outside : ¬ (stack s).Contains a := fun inStack => entry.stackOutput a ⟨inStack, inOutput⟩
        exact cryptoUnwritten run a
          (fun event seen writes => outside (entry.rejectWritesStack rejected event seen a writes))
    | some point =>
        have answer : reference (inputTag ghost) (inputX ghost) =
            some (coordinateBytes point.x ++ coordinateBytes point.y) := by simp [reference, key]
        have origin := returned.result
        rw [answer] at origin
        have ret : reference (inputTag s) (inputX s) = some (coordinateBytes point.x ++ coordinateBytes point.y) :=
          tag ▸ coordinate ▸ answer
        rw [ret]
        simpa [ghost, outputAt, coordinateAt, output, State.setMem]
          using origin
  · intro success i fits
    cases key : liftX (inputTag ghost) (inputX ghost) with
    | none =>
        have invalid : reference (inputTag s) (inputX s) = none := by
          rw [← tag, ← coordinate]
          simp [reference, key]
        change out.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputTag s) (inputX s))) at rets
        rw [invalid, success] at rets
        exact (by decide : (0 : BitVec 64) ≠ BitVec.ofNat 64 (status none)) rets |>.elim
    | some point =>
        have accepted : hasAcceptedTrace ghost (out.setMem (eagerOn paint out.mem)) events := by
          simpa only [hasSerialTrace, key] using shape
        obtain ⟨event, present, wrote⟩ := publishedPoint_written accepted i fits
        apply eager
        exact replayWritten_iff.mpr (.inr ⟨observationAccesses event, List.mem_map_of_mem present, wrote⟩)


end Discv5.ENRDecode.ARM64
