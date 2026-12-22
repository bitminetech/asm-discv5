import ImportedProofs.Discv5ENRDecode.ARM64ExpandConvert

namespace Discv5.ENRDecode.ARM64.Expand

open Arm64
open Crypto.Baseline (Region)
open Crypto.Secp256k1 Crypto.Secp256k1.Decompress.ARM64
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events frameEnterEvents)
open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned)
open Crypto.HMACSHA256 (stackRegion_aligned)
open Curve (after take_span)

variable {b : BitVec 64} {s u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}


open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (address)

def loadCoordinate (offset : Nat) : List Instr :=
  [address .x15 .sp offset, .ldp .W64 false .x9 .x10 (.Offset .x15 0),
   .ldp .W64 false .x11 .x12 (.Offset .x15 16)]

def storeCoordinate (destination : Arm64.Reg) : List Instr :=
  [.dataProc1 .W64 .REV .x13 .x12, .dataProc1 .W64 .REV .x14 .x11,
   .stp .W64 .x13 .x14 (.Offset destination 0),
   .dataProc1 .W64 .REV .x13 .x10, .dataProc1 .W64 .REV .x14 .x9,
   .stp .W64 .x13 .x14 (.Offset destination 16)]

inductive Coordinate | x | y

def Coordinate.offset : Coordinate → BitVec 64 | .x => 0 | .y => 32

def Coordinate.code : Coordinate → List Instr
  | .x => loadCoordinate 96 ++ storeCoordinate .x20
  | .y => loadCoordinate 128 ++ [address .x15 .x20 32] ++ storeCoordinate .x15

theorem store_x : storeCode false = Coordinate.x.code := rfl
theorem store_y : storeCode true = Coordinate.y.code := rfl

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

theorem coordinateWrite (s : State) (c : Coordinate) (i : Nat) (fits : i < 32) :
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

set_option linter.unusedSimpArgs false in
theorem coordinateLoads (s : State) (off : Nat) (exactOffset : off = 96 ∨ off = 128) :
    (decodedEvents (loadCoordinate off) s).flatMap (fun event => (observationAccesses event).reads) =
      (keccakFrameSpan 0 32).map ((s.sp + BitVec.ofNat 64 off) + ·) := by
  let ptr := execute (address .x15 .sp off) s
  let first := execute (.ldp .W64 false .x9 .x10 (.Offset .x15 0)) ptr
  have projected : ptr.readReg64 .x15 = s.sp + BitVec.ofNat 64 off := by
    rcases exactOffset with rfl | rfl <;>
      simp [ptr, execute, address, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
        State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
        Reg.x15, addWithCarry64_add, State.advancePC]
  have retained : first.readReg64 .x15 = ptr.readReg64 .x15 := by
    simp (config := { decide := true }) [first, execute, execInstWithSvc, execLdp, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.advancePC, Reg.x15, Reg.x9, Reg.x10, RegFile.write, RegFile.read]
    split <;> rfl
  simp only [loadCoordinate, decodedEvents, List.flatMap_cons, List.flatMap_nil]
  change (observationAccesses (instructionObservation (address .x15 .sp off) s)).reads ++
    ((observationAccesses (instructionObservation (.ldp .W64 false .x9 .x10 (.Offset .x15 0)) ptr)).reads ++
     ((observationAccesses (instructionObservation (.ldp .W64 false .x11 .x12 (.Offset .x15 16)) first)).reads ++ [])) = _
  simp (config := { decide := true }) [observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
    address, retained, projected, accessBytes, keccakFrameSpan, List.map_map, BitVec.add_assoc]
  rfl

end Discv5.ENRDecode.ARM64.Expand
