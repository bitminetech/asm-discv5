import ImportedProofs.Discv5ChallengeNew.ARM64.FindCall
import ImportedProofs.Discv5ChallengeNew.ARM64.Stages

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def lookupChoiceCode : Instr := .cbz .W64 false .x0 8
def lookupLoadCode : Instr := .ldr .W64 .X64 false .x0 (.Offset .x0 112)

theorem lookup_load_decodes : decode Image.arm64[51]! = some lookupLoadCode := by decide +kernel

theorem node_nonzero {s : State} {sha calls} (entry : Entry s sha calls)
    {i : Nat} (bound : i < NodeFind.slotCount) : nodeAddress s i ≠ 0#64 := by
  have member := caller_region_contains_offset (tableLoan s)
    (entry.readValid _ (by simp [dataRegions])) (i * NodeFind.slotSize) (by
      change i * 448 < 442 * 448
      change i < 442 at bound
      omega)
  have below : (tableAddress s).toNat ≤ (nodeAddress s i).toNat := member.1
  have nonzero : (tableAddress s).toNat ≠ 0 := fun h =>
    entry.tableNonzero (BitVec.eq_of_toNat_eq h)
  intro h
  rw [h] at below
  change (tableAddress s).toNat ≤ 0 at below
  omega

theorem lookup_choice (t : State) :
    runDecoded [lookupChoiceCode] t =
      t.setPC (t.pc + if t.readReg64 .x0 = 0#64 then 8#64 else 4#64) := by
  by_cases zero : t.readReg64 .x0 = 0#64
  · have b : (t.readReg .W64 .x0 == 0#64) = true := beq_iff_eq.mpr zero
    simp [runDecoded, Crypto.ChaCha20.ARM64.execute, lookupChoiceCode, execInstWithSvc, b, zero]
  · have b : (t.readReg .W64 .x0 == 0#64) = false := beq_eq_false_iff_ne.mpr zero
    simp [runDecoded, Crypto.ChaCha20.ARM64.execute, lookupChoiceCode, execInstWithSvc, b, zero,
      State.advancePC, State.setPC]

theorem lookup_load (t : State)
    (read : t.mem.canRead (t.readReg64 .x0 + 112#64) 8 = true) :
    runDecoded [lookupLoadCode] t =
      (t.writeReg64 .x0 (t.mem.read64 (t.readReg64 .x0 + 112#64))).advancePC := by
  change t.mem.canRead (t.regs.read 0#5 + 112#64) 8 = true at read
  simp [runDecoded, Crypto.ChaCha20.ARM64.execute, lookupLoadCode, execInstWithSvc,
    execLdr, checkRegSPAligned, checkAddrSPAligned, evalAddrMode, AddrMode.baseReg, Memory.readSized,
    read, State.readReg64, State.writeReg64, State.writeReg]

theorem sequence_same {s v : State} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s v.mem) {i : Nat} (bound : i < NodeFind.slotCount) :
    v.mem.read64 (nodeAddress s i + 112#64) = (input s).sequence i := by
  apply Discv5.Reseed.ARM64.read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact table_cells entry frame bound (by
    change 112 + j.val < 448
    have := j.isLt
    omega)

def lookupChoice (s : State) : List Instr :=
  lookupChoiceCode :: if (matchedSlot s).isSome then [lookupLoadCode] else []

theorem lookup_join {s v : State} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s v.mem) (start : v.pc = site s.pc 200)
    (found : v.readReg64 .x0 = ((matchedSlot s).map (nodeAddress s)).getD 0#64) :
    let t := runDecoded (lookupChoice s) v
    t.pc = site s.pc 208 ∧ t.mem = v.mem ∧ t.sp = v.sp ∧ t.status = v.status ∧
      t.readReg64 .x0 = knownSequence (input s) ∧ t.readReg64 .x20 = v.readReg64 .x20 := by
  dsimp only
  rw [matched_sequence]
  cases selected : matchedSlot s with
  | none =>
    have zero : v.readReg64 .x0 = 0#64 := by simpa [selected] using found
    have choice : lookupChoice s = [lookupChoiceCode] := by simp [lookupChoice, selected]
    rw [choice, lookup_choice, if_pos zero]
    change _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _ ∧ v.readReg64 .x0 = 0#64 ∧
      v.readReg64 .x20 = v.readReg64 .x20
    simp [State.setPC, start, site, BitVec.add_assoc, zero]
  | some i =>
    have address : v.readReg64 .x0 = nodeAddress s i := by simpa [selected] using found
    have bound := ((NodeFind.reference_is_first _ _ i).mp selected).1
    have zero : v.readReg64 .x0 ≠ 0#64 := address ▸ node_nonzero entry bound
    have choice : lookupChoice s = [lookupChoiceCode, lookupLoadCode] := by simp [lookupChoice, selected]
    have split : [lookupChoiceCode, lookupLoadCode] = [lookupChoiceCode] ++ [lookupLoadCode] := rfl
    rw [choice, split, Crypto.Poly1305.ARM64.run_append, lookup_choice, if_neg zero]
    have available : (v.setPC (v.pc + 4#64)).mem.canRead
        ((v.setPC (v.pc + 4#64)).readReg64 .x0 + 112#64) 8 = true := by
      change v.mem.canRead (v.readReg64 .x0 + 112#64) 8 = true
      rw [address]
      exact table_read entry frame bound (off := 112) (by decide)
    rw [lookup_load _ available]
    have data := sequence_same entry frame bound
    simp (config := {decide := true}) [State.advancePC, State.setPC, State.readReg64, State.readReg,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, Reg.x20, start, site,
      BitVec.add_assoc, address, data]
    change v.mem.read64 (v.readReg64 .x0 + 112#64) = (input s).sequence i
    rw [address, data]

end Discv5.ChallengeNew.ARM64
