import ImportedProofs.Discv5ENRDecode.ARM64OptionalFieldMemory
import ImportedProofs.Discv5ENRDecode.ARM64PairOutputFrame

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Rlp.Reference
open Discv5.Zero.ARM64 (Within)
open EthLib.Networking.Enr (readPairs)

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000

theorem optionalPairAdvance {base target encoded table out stack off wire rows s prepared t}
    (loan : PairLoan base target encoded table out stack)
    (within : RowsWithin wire rows)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (advance : PairCursorAdvanced base s prepared t) :
    let i := (s.readReg64 .x25).toNat
    EndpointAgreement out.base t.mem
      (optionalPairMemory s.mem out.base (wireRowBytes wire (recordAt rows i)) (itemAt rows wire (i + 1))) := by
  dsimp only
  obtain ⟨active, _, present, setup, result, accepted⟩ := advance
  have count : rows.size < 2 ^ 64 := inv.memory.items.1.2.2.2.2.2.1
  rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count] at active
  let i := (s.readReg64 .x25).toNat
  let key := recordAt rows i
  let value := recordAt rows (i + 1)
  let d := pairDispatchState base prepared
  have next := pairValueIndex_ofTable inv.memory.items inv.count active present
  have keyIndex : i < rows.size := active
  have valueIndex : i + 1 < rows.size := next
  have keyEq : key = rows[i] := by
    simp only [key, recordAt, Array.getElem?_eq_getElem keyIndex, Option.getD_some]
  have valueEq : value = rows[i + 1] := by
    simp only [value, recordAt, Array.getElem?_eq_getElem valueIndex, Option.getD_some]
  have rowAddr : prepared.readReg64 .x12 = pairTableAddress table (i + 1) := by
    rw [setup.row, pairNextValueRow_eq inv.memory.items inv.atTable next]
  have effect : PairMemoryEffect out stack s.mem prepared.mem := by
    rw [setup.memory, inv.sp]
    exact PairMemoryEffect.saveWidth
  have before := pairMemory_after loan inv.memory effect
  have lane : PairTableRow prepared.mem (prepared.readReg64 .x12) value := by
    rw [rowAddr, valueEq]
    exact pairTableRow before.items before.tableRead next
  have pOut : prepared.readReg64 .x21 = out.base :=
    (setup.regs 21#5 (by decide) (by decide)).trans inv.output
  have slot : prepared.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
    rw [setup.output, pairOutputAddress_eq, inv.output]
  have slotEffect := PairMemoryEffect.slot (base := base) (stack := stack) loan.outValid
    (Nat.le_trans (pairSlotOffset_fits present) loan.outFit) slot
  have after := pairMemory_after loan before slotEffect
  have wirePtr := (setup.regs 22#5 (by decide) (by decide)).trans inv.atWire
  have dOut : d.readReg64 .x21 = out.base := by
    simpa (config := {decide := true}) [d, pairDispatchState, dispatchAddress, Reg.x21, Reg.x10, Reg.x11, Reg.x16] using pOut
  have beforeFields : EndpointAgreement out.base d.mem s.mem := by
    intro j lo hi
    let a := out.base + BitVec.ofNat 64 j
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset out loan.outValid j (by have := loan.outFit; omega)
    have endpoint : Within (out.base + BitVec.ofNat 64 j) 1 a := ⟨0, by decide, by simp [a]⟩
    have slotFit := pairSlotOffset_fits present
    have away : ¬ Within (prepared.readReg64 .x17) 20 a := by
      rw [slot]
      exact differentSlices (by unfold pairSlotOffset; omega) (by omega) endpoint
    change (pairSlotMemory base prepared).cells a = _
    rw [pairSlotMemory_keeps away, setup.memory, inv.sp]
    exact writeWord_outside _ _ _ (fun k hi atStack => loan.stackApart _ ⟨k, by omega, atStack⟩ inside)
  by_cases bytes : value.kind = .bytes
  · have string : prepared.mem.read64 (prepared.readReg64 .x12) = 1#64 := by
      rw [lane.kind, if_pos bytes]
      rfl
    have dValue := pairDispatchValue (base := base) lane bytes
    have dKey := pairKeyWire_ofTable inv.memory.input inv.memory.items inv.memory.tableRead inv.atTable within active
    rw [← keyEq] at dKey
    have dKeyAddr : d.readReg64 .x14 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 key.offset := by
      have e := setup.key.trans (dKey.2.1.trans (congrArg (· + _) inv.atWire))
      simpa (config := {decide := true}) [d, pairDispatchState, dispatchAddress, Reg.x14, Reg.x10, Reg.x11, Reg.x16] using e
    have dKeyLength : (d.readReg64 .x15).toNat = key.length := by
      have e := (congrArg BitVec.toNat setup.width).trans dKey.2.2
      simpa (config := {decide := true}) [d, pairDispatchState, dispatchAddress, Reg.x15, Reg.x10, Reg.x11, Reg.x16] using e
    have valueFit : value.offset + value.length ≤ wire.size := within (i + 1) next
    have valueLen : (d.readReg64 .x11).toNat = value.length := by
      change ((pairDispatchState base prepared).readReg64 .x11).toNat = _
      rw [dValue.2, BitVec.toNat_ofNat]
      have b : wire.size < 2 ^ 64 := after.input.countWord.1
      exact Nat.mod_eq_of_lt (by omega)
    have congruent := optionalPair_agrees beforeFields (wireRowBytes wire key) (.bytes (wireRowBytes wire value))
    intro j lo hi
    rw [result.memory, pairContinuedMemory, if_pos string, wireRowBytes_item valueIndex bytes]
    have declared := stringFieldOptionalOutput after.input dKey.1 valueFit dKeyAddr
      (dValue.1.trans (congrArg (· + _) wirePtr)) dKeyLength valueLen lo hi
    rw [dOut] at declared
    exact declared.trans (congruent j lo hi)
  · have list : value.kind = .list := by
      cases h : value.kind
      · exact (bytes h).elim
      · rfl
    have string : prepared.mem.read64 (prepared.readReg64 .x12) ≠ 1#64 := by
      rw [lane.kind, if_neg bytes]
      decide
    have item : itemAt rows wire (i + 1) =
        .list ((childrenOf rows (i + 1)).map (itemAt rows wire)) := by
      rw [itemAt.eq_def, dif_pos valueIndex]
      dsimp only
      change (match value.kind with | .bytes => _ | .list => _) = _
      simp only [list, List.map_subtype, List.unattach_attach]
    intro j lo hi
    rw [result.memory, pairContinuedMemory, if_neg string, item, optionalPair_list]
    exact beforeFields j lo hi

def recordOptionalMemory (out : BitVec 64) (m : Memory) (pairs : List (ByteArray × EthLib.Serialization.Rlp.Item)) : Memory :=
  pairs.foldl (fun prior (key, item) => optionalPairMemory prior out key item) m

private theorem recordOptionalAgreement {out m n} (same : EndpointAgreement out m n) (pairs : List (ByteArray × EthLib.Serialization.Rlp.Item)) :
    EndpointAgreement out (recordOptionalMemory out m pairs) (recordOptionalMemory out n pairs) := by
  induction pairs generalizing m n with
  | nil => exact same
  | cons pair tail ih => exact ih (optionalPair_agrees same pair.1 pair.2)

theorem PairScanResult.optionalPairEffects {base target encoded table out stack off wire rows s t n}
    (loan : PairLoan base target encoded table out stack)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (run : PairScanResult base (PairInvariant base target encoded table out stack off wire rows) s n t)
    (auth : t.pc = base + 0x3c8) {pairs}
    (read : readPairs ((childIndices rows (s.readReg64 .x25).toNat rows.size).map (itemAt rows wire)) =
      .ok pairs) :
    EndpointAgreement out.base t.mem (recordOptionalMemory out.base s.mem pairs) := by
  obtain ⟨wf, _⟩ := Discv5.RLPDecode.canonical_table parsed
  have within := decode_rowsWithin parsed
  have distinct {x : BitVec 64} (h : x ≠ 0x3c8#64) : base + x ≠ base + 0x3c8 := by
    intro same
    have shifted : base + x - base = base + 0x3c8#64 - base := congrArg (· - base) same
    rw [BitVec.add_comm base x, BitVec.add_sub_cancel,
      BitVec.add_comm base 0x3c8#64, BitVec.add_sub_cancel] at shifted
    exact h shifted
  induction run generalizing pairs with
  | @stop start final inv iteration _ =>
    cases iteration with
    | exhausted _ done equal =>
      have count : rows.size < 2^64 := inv.memory.items.1.2.2.2.2.2.1
      rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count] at done
      rw [childIndices, if_neg (Nat.not_lt.mpr done)] at read
      change Except.ok (ε := EthLib.Networking.Enr.EnrError) [] = .ok pairs at read
      cases read
      cases equal
      exact EndpointAgreement.refl _ _
    | keyRejected _ _ _ pc => exact (distinct (x := 0x494#64) (by decide) (pc.symm.trans auth)).elim
    | valueMissing _ _ _ _ pc => exact (distinct (x := 0x494#64) (by decide) (pc.symm.trans auth)).elim
    | valueProcessed prepared _ _ _ _ _ effects =>
      by_cases rejected : pairContinuedRejected base prepared
      · have pc : final.pc = base + 0x494 := by simpa only [if_pos rejected] using effects.pc
        exact (distinct (x := 0x494#64) (by decide) (pc.symm.trans auth)).elim
      · have pc : final.pc = base + 0x12c := by simpa only [if_neg rejected] using effects.pc
        exact (distinct (x := 0x12c#64) (by decide) (pc.symm.trans auth)).elim
  | @next start prepared middle final k inv advanced _ ih =>
    let i := (start.readReg64 .x25).toNat
    have count : rows.size < 2^64 := inv.memory.items.1.2.2.2.2.2.1
    have active : i < rows.size := by
      have active := advanced.1
      rwa [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count] at active
    have next := pairValueIndex_ofTable inv.memory.items inv.count active advanced.2.2.1
    change i + 1 < rows.size at next
    have current := currentPairTableRow inv.memory.items inv.memory.tableRead inv.atTable active
    have tag := advanced.2.1.1
    have kind : (recordAt rows i).kind = .bytes := by
      change i < rows.size at active
      have rowEq : recordAt rows i = rows[i] := by
        simp only [recordAt, Array.getElem?_eq_getElem active, Option.getD_some]
      have tagRead := current.kind
      change start.mem.read64 (pairKeyRow start) = (if rows[i].kind = .bytes then 1 else 2) at tagRead
      rw [← rowEq, tag] at tagRead
      by_contra no
      rw [if_neg no] at tagRead
      exact (by decide : (1 : BitVec 64) ≠ 2) tagRead
    have keyItems := (wf.record i active).2.2
    rw [kind] at keyItems
    have valueItems := (wf.record (i + 1) next).1
    have ⟨cursor, _, _, _⟩ := canonicalPairCursor loan wf inv advanced
    have published := optionalPairAdvance loan within inv advanced
    change readPairs ((childIndices rows i rows.size).map (itemAt rows wire)) = .ok pairs at read
    rw [childIndices, if_pos active, keyItems.1, Nat.max_self, childIndices, if_pos next,
      Nat.max_eq_right (by omega : 1 ≤ (recordAt rows (i + 1)).items)] at read
    change readPairs (itemAt rows wire i :: itemAt rows wire (i + 1) ::
      (childIndices rows (i + 1 + (recordAt rows (i + 1)).items) rows.size).map (itemAt rows wire)) = .ok pairs at read
    rw [wireRowBytes_item active kind, readPairs, ← cursor] at read
    cases readTail : readPairs
        ((childIndices rows (middle.readReg64 .x25).toNat rows.size).map (itemAt rows wire)) with
    | error error => simp [readTail, bind, Except.bind] at read
    | ok tail =>
      simp only [readTail, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at read
      rw [← read]
      exact (ih auth readTail).trans (recordOptionalAgreement published tail)

end Discv5.ENRDecode.ARM64
