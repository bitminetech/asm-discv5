import ImportedProofs.Discv5ChallengeNew.ARM64.StoreCall
import Proofs.Discv5NodeFindReference

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

def findCode (s : State) : Region := ⟨nodeFindBase s.pc, 128⟩
def compareCode (s : State) : Region := ⟨NodeFind.ARM64.target (nodeFindBase s.pc), 44⟩
def findStack (s : State) : Region := regionSlice (stackBytes s) 512 96

structure FindCall (s v : State) : Prop where
  pc : v.pc = nodeFindBase s.pc
  link : v.readReg64 .lr = site s.pc 200
  live : v.status = .Running
  sp : v.sp = s.sp - 96#64
  mem : Frame s v.mem
  reads : ReadsKept s.mem v.mem
  contextArg : v.readReg64 .x0 = scratch s
  senderArg : v.readReg64 .x1 = senderAddress s

theorem FindCall.stack {s v : State} (call : FindCall s v) :
    (⟨(NodeFind.ARM64.stack v).base, 96⟩ : Region) = findStack s := by
  change (⟨v.sp - 96#64, 96⟩ : Region) = ⟨s.sp - 704#64 + 512#64, 96⟩
  rw [call.sp]
  apply congrArg (fun p => (⟨p, 96⟩ : Region))
  bv_omega

theorem FindCall.context {s v : State} (call : FindCall s v) :
    NodeFind.ARM64.context v = rootAddress s := by
  unfold NodeFind.ARM64.context rootAddress
  rw [call.contextArg]

theorem FindCall.table {s v : State} {sha calls} (entry : Entry s sha calls)
    (call : FindCall s v) : NodeFind.ARM64.table v = tableAddress s := by
  unfold NodeFind.ARM64.table
  rw [call.context]
  exact congrArg (· + 2096#64) (call.mem.keepsRead64 entry (r := rootBytes s) (by simp [dataRegions]) (by change 8 ≤ 8; decide))

theorem find_stack_valid {s : State} {sha calls} (entry : Entry s sha calls) :
    (findStack s).Valid :=
  regionSlice_valid (stackBytes s) 512 96 (stack_valid entry) (by change 512+96≤704; decide)

theorem find_stack_inside {s : State} {sha calls} (entry : Entry s sha calls)
    {p : Word} (inside : (findStack s).Contains p) :
    (stackBytes s).Contains p :=
  regionSlice_inside (stackBytes s) 512 96 (stack_valid entry) (by change 512+96≤704; decide) p inside

theorem FindCall.image {s v : State} {sha calls} (entry : Entry s sha calls)
    (call : FindCall s v) : NodeFind.ARM64.ImageLoaded v.pc v.mem := by
  rw [call.pc]
  intro i
  obtain ⟨align, exec, word⟩ := entry.nodeFind i
  refine ⟨align, (call.mem.exec _ _).trans exec, ?_⟩
  apply Eq.trans _ word
  apply read32_of_cells
  intro j
  unfold NodeFind.ARM64.sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have member : findCode s ∈ codeRegions s sha := by simp [findCode, codeRegions]
  exact call.mem.keepsShared entry (shared_code member (caller_region_contains_offset _
    (entry.codeValid _ member) (4 * i.val + j.val) (by
      change 4 * i.val + j.val < 128
      have := i.isLt
      have := j.isLt
      omega)))

theorem FindCall.compare {s v : State} {sha calls} (entry : Entry s sha calls)
    (call : FindCall s v) :
    Discv5.Model.ByteEqual.ARM64.ImageLoaded (NodeFind.ARM64.target v.pc) v.mem := by
  rw [call.pc]
  intro i hi
  obtain ⟨align, exec, word⟩ := entry.compare i hi
  refine ⟨align, (call.mem.exec _ _).trans exec, ?_⟩
  apply Eq.trans _ word
  apply read32_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have member : compareCode s ∈ codeRegions s sha := by simp [compareCode, codeRegions]
  exact call.mem.keepsShared entry (shared_code member (caller_region_contains_offset _
    (entry.codeValid _ member) (4 * i + j.val) (by
      change 4 * i + j.val < 44
      change i < 11 at hi
      have := j.isLt
      omega)))

theorem table_read {s v : State} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s v.mem) {i off n : Nat} (index : i < NodeFind.slotCount)
    (within : off + n ≤ NodeFind.slotSize) :
    v.mem.canRead (nodeAddress s i + BitVec.ofNat 64 off) n = true := by
  unfold nodeAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frame.read_slice entry (r := tableLoan s) (by simp [dataRegions])
    (i * NodeFind.slotSize + off) n (by
      change (i * 448 + off) + n ≤ 442 * 448
      change i < 442 at index
      change off+n≤448 at within
      omega)

theorem find_entry {s v : State} {sha calls} (entry : Entry s sha calls)
    (call : FindCall s v) : NodeFind.ARM64.Entry v := by
  have findMember : findCode s ∈ codeRegions s sha := by simp [findCode, codeRegions]
  have cmpMember : compareCode s ∈ codeRegions s sha := by simp [compareCode, codeRegions]
  have fg := entry.codeValid _ findMember
  have cg := entry.codeValid _ cmpMember
  have ⟨linkAlign, linkExec⟩ := return_grant entry call.mem 200 (by decide) (by decide)
  have bounds := entry.frameAvailable
  have vz : v.sp.toNat = s.sp.toNat - 96 := by
    rw [call.sp, Discv5.Reseed.ARM64.stack_address s 96 (by omega)]
  have tableEq := call.table entry
  have stackShared (p : Word) (stk : (NodeFind.ARM64.stack v).Contains p) :
      ¬(scope s sha).shared p := by
    exact entry.separated _ ⟨stackBytes s, by simp, find_stack_inside entry (call.stack ▸ stk)⟩
  have pairwise := entry.codeSeparate
  unfold codeRegions at pairwise
  have apart := (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp pairwise).2).2).2
  refine {
    running := call.live, callerImage := call.image entry, calleeImage := call.compare entry
    callerValid := ?_, calleeValid := ?_, calleeBelow := ?_, separateCode := ?_
    stackLower := by rw [vz]; omega
    stackAligned := by rw [vz]; have := entry.stackAligned; omega
    stackRead := ?_, stackWrite := ?_, contextValid := ?_, needleValid := ?_, tableValid := ?_
    tableNonzero := tableEq.symm ▸ entry.tableNonzero, contextRead := ?_, needleRead := ?_
    markerRead := ?_, identifierRead := ?_, stackCaller := ?_, stackCallee := ?_
    stackContext := ?_, stackNeedle := ?_, stackTable := ?_, returnOutside := ?_
    returnAligned := by simpa only [NodeFind.ARM64.returnPC, call.link] using linkAlign
    returnExecutable := by simpa only [NodeFind.ARM64.returnPC, call.link] using linkExec
  }
  · unfold NodeFind.ARM64.callerCode
    rw [call.pc]
    exact fg
  · unfold NodeFind.ARM64.calleeCode
    rw [call.pc]
    exact cg
  · rw [call.pc]
    unfold nodeFindBase
    have h := entry.coreBase
    rw [BitVec.toNat_sub_of_le (by change 1984 ≤ s.pc.toNat; omega)]
    change 7808 ≤ s.pc.toNat - 1984
    omega
  · intro p c f
    apply (List.pairwise_cons.mp apart).1 (compareCode s) (by simp [compareCode]) p
    unfold NodeFind.ARM64.calleeCode at c
    unfold NodeFind.ARM64.callerCode at f
    rw [call.pc] at c f
    exact ⟨f, c⟩
  · intro i hi
    have inside := caller_region_contains_offset _ (find_stack_valid entry) i hi
    have h := call.reads _ 1 (entry.reads _ ⟨stackBytes s, by simp, find_stack_inside entry inside⟩)
    change v.mem.canRead ((findStack s).base + BitVec.ofNat 64 i) 1 = true at h
    rw [← call.stack] at h
    exact h
  · have h := call.mem.write_slice entry (find_stack_valid entry)
      (fun p inside => ⟨stackBytes s, by simp, find_stack_inside entry inside⟩) 0 96
      (by change 0+96≤96; decide)
    rw [← call.stack] at h
    simpa using h
  · rw [call.contextArg]
    have := entry.scratchExtent
    omega
  · unfold NodeFind.ARM64.needleLoan NodeFind.ARM64.needle
    rw [call.senderArg]
    exact entry.readValid (senderBytes s) (by simp [dataRegions])
  · rw [call.context, show rootAddress s = (rootBytes s).base from rfl,
      call.mem.keepsRead64 entry (by simp [dataRegions]) (by change 8 ≤ 8; decide)]
    exact entry.stateExtent
  · rw [call.context]
    exact call.mem.keepsSharedRead entry (r := rootBytes s) (by simp [dataRegions]) (by change 8 ≤ 8; decide)
  · intro i hi
    unfold NodeFind.ARM64.needle
    rw [call.senderArg]
    exact call.mem.read_slice entry (r := senderBytes s) (by simp [dataRegions]) i 1
      (by change i+1≤32; omega)
  · intro i hi
    rw [tableEq]
    exact table_read entry call.mem hi (off := 104) (by decide)
  · intro i hi _ j hj
    rw [tableEq, BitVec.add_zero]
    exact table_read entry call.mem hi (off := j) (by change j + 1 ≤ 448; omega)
  · intro p code stk
    apply stackShared p stk
    unfold NodeFind.ARM64.callerCode at code
    rw [call.pc] at code
    exact shared_code findMember code
  · intro p code stk
    apply stackShared p stk
    unfold NodeFind.ARM64.calleeCode at code
    rw [call.pc] at code
    exact shared_code cmpMember code
  · intro p ctx stk
    apply stackShared p stk
    unfold NodeFind.ARM64.contextLoan at ctx
    rw [call.context] at ctx
    exact shared_data (region := rootBytes s) (by simp [dataRegions]) ctx
  · intro p needle stk
    apply stackShared p stk
    unfold NodeFind.ARM64.needleLoan NodeFind.ARM64.needle at needle
    rw [call.senderArg] at needle
    exact shared_data (region := senderBytes s) (by simp [dataRegions]) needle
  · intro p tbl stk
    apply stackShared p stk
    unfold NodeFind.ARM64.tableLoan at tbl
    rw [tableEq] at tbl
    exact shared_data (region := tableLoan s) (by simp [dataRegions]) tbl
  · unfold NodeFind.ARM64.returnPC NodeFind.ARM64.callerCode NodeFind.ARM64.calleeCode
    rw [call.link, call.pc]
    have own := caller_region_contains_offset (ownCode s)
      (entry.codeValid _ (by simp [ownCode, codeRegions])) 200 (by change 200 < 252; decide)
    exact ⟨fun p => (List.pairwise_cons.mp pairwise).1 (findCode s)
      (by simp [findCode]) _ ⟨own, p⟩,
      fun p => (List.pairwise_cons.mp pairwise).1 (compareCode s)
        (by simp [compareCode]) _ ⟨own, p⟩⟩

private theorem read8_of_cells {m n : Memory} {a : Word} (same : m.cells a = n.cells a) :
    m.read8 a = n.read8 a :=
  congrArg (fun c => match c with | some (_, value) => value | none => 0#8) same

def matchedSlot (s : State) : Option Nat :=
  NodeFind.reference (input s).nodes
    (fun n => if h : n < 32 then (input s).sender ⟨n, h⟩ else 0#8)

theorem matched_sequence (s : State) :
    knownSequence (input s) = ((matchedSlot s).map (input s).sequence).getD 0#64 := rfl

theorem FindCall.request_same {s v : State} {sha calls} (entry : Entry s sha calls)
    (call : FindCall s v) (j : Nat) (bound : j < NodeFind.identifierSize) :
    NodeFind.ARM64.request v j = (if h : j < 32 then (input s).sender ⟨j, h⟩ else 0#8) := by
  change j < 32 at bound
  rw [dif_pos bound]
  unfold NodeFind.ARM64.request NodeFind.ARM64.needle
  rw [call.senderArg]
  apply read8_of_cells
  exact call.mem.keepsShared entry (shared_data (region := senderBytes s) (by simp [dataRegions])
    (caller_region_contains_offset _ (entry.readValid (senderBytes s) (by simp [dataRegions])) j bound))

theorem table_cells {s v : State} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s v.mem) {i off : Nat} (index : i < NodeFind.slotCount) (within : off < NodeFind.slotSize) :
    v.mem.cells (nodeAddress s i + BitVec.ofNat 64 off) =
      s.mem.cells (nodeAddress s i + BitVec.ofNat 64 off) := by
  unfold nodeAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply frame.keepsShared entry
  apply shared_data (region := tableLoan s) (by simp [dataRegions])
  apply caller_region_contains_offset _ (entry.readValid (tableLoan s) (by simp [dataRegions]))
  change i * 448 + off < 442 * 448
  change i < 442 at index
  change off < 448 at within
  omega

theorem FindCall.marker_same {s v : State} {sha calls} (entry : Entry s sha calls)
    (call : FindCall s v) (i : Nat) (bound : i < NodeFind.slotCount) :
    (NodeFind.ARM64.slotData v i).marker = ((input s).nodes i).marker := by
  unfold NodeFind.ARM64.slotData
  rw [call.table entry]
  apply read8_of_cells
  exact table_cells entry call.mem bound (off := 104) (by decide)

theorem FindCall.identifier_same {s v : State} {sha calls} (entry : Entry s sha calls)
    (call : FindCall s v) (i j : Nat) (bound : i < NodeFind.slotCount) (read : j < NodeFind.identifierSize) :
    (NodeFind.ARM64.slotData v i).identifier j = ((input s).nodes i).identifier j := by
  unfold NodeFind.ARM64.slotData
  rw [call.table entry]
  change v.mem.read8 (nodeAddress s i + 0#64 + BitVec.ofNat 64 j) =
    s.mem.read8 (nodeAddress s i + 0#64 + BitVec.ofNat 64 j)
  rw [BitVec.add_zero]
  apply read8_of_cells
  exact table_cells entry call.mem bound (by change j < 448; change j < 32 at read; omega)

theorem FindCall.match_same {s v : State} {sha calls} (entry : Entry s sha calls)
    (call : FindCall s v) :
    NodeFind.reference (NodeFind.ARM64.slotData v) (NodeFind.ARM64.request v) = matchedSlot s := by
  apply Option.eq_of_eq_some
  intro i
  unfold matchedSlot
  rw [NodeFind.reference_is_first, NodeFind.reference_is_first]
  constructor <;> rintro ⟨hi, used, equal, first⟩ <;>
    refine ⟨hi, ?_, ?_, ?_⟩
  · rwa [← call.marker_same entry i hi]
  · intro j hj
    rw [← call.identifier_same entry i j hi hj, ← call.request_same entry j hj]
    exact equal j hj
  · intro j hj
    have inRange : j < NodeFind.slotCount := by omega
    rcases first j hj with free | ⟨k, hk, diff⟩
    · exact .inl ((call.marker_same entry j inRange).symm.trans free)
    · refine .inr ⟨k, hk, ?_⟩
      rwa [← call.identifier_same entry j k inRange hk, ← call.request_same entry k hk]
  · rwa [call.marker_same entry i hi]
  · intro j hj
    rw [call.identifier_same entry i j hi hj, call.request_same entry j hj]
    exact equal j hj
  · intro j hj
    have inRange : j < NodeFind.slotCount := by omega
    rcases first j hj with free | ⟨k, hk, diff⟩
    · exact .inl ((call.marker_same entry j inRange).trans free)
    · refine .inr ⟨k, hk, ?_⟩
      rwa [call.identifier_same entry j k inRange hk, call.request_same entry k hk]

theorem FindCall.result_same {s v : State} {sha calls} (entry : Entry s sha calls)
    (call : FindCall s v) : NodeFind.ARM64.resultAddress v =
      ((matchedSlot s).map (nodeAddress s)).getD 0#64 := by
  unfold NodeFind.ARM64.resultAddress
  rw [call.table entry, call.match_same entry]
  rfl

theorem find_advance {s v : State} {sha calls} (entry : Entry s sha calls)
    (call : FindCall s v) :
    ∃ t trace, NodeFind.ARM64.Completed v t trace ∧ trace.length ≤ 105658 ∧
      t.pc = site s.pc 200 ∧ t.sp = v.sp ∧ NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine v ∧
      (∀ r, NodeFind.ARM64.preservedRegister r = true → t.readReg64 (.gpr r) = v.readReg64 (.gpr r)) ∧
      t.readReg64 .x0 = ((matchedSlot s).map (nodeAddress s)).getD 0#64 ∧ Frame s t.mem ∧
      (∀ p, ¬(findStack s).Contains p → t.mem.cells p = v.mem.cells p) := by
  have ready := find_entry entry call
  let verified := _root_.ARM64.discv5_node_find.equal
  obtain ⟨t, trace, actual, count, _⟩ := verified.termination _ ready
  obtain ⟨pc, sp, kept, regs⟩ := verified.abi _ _ _ ready actual
  obtain ⟨_, frame, perms⟩ := verified.memorySafety _ _ _ ready actual
  have footprint : ∀ p, ¬(findStack s).Contains p → t.mem.cells p = v.mem.cells p := by
    simpa only [← call.stack] using frame
  refine ⟨t, trace, actual, count, pc.trans call.link, sp, kept, regs,
    (verified.reference _ _ _ ready actual).trans (call.result_same entry), ?_, footprint⟩
  · exact call.mem.advance (fun p away => footprint p
      (fun h => away ⟨stackBytes s, by simp, find_stack_inside entry h⟩)) perms

end Discv5.ChallengeNew.ARM64
