import ImportedProofs.Discv5ChallengeNew.ARM64.Children
import ImportedProofs.Discv5ChallengeNew.ARM64.CopyCall
import Proofs.Discv5NodeAddARM64X18

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.ARM64 (decodeAt)
open Discv5.Reseed.ARM64 (frameMem)

set_option maxRecDepth 12000

private def ambient (s : State) : State :=
  {s with pc := 0, sp := 0, regs := RegFile.empty, mem := Memory.empty, pstate := PState.zero, status := .Running}

@[local simp] private theorem ambient_setPC (s : State) (pc : Word) : ambient (s.setPC pc) = ambient s := rfl
@[local simp] private theorem ambient_advance (s : State) : ambient s.advancePC = ambient s := rfl
@[local simp] private theorem ambient_pstate (s : State) (p : PState) : ambient (s.setPState p) = ambient s := rfl
@[local simp] private theorem ambient_mem (s : State) (m : Memory) : ambient (s.setMem m) = ambient s := rfl
@[local simp] private theorem ambient_status (s : State) (status : ExecStatus) : ambient (s.setStatus status) = ambient s := rfl
@[local simp] private theorem ambient_reg64 (s : State) (r : Reg) (v : BitVec 64) : ambient (s.writeReg64 r v) = ambient s := by cases r <;> rfl
@[local simp] private theorem ambient_reg (s : State) (w : Width) (r : Reg) (v : BitVec 64) : ambient (s.writeReg w r v) = ambient s := by simp [State.writeReg]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
private theorem supported_ambient (base : Word) (s : State) (i : Instr)
    (supported : NodeAdd.ARM64.supportedInstruction i = true) : ambient ((NodeAdd.ARM64.program base).evalInst i s) = ambient s := by
  have supported := (Bool.and_eq_true_iff.mp supported).1
  cases i <;> simp only [NodeAdd.ARM64.supportedKind] at supported <;> try contradiction
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    execLdr, execStr, execLdp, execStp, ambient_reg, ambient_reg64, ambient_advance,
    ambient_setPC, ambient_pstate, ambient_mem, ambient_status]
  all_goals repeat' split <;> simp_all [ambient, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, State.setPState, State.setMem, State.setStatus]

structure PreservedCPU (s t : State) : Prop where
  x18 : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  thread : t.tpidrEl0 = s.tpidrEl0

theorem PreservedCPU.trans {s t u : State} (a : PreservedCPU s t) (b : PreservedCPU t u) :
    PreservedCPU s u :=
  ⟨b.x18.trans a.x18, b.vectors.trans a.vectors, b.fpsr.trans a.fpsr, b.thread.trans a.thread⟩

theorem decoded_preserved (code : List Instr) (v : State)
    (safe : code.all NodeAdd.ARM64.supportedInstruction = true) :
    PreservedCPU v (runDecoded code v) := by
  induction code generalizing v with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have x := NodeAdd.ARM64.supported_x18 0 v op safe.1
    have ambient := supported_ambient 0 v op safe.1
    let after := (NodeAdd.ARM64.program 0).evalInst op v
    have regs := congrArg State.vregs ambient
    have status := congrArg State.fpsr ambient
    have thread := congrArg State.tpidrEl0 ambient
    have physical : PreservedCPU v after := ⟨x, regs, status, thread⟩
    have agree : execInstWithSvc noSyscalls op v = after := by
      cases op <;> first | rfl | cases safe.1
    have actual : runDecoded (op :: tail) v = runDecoded tail after :=
      congrArg (runDecoded tail) agree
    rw [actual]
    exact physical.trans (ih after safe.2)

structure Phase (s v : State) (off : Nat) : Prop where
  pc : v.pc = site s.pc off
  live : v.status = .Running
  sp : v.sp = s.sp - 96#64
  mem : Frame s v.mem
  reads : ReadsKept s.mem v.mem
  x19 : v.readReg64 .x19 = challenge s
  x21 : v.readReg64 .x21 = root s
  x22 : v.readReg64 .x22 = scratch s + 136#64
  x28 : v.readReg64 .x28 = scratch s
  preserved : PreservedCPU s v

theorem Phase.aligned {s v : State} {sha calls off} (entry : Entry s sha calls)
    (phase : Phase s v off) : v.sp.toNat % 16 = 0 := by
  rw [phase.sp, Discv5.Reseed.ARM64.stack_address s 96 (by have := entry.frameAvailable; omega)]
  have := entry.stackAligned
  omega

theorem Phase.position {s v : State} {a b : Nat} (phase : Phase s v a)
    (same : a = b) : Phase s v b := same ▸ phase

theorem linked_regs (s : State) (target : Word) (r : BitVec 5) (away : r ≠ 30#5) :
    (linked s target).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [linked, State.writeReg64, State.readReg64, RegFile.read,
    RegFile.write, State.setPC, away]

theorem linked_preserved (s : State) (target : Word) : PreservedCPU s (linked s target) :=
  ⟨linked_regs _ _ 18 (by decide), rfl, rfl, rfl⟩

theorem linked_resume {s v : State} {off : Nat} {target : Word} (pc : v.pc = site s.pc off) :
    (linked v target).readReg64 .lr = site s.pc (off + 4) := by
  simp [linked, State.writeReg64, State.readReg64, RegFile.read,
    RegFile.write, State.setPC, pc, site, BitVec.add_assoc, BitVec.ofNat_add]

theorem linked_branch_at {s v : State} {sha calls off} {target offset : Word}
    (entry : Entry s sha calls) (phase : Phase s v off) (fit : off < 2^64)
    (decoded : decodeAt program off = some (.bl offset))
    (edge : site s.pc off + offset = target) :
    Replay s.pc v [instructionObservation (.bl offset) v] (linked v target) := by
  have displacement : target - v.pc = offset := by
    rw [phase.pc, ← edge]; bv_omega
  have native := native_branch (target := target)
    (frame_keeps_wrapper entry phase.mem) phase.pc fit (by rw [displacement]; exact decoded) phase.live
  rwa [displacement] at native

theorem bl_granted {s v : State} {sha calls off} (entry : Entry s sha calls)
    (pc : v.pc = site s.pc off) (fit : off + 4 ≤ 252) (delta : Word) :
    CallAccess (scope s sha) (observedAccessEvent (instructionObservation (.bl delta) v)) := by
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · intro p touched
    rcases touched with ⟨j, bound, rfl⟩ | ⟨a, impossible, _⟩
    · have member : ownCode s ∈ codeRegions s sha := by simp [codeRegions, ownCode]
      apply Or.inl
      apply shared_code member
      change (ownCode s).Contains (v.pc + BitVec.ofNat 64 j)
      rw [pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (entry.codeValid _ member) _ (by
        change off+j<252
        omega)
    · simp [instructionObservation, dataAccesses] at impossible
  · intro p wrote
    obtain ⟨a, impossible, _⟩ := wrote
    simp [instructionObservation, dataAccesses] at impossible

theorem bl_verified {s v : State} {sha calls off} (entry : Entry s sha calls)
    (pc : v.pc = site s.pc off) (fit : off + 4 ≤ 252) (delta : Word) :
    TraceVerified s sha [instructionObservation (.bl delta) v] := by
  constructor
  · intro e seen
    have point := List.mem_singleton.mp seen
    subst e
    exact bl_granted entry pc fit delta
  · intro e seen
    have point := List.mem_singleton.mp seen
    subst e
    change InRegions (codeRegions s sha) v.pc
    rw [pc]
    exact wrapper_site entry (by omega)

private theorem copy_keep_reg {s t : State} (kept : Copy.ARM64.kept t = Copy.ARM64.kept s)
    (r : BitVec 5) (r0 : r ≠ 0#5) (r1 : r ≠ 1#5) (r2 : r ≠ 2#5) (r3 : r ≠ 3#5) :
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have view := congrArg (fun v : State => v.regs.read r) kept
  simp [Copy.ARM64.kept, RegFile.read, r0, r1, r2, r3] at view
  simp [State.readReg64, RegFile.read, view]

theorem copy_exact_memory {s v t : State} {sha calls src off ret}
    {events : List Copy.ARM64.Observation} (entry : Entry s sha calls)
    (call : CopyCall s v src off ret) (source : src ∈ dataRegions s)
    (fits : off + src.bytes ≤ 135) (retFit : ret + 4 ≤ 252) (alignment : ret % 4 = 0)
    (done : Copy.ARM64.Completed v t events) :
    t.mem = v.mem.writeBytes (regionSlice (slotLoan s) off src.bytes).base
      (Copy.ARM64.readBytes v.mem src.base src.bytes) := by
  have ready := copy_entry entry call source fits retFit alignment
  obtain ⟨w, run, returned, kept, memory, _⟩ := Copy.ARM64.wholeCall ready.cursor rfl
  let verified := _root_.ARM64.discv5_copy.equal
  obtain ⟨_, _, _, _, _, _, unique, _⟩ := verified.termination v ready
  have stable := unique w _ ⟨run, returned, (Copy.ARM64.kept_status kept).trans call.live⟩
  have same := (unique t _ done).1.trans stable.1.symm
  rw [call.destArg, call.sourceArg, Copy.ARM64.size, call.size] at memory
  exact (congrArg State.mem same).trans memory

structure CopyObservation (s before : State) (src : Region) (offset siteOffset : Nat)
    (delta : Word) (events : List InstructionObservation) : Prop where
  stack : before.sp = s.sp - 96#64
  witnessed : ∃ t child native typed,
    child = linked before (copyBase s.pc) ∧
    CopyCall s child src offset (siteOffset + 4) ∧
    Copy.ARM64.Entry child ∧ Copy.ARM64.Completed child t typed ∧
    events = instructionObservation (.bl delta) before :: native ∧
    native.map InstructionObservation.pc = typed.map Copy.ARM64.Observation.pc ∧
    native.map observedAccessEvent = typed.map copyAccess

theorem copy_stage {s v : State} {sha calls off offset} {src : Region} {delta : Word}
    (entry : Entry s sha calls) (phase : Phase s v off)
    (source : src ∈ dataRegions s) (fits : offset + src.bytes ≤ 135)
    (retFit : off + 4 + 4 ≤ 252) (alignment : (off + 4) % 4 = 0)
    (decoded : decodeAt program off = some (.bl delta))
    (edge : site s.pc off + delta = copyBase s.pc)
    (x0 : v.readReg64 .x0 = (regionSlice (slotLoan s) offset src.bytes).base)
    (x1 : v.readReg64 .x1 = src.base) (x2 : (v.readReg64 .x2).toNat = src.bytes) :
    ∃ t events, Replay s.pc v events t ∧
      Phase s t (off + 4) ∧ t.mem = v.mem.writeBytes (regionSlice (slotLoan s) offset src.bytes).base
        (Copy.ARM64.readBytes v.mem src.base src.bytes) ∧
      t.readReg64 .x0 = (regionSlice (slotLoan s) offset src.bytes).base + BitVec.ofNat 64 src.bytes ∧
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 30#5 →
        t.readReg64 (.gpr r) = v.readReg64 (.gpr r)) ∧ events.length ≤ 5 * src.bytes + 5 ∧
      TraceVerified s sha events ∧ CopyObservation s v src offset off delta events := by
  let entered := linked v (copyBase s.pc)
  have before : CopyCall s entered src offset (off + 4) := {
    pc := rfl, link := linked_resume phase.pc, live := phase.live
    spAlign := by change v.sp.toNat % 16 = 0; exact Phase.aligned entry phase, mem := phase.mem
    sourceArg := (linked_regs _ _ 1 (by decide)).trans x1
    destArg := (linked_regs _ _ 0 (by decide)).trans x0
    size := (congrArg BitVec.toNat (linked_regs _ _ 2 (by decide))).trans x2
  }
  obtain ⟨t, trace, actual, ip, kept, result, _, _, frame, granted, count⟩ :=
    copy_advance entry before source fits retFit alignment
  have ops := (_root_.ARM64.discv5_copy.equal.effects _ _ _
    (copy_entry entry before source fits retFit alignment) actual).2
  obtain ⟨events, native, len, accesses, points⟩ := copy_replay (base := s.pc) actual.1 ops
  have mem := copy_exact_memory entry before source fits retFit alignment actual
  have reg (r : BitVec 5) (r0 : r ≠ 0#5) (r1 : r ≠ 1#5) (r2 : r ≠ 2#5) (r3 : r ≠ 3#5) (lr : r ≠ 30#5) :
      t.readReg64 (.gpr r) = v.readReg64 (.gpr r) :=
    (copy_keep_reg kept r r0 r1 r2 r3).trans (linked_regs _ _ _ lr)
  have branch := linked_branch_at entry phase (by omega) decoded edge
  refine ⟨t, _, branch.append native, ?_, mem, result, reg, ?_, ?_, ?_⟩
  · refine ⟨ip, actual.2.2, (congrArg State.sp kept).trans phase.sp, frame, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem]
      exact phase.reads.trans (.writeBytes _ _ _)
    · exact (reg 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans phase.x19
    · exact (reg 21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans phase.x21
    · exact (reg 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans phase.x22
    · exact (reg 28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans phase.x28
    · have regs := congrArg State.vregs kept
      have status := congrArg State.fpsr kept
      have thread := congrArg State.tpidrEl0 kept
      exact phase.preserved.trans ⟨reg 18 (by decide) (by decide) (by decide) (by decide) (by decide),
        regs, status, thread⟩
  · simp only [List.cons_append, List.nil_append, List.length_cons, len]
    omega
  · apply TraceVerified.append (bl_verified entry phase.pc (by omega) delta)
    constructor
    · intro e hit
      have present := List.mem_map_of_mem (f := observedAccessEvent) hit
      rw [accesses] at present
      obtain ⟨event, inTrace, same⟩ := List.mem_map.mp present
      rw [← same]
      apply copy_access_granted (granted event inTrace)
      · intro p within
        have member : copyCode s ∈ codeRegions s sha := by simp [codeRegions, copyCode]
        rw [before.pc] at within
        exact .inl (shared_code member (within_region (entry.codeValid _ member) within))
      · intro p within
        unfold Copy.ARM64.source Copy.ARM64.size at within
        rw [before.sourceArg, before.size] at within
        exact .inl (shared_data source (within_region (entry.readValid _ source) within))
      · intro p within
        unfold Copy.ARM64.destination Copy.ARM64.size at within
        rw [before.destArg, before.size] at within
        have fit : offset + src.bytes ≤ 136 := by omega
        exact ⟨slotLoan s, by simp, regionSlice_inside (slotLoan s) offset src.bytes
          entry.slotValid fit p (within_region (regionSlice_valid _ _ _ entry.slotValid fit) within)⟩
    · intro e seen
      have present := List.mem_map_of_mem (f := InstructionObservation.pc) seen
      rw [points] at present
      obtain ⟨event, inTrace, same⟩ := List.mem_map.mp present
      rw [← same]
      have member : copyCode s ∈ codeRegions s sha := by simp [codeRegions, copyCode]
      have fact := ((granted event inTrace).2.1 0 (by decide)).1
      rw [before.pc] at fact
      refine ⟨copyCode s, member, ?_⟩
      exact within_region (entry.codeValid _ member) (by simpa using fact)

  · exact ⟨phase.sp, ⟨t, entered, events, trace, rfl, before,
      copy_entry entry before source fits retFit alignment, actual, rfl, points, accesses⟩⟩

theorem phase_setup {s : State} {sha calls} (entry : Entry s sha calls) :
    Phase s (runDecoded setupCode s) 56 := by
  have done := setup_effect entry
  refine ⟨done.pc, done.live, done.sp, ?_, ?_, done.x19, done.x21, done.x22, done.x28, decoded_preserved _ _ (by decide +kernel)⟩
  · rw [done.mem]
    exact frame_mem entry
  · rw [done.mem]
    exact Discv5.Reseed.ARM64.writeWords_canRead _ _ _ _

structure DrawResult (s : State) (before after : Memory) (off : Nat) : Prop where
  counter : after.read64 (counterAddress s) = before.read64 (counterAddress s) + 1#64
  bytes : ∀ i < 16, after.read8 (challenge s + BitVec.ofNat 64 (off + i)) =
    (Random.Reference.outputByte (input s).randomKey (before.read64 (counterAddress s)) i).toBitVec

structure RandomObservation (s before : State) (sha : Word) (calls : Random.ARM64.BranchWords)
    (offset siteOffset : Nat) (delta : Word) (events : List InstructionObservation) : Prop where
  witnessed : ∃ t child native,
    child = linked before (randomBase s.pc) ∧
    RandomCall s child offset (siteOffset + 4) ∧
    Random.ARM64.Entry (randomBase s.pc) sha (copyBase s.pc) calls child ∧
    Random.ARM64.Completed (randomBase s.pc) sha (copyBase s.pc) calls child t native ∧
    events = instructionObservation (.bl delta) before :: native

theorem random_stage {s v : State} {sha calls off offset} {delta : Word}
    (entry : Entry s sha calls) (phase : Phase s v off)
    (fits : offset + 16 ≤ 135) (near : off + 4 ≤ 252)
    (decoded : decodeAt program off = some (.bl delta))
    (edge : site s.pc off + delta = randomBase s.pc)
    (x0 : v.readReg64 .x0 = root s)
    (x1 : v.readReg64 .x1 = (regionSlice (slotLoan s) offset 16).base)
    (x2 : v.readReg64 .x2 = 16#64) :
    ∃ t events, Replay s.pc v events t ∧ Phase s t (off + 4) ∧
      DrawResult s v.mem t.mem offset ∧
      (∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
        ¬(regionSlice (slotLoan s) offset 16).Contains p → t.mem.cells p = v.mem.cells p) ∧
      t.readReg64 .x20 = v.readReg64 .x20 ∧
      TraceVerified s sha events ∧ RandomObservation s v sha calls offset off delta events := by
  let entered := linked v (randomBase s.pc)
  have before : RandomCall s entered offset (off + 4) := {
    pc := rfl, link := linked_resume phase.pc, live := phase.live, sp := phase.sp,
    mem := phase.mem, reads := phase.reads
    stateArg := (linked_regs _ _ 0 (by decide)).trans x0
    outputArg := (linked_regs _ _ 1 (by decide)).trans x1
    sizeArg := (linked_regs _ _ 2 (by decide)).trans x2
  }
  obtain ⟨t, events, complete, actual, pc, live, abi, functional, frame, reads, _, granted, footprint⟩ :=
    random_advance entry before fits
  have nonvol (r : BitVec 5) (lo : 19 ≤ r.toNat) (hi : r.toNat ≤ 29) :
      t.readReg64 (.gpr r) = entered.readReg64 (.gpr r) := by
    have view := congrFun abi.nonvolatile ⟨r.toNat - 18, by omega⟩
    have same : BitVec.ofNat 5 (18 + (r.toNat - 18)) = r := by
      have add : 18 + (r.toNat - 18) = r.toNat := by omega
      rw [add]; apply BitVec.eq_of_toNat_eq; simp
    simpa only [nonvolatile, same] using view
  refine ⟨t, _, (linked_branch_at entry phase (by omega) decoded edge).append (random_replay actual),
    ⟨pc, live, abi.stack.trans phase.sp, frame, phase.reads.trans reads, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, footprint, ?_, ?_, ?_⟩
  · exact ((nonvol 19 (by decide) (by decide)).trans (linked_regs _ _ 19 (by decide))).trans phase.x19
  · exact ((nonvol 21 (by decide) (by decide)).trans (linked_regs _ _ 21 (by decide))).trans phase.x21
  · exact ((nonvol 22 (by decide) (by decide)).trans (linked_regs _ _ 22 (by decide))).trans phase.x22
  · exact ((nonvol 28 (by decide) (by decide)).trans (linked_regs _ _ 28 (by decide))).trans phase.x28
  · have x18 : t.readReg64 .x18 = entered.readReg64 .x18 := congrFun abi.nonvolatile ⟨0, by decide⟩
    exact (phase.preserved.trans (linked_preserved _ _)).trans ⟨x18, abi.vectors, abi.fpsr, abi.threadPointer⟩
  · have output : Random.ARM64.callerOutputRegion entered = regionSlice (slotLoan s) offset 16 :=
      before.randomOutput
    have counter : Random.ARM64.callerCounterRegion entered = counterBytes s := before.randomCounter
    have key : Random.ARM64.initialKey entered = (input s).randomKey := by
      funext i
      unfold Random.ARM64.initialKey
      rw [before.randomKey]
      unfold Memory.read8
      rw [show entered.mem = v.mem from rfl]
      rw [phase.mem.keepsShared entry (shared_data (region := keyBytes s) (by simp [dataRegions])
        (caller_region_contains_offset _ (entry.readValid (keyBytes s) (by simp [dataRegions])) i.val i.isLt))]
      rfl
    have count := functional.counter
    have bytes := functional.bytes
    rw [output, counter] at count
    rw [output, counter, key] at bytes
    refine ⟨?_, ?_⟩
    · simpa [counterBytes, regionSlice, Random.Reference.finalCounter, Random.Reference.blockCount] using count
    ·
      intro i hi
      have value := bytes i hi
      change t.mem.read8 (challenge s + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) = _ at value
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at value
  · exact (nonvol 20 (by decide) (by decide)).trans (linked_regs _ _ 20 (by decide))
  · exact (bl_verified entry phase.pc near delta).append
      ⟨granted, random_call_sites entry before fits complete⟩

  · exact ⟨t, entered, events, rfl, before, random_entry entry before fits, complete, rfl⟩

end Discv5.ChallengeNew.ARM64
