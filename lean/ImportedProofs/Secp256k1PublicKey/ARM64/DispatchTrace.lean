import ImportedProofs.Secp256k1PublicKey.ARM64.Dispatch

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem enteredState enter_code saveCode save_code_events)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay run_append)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.ARM64.Imported (addWithCarry64_sub)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Secp256k1PointAdd.ARM64 (publicWalk finalKnown paired_walk)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)
open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect)
open Crypto.Kzg.FrFromDigest (digestWords)

theorem public_fragment {base : BitVec 64} {off : Nat} {ops : List Instr}
    {known : List (BitVec 5)} {ledger : List (List (BitVec 5))} {s t : State}
    (form : checkStraightLine program off ops = true) (checked : publicWalk known ops ledger = true)
    (same : PublicRegisters known s t) (pc : s.pc = base + BitVec.ofNat 64 off)
    (ls : (program base).CodeLoaded s.mem) (lt : (program base).CodeLoaded t.mem)
    (liveS : (runDecoded ops s).status = .Running) (liveT : (runDecoded ops t).status = .Running) :
    decodedEvents ops s = decodedEvents ops t ∧
      PublicRegisters (finalKnown known ledger) (runDecoded ops s) (runDecoded ops t) := by
  obtain ⟨_, runS⟩ := fragment_replay form pc ls liveS
  obtain ⟨_, runT⟩ := fragment_replay form (same.pc.symm.trans pc) lt liveT
  rw [← runS.decoded_events, ← runT.decoded_events]
  exact paired_walk runS runT same checked

private def setupEvents (pc sp : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp - 288#64, []⟩,
   ⟨pc + 4#64, pc + 8#64, sp - 288#64, sp - 288#64, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp - 288#64, sp - 288#64, []⟩]

set_option maxRecDepth 12000 in
set_option linter.unusedSimpArgs false in
private theorem setup_trace (s : State) : decodedEvents setup s = setupEvents s.pc s.sp := by
  simp (config := {decide := true}) [setup, setupEvents, decodedEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift, Arm64.evalAddSub, Arm64.evalLogical,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.checkRegSPAligned,
    Arm64.State.spAligned, mov, addWithCarry64_sub, BitVec.add_assoc]
  rw [show (18446744073709551327#64 : BitVec 64) = ~~~288#64 by decide, addWithCarry64_sub]

private theorem opening_trace (s : State) {base : BitVec 64} (grants : DispatchMemory base s) :
    decodedEvents openFrame s =
      Crypto.HMACSHA256.ARM64.frameEnterEvents s.pc s.sp 96 ++ setupEvents (s.pc + 28#64) (s.sp - 96#64) := by
  rw [openFrame, decodedEvents_append, save_code_events s 96 grants.stackAligned grants.savesAligned grants.saveWrites,
    enter_code s 96 grants.stackAligned grants.savesAligned grants.saveWrites, setup_trace]
  rfl

private def readsLedger : List (List (BitVec 5)) :=
  List.replicate 7 [19, 20] ++ [[17, 20], [17, 20], [20]]

private theorem public_reads : publicWalk [19, 20] (readScalar ++ readOrder) readsLedger = true := by decide +kernel
private def compareEvents (pc sp : BitVec 64) : List InstructionObservation :=
  (List.range 8).map fun j =>
    ⟨pc + BitVec.ofNat 64 (4 * j), pc + BitVec.ofNat 64 (4 * (j + 1)), sp, sp, []⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
private theorem compare_trace (s : State) :
    decodedEvents (compareModulus ++ maskCode) s = compareEvents s.pc s.sp ∧
    (checkScalar s).pc = s.pc + 32#64 ∧ (checkScalar s).sp = s.sp := by
  constructor
  · simp (config := {decide := true}) [compareEvents, compareModulus, maskCode,
      merge, List.range_succ, decodedEvents, instructionObservation, dataAccesses,
      Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.execLogicalShift, Arm64.execCondSelect,
      Arm64.evalAddSub, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPState,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.checkRegSPAligned, Arm64.State.spAligned, BitVec.add_assoc]
  · rw [checkScalar, run_append]
    have e := mask_effect (runDecoded compareModulus s)
    have c := compare_effect s
    exact ⟨by rw [e.2.1, c.pc]; simp [BitVec.add_assoc], e.2.2.2.1.trans c.stack⟩

structure DispatchPublic (s t : State) : Prop where
  regs : PublicRegisters [0, 1] s t
  branch : validScalar (digestWords s.mem (s.readReg64 .x0)).value ↔
    validScalar (digestWords t.mem (t.readReg64 .x0)).value

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem dispatch_trace_public {base : BitVec 64} {s t : State} (same : DispatchPublic s t)
    (pc : s.pc = base)
    (grantS : DispatchMemory base s) (grantT : DispatchMemory base t)
    (imageS : (program base).CodeLoaded s.mem) (imageT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    dispatchEvents s = dispatchEvents t := by
  let opened := runDecoded openFrame s
  let openedT := runDecoded openFrame t
  let input := dispatchInput s
  let inputT := dispatchInput t
  have front := open_frame s grantS.stackAligned grantS.savesAligned grantS.saveWrites
  have frontT := open_frame t grantT.stackAligned grantT.savesAligned grantT.saveWrites
  have rs (u : State) (entry : DispatchMemory base u) (atBase : u.pc = base) :
      FrontRead (runDecoded openFrame u) (dispatchInput u) := by
    have f := open_frame u entry.stackAligned entry.savesAligned entry.saveWrites
    apply read_front
    · rw [f.mem, f.scalar]
      exact entry.scalarRead
    · rw [f.mem, f.pc, atBase]
      rw [BitVec.add_assoc]
      exact entry.tableRead
  have tPC := same.regs.pc.symm.trans pc
  have finish := rs s grantS pc
  have finishT := rs t grantT tPC
  have enterTrace : decodedEvents openFrame s = decodedEvents openFrame t := by
    rw [opening_trace s grantS, opening_trace t grantT, same.regs.pc, same.regs.stack]
  have enterPub : PublicRegisters [19, 20] opened openedT := by
    refine ⟨front.pc.trans ((congrArg (· + 40#64) same.regs.pc).trans frontT.pc.symm),
      front.stack.trans ((congrArg (· - 384#64) same.regs.stack).trans frontT.stack.symm), ?_⟩
    intro reg hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact front.scalar.trans ((same.regs.values 0 (by decide)).trans frontT.scalar.symm)
    · exact front.destination.trans ((same.regs.values 1 (by decide)).trans frontT.destination.symm)
  have openedPC : opened.pc = base + 0x28#64 := by rw [front.pc, pc]
  obtain ⟨readTrace, readPub⟩ := public_fragment reads_code public_reads enterPub openedPC
    (by rw [front.mem]; exact grantS.codeKept) (by rw [frontT.mem]; exact grantT.codeKept)
    (finish.live.trans (front.live.trans liveS)) (finishT.live.trans (frontT.live.trans liveT))
  have readPublic : PublicRegisters [20] input inputT := readPub
  have cmpTrace : decodedEvents (compareModulus ++ maskCode) input =
      decodedEvents (compareModulus ++ maskCode) inputT := by
    rw [(compare_trace input).1, (compare_trace inputT).1, readPublic.pc, readPublic.stack]
  obtain ⟨ds, _, _, decision, hds⟩ := dispatch_replay_trace s grantS pc liveS imageS
  obtain ⟨dt, _, _, decisionT, hdt⟩ := dispatch_replay_trace t grantT tPC liveT imageT
  have nextPC : ds.pc = dt.pc := by
    rw [decision.pc, decisionT.pc]
    by_cases ok : validScalar (digestWords s.mem (s.readReg64 .x0)).value
    · rw [if_pos ok, if_pos (same.branch.mp ok)]
    · rw [if_neg ok, if_neg (fun yes => ok (same.branch.mpr yes))]
  have branch :
      instructionObservation reject (checkScalar input) = instructionObservation reject (checkScalar inputT) := by
    change (⟨(checkScalar input).pc, (checkedScalar input).pc, (checkScalar input).sp,
        (checkedScalar input).sp, []⟩ : InstructionObservation) =
      ⟨(checkScalar inputT).pc, (checkedScalar inputT).pc, (checkScalar inputT).sp,
        (checkedScalar inputT).sp, []⟩
    have pcSame : (checkScalar input).pc = (checkScalar inputT).pc := by
      rw [(compare_trace input).2.1, (compare_trace inputT).2.1, readPublic.pc]
    have stackSame : (checkScalar input).sp = (checkScalar inputT).sp := by
      rw [(compare_trace input).2.2, (compare_trace inputT).2.2, readPublic.stack]
    change ds = checkedScalar input at hds
    change dt = checkedScalar inputT at hdt
    rw [pcSame, stackSame, ← hds, ← hdt, nextPC, decision.stack, decisionT.stack, same.regs.stack]
  simp only [dispatchEvents, validationEvents]
  change decodedEvents (compareModulus ++ maskCode) (dispatchInput s) =
    decodedEvents (compareModulus ++ maskCode) (dispatchInput t) at cmpTrace
  change instructionObservation reject (checkScalar (dispatchInput s)) =
    instructionObservation reject (checkScalar (dispatchInput t)) at branch
  rw [enterTrace, readTrace, cmpTrace, branch]

end Discv5.Imported.Secp256k1PublicKey.ARM64
