import ImportedProofs.Secp256k1ECDH.ARM64.PublicPeer

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Secp256k1PointAdd.ARM64 (publicWalk)
open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect)
open Secp256k1PublicKey (validScalar)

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

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

private theorem prepared {s u : State} {events} (h : Resources s) (a : PeerReady s u)
    (path : PeerTrace s u events) (valid : (peerPoint s).isSome = true) :
    (program s.pc).CodeLoaded u.mem ∧ (atCompare u).status = .Running ∧
    (checkedScalar (atCompare u)).pc =
      s.pc + (if validScalar (scalarWords s).value then 0x88#64 else 0xec#64) ∧
    (checkedScalar (atCompare u)).sp = u.sp := by
  obtain ⟨_, _, _, _, run, _⟩ := path
  have mem := h.entry.scalarMemory a run h.order
  have pc : u.pc = s.pc + 0x3c#64 := by rw [a.pc, if_pos valid]
  have image := run.keeps_code (h.entry.code .wrapper)
  have checked := (scalar_replay u mem pc a.live image).2.2
  have ready := read_front u mem.scalarRead (by
    rw [pc, BitVec.add_assoc]
    exact mem.tableRead)
  refine ⟨image, ready.live.trans a.live, ?_, checked.stack⟩
  rw [checked.pc, a.key h.entry, scalarWords]

theorem scalar_public {s t u v : State} {left right}
    (p : PublicInputs s t) (hs : Resources s) (ht : Resources t)
    (l : PeerReady s u) (r : PeerReady t v) (a : PeerTrace s u left) (b : PeerTrace t v right)
    (ok : (peerPoint s).isSome = true) (yes : (peerPoint t).isSome = true) :
    scalarEvents u = scalarEvents v := by
  obtain ⟨ls, liveS, nextS, spS⟩ := prepared hs l a ok
  obtain ⟨lt, liveT, nextT, spT⟩ := prepared ht r b yes
  have same : PublicRegisters [19, 20] u v := by
    refine ⟨by rw [l.pc, r.pc, p.peer, p.pc], by rw [l.stack, r.stack, p.stack], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact l.scalar.trans (p.key.trans r.scalar.symm)
    · exact l.dest.trans (p.output.trans r.dest.symm)
  have pc : u.pc = s.pc + 0x3c#64 := by rw [l.pc, if_pos ok]
  obtain ⟨reads, paired⟩ := public_fragment front_code.2 public_reads same pc ls
    (by rw [p.pc]; exact lt) liveS liveT
  have cp : (atCompare u).pc = (atCompare v).pc := paired.pc
  have st : (atCompare u).sp = (atCompare v).sp := paired.stack
  have next : (checkedScalar (atCompare u)).pc = (checkedScalar (atCompare v)).pc := by
    rw [nextS, nextT, p.pc]
    by_cases good : validScalar (scalarWords s).value
    · rw [if_pos good, if_pos ((p.validity ok).mp good)]
    · rw [if_neg good, if_neg (mt (p.validity ok).mpr good)]
  have branch : instructionObservation reject (checkScalar (atCompare u)) =
      instructionObservation reject (checkScalar (atCompare v)) := by
    change (⟨(checkScalar (atCompare u)).pc, (checkedScalar (atCompare u)).pc, (checkScalar (atCompare u)).sp,
        (checkedScalar (atCompare u)).sp, []⟩ : InstructionObservation) =
      ⟨(checkScalar (atCompare v)).pc, (checkedScalar (atCompare v)).pc, (checkScalar (atCompare v)).sp,
        (checkedScalar (atCompare v)).sp, []⟩
    rw [(compare_trace _).2.1, (compare_trace (atCompare v)).2.1, cp, next, spS, spT, same.stack,
      (compare_trace _).2.2, (compare_trace (atCompare v)).2.2, st]
  rw [scalarEvents, scalarEvents, reads, validationEvents, validationEvents, branch,
    (compare_trace _).1, (compare_trace _).1, cp, st]

end Discv5.Imported.Secp256k1ECDH.ARM64
