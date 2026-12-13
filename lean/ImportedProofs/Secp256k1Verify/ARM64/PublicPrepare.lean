import ImportedProofs.Secp256k1Verify.ARM64.Public
import ImportedProofs.Secp256k1Verify.ARM64.Setup

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (PublicFlow operations fixedRegisters paired_flow address)
open Crypto.Kzg.FrFromBytes.ARM64 (compareEvents)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Arm64 in
private theorem subtractEvents (s : State) :
    decodedEvents subtractBound s = compareEvents s.pc s.sp := by
  simp (config := {decide := true}) [subtractBound, compareEvents, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execAddSubShift, execAddSubCarry, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, State.setPState, State.advancePC, BitVec.add_assoc]

open Arm64 in
private theorem selectEvents (s : State) : decodedEvents selectReduced s = compareEvents s.pc s.sp := by
  simp (config := {decide := true}) [selectReduced, compareEvents, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execCondSelect, State.writeReg, State.writeReg64, State.advancePC,
    BitVec.add_assoc]

theorem reduce_trace {s t : State} (same : PublicRegisters [26#5] s t)
    (liveS : (runDecoded reduceOrder s).status = .Running)
    (liveT : (runDecoded reduceOrder t).status = .Running) :
    decodedEvents reduceOrder s = decodedEvents reduceOrder t := by
  let load := fixedRegisters [26#5] (loadBound .x26)
  have parts : reduceOrder = operations load ++ (subtractBound ++ selectReduced) := rfl
  rw [parts, run_append, run_append] at liveS liveT
  have subtractLive (q : State) (h : (runDecoded (selectReduced) q).status = .Running) :
      q.status = .Running := (select_reduced q).live.symm.trans h
  have loadsLive (q : State) (h : (runDecoded (selectReduced)
      (runDecoded subtractBound (runDecoded (operations load) q))).status = .Running) :
      (runDecoded (operations load) q).status = .Running :=
    (subtract_bound _).live.symm.trans (subtractLive _ h)
  obtain ⟨loadTrace, known⟩ :=
    paired_flow load same (fun h => by cases h) (by decide +kernel) (loadsLive s liveS) (loadsLive t liveT)
  let a := runDecoded (operations load) s
  let b := runDecoded (operations load) t
  have subA := subtract_bound a
  have subB := subtract_bound b
  rw [parts, decodedEvents_append, decodedEvents_append, loadTrace,
    decodedEvents_append, decodedEvents_append, subtractEvents, subtractEvents,
    selectEvents, selectEvents, subA.pc, subB.pc, subA.stack, subB.stack,
    known.pc, known.stack]

private def saveHashFlow : PublicFlow :=
  [(address .x15 .sp 608, [15#5])] ++ fixedRegisters [15#5] ((storeScalar 608).drop 1)

theorem prepare_hash_trace {s t u v : State} {a b : List InstructionObservation}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (hash : s.readReg64 .x20 = t.readReg64 .x20) (modulus : s.readReg64 .x26 = t.readReg64 .x26)
    (left : PrepareHashTrace s u a) (right : PrepareHashTrace t v b)
    (liveU : u.status = .Running) (liveV : v.status = .Running) : a = b := by
  obtain ⟨_, _, rfl, rfl, rfl, rfl, apc, asp, la, lra⟩ := left
  obtain ⟨_, _, rfl, rfl, rfl, rfl, bpc, bsp, lb, lrb⟩ := right
  have known : PublicRegisters [20#5, 26#5] s t := by
    refine ⟨pc, stack, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact hash
    · exact modulus
  let load := fixedRegisters [20#5, 26#5] (loadBE .x20)
  obtain ⟨read, regs⟩ := paired_flow load known (fun h => by cases h) (by decide +kernel) la lb
  have args : PublicRegisters [26#5] (runDecoded (loadBE .x20) s) (runDecoded (loadBE .x20) t) := by
    refine ⟨regs.pc, regs.stack, ?_⟩
    intro r member
    obtain rfl := List.mem_singleton.mp member
    exact regs.values _ (by decide)
  have reduced := reduce_trace args lra lrb
  have knownSave : PublicRegisters [] (runDecoded reduceOrder (runDecoded (loadBE .x20) s))
      (runDecoded reduceOrder (runDecoded (loadBE .x20) t)) :=
    ⟨apc.trans ((congrArg (· + 64#64) pc).trans bpc.symm),
      asp.trans (stack.trans bsp.symm), fun _ h => (List.not_mem_nil h).elim⟩
  have save := (paired_flow saveHashFlow knownSave (fun h => by cases h) (by decide +kernel) liveU liveV).1
  change decodedEvents (loadBE .x20) s = decodedEvents (loadBE .x20) t at read
  change decodedEvents (storeScalar 608) (runDecoded reduceOrder (runDecoded (loadBE .x20) s)) =
    decodedEvents (storeScalar 608) (runDecoded reduceOrder (runDecoded (loadBE .x20) t)) at save
  rw [read, reduced, save]

private def copyFlow (dst src : Reg) (outOff inOff : Nat) (keep final : List (BitVec 5)) : PublicFlow :=
  [(address .x13 src inOff, 13#5 :: keep),
    (address .x14 dst outOff, 14#5 :: 13#5 :: keep)] ++
    fixedRegisters (14#5 :: 13#5 :: keep) ((copyLimbs dst src outOff inOff).drop 2 |>.take 3) ++
    [((copyLimbs dst src outOff inOff)[5]!, final)]

private def setupFlow : PublicFlow :=
  [(storeOne[0]!, [13#5, 26#5])] ++ fixedRegisters [13#5, 26#5] (storeOne.drop 1) ++
    [(address .x16 .sp 0, [16#5, 26#5])] ++ copyFlow .x16 .x26 800 72 [16#5] [] ++
    [(.adr false .x17 0x11b0, [17#5])] ++ copyFlow .sp .x17 96 0 [17#5] [17#5] ++
    copyFlow .sp .x17 128 32 [17#5] [] ++
    [(.adr false .x17 0x10ac, [17#5])] ++ copyFlow .sp .x17 160 40 [] []

theorem setup_trace {s t : State} (same : PublicRegisters [26#5] s t)
    (liveS : (runDecoded (storeOne ++ copyOrderR2 ++ copyGenerator) s).status = .Running)
    (liveT : (runDecoded (storeOne ++ copyOrderR2 ++ copyGenerator) t).status = .Running) :
    decodedEvents (storeOne ++ copyOrderR2 ++ copyGenerator) s =
      decodedEvents (storeOne ++ copyOrderR2 ++ copyGenerator) t := by
  exact (paired_flow setupFlow same (fun h => by cases h) (by decide +kernel) liveS liveT).1

end Discv5.Imported.Secp256k1Verify.ARM64
