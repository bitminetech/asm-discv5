import ImportedProofs.Secp256k1PointMul.ARM64.FPCR

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Secp256k1PointAdd.ARM64 (PublicFrame)

private theorem capture_checked : checkStraightLine program 0 captureEntry = true := by decide +kernel

private theorem publications_checked : checkStraightLine program 260 publications = true := by decide +kernel

def captureKnown : List (BitVec 5) := [2, 19, 20, 28]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem capture_public : PublicFrame [0, 1, 2] captureEntry captureKnown := by
  unfold captureEntry
  refine .special (next := [0, 1, 2]) rfl rfl rfl ?_
  iterate 6 refine .normal (next := [0, 1, 2]) rfl rfl ?_
  refine .special (next := [0, 1, 2]) rfl rfl rfl ?_
  refine .normal (next := [1, 2, 19]) rfl rfl ?_
  refine .normal (next := [2, 19, 20]) rfl rfl ?_
  refine .normal (next := captureKnown) rfl rfl ?_
  iterate 3
    refine .normal (next := 13 :: captureKnown) rfl rfl ?_
    iterate 4 refine .normal (next := 14 :: 13 :: captureKnown) rfl rfl ?_
    refine .normal (next := captureKnown) rfl rfl ?_
  exact .nil _

set_option maxRecDepth 16000 in
private theorem infinity_public : PublicFrame captureKnown infinityCode [] := by
  unfold infinityCode
  iterate 2 refine .normal (next := [28]) rfl rfl ?_
  refine .normal (next := [13]) rfl rfl ?_
  iterate 4 refine .normal (next := [13, 14]) rfl rfl ?_
  refine .normal (next := []) rfl rfl ?_
  iterate 3 refine .normal (next := []) rfl rfl ?_
  exact .nil []

set_option maxRecDepth 16000 in
private theorem publications_public : PublicFrame [19] publications [19] := by
  unfold publications
  iterate 3
    refine .normal (next := [13, 19]) rfl rfl ?_
    iterate 4 refine .normal (next := [14, 13, 19]) rfl rfl ?_
    refine .normal (next := [19]) rfl rfl ?_
  exact .nil _

private theorem unwind_public : PublicFrame [] unwind [] := by
  unfold unwind restoreCode
  refine .special (next := []) rfl rfl rfl ?_
  iterate 5 refine .normal (next := []) rfl rfl ?_
  exact .special (next := []) rfl rfl rfl (.terminal [])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem entry_public {base : Word} {a b : Invocation base} (same : SamePublic a b) :
    entryEvents a.cpu = entryEvents b.cpu := by
  obtain ⟨_, sa, _⟩ := capture_base a
  obtain ⟨_, sb, _⟩ := capture_base b
  obtain ⟨_, ia, _⟩ := initialize_accumulator a sa
  obtain ⟨_, ib, _⟩ := initialize_accumulator b sb
  have front : PublicRegisters [0, 1, 2] a.cpu b.cpu := by
    refine ⟨a.pc.trans b.pc.symm, same.stack, ?_⟩
    intro reg member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact same.output
    · exact same.scalar
    · exact same.source
  have pc : a.cpu.pc = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using a.pc
  obtain ⟨head, captured⟩ := paired_fragment capture_checked capture_public front pc
    a.loaded b.loaded sa.active.live sb.active.live (sa.pcAt.trans sb.pcAt.symm)
  have init := (paired_fragment infinity_checked infinity_public captured sa.pcAt sa.active.loaded
    sb.active.loaded ia.entry.active.live ib.entry.active.live
    (ia.entry.pcAt.trans ib.entry.pcAt.symm)).1
  exact congrArg₂ (· ++ ·) head init

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem SerialEffect.public_trace {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {left right : List InstructionObservation} {s t : Arm64.State}
    (runS : SerialEffect a left s) (runT : SerialEffect b right t) : left = right := by
  obtain ⟨as, loopS, seenS, doneS, storeS, retS, traceS⟩ := runS.traces.phases
  obtain ⟨bs, loopT, seenT, doneT, storeT, retT, traceT⟩ := runT.traces.phases
  have before := entry_public same
  have loop := seenS.public same seenT
  have publishInput : PublicRegisters [19] as bs := by
    refine ⟨doneS.pc.trans doneT.pc.symm, same.core doneS.active doneT.active, ?_⟩
    intro r member
    rw [List.mem_singleton.mp member]
    exact doneS.destination.trans (same.output.trans doneT.destination.symm)
  obtain ⟨published, state⟩ := paired_fragment publications_checked publications_public publishInput
    doneS.pc doneS.active.loaded doneT.active.loaded storeS.live storeT.live (storeS.pcAt.trans storeT.pcAt.symm)
  have result : (runDecoded unwind (runDecoded publications as)).pc =
      (runDecoded unwind (runDecoded publications bs)).pc := by
    rw [← retS, ← retT, runS.returned.pc, runT.returned.pc, same.continuation]
  have final := (paired_fragment unwind_checked unwind_public ⟨state.pc, state.stack, by simp⟩
    storeS.pcAt storeS.loaded storeT.loaded (retS ▸ runS.returned.live)
    (retT ▸ runT.returned.live) result).1
  rw [traceS, traceT, before, loop, published, final]

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun inv => scopeAt _ inv.cpu
  accesses := fun e => [observedAccessEvent e]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env tick state => env.accesses tick state trivial
  result := CallResult
  stepBound := fun _ => instructionCount
  scheduled := fun {base} inv env events out => LinkedSchedule (images base) env 0 inv.cpu events out
  costed := fun {base} inv env _ events out cost =>
    LinkedSchedule (images base) env 0 inv.cpu events out ∧ cost = events.length
  samePublic := SamePublic

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base inv env
    obtain ⟨events, serial, proof⟩ := execute_serial inv
    obtain ⟨out, schedule, result, _, accesses⟩ := proof.scheduled env 0
    refine ⟨out, events, schedule, proof.steps.le, result, ?_⟩
    intro e observed access member
    exact (List.mem_singleton.mp member).symm ▸ accesses e observed
  · intro base a b envA envB same _
    obtain ⟨eventsA, serialA, proofA⟩ := execute_serial a
    obtain ⟨eventsB, serialB, proofB⟩ := execute_serial b
    obtain ⟨outA, scheduleA, _⟩ := proofA.scheduled envA 0
    obtain ⟨outB, scheduleB, _⟩ := proofB.scheduled envB 0
    have eq := proofA.public_trace same proofB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduleA, rfl⟩, ⟨eq.symm ▸ scheduleB, rfl⟩⟩
  · intro base inv env profile events out cost ran
    exact ran.1

end Discv5.Imported.Secp256k1PointMul.ARM64

namespace ARM64.crypto_secp256k1_point_mul

def requirements := Discv5.Imported.Secp256k1PointMul.ARM64.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1PointMul.ARM64.baseline_equal

end ARM64.crypto_secp256k1_point_mul
