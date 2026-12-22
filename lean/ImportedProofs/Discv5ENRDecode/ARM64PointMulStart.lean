import ImportedProofs.Discv5ENRDecode.ARM64PointMulEntryAccess

namespace Discv5.ENRDecode.ARM64.PointMul

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointMul Crypto.Secp256k1.PointMul.ARM64
open Curve (after take_span)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

variable {b : BitVec 64} {s t u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents)

structure Input (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) (b : BitVec 64) (s : State) : Prop where
  point : availableSpan mark known (s.readReg64 .x0) 96
  scalar : availableSpan mark known (s.readReg64 .x1) 32
  table : availableSpan mark known (b + 0xd50#64) 72
  coef : availableSpan mark known (b + 0xe60#64) 32

theorem start_access (c : Invocation b s) {p : Point} (started : Started b s (enteredLoop s) p)
    (d : Input mark known b s) :
    ReplayReady mark known ((entryEvents s).map observationAccesses) ∧
    Data mark (after known (entryEvents s)) b (enteredLoop s) ∧
    ∀ e ∈ frameEnterEvents s.pc s.sp 96#64, e ∈ entryEvents s := by
  obtain ⟨run,opened⟩ := c.opening
  have copied : InputCopied (openFrame s) (copiedState s) := read_input _ (c.input_frame opened run)
  let a := decodedEvents (callerEnter 288 ++ setup) s
  let l := decodedEvents copyBase (openFrame s)
  have pre : ReplayReady mark known (a.map observationAccesses) ∧
      ∀ e ∈ frameEnterEvents s.pc s.sp 96#64, e ∈ a :=
    pointFrameEntryReady (setup := [Crypto.Poly1305.ARM64.subImm .sp .sp 288] ++ setup)
      c.aligned (aligned_saves c.aligned) c.writes_saved (by decide +kernel) mark known
  have stable : StablePointCopyRegister .x0 := .inr ⟨0,rfl,rfl⟩
  obtain ⟨load,w⟩ := pointCopy96Ready (openFrame s) .sp .x0 192 0 (.inl rfl) stable
    (by decide) (by decide) mark (after known a)
    (by rw [opened.input]; simpa using availableSpan_after d.point (a.map observationAccesses))
  have init : availableSpan mark (after known (a ++ l)) ((copiedState s).readReg64 .x28 + 40#64) 32 := by
    rw [copied.modulus,opened.table]
    exact availableSpan_after (take_span d.table 40 32 (by decide)) _
  obtain ⟨seedReady,acc⟩ := initializePointReady _ _ _ init
  have same : (enteredLoop s).sp = (copiedState s).sp := started.stack.trans (copied.stack.trans opened.stack).symm
  refine ⟨?_,⟨?_,?_,?_,availableSpan_after d.table _,availableSpan_after d.coef _⟩,
    fun e h => List.mem_append_left _ (List.mem_append_left _ (pre.2 e h))⟩
  · rw [entryEvents,List.map_append,replayReady_append]
    refine ⟨?_,seedReady⟩
    rw [List.map_append,replayReady_append]
    exact ⟨pre.1,load⟩
  · rw [same,copied.stack]
    unfold after
    simp only [entryEvents,List.map_append,replayWritten_append]
    exact availableSpan_after (fun i hi _ => w i hi) _
  · rw [same]
    unfold after
    rw [entryEvents,List.map_append,replayWritten_append]
    exact acc
  · rw [started.scalar]
    exact availableSpan_after d.scalar _

end Discv5.ENRDecode.ARM64.PointMul
