import ImportedProofs.Discv5ENRDecode.ARM64PointMulProbe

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

theorem cycle {n : Nat} (tr : CycleTranscript b s t es n) (d : Data mark known b s) :
    ReplayReady mark known (es.map observationAccesses) ∧ Data mark (after known es) b t := by
  obtain ⟨u,v,ed,ea,td,ta,pd,pa,rd,ra,dt,atc,rfl,rfl,rfl,rfl⟩ := tr.splitEvents
  have w := rd.kept_work tr.work pd
  have scalar := (tr.scalar.kept pd rd.registers (rd.frame tr.work).outside).1
  have work := ra.kept_work w pa
  have input := (scalar.kept pa ra.registers (ra.frame w).outside).1
  have stack := ra.registers.stack.trans rd.registers.stack
  have ptr := ra.registers.scalar.trans rd.registers.scalar
  let first := Child.double.events s ++ td
  let second := Child.add.events u ++ ta
  obtain ⟨ok,writes⟩ := twice tr.work tr.pc d dt
  have next := plus w rd.pc (d.later first rd.registers.stack rd.registers.scalar)
    (by rw [rd.registers.stack]; exact writes) atc
  have index := ra.registers.counter.trans (rd.registers.counter.trans tr.index)
  have side : availableSpan mark (after known (first ++ second)) (v.sp + 96#64) 96 := by
    unfold after
    rw [stack,List.map_append,replayWritten_append]
    exact availableSpan_after writes _
  obtain ⟨ready,sp,port⟩ := select_access work input ⟨n,tr.bound⟩ ra.pc index
    (d.later (first ++ second) stack ptr) side
  refine ⟨?_,d.later _ (sp.trans stack) (port.trans ptr)⟩
  rw [List.map_append,replayReady_append]
  refine ⟨?_,ready⟩
  rw [List.map_append,replayReady_append]
  exact ⟨ok,next⟩

theorem loop {n : Nat} (tr : LoopTranscript b n s t es) (d : Data mark known b s) :
    ReplayReady mark known (es.map observationAccesses) ∧ Data mark (after known es) b t := by
  induction tr generalizing known with
  | done => exact ⟨True.intro,d⟩
  | step round _ ih =>
    obtain ⟨r,start⟩ := cycle round d
    obtain ⟨tail,finish⟩ := ih start
    unfold after
    rw [List.map_append,replayReady_append,replayWritten_append]
    exact ⟨⟨r,tail⟩,finish⟩

end Discv5.ENRDecode.ARM64.PointMul
