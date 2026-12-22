import ImportedProofs.Discv5ENRDecode.ARM64AffinePower

namespace Discv5.ENRDecode.ARM64.Affine

open Arm64
open Crypto.Secp256k1.PointAffine Crypto.Secp256k1.PointAffine.ARM64
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Curve (after take_span)

set_option maxHeartbeats 3800000
set_option maxRecDepth 18000

variable {b : BitVec 64} {s u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.ARM64.Linked (LinkedExecution)

private theorem join {a b c : List InstructionObservation} {p : BitVec 64}
    (first : ReplayReady mark known (a.map observationAccesses))
    (next : ReplayReady mark (after known a) (b.map observationAccesses))
    (last : ReplayReady mark (after known (a ++ b)) (c.map observationAccesses))
    (x : availableSpan mark (after (after known a) b) p 32)
    (y : availableSpan mark (after (after known a) b) (p + 32#64) 32) :
    ReplayReady mark known (((a ++ b) ++ c).map observationAccesses) ∧
    availableSpan mark (after known ((a ++ b) ++ c)) p 32 ∧
    availableSpan mark (after known ((a ++ b) ++ c)) (p + 32#64) 32 := by
  unfold after at *
  rw [List.map_append,replayWritten_append] at last
  simp only [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨⟨first,next⟩,last⟩,availableSpan_after x _,availableSpan_after y _⟩

theorem transcript_access (c : Invocation b s) (d : Data mark known b s)
    (child : Crypto.Secp256k1.ModPow.ARM64.Invocation (powerBase b))
    (cpu : child.cpu = powerView b (powerEntry s)) (through : ThroughPower b s u)
    (ctrl : ProductControls b u) (saved : FrameRegisters u (afterProducts u))
    (closing : ClosingReady b s (afterProducts u)) :
    let tr := transcript s u child.trace
    ReplayReady mark known (tr.map observationAccesses) ∧
    availableSpan mark (after known tr) (s.readReg64 .x1) 32 ∧
    availableSpan mark (after known tr) (s.readReg64 .x1 + 32#64) 32 := by
  obtain ⟨start,inv,one⟩ := through_access c d child cpu through
  obtain ⟨body,x,y⟩ := products_access through ctrl (availableSpan_after d.point _) inv one
    (availableSpan_after d.table _)
  let older := (entryEvents s ++ child.trace) ++ allProductEvents u
  have restored := restore_ready (es := older) c closing (saved.stack.trans through.sp)
    (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)) mark known
  exact join (a := entryEvents s ++ child.trace) (b := allProductEvents u)
    (c := decodedEvents leave (afterProducts u)) start body restored x y

theorem execute (c : Invocation b s) (d : Data mark known b s) :
    ∃ t es, LinkedExecution (imageAt b) s es t ∧ Result s t c.inputPoint ∧
      es.length ≤ 121067 ∧ ReplayReady mark known (es.map observationAccesses) ∧
      availableSpan mark (after known es) (outputBuffer s).base 32 ∧
      availableSpan mark (after known es) ((outputBuffer s).base + 32#64) 32 := by
  obtain ⟨u,child,path,out,through,ctrl,saved,cpu,_,close⟩ := c.execute
  exact ⟨_,_,path,out,transcript_bound _ _ child,
    transcript_access c d child cpu through ctrl saved close⟩

end Discv5.ENRDecode.ARM64.Affine
