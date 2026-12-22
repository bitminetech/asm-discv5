import ImportedProofs.Discv5ENRDecode.ARM64CheckReads

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.Supplier.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

structure SourceData (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (b : BitVec 64) (d : Verify.Request) (s : State) : Prop where
  table : availableSpan mark known (primePool b) 464
  signature : availableSpan mark known d.sig 64
  digest : availableSpan mark known d.hash 32
  key : availableSpan mark known (s.sp + 0#64) 96

structure Trail (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (b : BitVec 64) (d : Verify.Request) (s : State) (slots : List Nat) (t : State)
    (es : List InstructionObservation) (budget : Nat) : Prop where
  walk : Walk b s es t budget
  ready : ReplayReady mark known (es.map observationAccesses)
  data : SourceData mark (after known es) b d t
  written : ∀ n ∈ slots, availableSpan mark (after known es) (t.sp + BitVec.ofNat 64 n) 32

variable {d : Verify.Request} {ev : List InstructionObservation} {slots : List Nat} {m n : Nat}

theorem SourceData.keep (h : SourceData mark known b d s) (p : Walk b s ev t n) :
    SourceData mark (after known ev) b d t :=
  ⟨availableSpan_after h.table _,availableSpan_after h.signature _,availableSpan_after h.digest _,
    by rw [p.stack]; exact availableSpan_after h.key _⟩

theorem SourceData.pool {q k pos} (h : SourceData mark known b d s) (p : Scan b d q k pos s) :
    availableSpan mark known (s.readReg64 .x26) 32 := by
  have part := take_span h.table 104 32 (by decide)
  rw [primePool,BitVec.add_assoc] at part
  rw [p.pool]
  exact part

theorem Trail.keep (h : Trail mark known b d s slots t es m) (p : Walk b t ev u n)
    (r : ReplayReady mark (after known es) (ev.map observationAccesses)) :
    Trail mark known b d s slots u (es ++ ev) (m+n) := by
  refine ⟨h.walk.join p,?_,?_,?_⟩
  · rw [List.map_append,replayReady_append]; exact ⟨h.ready,r⟩
  · unfold after
    rw [List.map_append,replayWritten_append]
    exact h.data.keep p
  · intro i hi
    unfold after
    rw [p.stack,List.map_append,replayWritten_append]
    exact availableSpan_after (h.written i hi) _

theorem Trail.push (h : Trail mark known b d s slots t es m) (i : Nat) (p : Walk b t ev u n)
    (r : ReplayReady mark (after known es) (ev.map observationAccesses))
    (w : availableSpan mark (after (after known es) ev) (t.sp + BitVec.ofNat 64 i) 32) :
    Trail mark known b d s (i :: slots) u (es ++ ev) (m+n) := by
  have g := h.keep p r
  refine ⟨g.walk,g.ready,g.data,?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with eq | mem
  · subst j
    unfold after
    rw [p.stack,List.map_append,replayWritten_append]
    exact w
  · exact g.written j mem

theorem Trail.bound (h : Trail mark known b d s slots t es m) (le : m ≤ n) :
    Trail mark known b d s slots t es n := { h with walk := h.walk.bound le }

end Discv5.ENRDecode.ARM64.Check
