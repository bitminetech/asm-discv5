import ImportedProofs.Discv5ENRDecode.ARM64CheckCombine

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

theorem combine {a a' c c' : List InstructionObservation} {p : BitVec 64}
    (first : ReplayReady mark known (a.map observationAccesses))
    (second : ReplayReady mark (after known a) (a'.map observationAccesses))
    (third : ReplayReady mark (after (after known a) a') (c.map observationAccesses))
    (last : ReplayReady mark (after (after (after known a) a') c) (c'.map observationAccesses))
    (out : availableSpan mark (after (after (after (after known a) a') c) c') p 32) :
    ReplayReady mark known ((a ++ a' ++ c ++ c').map observationAccesses) ∧
    availableSpan mark (after known (a ++ a' ++ c ++ c')) p 32 := by
  unfold after
  simp only [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨⟨⟨first,second⟩,third⟩,last⟩,out⟩

structure Points (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) (b : BitVec 64) (s : State) : Prop where
  table : availableSpan mark known (primePool b) 464
  key : availableSpan mark known (s.sp + 0#64) 96
  generator : availableSpan mark known (s.sp + 96#64) 96
  first : availableSpan mark known (s.sp + 672#64) 32
  second : availableSpan mark known (s.sp + 704#64) 32

theorem points {j k q} (z : Site b v) (p : PointPath b s j k q es t) (d : Points mark known b s) :
    ReplayReady mark known (es.map observationAccesses) ∧
    availableSpan mark (after known es) (s.sp + 480#64) 32 ∧ t.sp = s.sp := by
  cases p with
  | @run a r c t f g h l one two plus last =>
    let e := pointEvents .generator s ++ f
    let e' := pointEvents .peer a ++ g
    let e'' := pointEvents .combine r ++ h
    have oneArgs := one.before.access
    have twoArgs := two.before.access
    have addArgs := plus.before.access
    have endArgs := last.before.access
    have sp1 : a.sp = s.sp := one.result.stack.trans (oneArgs.called.stack.trans oneArgs.setup.stack)
    have sp2 : r.sp = s.sp := two.result.stack.trans (twoArgs.called.stack.trans (twoArgs.setup.stack.trans sp1))
    have sp3 : c.sp = s.sp := plus.result.stack.trans (addArgs.called.stack.trans (addArgs.setup.stack.trans sp2))
    have sp4 : t.sp = s.sp := last.result.stack.trans (endArgs.called.stack.trans (endArgs.setup.stack.trans sp3))
    have first := (generator_inputs oneArgs.setup oneArgs.called one.before.cells one.before.scalar).2
    have second := (peer_inputs twoArgs.setup twoArgs.called two.before.cells two.before.scalar).2
    obtain ⟨r1,x⟩ := multiply z oneArgs (by decide) one.before.invoke first one.child one.result.pc
      d.generator d.first d.table
    obtain ⟨r2,y⟩ := multiply z twoArgs (by decide) two.before.invoke second two.child two.result.pc
      (mark := mark) (known := after known e)
      (by rw [sp1]; exact availableSpan_after d.key _)
      (by rw [sp1]; exact availableSpan_after d.second _) (availableSpan_after d.table _)
    rw [sp1] at y
    obtain ⟨r3,sum⟩ := add z plus (mark := mark) (known := after (after known e) e')
      (by rw [sp2]; exact availableSpan_after x _)
      (by rw [sp2]; exact y)
      (availableSpan_after (availableSpan_after d.table _) _)
    rw [sp2] at sum
    obtain ⟨r4,result⟩ := normalize z last (mark := mark)
      (known := after (after (after known e) e') e'')
      (by rw [sp3]; exact sum)
      (availableSpan_after (availableSpan_after (availableSpan_after d.table _) _) _)
    rw [sp3] at result
    obtain ⟨ready,out⟩ := combine r1 r2 r3 r4 result
    exact ⟨ready,out,sp4⟩

end Discv5.ENRDecode.ARM64.Check
