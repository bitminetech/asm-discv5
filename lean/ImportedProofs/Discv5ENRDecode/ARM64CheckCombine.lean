import ImportedProofs.Discv5ENRDecode.ARM64CheckMultiply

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

theorem add {p q} (z : Site b v) (path : Combine.Path b s p q es t)
    (x : availableSpan mark known (s.sp + 192#64) 96)
    (y : availableSpan mark known (s.sp + 288#64) 96)
    (table : availableSpan mark known (primePool b) 464) :
    let events := pointEvents .combine s ++ es
    ReplayReady mark known (events.map observationAccesses) ∧
    availableSpan mark (after known events) (s.sp + 384#64) 96 := by
  have h := path.before.access
  obtain ⟨u,ev,run,done,_,transcript⟩ := Crypto.Secp256k1.PointAdd.ARM64.execute_invocation _
    path.before.invoke p q path.before.first path.before.second
  have same := child_unique z (fun i => product_covers z.valid (.add i))
    (fun i => ⟨.product (.add i),rfl⟩) (point_return h) path.child path.result.returns run done.returns
  subst ev
  let a := pointEntry .combine s
  have src : a.readReg64 .x0 = s.sp + 192#64 := (h.called.saved 0 (by decide)).trans h.setup.first
  have snd : a.readReg64 .x1 = s.sp + 288#64 := (h.called.saved 1 (by decide)).trans h.setup.second
  have dst : a.readReg64 .x2 = s.sp + 384#64 := (h.called.saved 2 (by decide)).trans (h.setup.product (by decide))
  have prime : Crypto.Secp256k1.PointMul.ARM64.addBase (b + destination .multiply) + 0xbe0#64 = primePool b := by
    change b + 1280#64 + 368#64 + 3040#64 = _
    rw [BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have coef : Crypto.Secp256k1.PointMul.ARM64.addBase (b + destination .multiply) + 0xcf0#64 =
      primePool b + BitVec.ofNat 64 272 := by
    rw [← prime,BitVec.add_assoc]
    rfl
  obtain ⟨ready,out⟩ := Discv5.ENRDecode.ARM64.PointAdd.run path.before.invoke transcript
    (mark := mark) (known := after known (pointEvents .combine s))
    (by rw [src]; exact availableSpan_after x _)
    (by rw [snd]; exact availableSpan_after y _)
    (by rw [coef]; exact availableSpan_after (take_span table 272 32 (by decide)) _)
    (by rw [prime]; exact availableSpan_after (fun i hi => table i (by omega)) _)
  rw [dst] at out
  dsimp only
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨point_start _ _,ready⟩,out⟩

theorem normalize {q} (z : Site b v) (path : Crypto.Secp256k1.Verify.ARM64.Affine.Path b s q es t)
    (point : availableSpan mark known (s.sp + 384#64) 96)
    (table : availableSpan mark known (primePool b) 464) :
    let events := pointEvents .normalize s ++ es
    ReplayReady mark known (events.map observationAccesses) ∧
    availableSpan mark (after known events) (s.sp + 480#64) 32 := by
  have h := path.before.access
  have src : (pointEntry .normalize s).readReg64 .x0 = s.sp + 384#64 :=
    (h.called.saved 0 (by decide)).trans h.setup.first
  have dst : (PointAffine.ARM64.outputBuffer (pointEntry .normalize s)).base = s.sp + 480#64 :=
    (h.called.saved 1 (by decide)).trans h.setup.second
  have data : Discv5.ENRDecode.ARM64.Affine.Data mark (after known (pointEvents .normalize s))
      (b + destination .affine) (pointEntry .normalize s) := by
    constructor
    · rw [src]
      exact availableSpan_after point _
    · rw [affine_table]
      exact availableSpan_after (take_span table 0 104 (by decide)) _
    · rw [affine_power]
      exact availableSpan_after (take_span table 336 32 (by decide)) _
  obtain ⟨u,ev,run,done,_,ready,x,_⟩ := Discv5.ENRDecode.ARM64.Affine.execute path.before.invoke data
  have same := child_unique z (affine_covers z.valid) (fun i => ⟨.inverse i,rfl⟩)
    (point_return h) path.child path.result.returns run done.returns
  subst ev
  rw [dst] at x
  dsimp only
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨point_start _ _,ready⟩,x⟩

end Discv5.ENRDecode.ARM64.Check
