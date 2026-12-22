import ImportedProofs.Discv5ENRDecode.ARM64CheckFirst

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

open Crypto.Secp256k1.Verify (Stage pointSite)

theorem point_start (j : Stage) (s : State) :
    ReplayReady mark known ((pointEvents j s).map observationAccesses) := by
  apply keccakReadyNoReads
  intro e h
  rcases List.mem_append.mp h with args | jump
  · exact wrapperNoRead_events (ops := pointArgs j) (by cases j <;> decide +kernel) s e args
  · exact wrapperNoRead_events (ops := [transfer (pointSite j)]) (by cases j <;> decide +kernel) _ e jump

theorem point_return {j : Stage} (h : PointAccess b j s) :
    ((pointEntry j s).readReg64 .lr).toNat < b.toNat + 800 := by
  apply small (off := site (pointSite j) + 4) (by cases j <;> decide +kernel)
  rw [h.called.link,BitVec.ofNat_add,BitVec.add_assoc]

theorem multiply {j : Stage} {q : Crypto.Secp256k1.PointMul.Point} (z : Site b v)
    (h : PointAccess b j s) (kind : j ≠ .normalize)
    (c : Crypto.Secp256k1.PointMul.ARM64.Invocation (b + destination .multiply) (pointEntry j s))
    (input : Crypto.Secp256k1.PointAdd.ARM64.readPoint (pointEntry j s)
      (Crypto.Secp256k1.PointMul.ARM64.inputBuffer (pointEntry j s)).base =
      Crypto.Secp256k1.PointAdd.ARM64.residues q)
    (path : LinkedExecution (Crypto.Secp256k1.PointMul.ARM64.imageAt (b + destination .multiply))
      (pointEntry j s) es t) (ret : t.pc = (pointEntry j s).readReg64 .lr)
    (key : availableSpan mark known (s.sp + j.left) 96)
    (scalar : availableSpan mark known (s.sp + j.right) 32)
    (pool : availableSpan mark known (primePool b) 464) :
    ReplayReady mark known ((pointEvents j s ++ es).map observationAccesses) ∧
    availableSpan mark (after known (pointEvents j s ++ es)) (s.sp + j.dst) 96 := by
  obtain ⟨u,ev,run,done,_,transcript⟩ := c.execute q input
  have same := child_unique z (product_covers z.valid) (fun i => ⟨.product i,rfl⟩)
    (point_return h) path ret run done.pc
  subst ev
  have data : Discv5.ENRDecode.ARM64.PointMul.Input mark (after known (pointEvents j s))
      (b + destination .multiply) (pointEntry j s) := by
    constructor
    · have addr := (h.called.saved 0 (by decide)).trans h.setup.first
      rw [show (pointEntry j s).readReg64 .x0 = _ from addr]
      exact availableSpan_after key _
    · have addr := (h.called.saved 1 (by decide)).trans h.setup.second
      rw [show (pointEntry j s).readReg64 .x1 = _ from addr]
      exact availableSpan_after scalar _
    · rw [BitVec.add_assoc]
      exact availableSpan_after (fun i hi => pool i (by omega)) _
    · rw [BitVec.add_assoc]
      have coef := take_span pool 272 32 (by decide)
      rw [primePool,BitVec.add_assoc] at coef
      exact availableSpan_after coef _
  obtain ⟨r,out⟩ := Discv5.ENRDecode.ARM64.PointMul.run c (c.start q input).2 transcript data
  have loc : (pointEntry j s).readReg64 .x2 = s.sp + j.dst :=
    (h.called.saved 2 (by decide)).trans (h.setup.product kind)
  rw [loc] at out
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨point_start _ _,r⟩,out⟩

end Discv5.ENRDecode.ARM64.Check
