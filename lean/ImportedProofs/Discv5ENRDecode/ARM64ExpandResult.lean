import ImportedProofs.Discv5ENRDecode.ARM64ExpandLoan

namespace Discv5.ENRDecode.ARM64.Expand

open Arm64
open Crypto.Baseline (Region)
open Crypto.Secp256k1 Crypto.Secp256k1.Decompress.ARM64
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Secp256k1.Decompress (matchesOutput)

structure SerialResult (s out : State) : Prop where
  running : out.status = .Running
  stackRestored : out.sp = s.sp
  continuation : out.pc = s.readReg64 .lr
  preserved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  outside : ∀ p, ¬ (stackBuffer s).Contains p → ¬ (outputBuffer s).Contains p →
    out.mem.cells p = s.mem.cells p
  result : agrees s (out.readReg64 .x0) out.mem

variable {s t u : State} {b : BitVec 64}

attribute [local irreducible] agrees

theorem serial_of_returned (h : Result b s u) (r : Returned s u t) :
    SerialResult s t := by
  refine ⟨r.live,r.stack,r.pc,r.saved,?_,?_⟩
  · rw [r.memory]
    exact h.unchanged
  · rw [r.memory,r.status]
    exact Crypto.Secp256k1.Decompress.ARM64.Result.value h

theorem serial_of_finished (h : Finished b s u) :
    SerialResult s (runDecoded leave u) :=
  serial_of_returned h.before h.after

theorem staged_input (s : State) : inputBytes (staged s) = inputBytes s := by
  change LiftX.bytesAt (eagerOn (paint s) s.mem) (inputBuffer s).base = _
  simp only [inputBytes,LiftX.bytesAt,AES128GHASH.RV64.octets,eagerOn_read8]

attribute [local irreducible] Crypto.Secp256k1.Decompress.reference inputBytes

def stagedReturn (s t : State) := t.setMem (eagerOn (paint s) t.mem)

theorem SerialResult.transfer (r : SerialResult (staged s) (stagedReturn s t))
    (h : Loan s) : SerialResult s t := by
  refine ⟨r.running,r.stackRestored,r.continuation,r.preserved,?_,?_⟩
  · intro p hs ho
    have eq := r.outside p hs ho
    change (eagerOn (paint s) t.mem).cells p = (eagerOn (paint s) s.mem).cells p at eq
    have clear : paint s p = false := markMutable_clear hs hs
    simpa only [eagerOn_cells (.inl clear)] using eq
  · have v := r.result
    unfold agrees at v ⊢
    rw [staged_input] at v
    cases eq : Crypto.Secp256k1.Decompress.reference (inputBytes s) with
    | none =>
      rw [eq] at v
      refine ⟨v.1,fun p hit => ?_⟩
      have eq := v.2 p hit
      change (eagerOn (paint s) t.mem).cells p = (eagerOn (paint s) s.mem).cells p at eq
      simpa only [eagerOn_cells (.inl (h.output_clear hit))] using eq
    | some bytes =>
      rw [eq] at v
      refine ⟨v.1,fun i => ?_⟩
      exact (eagerOn_read8 (paint s) t.mem _).symm.trans (v.2 i)

structure Access (s : State) (events : List InstructionObservation) (out : State) : Prop where
  ready : ReplayReady (paint s) (fun _ => False) (events.map observationAccesses)
  publish : out.readReg64 .x0 = 0 → ∀ i < 64,
    replayWritten (fun _ => False) (events.map observationAccesses)
      (s.readReg64 .x1 + BitVec.ofNat 64 i)

theorem recover (loan : Loan s) {events : List InstructionObservation}
    (path : LinkedExecution (imagesAt s.pc) (staged s) events u)
    (r : SerialResult (staged s) u) (h : Access s events u) :
    ∃ t, LinkedExecution (imagesAt s.pc) s events t ∧ SerialResult s t ∧
      (t.readReg64 .x0 = 0 → ∀ i < 64, t.mem.isLazyFree
        (s.readReg64 .x1 + BitVec.ofNat 64 i) = false) := by
  obtain ⟨t,run,eq,clean⟩ := replayCryptoPath path (paint s) s (fun _ => False)
    rfl (fun _ h => h.elim) h.ready
  subst u
  refine ⟨t,run,SerialResult.transfer r loan,fun ok i hi => clean _ (h.publish ok i hi)⟩

end Discv5.ENRDecode.ARM64.Expand
