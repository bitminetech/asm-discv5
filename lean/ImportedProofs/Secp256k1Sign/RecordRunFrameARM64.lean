import ImportedProofs.Secp256k1Sign.RecordFootprintARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


theorem Execution.frame {l link a fpcr i x sk scope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick out trace fields more}
    (h : Execution l link a fpcr i x sk env tick out trace fields more)
    (room : SignSpace (statePtr i) (workPtr i) 2032)
    (q : Address) (held : scope.protected q) (away : ¬footprint (statePtr i) (workPtr i) q) :
    (runDecoded leave out).mem.cells q = i.mem.cells q := by
  have stack : ¬storage (workPtr i) 2032 96 q := fun hit => away (.inl hit)
  have off := fun hit => away (record_footprint room q hit)
  rw [(exit_effect out h.exit_path.access).memory]
  cases h with
  | decline _ first _ => exact (first.storage room).outside q stack
  | signed front _ _ sign resume _ writes _ =>
    have issued := front.signer.issued
    have pos : SignPosition (statePtr i) (workPtr i) _ :=
      ⟨issued.key,issued.hash,issued.dst,issued.stack⟩
    have kept := sign.2.2.1 q held (fun hit => stack (pos.writes room _ q hit))
    have ram := (status_branch resume.resume.back).2.1
    rw [writes.outside q off,afterSign,ram,kept]
    exact front.retained.outside q stack

end Discv5.RecordBuild.ARM64
