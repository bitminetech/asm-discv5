import ImportedProofs.Secp256k1Sign.RecordFootprintX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


theorem Execution.frame {l link a i x sk scope} {env : Environment scope}
    {tick out trace fields more}
    (h : Execution l link a i x sk env tick out trace fields more)
    (room : SignSpace (statePtr i) (workPtr i) 1992)
    (q : Address) (held : scope.protected q) (away : ¬footprint (statePtr i) (workPtr i) q) :
    (byteView (execute leave out).mem).cells q = (byteView i.mem).cells q := by
  have stack : ¬storage (workPtr i) 1992 56 q := fun hit => away (.inl hit)
  have off := fun hit => away (record_footprint room q hit)
  rw [h.exit_path.abi.memory]
  cases h with
  | decline _ first _ => exact (first.storage room).outside q stack
  | signed front sign resume _ writes _ =>
    have issued := front.signer.issued
    have pos : SignPosition (statePtr i) (workPtr i) _ :=
      ⟨issued.key,issued.hash,issued.dst,issued.stack⟩
    have kept := sign.2.2.1 q held (fun hit => stack (pos.writes room _ q hit))
    have ram := (status_branch resume.resume.back resume.live resume.small front.signer.mid front.signer.exit).2.2.1
    rw [writes.outside q off,afterSign,ram,kept]
    exact front.retained.outside q stack

end Discv5.RecordBuild.X86_64
