import ImportedProofs.Secp256k1Sign.RecordPairARM64
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Discv5.RecordBuild.ARM64
open Arm64 (State Memory)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Authority BorrowScope Address)
open Crypto.Secp256k1.Sign.ARM64
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.IDSign.ARM64 (Nested Loan Scheduled PublicAddresses)
set_option maxRecDepth 42000
set_option maxHeartbeats 4200000
attribute [local irreducible] expected Crypto.Secp256k1.Sign.reference decodedEvents runDecoded

variable {fast os base a fpcr d e z} {s t u : State}

theorem return_reads {Image : Type} {imageAt : Image → Arm64.Program} {events}
    (run : LinkedExecution imageAt s events t)
    (p : Address) (read : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
  induction run with
  | nil => exact read
  | @step s t i routine seen allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep form => exact Crypto.Poly1305.ARM64.local_keeps_read i form s p 1 read
    | call => exact read
    | pure effects => rwa [effects.keepsMemory]

def OutputRights (s t : State) : Prop :=
  ∀ j < 64, let p := s.readReg64 .x2 + BitVec.ofNat 64 j
    t.mem.perm p = s.mem.perm p ∧ (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)

theorem output_rights {events} (cert : AcceptedResult fast os base a s u t d e z)
    (suffix : LinkedExecution (program os base) u events t) : OutputRights s t := by
  intro j fit
  let p := s.readReg64 .x2 + BitVec.ofNat 64 j
  have eq : u.mem.cells p = s.mem.cells p := cert.previous j fit
  have same : CellsOnRange u.mem s.mem p 1 := by
    intro k hk
    rw [show k = 0 by omega,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
    exact eq
  refine ⟨(cert.delivered.perm p).trans ?_,fun read => return_reads suffix p
    ((canRead_cells_eq _ _ p 1 same).trans read)⟩
  change u.mem.perm p = s.mem.perm p
  unfold Memory.perm
  rw [eq]

end Discv5.RecordBuild.ARM64
