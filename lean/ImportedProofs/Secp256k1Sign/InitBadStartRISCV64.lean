import ImportedProofs.Secp256k1Sign.InitBadPolicyRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

variable {u : CPU} {n : RegisterMachine}

def access (m : Mounted (invoke plan.link args .publicKey u))
    (view : VirtualState flat n (invoke plan.link args .publicKey u))
    (b : Board n) (r : Resident n) : KeyAccess plan.link args u where
  policy := policy
  key := {
    cpu := invoke plan.link args .publicKey u
    body := m.body
    aligned := by change keyBase.toNat % 2 = 0; decide +kernel
    fetch := fun i => m.execute i _ (Nat.le_refl _)
    outside := m.outside
    machine := n
    layout := flat
    ordinary := ordinary
    platform := (backing m.perm r).platform b fun _ h =>
      Nat.lt_trans h (by decide : 1048576 < total)
    view := view
    separate := m.separate
    grants := m.grants
    observed := fun q h => protect q h
    included := m.included
  }
  entered := rfl
  env := {
    peer := fun _ => none
    event := fun _ _ => ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩
    permitted := fun _ _ => ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩
  }

theorem start_access : StartAccess plan cpu := by
  refine ⟨stage_loan,?_⟩
  intro v tr run
  exact ⟨access (mounted run) (virtualState _) (machine_board _ _) (resident _)⟩

end Discv5.Init.RISCV64.Example
