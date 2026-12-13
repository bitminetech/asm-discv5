import ImportedProofs.Secp256k1PublicKey.RISCV64.UserPeers
import ImportedProofs.Secp256k1PublicKey.RISCV64.UserRejection

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrFromDigest (digestWords)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

theorem rejection_peer_execution {layout : TranslatedMemory} {ordinary : Addr → Prop} {base : Addr}
    {s : CPU} {m : RegisterMachine} (platform : PeerPlatform layout ordinary m s)
    (view : VirtualState layout m s) (ready : WrapperCertified base s rejectionOps)
    (textValid : (wrapperText base).Valid) (outside : ¬ (wrapperText base).Contains (s.reg 1))
    (entry : s.pc = base) (constants : (orderWordsAt (atCompare s)).value = order)
    (preserved : digestWords (Secp256k1PointDouble.RISCV64.savedMemory s) (s.reg 10) = digestWords s.mem (s.reg 10))
    (invalid : ¬ validScalar (digestWords s.mem (s.reg 10)).value) (link : (s.reg 1).toNat % 2 = 0)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = 145) :
    ∃ native out, WrapperPeerExecution layout ordinary m peers (wrapperTrace rejectionOps s) native ∧
      VirtualState layout native out ∧ Rejected s out ∧ SystemRegistersAgree m native ∧
      RAMFrame ordinary m native ∧ (∀ e ∈ wrapperTrace rejectionOps s, e.1 ≠ s.reg 1) := by
  have rights : SamePermission s s := fun _ => rfl
  have stable : SystemRegistersAgree m m := fun _ _ => rfl
  obtain ⟨native, ran, projected, system, frame, _⟩ := wrapper_peer_execution platform view ready
    stable rights (RAMFrame.refl _ _) peers (ticks.trans rejection_code.2.2.2.symm)
  rw [rejection_execution] at projected
  exact ⟨native, _, ran, projected, (rejected_effect (dispatch_effect entry constants preserved) invalid link).2,
    system, frame, ready.first_return textValid outside⟩

end Discv5.Imported.Secp256k1PublicKey.RISCV64
