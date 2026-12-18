import ImportedProofs.Secp256k1ECDH.ARM64.WriteOutput

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Secp256k1PublicKey.ARM64 (Published)

theorem ReadyToPublish.restore {s u t w : State} {i events} (ready : ReadyToPublish s u t i)
    (h : Entry s) (trace : AcceptedTrace s u t events) (done : Published t w) :
    ExitAccess w ∧ ∀ j : Fin 12, w.mem.read64
      (w.sp + 288#64 + BitVec.ofNat 64 (8 * j.val)) = s.readReg64 (savedRegister j.val) := by
  obtain ⟨_, _, _, _, validation, _⟩ := trace
  apply h.restoreSpills (done.sp.trans ready.sp)
  intro p hit
  have away := fun out => h.stackOutput p ⟨h.spillInside p hit, out⟩
  rw [done.memory, published_frame h ready.dest p away, ready.saved p hit]
  exact validation.frame p (h.liftAvoidsSaved p hit)

end Discv5.Imported.Secp256k1ECDH.ARM64
