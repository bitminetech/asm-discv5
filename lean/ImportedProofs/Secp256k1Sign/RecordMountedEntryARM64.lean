import ImportedProofs.Secp256k1Sign.RecordHashStorageARM64
import ImportedProofs.Secp256k1Sign.RecordStartStorageARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Discv5.IDSign.ARM64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64 (CallWords CallTrace)
variable {s t : State} {copy sha keccak : Address} {calls : CallWords} {seen : CallTrace}
    {fast os} {c d : Nested fast os (target l base .sign)}

open Discv5.Copy.ARM64 (Observation)
variable {i u v : State} {xs : List RLPHeader.ARM64.Access} {ys : List Observation}

open Discv5.Hash.ARM64 (stackOwned digestAddress digestRegion)

open Crypto.Baseline (BorrowScope Authority Region)
open Crypto.HMACSHA256 (stackRegion regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.ARM64 (borrowScope linkedText)
open Discv5.IDSign.ARM64 (Loan)


variable {scope : BorrowScope}

theorem Enclosed.mounted {history trace} {authority : Authority}
    (h : Enclosed l base (statePtr i) (workPtr i) x sk i s t u xs ys)
    (data : StateInput i.mem (statePtr i) x sk)
    (prefixRun : PayloadRun l x sk i s trace history)
    (hashed : HashRun l base (statePtr i) (workPtr i) copy sha keccak calls x u v seen)
    (room : SignSpace (statePtr i) (workPtr i) 2032)
    (assets : Mounted authority (statePtr i) (workPtr i) (target l base .sign) i)
    (held : Held scope (statePtr i) (workPtr i) (target l base .sign))
    (save : ∀ q, savedAt i q → scope.protected q)
    (rights : ScopedPermissions scope i.mem) (fpcr : BitVec 32) :
    ∃ c, AtSigner l base (statePtr i) i x sk i.mem v c scope ∧ c.fpcr = fpcr ∧ c.authority = authority := by
  have kept := (prefixRun.storage room).trans (h.sign_storage hashed room)
  have pos := hashed.sign_position.1
  exact h.to_signer data prefixRun.outcome.2.1 hashed room (assets.grants kept)
    (assets.images pos room kept) held save (rights.transport kept.perm) fpcr

end Discv5.RecordBuild.ARM64
