import ImportedProofs.Secp256k1Sign.RecordSignNativeARM64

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

theorem Enclosed.to_signer {authority : Authority}
    (h : Enclosed l base state (workPtr i) x sk i s t u xs ys)
    (data : StateInput i.mem state x sk) (prior : Saved i s)
    (hashed : HashRun l base state (workPtr i) copy sha keccak calls x u v seen)
    (room : SignSpace state (workPtr i) 2032)
    (grants : SignGrant state (workPtr i) (target l base .sign) (signCall l v))
    (images : SignImages authority (target l base .sign) (signCall l v))
    (held : Held scope state (workPtr i) (target l base .sign))
    (save : ∀ q, savedAt i q → scope.protected q)
    (rights : ScopedPermissions scope (signCall l v).mem) (fpcr : BitVec 32) :
    ∃ c, AtSigner l base state i x sk i.mem v c scope ∧ c.fpcr = fpcr ∧ c.authority = authority := by
  obtain ⟨c,issue,loan,facts⟩ := hashed.launch data h.kept room grants images held rights fpcr
  exact ⟨c,⟨issue,loan,held,room,save,h.saved_hash prior hashed,hashed.pc⟩,facts⟩

end Discv5.RecordBuild.ARM64
