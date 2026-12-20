import ImportedProofs.Secp256k1Sign.RecordToSignerARM64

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

theorem Enclosed.public {i' s' t' u' xs' ys'}
    (one : Enclosed l base state work x sk i s t u xs ys)
    (two : Enclosed l base state work x sk' i' s' t' u' xs' ys') :
    xs = xs' ∧ ys = ys' :=
  ⟨one.header.public two.header, one.body.public two.body⟩

theorem Enclosed.hash_public {i' s' t' u' xs' ys' v' seen'}
    (one : Enclosed l base state work x sk i s t u xs ys)
    (two : Enclosed l base state work x sk' i' s' t' u' xs' ys')
    (left : HashRun l base state work copy sha keccak calls x u v seen)
    (right : HashRun l base state work copy sha keccak calls x u' v' seen') :
    xs = xs' ∧ ys = ys' ∧ seen = seen' :=
  ⟨(one.public two).1, (one.public two).2, left.public right⟩

end Discv5.RecordBuild.ARM64
