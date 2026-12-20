import ImportedProofs.Secp256k1Sign.RecordToSignerX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open Discv5.IDSign.X86_64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open X86
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20.X86_64 (execute)
variable {s t : Cpu} {a : Crypto.Baseline.Authority} {sha keccak : Address} {sh kw : UInt32} {seen : List Event}
    {fast os} {c d : Nested fast os (base + BitVec.ofInt 64 (targetOffset l .sign))}

open Discv5.Copy.X86_64 (Observation Grants)
variable {i u v : Cpu} {xs : List RLPHeader.X86_64.Access} {ys : List Observation}
    {aH : RLPHeader.X86_64.Authority} {g : Grants}

open Discv5.Hash.X86_64 (writableStack)

open Crypto.Baseline (BorrowScope Authority Region)
open Crypto.HMACSHA256 (stackRegion regionSlice_inside regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Secp256k1.Sign.X86_64 (borrowScope linkedText returnSlot)
open Discv5.IDSign.X86_64 (Loan TextBounds)


variable {scope : BorrowScope}

open Discv5.Hash.X86_64 (allEvents)

theorem Enclosed.public {aH' g' i' s' t' u' xs' ys'}
    (one : Enclosed aH g l base state work x sk i s t u xs ys)
    (two : Enclosed aH' g' l base state work x sk' i' s' t' u' xs' ys') :
    xs = xs' ∧ ys = ys' :=
  ⟨one.header.public two.header, one.body.public two.body⟩

theorem Enclosed.hash_public {aH' g' a' i' s' t' u' xs' ys' v' seen'}
    (one : Enclosed aH g l base state work x sk i s t u xs ys)
    (two : Enclosed aH' g' l base state work x sk' i' s' t' u' xs' ys')
    (left : HashRun a l base state work sha keccak sh kw x u v seen)
    (right : HashRun a' l base state work sha keccak sh kw x u' v' seen') :
    xs = xs' ∧ ys = ys' ∧ allEvents (hashPC l base) sha keccak (digestCall l base u) (content x).length seen =
      allEvents (hashPC l base) sha keccak (digestCall l base u') (content x).length seen' :=
  ⟨(one.public two).1, (one.public two).2, left.public right⟩

end Discv5.RecordBuild.X86_64
