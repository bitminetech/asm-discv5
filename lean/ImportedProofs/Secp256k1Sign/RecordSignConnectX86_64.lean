import ImportedProofs.Secp256k1Sign.RecordSignNativeX86_64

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

theorem Enclosed.to_signer {authority : Authority}
    (h : Enclosed aH g l base state (workPtr i) x sk i s t u xs ys)
    (data : StateInput (byteView i.mem) state x sk) (prior : Saved i s)
    (hashed : HashRun a l base state (workPtr i) sha keccak sh kw x u v seen)
    (room : SignSpace state (workPtr i) 1992)
    (slot : ReturnSpace state (workPtr i) (workPtr i)) (link : canonical (base + 211) = true)
    (mid : canonical (base + 218) = true) (exit : canonical (base + 327) = true)
    (bounds : TextBounds (base + BitVec.ofInt 64 (targetOffset l .sign)))
    (grants : SignGrant authority state (workPtr i) (base + BitVec.ofInt 64 (targetOffset l .sign)) (signCall l base v))
    (images : SignImages authority (base + BitVec.ofInt 64 (targetOffset l .sign)) (signCall l base v))
    (held : Held scope state (workPtr i) (base + BitVec.ofInt 64 (targetOffset l .sign)))
    (save : ∀ q, savedAt i q → scope.protected q)
    (rights : ScopedAuthority scope authority) :
    ∃ c, AtSigner l base state i x sk (byteView i.mem) v c scope ∧ c.authority = authority := by
  obtain ⟨c,issue,loan,facts⟩ := hashed.launch data h.kept room slot link bounds grants images held rights
  exact ⟨c,⟨issue,loan,held,room,save,h.saved_hash prior hashed,hashed.live,hashed.stack,mid,exit⟩,facts⟩

end Discv5.RecordBuild.X86_64
