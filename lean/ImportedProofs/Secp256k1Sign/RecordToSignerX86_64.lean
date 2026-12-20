import ImportedProofs.Secp256k1Sign.RecordMountedEntryX86_64
import ImportedProofs.Secp256k1Sign.RecordDigestAssetsX86_64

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

theorem Enclosed.reach {history trace} {au ab} {authority : Authority}
    (h : Enclosed aH g l base (statePtr i) (workPtr i) x sk i s t u xs ys)
    (data : StateInput (byteView i.mem) (statePtr i) x sk)
    (prefixRun : PayloadRun au ab l x sk i s trace history)
    (room : SignSpace (statePtr i) (workPtr i) 1992)
    (back : canonical (base + 187) = true) (link : canonical (base + 211) = true)
    (mid : canonical (base + 218) = true) (exit : canonical (base + 327) = true)
    (bounds : TextBounds (base + BitVec.ofInt 64 (targetOffset l .sign)))
    (images : DigestAssets authority (hashPC l base) sha keccak (workPtr i) sh kw i)
    (assets : Mounted authority (statePtr i) (workPtr i) (base + BitVec.ofInt 64 (targetOffset l .sign)) i)
    (held : Held scope (statePtr i) (workPtr i) (base + BitVec.ofInt 64 (targetOffset l .sign)))
    (save : ∀ q, savedAt i q → scope.protected q)
    (rights : ScopedAuthority scope authority) :
    ∃ v seen, HashRun authority l base (statePtr i) (workPtr i) sha keccak sh kw x u v seen ∧
    ∃ c, AtSigner l base (statePtr i) i x sk (byteView i.mem) v c scope ∧ c.authority = authority := by
  obtain ⟨pos,kept⟩ := h.digest_position prefixRun room
  have space := room.hash_space (pos.inside room)
  have grant := pos.entry room assets.grant images kept back
  obtain ⟨v,seen,hashed⟩ := h.digest (caller_slot room) space grant
  exact ⟨v,seen,hashed,h.mounted data prefixRun hashed room (caller_slot room) link mid exit bounds assets held save rights⟩

end Discv5.RecordBuild.X86_64
