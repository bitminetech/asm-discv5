import ImportedProofs.Secp256k1Sign.RecordChangeBuildX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire

/-- Loader, permissions and stack for the nested signer. The data at the state
    pointer is obtained separately from the successful setter and increment. -/
structure ChangeGrant (l : LinkLayout) (base : Address) where
  cpu : Cpu
  scope : BorrowScope
  authority : Authority
  text : (⟨base,extent⟩ : Discv5.Baseline.Region).Valid
  loaded : ∀ i : Fin (bytes l).length,
    (byteView cpu.mem).read8 (base + BitVec.ofNat 64 i.val) = (bytes l)[i.val].toBitVec
  executeText : ∀ j < extent, canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  readOnly : ∀ i < extent, ¬scope.exclusive (base + BitVec.ofNat 64 i)
  disjoint : ∀ q, scope.shared q → ¬scope.exclusive q
  continuation : CallerText scope cpu
  room : SignSpace (statePtr cpu) (workPtr cpu) 1992
  before : BeforeAssets authority l cpu
  hash : DigestAssets authority (hashPC l cpu.rip) (linkedDigest l base).sha (linkedDigest l base).keccak (workPtr cpu) (linkedDigest l base).sh (linkedDigest l base).kw cpu
  sign : Mounted authority (statePtr cpu) (workPtr cpu) (childPC l cpu.rip .sign) cpu
  held : Held scope (statePtr cpu) (workPtr cpu) (childPC l cpu.rip .sign)
  saved : ∀ q, savedAt cpu q → scope.protected q
  rights : ScopedAuthority scope authority
  afterCall : AfterAssets authority l cpu.rip (statePtr cpu) (workPtr cpu) cpu.mem
  backHash : canonical (cpu.rip + 187) = true
  backSign : canonical (cpu.rip + 211) = true
  mid : canonical (cpu.rip + 218) = true
  bounds : TextBounds (childPC l cpu.rip .sign)
  wrapper : LocalLoans cpu.rip (statePtr cpu) (workPtr cpu) scope

end Discv5.RecordBuild.X86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

variable {sk : Vector UInt8 32}

def mount (g : ChangeGrant l base) (ip : g.cpu.rip = base)
    (start : BuildStart x req sk before saved (byteView g.cpu.mem) (statePtr g.cpu)) :
    NestedBuild l base (Change.next x req.writes) :=
  ⟨g.cpu,ip,sk,g.scope,g.authority,g.text,g.loaded,g.executeText,
    g.readOnly,g.disjoint,g.continuation,
    ⟨⟨start.input,g.room,g.before,g.hash,g.sign,g.held,g.saved,
      g.rights,g.afterCall,g.backHash,g.backSign,g.mid,g.bounds⟩,
      g.wrapper⟩⟩

theorem mount_journal (g : ChangeGrant l base) (ip : g.cpu.rip = base)
    (start : BuildStart x req sk before saved (byteView g.cpu.mem) (statePtr g.cpu)) :
    Journal (req := req) (mount g ip start) before saved :=
  ⟨start.seq,start.backup,start.staged⟩

end Discv5.RecordChange.X86_64
