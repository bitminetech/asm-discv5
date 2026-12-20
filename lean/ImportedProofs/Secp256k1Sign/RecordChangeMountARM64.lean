import ImportedProofs.Secp256k1Sign.RecordChangeBuildARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire

/-- Loader, permissions and stack for the nested signer. The data at the state
    pointer is obtained separately from the successful setter and increment. -/
structure ChangeGrant (l : LinkLayout) (base : Address) where
  cpu : State
  scope : BorrowScope
  authority : Authority
  fpcr : BitVec 32
  aligned : base.toNat % 4 = 0
  back : (cpu.readReg64 .lr).toNat % 4 = 0
  text : (⟨base,extent⟩ : Discv5.Baseline.Region).Valid
  loaded : ∀ i : Fin (bytes l).length,
    cpu.mem.read8 (base + BitVec.ofNat 64 i.val) = (bytes l)[i.val].toBitVec
  executeText : cpu.mem.canExec base extent = true
  readOnly : ∀ i < extent, ¬scope.exclusive (base + BitVec.ofNat 64 i)
  disjoint : ∀ q, scope.shared q → ¬scope.exclusive q
  continuation : CallerText scope cpu
  room : SignSpace (statePtr cpu) (workPtr cpu) 2032
  before : BeforeAssets l cpu
  hash : DigestAssets (target l cpu.pc .digest) (linkedDigest l base).copy (linkedDigest l base).sha (linkedDigest l base).keccak (workPtr cpu) (linkedDigest l base).words cpu
  sign : Mounted authority (statePtr cpu) (workPtr cpu) (target l cpu.pc .sign) cpu
  held : Held scope (statePtr cpu) (workPtr cpu) (target l cpu.pc .sign)
  saved : ∀ q, savedAt cpu q → scope.protected q
  rights : ScopedPermissions scope cpu.mem
  afterCall : AfterAssets l cpu.pc (statePtr cpu) (workPtr cpu) cpu.mem
  wrapper : LocalLoans cpu.pc (statePtr cpu) (workPtr cpu) scope
  helper : LeafLoans l cpu.pc (statePtr cpu) (workPtr cpu) scope
  digest : DigestText l cpu.pc (linkedDigest l base) scope

end Discv5.RecordBuild.ARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

variable {sk : Vector UInt8 32}

def mount (g : ChangeGrant l base) (ip : g.cpu.pc = base)
    (start : BuildStart x req sk before saved g.cpu.mem (statePtr g.cpu)) :
    NestedBuild l base (Change.next x req.writes) :=
  ⟨g.cpu,ip,sk,g.scope,g.authority,g.fpcr,g.aligned,g.back,g.text,g.loaded,g.executeText,
    g.readOnly,g.disjoint,g.continuation,
    ⟨⟨start.input,g.room,g.before,g.hash,g.sign,g.held,g.saved,
      g.rights,g.afterCall⟩,
      g.wrapper,g.helper,g.digest⟩⟩

theorem mount_journal (g : ChangeGrant l base) (ip : g.cpu.pc = base)
    (start : BuildStart x req sk before saved g.cpu.mem (statePtr g.cpu)) :
    Journal (req := req) (mount g ip start) before saved :=
  ⟨start.seq,start.backup,start.staged⟩

end Discv5.RecordChange.ARM64
