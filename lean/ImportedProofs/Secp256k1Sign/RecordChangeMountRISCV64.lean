import ImportedProofs.Secp256k1Sign.RecordChangeBuildRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (linkedText)
open Discv5.IDSign.RISCV64 (Nested SignText)
attribute [local irreducible] reference signature wire

/-- Loader, permissions and stack for the nested signer. The data at the state
    pointer is obtained separately from the successful setter and increment. -/
structure ChangeGrant (l : LinkLayout) (layout : TranslatedMemory) (p : Placement) (x : Input) where
  cpu : CPU
  entered : RegisterMachine
  scope : BorrowScope
  authority : Authority
  loaded : ∀ i : Fin (bytes l).length,
    cpu.mem.read8 (linkedAddress l + BitVec.ofNat 64 i.val) = (bytes l)[i.val].toBitVec
  loans : NestedLoans layout p l cpu scope
  continuation : CallerText scope cpu
  exclusive : ∀ i < 2096, scope.exclusive (statePtr cpu + BitVec.ofNat 64 i)
  disjoint : ∀ q, scope.shared q → ¬scope.exclusive q
  before : BeforeAssets layout p l cpu entered
  boundary : SignBoundary layout p l (statePtr cpu) cpu entered (idle scope)
  images : DigestAssets layout p l (workPtr cpu) x cpu entered authority
  mounted : Mounted (statePtr cpu) (workPtr cpu) (linkedAddress l + relative l .sign) cpu
  text : SignText (linkedAddress l + relative l .sign) cpu
  off : ∀ q, linkedText (linkedAddress l + relative l .sign) q → ¬storage (workPtr cpu) 2224 0 q
  rights : ScopedPermissions scope cpu.mem

end Discv5.RecordBuild.RISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

variable {sk : Vector UInt8 32}

def mount (g : ChangeGrant l layout p (Change.next x req.writes))
    (start : BuildStart x req sk before saved g.cpu.mem (statePtr g.cpu)) :
    NestedBuild l layout p (Change.next x req.writes) :=
  ⟨g.cpu,g.entered,sk,g.scope,g.authority,g.loaded,
    ⟨start.input,g.before,g.boundary,g.images,g.mounted,g.text,g.off,g.rights⟩,
    g.loans,g.continuation,g.exclusive,g.disjoint⟩

theorem mount_journal (g : ChangeGrant l layout p (Change.next x req.writes))
    (start : BuildStart x req sk before saved g.cpu.mem (statePtr g.cpu)) :
    Journal (req := req) (mount g start) before saved :=
  ⟨start.seq,start.backup,start.staged⟩

end Discv5.RecordChange.RISCV64
