import ImportedProofs.Secp256k1Sign.InitSignPairRISCV64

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
    pointer is obtained separately from the three successful setters. -/
structure InitGrant (l : LinkLayout) (layout : TranslatedMemory) (p : Placement) (x : Input) where
  cpu : CPU
  entered : RegisterMachine
  scope : BorrowScope
  authority : Authority
  loaded : ∀ i : Fin (bytes l).length,
    cpu.mem.read8 (linkedAddress l + BitVec.ofNat 64 i.val) = (bytes l)[i.val].toBitVec
  loans : NestedLoans layout p l cpu scope
  continuation : Discv5.Init.RISCV64.Build.CallerText scope cpu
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

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (Input StateInput)
open Discv5.RecordBuild.RISCV64 (statePtr InitGrant)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Copy.RISCV64 (Placement)

set_option maxRecDepth 42000
set_option maxHeartbeats 2800000

variable {f : Frame} {l : LinkLayout} {s : CPU} {c : Config} {d : Fn} {x : Input}
    {layout : TranslatedMemory} {p : Placement}

theorem build_address (l : LinkLayout) :
    linkedAddress l + relative l .build = RecordBuild.RISCV64.linkedAddress l := by
  cases l <;> rfl

theorem BuildSite.ip (_h : BuildSite f s c d) (base : f.base = linkedAddress l) :
    (invoke l f .build s).pc = RecordBuild.RISCV64.linkedAddress l := by
  change f.base + relative l .build = _
  rw [base,build_address]

theorem BuildSite.state (h : BuildSite f s c d) (input : x = c.record d) :
    StateInput (invoke l f .build s).mem (statePtr (invoke l f .build s)) x c.key := by
  have root : statePtr (invoke l f .build s) = f.stage := by
    rw [← h.root]
    simp (config := {decide := true}) [statePtr,invoke,entryState,CPU.put,CPU.reg]
  rw [root,input,invoke_memory]
  exact h.input

def BuildSite.mount (h : BuildSite f s c d) (g : InitGrant l layout p x)
    (entered : g.cpu = invoke l f .build s) (input : x = c.record d) :
    Build.Call l layout p x :=
  let data : StateInput g.cpu.mem (statePtr g.cpu) x c.key := by
    rw [entered]
    exact h.state input
  ⟨g.cpu,g.entered,c.key,g.scope,g.authority,g.loaded,
    ⟨data,g.before,g.boundary,g.images,g.mounted,g.text,g.off,g.rights⟩,
    g.loans,g.continuation,g.exclusive,g.disjoint⟩

end Discv5.Init.RISCV64
