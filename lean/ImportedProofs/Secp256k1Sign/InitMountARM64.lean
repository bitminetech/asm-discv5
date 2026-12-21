import ImportedProofs.Secp256k1Sign.InitSignPairARM64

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
    pointer is obtained separately from the three successful setters. -/
structure InitGrant (l : LinkLayout) (base : Address) where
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
  continuation : Discv5.Init.ARM64.Build.CallerText scope cpu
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

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (Input StateInput)
open Discv5.RecordBuild.ARM64 (statePtr InitGrant)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 42000
set_option maxHeartbeats 2800000

variable {f : Frame} {l : LinkLayout} {s : State} {c : Config} {d : Fn} {x : Input}

theorem BuildSite.ip (_h : BuildSite f s c d) (g : InitGrant l (f.target l .build))
    (entered : g.cpu = invoke l f .build s) : g.cpu.pc = f.target l .build := by
  rw [entered]
  rfl

theorem BuildSite.state (h : BuildSite f s c d) (input : x = c.record d) :
    StateInput (invoke l f .build s).mem (statePtr (invoke l f .build s)) x c.key := by
  have root : statePtr (invoke l f .build s) = f.stage := h.root
  rw [root,input]
  exact h.input

def BuildSite.mount (h : BuildSite f s c d) (g : InitGrant l (f.target l .build))
    (entered : g.cpu = invoke l f .build s) (input : x = c.record d) :
    Build.Call l (f.target l .build) x :=
  let data : StateInput g.cpu.mem (statePtr g.cpu) x c.key := by
    rw [entered]
    exact h.state input
  ⟨g.cpu,h.ip g entered,c.key,g.scope,g.authority,g.fpcr,g.aligned,g.back,g.text,g.loaded,g.executeText,
    g.readOnly,g.disjoint,g.continuation,
    ⟨⟨data,g.room,g.before,g.hash,g.sign,g.held,g.saved,
      g.rights,g.afterCall⟩,
      g.wrapper,g.helper,g.digest⟩⟩

end Discv5.Init.ARM64
