import ImportedProofs.Secp256k1Sign.WhoSignScopeARM64

namespace Discv5.IDSign.ARM64.Embedded
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Authority CallAccess BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.Hash.ARM64 (ScheduledPath)
open Crypto.Secp256k1.Sign.ARM64 (Interleaved instructionBudget)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
open Discv5.IDVerify.ARM64 (leave)

set_option maxHeartbeats 3800000
set_option maxRecDepth 32000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

structure Host (layout : LinkLayout) (s : State) (a : Authority) (scope : BorrowScope) : Prop where
  embed : Includes layout s scope
  entry : CallerEntry layout s
  digest : DigestLinked layout s
  signer : SignImages s (signAddress s.pc layout) a
  buffers : Buffers s
  permissions : ScopedPermissions scope s.mem
  apart : (output s).Disjoint (wrapperCode s)

variable {scope : BorrowScope} {layout : LinkLayout} {s : State} {a : Authority} {env : BorrowEnvironment scope (fun _ => True)}
  {tick : Nat} {c : Nested false .linux (signAddress s.pc layout)}
  {prior actual out : State} {before middle : List InstructionObservation}

structure Opened {scope : BorrowScope} (layout : LinkLayout) (s : State) (a : Authority) (fpcr : BitVec 32)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (before : List InstructionObservation)
    (prior actual : State) (c : Nested false .linux (signAddress s.pc layout)) : Prop where
  run : ScheduledPath (program s.pc layout) env tick s before actual
  bounded : before.length ≤ beforeBound
  serial : Discv5.IDVerify.ARM64.FetchedTrace (program s.pc layout) s before c.cpu
  safe : ∀ e ∈ before, CallAccess (prefixScope layout s) (observedAccessEvent e)
  hash : Hashed s prior
  call : Launch layout s.pc prior (inputs s) c
  loan : Loan c scope
  control : c.fpcr = fpcr
  authority : c.authority = a
  cpu : CPUProjection c.cpu = CPUProjection actual
  memory : SameCellsOn scope.protected c.cpu.mem actual.mem

theorem Host.enter (r : Host layout s a scope) (fpcr : BitVec 32)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ before prior actual c, Opened layout s a fpcr env tick before prior actual c := by
  obtain ⟨prior,⟨events,run,bounded,safe⟩,hash,dispatch,_⟩ := r.entry.until_signer r.digest
  have site := hash.site r.entry dispatch
  let c : Nested false .linux (signAddress s.pc layout) :=
    ⟨invoke layout prior,a,fpcr,site.invocation r.signer r.buffers⟩
  have call : Launch layout s.pc prior (inputs s) c := ⟨hash.pc,hash.prepared r.entry,rfl⟩
  have loan : Loan c scope :=
    ⟨fun p hp => r.embed.seen _ (site.protected_bytes p hp),r.permissions.transport site.permissions⟩
  have live := call.dispatches.live.trans hash.live
  obtain ⟨actual,path,cpu,mem⟩ := run.scheduled_for (wrapper_eval _ _) live (fun e hit => r.embed.access (prefix_access (safe e hit))) env tick s rfl (fun _ _ => rfl)
  exact ⟨events,prior,actual,c,path,bounded,run,safe,hash,call,loan,rfl,rfl,cpu,mem⟩

structure Run {scope : BorrowScope} (layout : LinkLayout) (s : State) (a : Authority) (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (before middle after : List InstructionObservation) (actual out final : State) : Prop where
  prefixRun : ScheduledPath (program s.pc layout) env tick s before actual
  signerRun : Interleaved false .linux (signAddress s.pc layout) a env
    (tick + before.length) actual middle out
  suffixRun : ScheduledPath (program s.pc layout) env (tick + before.length + middle.length) out after final
  bound : (before ++ middle ++ after).length ≤ beforeBound +
    instructionBudget false .linux (signAddress s.pc layout) + afterBound
  access : ∀ e ∈ before ++ middle ++ after, CallAccess scope (observedAccessEvent e)

end Discv5.IDSign.ARM64.Embedded
