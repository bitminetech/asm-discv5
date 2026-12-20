import ImportedProofs.Secp256k1Sign.RecordChangeSettlePairARM64
import ImportedProofs.Secp256k1Sign.RecordChangeDeniedARM64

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

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.ARM64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop}

open Discv5.Copy.ARM64 (Observation)
open Discv5.EmitRecord.ARM64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)

structure Provision (l : LinkLayout) (base : Address) (s : State)
    (live keep : Address → Prop) (buffer : Address) (actual capacity used : Nat) where
  span : covers live buffer capacity
  backup : Address → Prop
  stack : Address → Prop
  fullLoan : StackLoan s backup
  partLoan : StackLoan s stack
  saved : covers backup buffer capacity
  prior : ∀ j < 24 + used, j < 16 ∨ 24 ≤ j → stack (buffer + BitVec.ofNat 64 j)
  sub : ∀ q, backup q → keep q
  assets : OutputAssets s live keep stack buffer actual capacity used
  scope : BorrowScope
  build : BuildAssets l base s live keep scope
  copy : covers live (copyPC s) 48
  exit : covers live (s.pc + 184) 4
  regions : ∀ u, BuildSite s u live → ∀ q, assets.access q → scope.protected q ∧
    ∀ signer : State, SignPosition (statePtr u) (workPtr u) signer →
      ¬(Crypto.Secp256k1.Sign.ARM64.borrowScope false .linux (target l u.pc .sign) signer).exclusive q
  sequence : ∀ u, BuildSite s u live →
    covers (fun q => scope.protected q ∧ ¬footprint (statePtr u) (workPtr u) q) (rootPtr s + 104) 8
  table : ∀ u, BuildSite s u live →
    covers (fun q => scope.protected q ∧ ¬footprint (statePtr u) (workPtr u) q) (rootPtr s + 496) 1544
  installed : Installed s.pc s
  text : covers live s.pc bytes.length

theorem Provision.resources {snapshot}
    (p : Provision l base s live keep buffer actual capacity used)
    (op : Opening s x req sk live)
    (fallback : Recovery.Fallback s live keep)
    (save : Saved s t snapshot) (val : key.val = ofBytesBE sk.toList)
    (ready : PreparedCall s t w x req sk live keep) :
    ∃ a : NestedBuild l base (Change.next x req.writes), a.key = sk ∧ a.scope = p.scope ∧
      AtBuild s t w x req a live keep ∧
      ∃ r : ReturnResources s t x req a key live keep buffer actual capacity used,
        r.snapshot = snapshot := by
  obtain ⟨child,secret,sc,call⟩ := ready.at_build p.build
  subst sk
  have recovery : RecoverySpace s child live keep := by
    refine ⟨fallback,p.copy,p.exit,?_,?_⟩
    · unfold loaned
      rw [sc]
      exact p.sequence _ call.site
    · unfold loaned
      rw [sc]
      exact p.table _ call.site
  have regions : ∀ q, p.assets.access q → reborrow child q := by
    unfold reborrow
    rw [sc]
    exact p.regions _ call.site
  exact ⟨child,rfl,sc,call,⟨snapshot,save,(op.start save).2.bytes,p.span,op.data,val,
    p.backup,p.stack,p.fullLoan,p.partLoan,p.saved,p.prior,p.sub,recovery,p.assets,regions⟩,rfl⟩

end Discv5.RecordChange.ARM64
