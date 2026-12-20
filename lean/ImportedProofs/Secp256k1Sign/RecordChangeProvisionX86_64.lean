import ImportedProofs.Secp256k1Sign.RecordChangeSettlePairX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeDeniedX86_64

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

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

variable {t w : Cpu} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {g : EntrySet.X86_64.Grants}



variable {u z v : Cpu} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.X86_64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop} {g : EmitRecord.X86_64.Grants}

open Discv5.Copy.X86_64 (Observation)
open Discv5.EmitRecord.X86_64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)
variable {c : Copy.X86_64.Grants}

structure Provision (l : LinkLayout) (base : Address) (c : Copy.X86_64.Grants) (g : EmitRecord.X86_64.Grants)
    (s : Cpu)
    (live keep : Address → Prop) (buffer : Address) (actual capacity used : Nat) where
  span : covers live buffer capacity
  backup : Address → Prop
  stack : Address → Prop
  fullLoan : StackLoan c s backup
  partLoan : StackLoan c s stack
  saved : covers backup buffer capacity
  prior : ∀ j < 24 + used, j < 16 ∨ 24 ≤ j → stack (buffer + BitVec.ofNat 64 j)
  sub : ∀ q, backup q → keep q
  assets : OutputAssets g s live keep stack buffer actual capacity used
  scope : BorrowScope
  build : BuildAssets l base s live keep scope
  exec : Address → Prop
  installed : Installed exec s.rip s
  text : covers live s.rip bytes.length

theorem Provision.resources {snapshot}
    (p : Provision l base c g s live keep buffer actual capacity used)
    (op : Opening c s x req sk live)
    (fallback : Recovery.Fallback c s live keep)
    (save : Saved s t snapshot) (val : key.val = ofBytesBE sk.toList)
    (ready : PreparedCall s t w x req sk live keep) :
    ∃ a : NestedBuild l base (Change.next x req.writes), a.key = sk ∧ a.scope = p.scope ∧
      AtBuild s t w x req a live keep ∧
      ∃ r : ReturnResources g s t x req a key live keep buffer actual capacity used,
        r.snapshot = snapshot := by
  obtain ⟨child,secret,sc,call⟩ := ready.at_build p.build
  subst sk
  exact ⟨child,rfl,sc,call,⟨snapshot,save,(op.start save).2,p.span,op.data,val,
    p.backup,p.stack,c,p.fullLoan,p.partLoan,p.saved,p.prior,p.sub,fallback,p.assets⟩,rfl⟩

end Discv5.RecordChange.X86_64
