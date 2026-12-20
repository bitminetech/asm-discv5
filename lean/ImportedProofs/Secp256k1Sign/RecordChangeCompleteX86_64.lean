import ImportedProofs.Secp256k1Sign.RecordChangeReclaimX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRolledX86_64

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



open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
variable {stack : Address → Prop} {key : Fn} {buffer : Address}

theorem AtBuild.rolled {e : a.Environment} {tick y tr xs snapshot events} {g : Copy.X86_64.Grants}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (loan : StackLoan g s stack)
    (sub : ∀ q, stack q → keep q)
    (save : Saved s t snapshot)
    (r : Recovery.Fallback g s live keep)
    (target : canonical (s.rip + 128) = true)
    (failure : route x req a.key = .failed) (val : key.val = ofBytesBE a.key.toList)
    (restored : Recovery.Restored s.rip (unbuild (execute RecordBuild.X86_64.leave y)) v events) :
    let q := execute RecordBuild.X86_64.leave y
    RolledBack s t v stack x req a.key key used ∧
    (journey s t w q (unbuild q) s v req.endpoint).Valid
      (Positioned (addresses s)) req.endpoint (route x req a.key) := by
  obtain ⟨bad,grant,kept⟩ := h.failed run r target failure
  have result := restored.rollback used loan save (kept.restrict sub) bad grant
    h.prepared.ordered val
  exact ⟨result,Rejoined.rollback_path h.reach run h.prepared.start h.prepared.progress
    h.prepared.ordered h.prepared.valid failure target bad result.exit⟩

theorem AtBuild.published {e : a.Environment} {tick y tr xs}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (target : canonical (s.rip + 128) = true)
    (ok : route x req a.key = .published)
    (emitted : Delivered s t v stack x req a.key key buffer used) :
    let q := execute RecordBuild.X86_64.leave y
    (journey s t w q s v (skipRestore v) req.endpoint).Valid
      (Positioned (addresses s)) req.endpoint (route x req a.key) :=
  Rejoined.publication_path h.reach run h.prepared.start h.prepared.progress
    h.prepared.ordered h.prepared.valid ok target emitted.back emitted.stack emitted.running emitted.exit

end Discv5.RecordChange.X86_64
