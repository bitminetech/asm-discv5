import ImportedProofs.Secp256k1Sign.RecordChangeActiveX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeDeliveredX86_64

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



theorem AtBuild.failed {e : a.Environment} {tick y tr xs} {g : Copy.X86_64.Grants}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (r : Recovery.Fallback g s live keep)
    (target : canonical (s.rip + 128) = true)
    (failure : route x req a.key = .failed) :
    let q := execute RecordBuild.X86_64.leave y
    Recovery.Failed s (unbuild q) x req a.key ∧
    Recovery.Grant g s.rip (unbuild q) ∧
    Retained keep t.mem.read (unbuild q).mem.read := by
  obtain ⟨bad,kept⟩ := Rejoined.unwind h.reach run h.prepared.ordered h.prepared.valid failure
    r.journal h.held r.off target
  have bytes := h.site.loaded.trans (kept.restrict r.retained)
  exact ⟨bad,bad.grant r.restore bytes r.span,h.stable.trans kept⟩

end Discv5.RecordChange.X86_64
