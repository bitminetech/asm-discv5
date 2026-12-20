import ImportedProofs.Secp256k1Sign.RecordChangeReclaimRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeRolledRISCV64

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

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}



variable {u z v : CPU} {more also : Address → Prop}
    {a b : NestedBuild l layout p (Change.next x req.writes)}

open Discv5.Copy.RISCV64 (virtualMemory LinuxBoundary codeRegion)

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
variable {stack : Address → Prop} {key : Fn} {buffer : Address}

theorem AtBuild.rolled {e : a.Environment} {tick y tr last snapshot events}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y last tr)
    (loan : StackLoan layout p s m stack)
    (sub : ∀ q, stack q → keep q)
    (save : Saved p s m k snapshot)
    (r : Recovery.Fallback layout p s m live keep)
    (includeLive : ∀ q, live q → keep q) (off : ∀ q, live q → Outside s q)
    (mapped : VirtualState layout n (toRestore s.pc (unbuild (RecordBuild.RISCV64.exitState y))))
    (ram : LinuxBoundary p n (codeRegion (copyPC s)) (dstLoan s) (srcLoan s))
    (first : VirtualState layout k t) (endView : VirtualState layout out v)
    (gp : v.reg 3 = s.reg 3) (tp : v.reg 4 = s.reg 4)
    (failure : route x req a.key = .failed) (val : key.val = ofBytesBE a.key.toList)
    (restored : Recovery.Restored p s.pc (unbuild (RecordBuild.RISCV64.exitState y)) n out events) :
    let q := RecordBuild.RISCV64.exitState y
    RolledBack s t v stack x req a.key key used ∧
    (journey s t w q (unbuild q) s v req.endpoint).Valid
      (Positioned (addresses s)) req.endpoint (route x req a.key) := by
  obtain ⟨bad,grant,kept⟩ := h.failed run r includeLive off mapped ram failure
  have result := restored.rollback used loan save (kept.restrict sub) bad grant
    first endView gp tp h.prepared.ordered val
  exact ⟨result,Rejoined.rollback_path h.reach run h.prepared.start h.prepared.progress
    h.prepared.ordered h.prepared.valid failure bad result.exit⟩

theorem AtBuild.published {e : a.Environment} {tick y tr last}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y last tr)
    (ok : route x req a.key = .published)
    (emitted : Delivered s t v stack x req a.key key buffer used) :
    let q := RecordBuild.RISCV64.exitState y
    (journey s t w q s v (skipRestore v) req.endpoint).Valid
      (Positioned (addresses s)) req.endpoint (route x req a.key) :=
  Rejoined.publication_path h.reach run h.prepared.start h.prepared.progress
    h.prepared.ordered h.prepared.valid ok emitted.back emitted.exit

end Discv5.RecordChange.RISCV64
