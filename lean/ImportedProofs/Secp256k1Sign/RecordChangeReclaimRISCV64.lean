import ImportedProofs.Secp256k1Sign.RecordChangeActiveRISCV64

import ImportedProofs.Secp256k1Sign.RecordChangeDeliveredRISCV64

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

theorem AtBuild.failed {e : a.Environment} {tick y tr last}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y last tr)
    (r : Recovery.Fallback layout p s m live keep)
    (sub : ∀ q, live q → keep q) (off : ∀ q, live q → Outside s q)
    (mapped : VirtualState layout n (toRestore s.pc (unbuild (RecordBuild.RISCV64.exitState y))))
    (ram : LinuxBoundary p n (codeRegion (copyPC s)) (dstLoan s) (srcLoan s))
    (failure : route x req a.key = .failed) :
    let q := RecordBuild.RISCV64.exitState y
    Recovery.Failed s (unbuild q) x req a.key ∧
    Recovery.Grant layout p s.pc (unbuild q) n ∧
    Retained keep t.mem.read8 (unbuild q).mem.read8 := by
  obtain ⟨bad,kept⟩ := Rejoined.unwind h.reach run h.prepared.ordered h.prepared.valid failure
    r.journal h.held r.off
  have bytes := h.site.loaded.trans (kept.restrict sub)
  refine ⟨bad,bad.grant r.restore ?_ r.span mapped ram,h.stable.trans kept⟩
  intro q hq
  have seen := r.seen q (sub q hq)
  have grant := r.restore.save
  unfold virtualMemory
  rw [grant.physical]
  refine (mapped.ram _ seen).trans (Eq.trans ?_ (grant.mapped.ram _ seen).symm)
  have mem : (saveCall s).mem = (openedState s).mem := by simp [saveCall,entryState,CPU.put]
  rw [mem,(enter_restore bad.ip).2.2.2.2.2.2,preserved s q (off q hq)]
  exact bytes q hq

end Discv5.RecordChange.RISCV64
