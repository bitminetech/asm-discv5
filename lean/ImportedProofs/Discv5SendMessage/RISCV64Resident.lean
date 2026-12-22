import ImportedProofs.Discv5SendMessage.RISCV64Across

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)

variable {initial t : Machine} {base : Address}

structure Resident (p : Placement) (base : Address) (l : Layout) (code : Address → Prop)
    (initial s : Machine) : Prop where
  fields : fixedRegs s = fixedRegs initial
  kept : Preserved l code (ramView p (pushState p initial base 13)) (ramView p s)
  ambient : OrdinaryStores p l initial → PacketEncode.RISCV64.Ambient p initial s

theorem Resident.advance (h : Resident p base l code initial s)
    (fields : fixedRegs t = fixedRegs s)
    (keep : Preserved l code (ramView p s) (ramView p t))
    (native : OrdinaryStores p l initial → PacketEncode.RISCV64.Ambient p s t) :
    Resident p base l code initial t :=
  ⟨fields.trans h.fields,h.kept.trans keep,fun ram => (h.ambient ram).trans (native ram)⟩

theorem Resident.unchanged (h : Resident p base l code initial s)
    (fields : fixedRegs t = fixedRegs s)
    (same : (ramView p t) = (ramView p s))
    (native : PacketEncode.RISCV64.Ambient p s t) : Resident p base l code initial t :=
  ⟨fields.trans h.fields,(by rw [same]; exact h.kept),fun ram => (h.ambient ram).trans native⟩

theorem Resident.loaded (h : Resident p base l code initial s)
    (entry : SaveEntry p initial base)
    (image : ∀ q, (callerCode base).Contains q → code q) :
    ImageMapped (view p s) base linkedBytes := by
  intro k hk
  have fit : k < (callerCode base).size := by
    change k < 316
    exact hk
  have inside : (callerCode base).Contains (base + BitVec.ofNat 64 k) := by
    have room := entry.callerValid
    change base.toNat + 316 ≤ 2^64 at room
    change k < 316 at fit
    simp only [Region.Contains,callerCode,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show k < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have prior := (prologue_frame entry 13 (by decide)).outside
    (p.physical (base + BitVec.ofNat 64 k)) (by
      rintro ⟨addr,onStack,same⟩
      exact entry.disjoint _ addr inside onStack same)
  have saved := congrArg (fun x => Option.getD x 0) prior
  exact (h.kept.image _ (image _ inside)).trans (saved.trans (entry.callerLoaded k hk))

end Discv5.SendMessage.RISCV64
