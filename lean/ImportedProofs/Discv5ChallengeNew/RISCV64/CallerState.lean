import ImportedProofs.Discv5ChallengeNew.RISCV64.FindSequence

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

structure CallerState (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU) : Prop where
  native : VirtualState layout m current
  resources : StageResources linked s current
  system : SystemRegistersAgree initial m
  physical : RAMFrame ordinary initial m

theorem wrapper_continues (entry : Entry layout ordinary p linked s initial)
    (site : Site) (member : site ∈ Discv5.ChallengeNew.RISCV64.sites) :
    wrappedAddress linked + BitVec.ofNat 64 site.offset ≠ s.reg 1 := by
  have within := (word_in_linked_image member).2.1
  rw [image_length] at within
  intro back
  apply entry.returnOutside
  rw [← back]
  exact loanAt (r := ⟨wrappedAddress linked, 220⟩) (by simp [codeLoans]) (code_geometry linked).1
    (i := site.offset) (by change _ < 220; omega)

theorem StageResources.unchanged {t : CPU}
    (resources : StageResources linked s current) (same : t.mem = current.mem) :
    StageResources linked s t := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [same]
    exact resources.permits a
  · rw [same]
    exact resources.eager
  · rw [same]
    exact resources.readOnly

theorem CallerState.localRun {t : CPU} {code obs}
    (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (path : LocalPath (wrappedAddress linked) current code obs t)
    (next : StageResources linked s t)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = code.length) :
    ∃ out, ScopedPrefix layout ordinary (s.reg 1) m peers code out ∧
      CallerState layout ordinary linked s initial out t ∧ NativeEffects m out := by
  obtain ⟨out, run, view, sys, mem, eff⟩ := path.schedule entry.authority before.native before.system
    before.resources.permits before.physical (wrapper_continues entry) peers ticks
  exact ⟨out, run, ⟨view, next, before.system.trans sys, before.physical.trans mem⟩, eff⟩

theorem CallerState.call (entry : Entry layout ordinary p linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (i : Fin 8) (atSite : current.pc = callPC linked i)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, ScopedPrefix layout ordinary (s.reg 1) m [peer] [(edge i).instr] out ∧
      CallerState layout ordinary linked s initial out (enteredState linked i current) ∧
      NativeEffects m out := by
  have live : current.pc ≠ s.reg 1 :=
    atSite.symm ▸ wrapper_continues entry (edge i) (member i)
  obtain ⟨out, path, view, sys, mem, eff⟩ := direct_scheduled entry.authority before.native before.system
    before.resources.permits before.physical linked i atSite (before.resources.loaded entry)
    (before.resources.exec entry) live peer
  exact ⟨out, path, ⟨view, before.resources.unchanged (entered_arguments linked i current).2.2.2,
    before.system.trans sys, before.physical.trans mem⟩, eff⟩

end Discv5.ChallengeNew.RISCV64
