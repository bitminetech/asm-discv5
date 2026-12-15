import ImportedProofs.Discv5ENRDecode.RISCV64.MoveView

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (Entry Call output input codeRegion Kept pointer sourcePointer count link
  outputBacking LinuxBoundary virtualMemory imageBytes publicTrace)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {s u v : CPU} {linked : LinkedImage} {site n : Nat} {p : CopyLayout}
  {src dst : Addr} {events : List Discv5.Copy.RISCV64.Access}
  {peers : List (Option (PeerWrite layout ram))}

open Discv5.RISCV64.LinuxRAM (Span)

def moveEvents (linked : LinkedImage) (src dst : Addr) (n : Nat) :=
  publicTrace (copyAddress linked) n dst src

def MoveSafe (p : CopyLayout) (base : Addr) (m : RegisterMachine)
    (events : List Discv5.Copy.RISCV64.Access) : Prop :=
  (∀ event ∈ events, ∀ g ∈ event.granules, Span (codeRegion base) g.1 g.2 ∧
    ∀ j, j < g.2 → p.executable (g.1 + BitVec.ofNat 64 j)) ∧
  (∀ addr ∈ events.filterMap Discv5.Copy.RISCV64.Access.read, (input m).Contains addr ∧ p.readable addr) ∧
  (∀ addr ∈ events.filterMap Discv5.Copy.RISCV64.Access.write, (output m).Contains addr ∧ p.writable addr)

def MoveRun (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage)
    (src dst : Addr) (n : Nat) (m : RegisterMachine)
    (peers : List (Option (PeerWrite layout ram))) (out : RegisterMachine) : Prop :=
  let obs := moveEvents linked src dst n
  ∃ p serial, Entry p (copyAddress linked) m ∧
    MoveMap layout ram p linked src dst n ∧
    (Region.mk src n).Valid ∧ (Region.mk dst n).Valid ∧
    Call (copyAddress linked) m serial obs ∧ MoveSafe p (copyAddress linked) m obs ∧
    RAMFrame layout.owned m serial ∧ out = applyHistory peers.reverse serial ∧
    ScheduledCopyPath layout ram (copyAddress linked) m peers obs out

structure MoveEffect (linked : LinkedImage) (site : Nat) (src dst : Addr) (n : Nat)
    (u v : CPU) : Prop where
  pc : v.pc = resumePC linked site
  mem : v.mem = moved u.mem src dst n
  kept : ∀ r, r ≠ 5 → r ≠ 10 → r ≠ 11 → r ≠ 12 → v.reg r = u.reg r

theorem move_schedule (args : MoveArgs linked site src dst n u)
    (g : MoveGrant layout ram p linked site src dst n m u)
    (platform : DecoderPlatform layout ram start s) (here : Live layout ram start s m u)
    (ticks : peers.length = 7 * n + 2) :
    ∃ final v, MoveRun layout ram linked src dst n m peers final ∧
      Live layout ram start s final v ∧ MoveEffect linked site src dst n u v := by
  have entry := args.entry here.view g
  obtain ⟨serial, events, call, steps, kept, _, ret, _, frame⟩ :=
    copyReturns (view := layout) entry (g.map.owned args here.view)
  obtain ⟨ptr, source, len, ra⟩ := args.params here.view
  have size : (output m).size = n := len
  have trace : events = moveEvents linked src dst n := by
    rw [actualCopyTrace entry call, ptr, source, size]; rfl
  subst events
  rw [size] at steps
  have path := scheduledCopy entry call (g.map.peer args here.view) peers (ticks.trans steps.symm)
  obtain ⟨fetch, read, write, _, _⟩ := _root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ entry call
  let v := moveResult u serial src dst n
  have regs : v.pc = resumePC linked site := by
    change (serial.regs.get? .PC).getD 0 = _
    rw [ret, ra]; rfl
  have stable : RAMFrame ram m serial := fun a h => frame a (fun inside => h (platform.ownsOrdinary a inside))
  have effects : NativeEffects m serial := ⟨kept.effects, kept.tags, kept.choice, kept.counter⟩
  refine ⟨_, v, ⟨p, serial, entry, g.map, args.source, args.destination, call, ⟨fetch, read, write⟩, frame, rfl, path⟩,
    ⟨applyHistory_view peers.reverse (g.map.view args here.view entry call),
      (here.system.trans (copy_system_stable kept)).trans (applyHistory_system _ _),
      (here.frame.trans stable).trans (applyHistory_frame _ _),
      (here.effects.trans effects).trans (history_effects _ _), ?_,
      here.fixed.trans (by
        intro r h
        rcases h with rfl | rfl <;>
          exact move_reg here.view kept _ (by decide) (by decide) (by decide) (by decide))⟩,
    ⟨regs, rfl, fun r => move_reg here.view kept r⟩⟩
  intro a
  exact (here.perms a).trans (moved_perms a).symm

end Discv5.ENRDecode.RISCV64
