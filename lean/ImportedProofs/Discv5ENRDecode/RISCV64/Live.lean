import ImportedProofs.Discv5ENRDecode.RISCV64.Fixed
import ImportedProofs.Discv5ReseedRISCV64.WholeEffects

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {initial s t : CPU} {linked : LinkedImage} {n : Nat} {events : List Access}
  {peers : List (Option (PeerWrite layout ram))}

structure Live (layout : TranslatedMemory) (ram : Addr → Prop) (start : RegisterMachine) (initial : CPU)
    (m : RegisterMachine) (s : CPU) : Prop where
  view : VirtualState layout m s
  system : SystemRegistersAgree start m
  frame : RAMFrame ram start m
  effects : NativeEffects start m
  perms : SamePermission initial s
  fixed : PlatformRegs initial s

theorem Live.first (view : VirtualState layout start initial) :
    Live layout ram start initial start initial :=
  ⟨view, fun _ _ => rfl, .refl _ _, .refl _, (fun _ => rfl), fun _ _ => rfl⟩

theorem ScheduledLocal.effects {rows : List Site} {base : Addr}
    (steps : ScheduledLocal layout ram linked base m peers rows events out) : NativeEffects m out := by
  induction steps with
  | nil => exact .refl _
  | cons _ _ _ _ _ _ _ _ effect _ ih => exact ((applyPeer_effects _ _).trans effect).trans ih

def NativeLocal (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage)
    (m : RegisterMachine) (peers : List (Option (PeerWrite layout ram))) (events : List Access)
    (out : RegisterMachine) : Prop :=
  ∃ rows, ScheduledLocal layout ram linked (linkedAddress linked) m peers rows events out

theorem LocalRun.scheduled (path : LocalRun linked s n events t)
    (platform : DecoderPlatform layout ram start initial) (here : Live layout ram start initial m s)
    (ticks : peers.length = n) : ∃ out, NativeLocal layout ram linked m peers events out ∧
      Live layout ram start initial out t := by
  obtain ⟨rows, steps, count, observed⟩ := path
  obtain ⟨out, run, view, sys, frame⟩ := steps.scheduled platform here.view here.system here.perms
    here.frame peers (ticks.trans count.symm)
  exact ⟨out, ⟨rows, observed ▸ run⟩, view, here.system.trans sys, here.frame.trans frame,
    here.effects.trans run.effects, (fun a => (here.perms a).trans (steps.permissions a)),
    here.fixed.trans steps.fixed⟩

theorem history_effects (peers : List (Option (PeerWrite layout ram))) (m : RegisterMachine) :
    NativeEffects m (applyHistory peers m) := by
  induction peers with
  | nil => exact .refl _
  | cons _ _ ih => exact ih.trans (applyPeer_effects _ _)

theorem zero_effects (run : ZeroRun layout ram linked s m peers out) : NativeEffects m out := by
  obtain ⟨p, serial, entry, _, done, _, _, rfl, _⟩ := run
  have k := (_root_.RISCV64.discv5_zero.equal.abi _ _ _ _ _ _ entry done).1
  exact NativeEffects.trans ⟨k.effects, k.tags, k.choice, k.counter⟩ (history_effects _ _)

theorem Live.after_zero (here : Live layout ram start initial m s)
    (call : AtZero linked initial s) (p : Discv5.StoreBE.RISCV64.Placement)
    (lease : ZeroLease linked initial p) (geo : ZeroMap layout p (zeroAddress linked) s)
    (loaded : ZeroLoaded linked s.mem)
    (env : Discv5.Zero.RISCV64.LinuxBoundary p ram m (zeroAddress linked))
    (ticks : peers.length = 16042) :
    ∃ out, ZeroRun layout ram linked s m peers out ∧ Live layout ram start initial out (cleared s) := by
  obtain ⟨out, run, view, sys, frame⟩ := zero_schedule call here.view lease geo loaded env peers ticks
  exact ⟨out, run, view, here.system.trans sys, here.frame.trans frame,
    here.effects.trans (zero_effects run), (fun a => (here.perms a).trans (clear_permissions s a)),
    here.fixed.trans (by
      intro r h
      rcases h with rfl | rfl <;> exact cleared_reg _ _ (by decide) (by decide))⟩

end Discv5.ENRDecode.RISCV64
