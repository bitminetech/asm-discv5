import ImportedProofs.Discv5ReseedRISCV64.CopySchedule
import ImportedProofs.Discv5HKDFExpand.UserDecode.Replay
import Proofs.Discv5DeriveKeysRISCV64OuterTail
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserGrants

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission
  NativeEffects applyPeer applyPeer_sys applyPeer_frame applyPeer_view applyPeer_effects
  frame_widen nativeObservation nativeCopyObservation fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}
  {m n out : RegisterMachine} {tick : Nat}

open Crypto.ARM64.Imported (allPerm_true_iff)

structure World where
  memory : TranslatedMemory
  ordinary : Addr → Prop
  entered : RegisterMachine
  initial : CPU
  platform : PeerPlatform memory ordinary entered initial
  entry : VirtualState memory entered initial
  covered : ∀ p, (initial.mem.perm p).r = true ∨ (initial.mem.perm p).w = true ∨
    (initial.mem.perm p).x = true → memory.observed p
  continuation : ¬ memory.observed (initial.reg 1)

abbrev World.Environment (w : World) := Nat → Option (PeerWrite w.memory w.ordinary)

structure Live (w : World) (m : RegisterMachine) (s : CPU) : Prop where
  view : VirtualState w.memory m s
  system : SystemRegistersAgree w.entered m
  rights : SamePermission w.initial s
  frame : RAMFrame w.ordinary w.entered m

variable {w : World}

theorem World.live (w : World) : Live w w.entered w.initial :=
  ⟨w.entry, fun _ _ => rfl, fun _ => rfl, .refl _ _⟩

theorem Live.peer (h : Live w m s) (update : Option (PeerWrite w.memory w.ordinary)) :
    Live w (applyPeer m update) s :=
  ⟨applyPeer_view h.view update, h.system.trans (applyPeer_sys m update), h.rights,
    h.frame.trans (applyPeer_frame m update)⟩

theorem Live.after (h : Live w m s) (view : VirtualState w.memory n t)
    (sys : SystemRegistersAgree m n) (perm : SamePermission s t) (frame : RAMFrame w.ordinary m n) :
    Live w n t :=
  ⟨view, h.system.trans sys, fun p => (h.rights p).trans (perm p), h.frame.trans frame⟩

theorem Live.visible (h : Live w m s) {a : Access} (ok : a.permitted s.mem = true) :
    a.Within w.memory.observed := by
  intro i hi
  apply w.covered
  rw [h.rights]
  cases a with
  | fetch p width =>
    exact .inr (.inr ((allPerm_true_iff s.mem (·.x) p width).mp (Bool.and_eq_true_iff.mp ok).2 i hi))
  | read p width =>
    exact .inl ((allPerm_true_iff s.mem (·.r) p width.bytes).mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1 i hi)
  | write p width =>
    have grant := (allPerm_true_iff s.mem (fun a => a.w && !a.x) p width.bytes).mp
      (Bool.and_eq_true_iff.mp ok).2 i hi
    exact .inr (.inl (Bool.and_eq_true_iff.mp grant).1)

theorem Live.before (h : Live w m s) (seen : w.memory.observed s.pc)
    :
    m.regs.get? .PC ≠ some (w.initial.reg 1) := by
  intro atExit
  exact w.continuation ((Option.some.inj (h.view.regs.pc.symm.trans atExit)) ▸ seen)


end Discv5.DeriveKeys.RISCV64
