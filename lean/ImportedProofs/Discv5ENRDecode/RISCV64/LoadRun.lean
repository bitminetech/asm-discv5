import ImportedProofs.Discv5ENRDecode.RISCV64.LoadInput

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.LoadBE.RISCV64 (textRegion byteLoan LoadedImage LinuxBoundary)
open Discv5.PacketDecode.RISCV64 (loadBEFor loadBEEnding LoadBEObservedPath
  load_be_plan_shape_for load_be_plan_trace_for scheduled_registered_load_be_for load_be_preserves)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {s u v : CPU} {linked : LinkedImage} {site n : Nat}
  {peers : List (Option (PeerWrite layout ram))}

def loadResult (u : CPU) (n : Nat) := loadBEEnding u (loadBEFor n)

def loadEvents (linked : LinkedImage) (a : Addr) (n : Nat) :=
  Discv5.LoadBE.RISCV64.callTrace (loadBEAddress linked) a n

def LoadRun (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage)
    (m : RegisterMachine) (u : CPU) (n : Nat)
    (peers : List (Option (PeerWrite layout ram))) (out : RegisterMachine) :=
  LoadBEObservedPath layout ram (loadBEAddress linked) m peers (loadBEFor n)
    (loadEvents linked (u.reg 10) n) out ∧
  ∀ event ∈ loadEvents linked (u.reg 10) n, Discv5.LoadBE.RISCV64.Granted (loadMap layout u)
    (loadBEAddress linked) m n event

theorem LoadRun.effects (path : LoadRun layout ram linked m u n peers out) : NativeEffects m out := by
  have steps := path.1
  clear path
  generalize loadBEFor n = plan, loadEvents linked (u.reg 10) n = trace at steps
  induction steps with
  | nil => exact .refl _
  | cons _ _ _ _ effect _ ih => exact ((applyPeer_effects _ _).trans effect).trans ih

theorem LoadArgs.shape (a : LoadArgs linked site n u) :
    (loadResult u n).pc = resumePC linked site ∧ (loadResult u n).mem = u.mem := by
  have align := a.member.link linked
  have path := load_be_plan_shape_for a.small a.pc a.count a.reads (by rw [a.link]; exact align.2.1)
  exact ⟨path.2.1.trans a.link, path.2.2⟩

theorem load_schedule (a : LoadArgs linked site n u) (g : LoadGrant layout linked site n m u)
    (platform : DecoderPlatform layout ram start s) (here : Live layout ram start s m u)
    (ticks : peers.length = 7 * n + 4) :
    ∃ final, LoadRun layout ram linked m u n peers final ∧ Live layout ram start s final (loadResult u n) ∧
      ((loadResult u n).reg 10).toNat =
        Discv5.LoadBE.reference (Discv5.LoadBE.RISCV64.inputBytes (loadMap layout u) (u.reg 10) n) := by
  have entry := a.entry here.view g
  have shape := load_be_plan_shape_for a.small a.pc a.count a.reads (by
    rw [a.link]; exact (a.member.link linked).2.1)
  obtain ⟨final, path, view, stable, frame, result, safe⟩ := scheduled_registered_load_be_for
    entry shape.1 g.loaded g.exec platform.toPeerPlatform here.view here.system here.perms here.frame peers ticks
  rw [load_be_plan_trace_for a.small a.pc a.count a.reads] at path
  rw [load_pointer here.view] at result safe
  have run : LoadRun layout ram linked m u n peers final := ⟨path, safe⟩
  refine ⟨_, run, ⟨view, here.system.trans stable, here.frame.trans frame, here.effects.trans run.effects, ?_,
    here.fixed.trans (by
      intro r h
      rcases h with rfl | rfl <;> exact load_be_preserves u _ _ (by decide) (by decide) (by decide) (by decide))⟩,
    result⟩
  intro addr
  rw [a.shape.2]
  exact here.perms addr

theorem load_kept (u : CPU) (n : Nat) (r : Reg)
    (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) (h10 : r ≠ 10#5) (h11 : r ≠ 11#5) :
    (loadResult u n).reg r = u.reg r :=
  load_be_preserves u _ r h5 h6 h10 h11

end Discv5.ENRDecode.RISCV64
