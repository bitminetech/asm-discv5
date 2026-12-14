import ImportedProofs.Discv5ENRDecode.RISCV64.PrefixRun
import ImportedProofs.Discv5PacketDecode.RISCV64.LoadBEScheduled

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

def LoadSite (site : Nat) : Prop := site = 218 ∨ site = 598 ∨ site = 730

theorem LoadSite.dest (a : LoadSite site) (linked : LinkedImage) :
    callDestination linked site = loadBEAddress linked := by
  rcases a with rfl | rfl | rfl <;> rfl

theorem LoadSite.link (a : LoadSite site) (linked : LinkedImage) :
    (resumePC linked site).toNat % 2 = 0 ∧ resumePC linked site &&& 1#64 = 0#64 ∧
    ¬(textRegion (loadBEAddress linked)).Contains (resumePC linked site) := by
  unfold Discv5.Baseline.Region.Contains
  rcases a with rfl | rfl | rfl <;> cases linked <;> decide +kernel

structure LoadArgs (linked : LinkedImage) (site n : Nat) (u : CPU) : Prop where
  member : LoadSite site
  pc : u.pc = loadBEAddress linked
  link : u.reg 1#5 = resumePC linked site
  stack : (u.reg 2).toNat % 16 = 0
  count : u.reg 11 = BitVec.ofNat 64 n
  small : n ≤ 8
  range : (byteLoan (u.reg 10) n).Valid
  reads : ∀ i < n, u.mem.canRead (u.reg 10 + BitVec.ofNat 64 i) 1 = true

def loadMap (layout : TranslatedMemory) (u : CPU) :=
  readView u.mem layout.observed layout.observed

structure LoadGrant (layout : TranslatedMemory) (linked : LinkedImage) (site n : Nat)
    (m : RegisterMachine) (u : CPU) : Prop where
  loaded : LoadedImage (loadMap layout u) (loadBEAddress linked)
  exec : ∀ offset width, offset + width ≤ Discv5.LoadBE.Image.riscv64Bytes.length →
    u.mem.canExec (loadBEAddress linked + BitVec.ofNat 64 offset) width = true
  returnSeen : layout.observed (resumePC linked site)
  boundary : LinuxBoundary (loadMap layout u) m (textRegion (loadBEAddress linked)) (byteLoan (u.reg 10) n)

theorem load_pointer (view : VirtualState layout m u) :
    Discv5.LoadBE.RISCV64.pointer m = u.reg 10 := by
  have h : m.regs.get? .x10 = some (u.reg 10) := x10_of_view view.regs
  simp [Discv5.LoadBE.RISCV64.pointer, h]

theorem LoadArgs.entry (args : LoadArgs linked site n u) (view : VirtualState layout m u)
    (grant : LoadGrant layout linked site n m u) :
    Discv5.LoadBE.RISCV64.Entry (loadMap layout u) m (loadBEAddress linked) n := by
  have ha : (loadBEAddress linked).toNat % 4 = 0 := by cases linked <;> decide
  have fit : (textRegion (loadBEAddress linked)).Valid := by
    unfold Discv5.Baseline.Region.Valid
    cases linked <;> decide
  have ra : m.regs.get? .x1 = some (resumePC linked site) :=
    (x1_of_view view.regs).trans (congrArg some args.link)
  have ret : Discv5.LoadBE.RISCV64.link m = resumePC linked site := by
    simp [Discv5.LoadBE.RISCV64.link, ra]
  obtain ⟨even, _, outside⟩ := args.member.link linked
  refine ⟨view.regs.pc.trans (congrArg some args.pc), ha, fit, ?_, grant.loaded,
    (x11_of_view view.regs).trans (congrArg some args.count), ?_, args.small,
    ⟨_, x2_of_view view.regs, args.stack⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [load_pointer view]; exact args.range
  · rw [load_pointer view]; exact x10_of_view view.regs
  · rw [ret]; exact ra
  · rw [ret]; exact even
  · rw [ret]; exact outside
  · rw [ret]; exact grant.returnSeen
  · rw [load_pointer view]; exact grant.boundary

end Discv5.ENRDecode.RISCV64
