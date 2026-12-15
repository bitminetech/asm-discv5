import ImportedProofs.Discv5ENRDecode.RISCV64.Live
import ImportedProofs.Discv5ReseedRISCV64.PostCopy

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

def MoveSite (site : Nat) : Prop :=
  site = 520 ∨ site = 642 ∨ site = 806 ∨ site = 894 ∨ site = 944

theorem MoveSite.binding (h : MoveSite site) (linked : LinkedImage) :
    site ∈ externalCallSites ∧ callDestination linked site = copyAddress linked ∧
    Sail.BitVec.access (resumePC linked site) 0 = 0#1 ∧
    ¬(codeRegion (copyAddress linked)).Contains (resumePC linked site) := by
  unfold Region.Contains
  rcases h with rfl | rfl | rfl | rfl | rfl <;> cases linked <;> decide +kernel

theorem move_image (linked : LinkedImage) :
    (codeRegion (copyAddress linked)).Valid ∧ (copyAddress linked).toNat % 4 = 0 := by
  unfold Region.Valid
  cases linked <;> decide

structure MoveArgs (linked : LinkedImage) (site : Nat) (src dst : Addr) (n : Nat) (u : CPU) : Prop where
  member : MoveSite site
  pc : u.pc = copyAddress linked
  ra : u.reg 1 = resumePC linked site
  stack : (u.reg 2).toNat % 16 = 0
  fromPtr : u.reg 11 = src
  toPtr : u.reg 10 = dst
  length : u.reg 12 = BitVec.ofNat 64 n
  fits : n < 2^64
  source : (Region.mk src n).Valid
  destination : (Region.mk dst n).Valid
  separate : (Region.mk src n).Disjoint ⟨dst, n⟩

structure MoveMap (layout : TranslatedMemory) (ram : Addr → Prop) (p : CopyLayout)
    (linked : LinkedImage) (src dst : Addr) (n : Nat) : Prop where
  address : ∀ a, p.physical a = layout.backing a
  ordinary : ∀ a, ram a → p.ordinary a
  text : ∀ a, (codeRegion (copyAddress linked)).Contains a → layout.observed a
  read : ∀ a, (Region.mk src n).Contains a → layout.observed a
  data : ∀ a, (Region.mk dst n).Contains a → layout.observed a
  write : ∀ a, (Region.mk dst n).Contains a → layout.owned (layout.backing a)
  exclusive : ∀ a, (Region.mk dst n).Contains a → ∀ b, layout.observed b →
    layout.backing b = layout.backing a → b = a

def MoveLoaded (linked : LinkedImage) (mem : Memory) : Prop :=
  ∀ i : Fin Discv5.Copy.RISCV64.imageBytes.length, mem.read8 (copyAddress linked + BitVec.ofNat 64 i.val) = Discv5.Copy.RISCV64.imageBytes[i.val]

structure MoveGrant (layout : TranslatedMemory) (ram : Addr → Prop) (p : CopyLayout)
    (linked : LinkedImage) (site : Nat) (src dst : Addr) (n : Nat) (m : RegisterMachine) (u : CPU) : Prop where
  map : MoveMap layout ram p linked src dst n
  loaded : MoveLoaded linked u.mem
  apart : (codeRegion (copyAddress linked)).Disjoint ⟨dst, n⟩
  continuation : p.executable (resumePC linked site)
  boundary : LinuxBoundary p m (codeRegion (copyAddress linked)) ⟨src, n⟩ ⟨dst, n⟩

theorem MoveArgs.params (args : MoveArgs linked site src dst n u) (view : VirtualState layout m u) :
    pointer m = dst ∧ sourcePointer m = src ∧ (count m).toNat = n ∧ link m = resumePC linked site := by
  simp only [pointer, sourcePointer, count, link, x10_of_view view.regs, x11_of_view view.regs,
    x12_of_view view.regs, x1_of_view view.regs, Option.getD_some, args.toPtr, args.fromPtr,
    args.length, args.ra, BitVec.toNat_ofNat, Nat.mod_eq_of_lt args.fits, and_self]

theorem MoveArgs.entry (args : MoveArgs linked site src dst n u) (view : VirtualState layout m u)
    (g : MoveGrant layout ram p linked site src dst n m u) : Entry p (copyAddress linked) m := by
  obtain ⟨ptr, fromPtr, len, ra⟩ := args.params view
  have srcEq : input m = ⟨src,n⟩ := by rw [input, fromPtr, len]
  have dstEq : output m = ⟨dst,n⟩ := by rw [output, ptr, len]
  obtain ⟨valid, aligned⟩ := move_image linked
  obtain ⟨_, _, even, outside⟩ := args.member.binding linked
  refine ⟨?_, view.regs.pc.trans (congrArg some args.pc), ?_, ?_, ?_, ?_, valid,
    by rw [srcEq]; exact args.source, by rw [srcEq, dstEq]; exact args.separate,
    by rw [dstEq]; exact args.destination, by rw [dstEq]; exact g.apart, aligned,
    ⟨_, x2_of_view view.regs, args.stack⟩, by rw [ra]; exact even,
    by rw [ra]; exact g.continuation, by rw [ra]; exact outside,
    by rw [srcEq, dstEq]; exact g.boundary⟩
  · intro i
    have live := Discv5.SendWhoareyou.RISCV64.zero_region_byte valid (show i.val < 20 from i.isLt)
    unfold virtualMemory
    rw [g.map.address]
    exact (view.ram _ (g.map.text _ live)).trans (g.loaded i)
  · rw [ptr, ← args.toPtr]; exact x10_of_view view.regs
  · rw [fromPtr, ← args.fromPtr]; exact x11_of_view view.regs
  · simp only [count, x12_of_view view.regs, Option.getD_some]
  · rw [ra, ← args.ra]; exact x1_of_view view.regs

end Discv5.ENRDecode.RISCV64
