import ImportedProofs.Discv5SendMessage.RISCV64Start
import ImportedProofs.Discv5SendMessage.DrawScope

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

open Discv5.Random.RISCV64
variable {d : DrawSite}

open Crypto.RISCV64 (CPU)
open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform saveLocations)
open Discv5.Hash.RISCV64 (LinkedImage)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def drawBacking (p : Placement) (linked : LinkedImage) (cpu : CPU) (a : Address) : Prop :=
  ∃ q, ((wholeFrame (entered linked cpu)).Contains q ∨
    (counterRegion (entered linked cpu)).Contains q ∨
    (outputRegion (entered linked cpu)).Contains q) ∧ p.physical q = a

def drawView (p : Placement) (l : Layout) (code : Address → Prop) (linked : LinkedImage) (cpu : CPU) :=
  translation p (SendMessage.scope l code).protected (drawBacking p linked cpu)

structure DrawPlatform (p : Placement) (copy : Copy.RISCV64.Placement) (l : Layout)
    (code : Address → Prop) (linked : LinkedImage) (cpu : CPU) (s : Machine) : Prop where
  view : VirtualState (drawView p l code linked cpu) s cpu
  platform : PeerPlatform (drawView p l code linked cpu) p.ordinary s cpu
  loaded : WrapperLoaded linked (wrappedAddress linked) cpu.mem
  exec : cpu.mem.canExec (wrappedAddress linked) 156 = true
  slotsWrite : ∀ slot ∈ saveLocations,
    (Crypto.RISCV64.Access.write (Reseed.RISCV64.frame cpu + BitVec.ofNat 64 slot.2) .double).permitted cpu.mem = true
  slotsRead : ∀ slot ∈ saveLocations,
    (entered linked cpu).mem.canRead (Reseed.RISCV64.frame cpu + BitVec.ofNat 64 slot.2) 8 = true
  deployment : DeploymentGrant (drawView p l code linked cpu) p.ordinary copy linked (entered linked cpu) s

theorem draw_entry {copy linked} {cpu : CPU}
    (v : l.Valid i) (a : l.isa = .riscv64)
    (state : cpu.reg 10 = l.state) (ptr : cpu.reg 2 = l.childSP)
    (dst : cpu.reg 11 = (d.region l).base) (len : (cpu.reg 12).toNat = d.size)
    (pc : cpu.pc = wrappedAddress linked) (ret : (cpu.reg 1).toNat % 2 = 0)
    (platform : DrawPlatform p copy l code linked cpu s) :
    Boundary (drawView p l code linked cpu) p.ordinary copy linked cpu s ∧
      (∀ q, drawBacking p linked cpu q → ∃ u, privateArea l u ∧ p.physical u = q) := by
  have fits : 688 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,a]
  have sp0 : (entered linked cpu).reg 2 = Reseed.RISCV64.frame cpu := (entry_registers linked cpu).1
  have root : (entered linked cpu).reg 9 = l.state := (entry_registers linked cpu).2.1.trans state
  have toBuf : (entered linked cpu).reg 18 = (d.region l).base :=
    (entry_registers linked cpu).2.2.1.trans dst
  have bytes : remaining (entered linked cpu) = d.size := by
    unfold remaining
    rw [show (entered linked cpu).reg 19#5 = cpu.reg 12 from (entry_registers linked cpu).2.2.2.1,len]
  have dest : outputRegion (entered linked cpu) = d.region l := by
    unfold outputRegion
    rw [toBuf,bytes]
    rfl
  have pos : counterRegion (entered linked cpu) = l.cursor := by
    unfold counterRegion
    rw [root]
    rfl
  have sub : Within (wholeFrame (entered linked cpu)) l.stack := by
    unfold wholeFrame
    rw [sp0,Reseed.RISCV64.frame,ptr,BitVec.sub_sub]
    exact Layout.child_stack v fits
  have source : Within (stateRegion (entered linked cpu)) l.stateArea := by
    unfold stateRegion
    rw [root]
    exact offset_within (off := 112) (n := 40) v.state.1 (by change 112+40 ≤ 245392; decide) (by decide)
  have area := draw_areas v d sub
  have separate : BlockRegions (entered linked cpu) := by
    refine ⟨?_,source.1,?_,?_,disjoint_flip (source.right (sub.left v.stackState))⟩
    · rw [dest]
      exact area.output.1
    · rw [dest]
      exact disjoint_flip (area.output.right (source.left v.stateScratch))
    · rw [dest]
      exact disjoint_flip area.stackOutput
  refine ⟨⟨⟨platform.view,platform.platform,pc,platform.loaded,platform.exec,platform.slotsWrite,
    platform.slotsRead,ret,separate,platform.deployment⟩,?_,?_,fun _ h => h⟩,?_⟩
  · intro k
    rw [state]
    exact writes_state l code _ (area.counter.2 _
      (caller_region_contains_offset _ area.counter.1 k.val k.isLt))
  · intro k h
    rw [len] at h
    rw [dst]
    exact .inr (.inr (.inr (.inl (area.output.2 _
      (caller_region_contains_offset _ area.output.1 k h)))))
  · rintro q ⟨u,h,eq⟩
    rw [pos,dest] at h
    exact ⟨u,area.owned u h,eq⟩

end Discv5.SendMessage.RISCV64
