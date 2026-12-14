import ImportedProofs.Discv5PacketDecode.RISCV64.LoadBEScheduled
import ImportedProofs.Discv5PacketDecode.RISCV64.CopyCall

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  ObservationGranted NativeEffects applyPeer fetchGranules SamePermission readView)
open Discv5.LoadBE.RISCV64 (LinuxBoundary LoadedImage textRegion byteLoan)

set_option maxRecDepth 23000
set_option maxHeartbeats 4500000

def loadBEEntered (linked : LinkedImage) (s : CPU) : CPU := enteredState linked loadBESite s

def loadBEEdge : Discv5.LogDistance.RISCV64.Site := sites6[7]

theorem load_be_edge (linked : LinkedImage) : siteAt linked loadBESite = some loadBEEdge := by
  cases linked <;> rfl

theorem load_be_entered_pc (linked : LinkedImage) (s : CPU) :
    (loadBEEntered linked s).pc = loadBEAddress linked := by
  cases linked <;> rfl

theorem load_be_entered_link (linked : LinkedImage) (s : CPU) :
    (loadBEEntered linked s).reg 1#5 = resumePC linked loadBESite := by
  change (s.put 1 (resumePC linked loadBESite)).reg 1 = _
  simp (config := {decide := true}) [reg_put]

theorem load_be_extent (linked : LinkedImage) : (textRegion (loadBEAddress linked)).Valid := by
  unfold Discv5.Baseline.Region.Valid
  cases linked <;> decide +kernel

theorem load_be_alignment (linked : LinkedImage) : (loadBEAddress linked).toNat % 4 = 0 := by
  cases linked <;> decide +kernel

theorem load_be_return_outside (linked : LinkedImage) :
    ¬(textRegion (loadBEAddress linked)).Contains (resumePC linked loadBESite) := by
  unfold Discv5.Baseline.Region.Contains
  cases linked <;> decide +kernel

theorem load_be_entered_link_alignment (linked : LinkedImage) (s : CPU) :
    ((loadBEEntered linked s).reg 1#5).toNat % 2 = 0 ∧
    (loadBEEntered linked s).reg 1#5 &&& 1#64 = 0#64 := by
  rw [load_be_entered_link]
  cases linked <;> decide +kernel

theorem load_be_enter {linked : LinkedImage} {initial s : CPU} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {start m : RegisterMachine}
    (platform : PeerPlatform layout ordinary start initial)
    (pc : s.pc = callPC linked loadBESite)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (executable : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (view : VirtualState layout m s) (system : SystemRegistersAgree start m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary start m)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ ready, PeerLocalPath layout ordinary m [peer] [loadBEEdge.instr] ready ∧
      VirtualState layout ready (loadBEEntered linked s) ∧ SystemRegistersAgree m ready ∧
      RAMFrame ordinary m ready ∧ NativeEffects (applyPeer m peer) ready ∧
      (∀ a ∈ fetchGranules s.pc 4, ObservationGranted layout (applyPeer m peer) s 4 a) := by
  have edge := load_be_edge linked
  have atSite := pc
  change s.pc = linkedAddress linked + BitVec.ofNat 64 loadBESite at atSite
  rw [← siteAt_offset edge] at atSite
  obtain ⟨even, grants⟩ := localFetchPermissions (siteAt_member edge) atSite
    (image_fits linked) (image_aligned linked) loaded executable
  exact enter_scheduled_child platform edge (by decide +kernel) pc loaded view system permissions
    metadata grants even peer

theorem load_be_entry {linked : LinkedImage} {s : CPU} {ready : RegisterMachine}
    {layout : TranslatedMemory}
    (view : VirtualState layout ready (loadBEEntered linked s))
    (count : s.reg 11#5 = 8#64) (stack : (s.reg 2#5).toNat % 16 = 0)
    (source : (byteLoan (s.reg 10#5) 8).Valid)
    (loaded : LoadedImage (readView s.mem layout.observed layout.observed) (loadBEAddress linked))
    (returnSeen : layout.observed (resumePC linked loadBESite))
    (boundary : LinuxBoundary (readView s.mem layout.observed layout.observed) ready
      (textRegion (loadBEAddress linked)) (byteLoan (s.reg 10#5) 8)) :
    Discv5.LoadBE.RISCV64.Entry (readView s.mem layout.observed layout.observed)
      ready (loadBEAddress linked) 8 := by
  let q := loadBEEntered linked s
  have addr : ready.regs.get? .x10 = some (s.reg 10#5) := by
    have mapped := (view.regs.gprs 10).trans (congrArg some (entered_reg linked loadBESite s 10 (by decide)))
    simpa only [Option.map_id] using (show (ready.regs.get? .x10).map id = _ from mapped)
  have input : Discv5.LoadBE.RISCV64.pointer ready = s.reg 10#5 := by
    simp [Discv5.LoadBE.RISCV64.pointer, addr]
  have length : ready.regs.get? .x11 = some 8#64 := by
    have mapped := (view.regs.gprs 11).trans
      (congrArg some ((entered_reg linked loadBESite s 11 (by decide)).trans count))
    simpa only [Option.map_id] using (show (ready.regs.get? .x11).map id = _ from mapped)
  have stackReg : ready.regs.get? .x2 = some (s.reg 2#5) := by
    have mapped := (view.regs.gprs 2).trans (congrArg some (entered_reg linked loadBESite s 2 (by decide)))
    simpa only [Option.map_id] using (show (ready.regs.get? .x2).map id = _ from mapped)
  have linkReg : ready.regs.get? .x1 = some (resumePC linked loadBESite) := by
    have mapped := (view.regs.gprs 1).trans (congrArg some (load_be_entered_link linked s))
    simpa only [Option.map_id] using (show (ready.regs.get? .x1).map id = _ from mapped)
  have link : Discv5.LoadBE.RISCV64.link ready = resumePC linked loadBESite := by
    simp [Discv5.LoadBE.RISCV64.link, linkReg]
  refine ⟨view.regs.pc.trans (congrArg some (load_be_entered_pc linked s)), load_be_alignment linked,
    load_be_extent linked, ?_, loaded, length, ?_, by decide, ⟨_, stackReg, stack⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [input]
    exact source
  · rw [input]
    exact addr
  · rw [link]
    exact linkReg
  · rw [link, ← load_be_entered_link linked s]
    exact (load_be_entered_link_alignment linked s).1
  · rw [link]
    exact load_be_return_outside linked
  · rw [link]
    exact returnSeen
  · rw [input]
    exact boundary

theorem load_be_invoke {linked : LinkedImage} {s initial : CPU}
    {ready start : RegisterMachine} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (view : VirtualState layout ready (loadBEEntered linked s))
    (count : s.reg 11#5 = 8#64) (stack : (s.reg 2#5).toNat % 16 = 0)
    (source : (byteLoan (s.reg 10#5) 8).Valid)
    (loaded : LoadedImage (readView s.mem layout.observed layout.observed) (loadBEAddress linked))
    (exec : ∀ offset width, offset + width ≤ Discv5.LoadBE.Image.riscv64Bytes.length →
      s.mem.canExec (loadBEAddress linked + BitVec.ofNat 64 offset) width = true)
    (readable : ∀ i < 8, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1 = true)
    (returnSeen : layout.observed (resumePC linked loadBESite))
    (boundary : LinuxBoundary (readView s.mem layout.observed layout.observed) ready
      (textRegion (loadBEAddress linked)) (byteLoan (s.reg 10#5) 8))
    (platform : PeerPlatform layout ordinary start initial)
    (system : SystemRegistersAgree start ready) (rights : SamePermission initial s)
    (metadata : RAMFrame ordinary start ready)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = 60) :
    let out := loadBEEnding (loadBEEntered linked s) loadBEPlan
    ∃ final, LoadBEObservedPath layout ordinary (loadBEAddress linked) ready peers loadBEPlan
      (Discv5.LoadBE.RISCV64.callTrace (loadBEAddress linked) (s.reg 10#5) 8) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree ready final ∧ RAMFrame ordinary ready final ∧
      out.pc = resumePC linked loadBESite ∧ out.mem = s.mem ∧
      (out.reg 10#5).toNat =
        Discv5.LoadBE.reference (Discv5.LoadBE.RISCV64.inputBytes
          (readView s.mem layout.observed layout.observed) (s.reg 10#5) 8) ∧
      (∀ event ∈ Discv5.LoadBE.RISCV64.callTrace (loadBEAddress linked) (s.reg 10#5) 8,
        Discv5.LoadBE.RISCV64.Granted (readView s.mem layout.observed layout.observed)
          (loadBEAddress linked) ready 8 event) := by
  let q := loadBEEntered linked s
  have entry := load_be_entry view count stack source loaded returnSeen boundary
  have address : Discv5.LoadBE.RISCV64.pointer ready = s.reg 10#5 := by
    have mapped := (view.regs.gprs 10).trans (congrArg some (entered_reg linked loadBESite s 10 (by decide)))
    have actual : ready.regs.get? .x10 = some (s.reg 10#5) := by
      simpa only [Option.map_id] using (show (ready.regs.get? .x10).map id = _ from mapped)
    simp [Discv5.LoadBE.RISCV64.pointer, actual]
  have countQ : q.reg 11#5 = 8#64 := (entered_reg linked loadBESite s 11 (by decide)).trans count
  have reads : ∀ i < 8, q.mem.canRead (q.reg 10#5 + BitVec.ofNat 64 i) 1 = true := by
    intro i inside
    rw [show q.reg 10#5 = s.reg 10#5 from entered_reg linked loadBESite s 10 (by decide)]
    exact readable i inside
  have run := load_be_plan_shape (load_be_entered_pc linked s) countQ reads
    (load_be_entered_link_alignment linked s).2
  obtain ⟨final, path, related, stable, frame, value, granted⟩ := scheduled_registered_load_be
    entry run.1 loaded exec platform view system rights metadata peers ticks
  have trace := load_be_plan_trace (load_be_entered_pc linked s) countQ reads
  rw [show q.reg 10#5 = s.reg 10#5 from entered_reg linked loadBESite s 10 (by decide)] at trace
  rw [trace] at path
  rw [address] at value granted
  exact ⟨final, path, related, stable, frame, run.2.1.trans (load_be_entered_link linked s), run.2.2, value, granted⟩

end Discv5.PacketDecode.RISCV64
