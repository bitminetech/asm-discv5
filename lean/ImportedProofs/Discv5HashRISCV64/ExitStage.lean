import ImportedProofs.Discv5HashRISCV64.Pipeline

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site)
set_option maxHeartbeats 1800000
set_option maxRecDepth 1000000

def restoreBlock (linked : LinkedImage) : List Site := (endBlock linked).take 14

theorem restore_peer_run {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {initial s : CPU} {entered m : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (input : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (metadata : RAMFrame ordinary entered m) (permissions : SamePermission initial s)
    (pc : s.pc = wrappedAddress linked + 72#64)
    (code : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true)
    (stack : s.reg 2 = wrapperFrame initial) (geometry : PrefixGeometry initial)
    (returnEven : (initial.reg 1).toNat % 2 = 0)
    (slots : ∀ u ∈ saveLocations, s.mem.read64 (wrapperFrame initial + BitVec.ofNat 64 u.2) = initial.reg u.1)
    (granted : ∀ a ∈ saveLocations, s.mem.canRead (s.reg 2 + BitVec.ofNat 64 a.2) 8 = true)
    (peers : List (Option (PeerWrite layout ordinary)))
    (ticks : peers.length = (restoreBlock linked).length) (last : Option (PeerWrite layout ordinary)) :
    ∃ mid final,
      ScheduledLocal layout ordinary linked (wrappedAddress linked) m peers (restoreBlock linked)
        (restoreObservation linked initial) mid ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) mid [last] [siteAt linked 45]
        (retObservation linked) final ∧
      VirtualState layout final (restored linked s) ∧
      SystemRegistersAgree entered final ∧ RAMFrame ordinary entered final ∧
      (restored linked s).pc = initial.reg 1 ∧ (restored linked s).reg 2 = initial.reg 2 ∧
      (∀ u ∈ saveLocations, u.1 ≠ 0 → (restored linked s).reg u.1 = initial.reg u.1) ∧
      (restored linked s).mem = s.mem := by
  have aligned : (s.reg 2).toNat % 16 = 0 := stack ▸ frame_aligned geometry
  obtain ⟨path,returnPath,returnPC⟩ := restore_logical pc code executable aligned granted
  obtain ⟨_,_,retained⟩ := path.keeps_memory_authority code executable
  obtain ⟨mid,trace,view,currentSys,currentFrame⟩ :=
    path.scheduled platform input system permissions metadata peers ticks
  obtain ⟨final,lastTrace,lastView,lastSys,lastFrame⟩ :=
    returnPath.scheduled platform view (system.trans currentSys)
      (fun a => (permissions a).trans (retained a)) (metadata.trans currentFrame) [last] rfl
  rw [restore_observation path stack] at trace
  rw [return_observation returnPC] at lastTrace
  exact ⟨mid,final,trace,lastTrace,lastView,(system.trans currentSys).trans lastSys,
    (metadata.trans currentFrame).trans lastFrame, restore_abi linked initial s stack returnEven slots⟩

theorem sha_resume_peer {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {initial s : CPU} {entered m : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (input : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (metadata : RAMFrame ordinary entered m) (permissions : SamePermission initial s)
    (pc : s.pc = resumePC linked .sha)
    (code : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true)
    (peer : Option (PeerWrite layout ordinary)) :
    let next := (⟨.jump 6,2⟩ : Instruction).step s
    ∃ out, ScheduledLocal layout ordinary linked (wrappedAddress linked) m [peer] [siteAt linked 29]
        (resumeObservation linked .sha) out ∧
      VirtualState layout out next ∧ SystemRegistersAgree entered out ∧ RAMFrame ordinary entered out ∧
      next.pc = wrappedAddress linked + 72#64 ∧ next.regs = s.regs ∧ next.mem = s.mem := by
  obtain ⟨path,pos,regs,mem⟩ := sha_resume_logical pc code executable
  obtain ⟨out,trace,view,sys,frame⟩ :=
    path.scheduled platform input system permissions metadata [peer] rfl
  rw [jump_observation pc] at trace
  exact ⟨out,trace,view,system.trans sys,metadata.trans frame,pos,regs,mem⟩

end Discv5.Hash.RISCV64
