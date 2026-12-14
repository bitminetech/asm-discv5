import ImportedProofs.Discv5RandomRISCV64.Geometry

namespace Discv5.Random.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite SamePermission
  PeerLocalPath NativeEffects WrapperFetchPermission ObservedPeerSHAPath publicSHAObserve)

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

attribute [local irreducible] staged

theorem wrapped_fits (linked : LinkedImage) : (wrappedAddress linked).toNat + 156 ≤ 2^64 := by
  cases linked <;> decide

theorem wrapped_aligned (linked : LinkedImage) : (wrappedAddress linked).toNat % 4 = 0 := by
  cases linked <;> decide

theorem native_before_digest {linked : LinkedImage} {s : CPU}
    (pc : s.pc = wrappedAddress linked + 34#64) (positive : s.reg 19 ≠ 0)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 156 = true)
    (permitted : ∀ a ∈ prepareAccesses (guardState s), a.permitted (guardState s).mem = true) :
    LogicalLocalPath linked (wrappedAddress linked) s ([guard] ++ prepareBlock linked) (staged linked (guardState s)) ∧
      (staged linked (guardState s)).pc = callPC linked .sha := by
  obtain ⟨guardRun,next,_,memory⟩ := guard_stage pc (wrapped_fits linked) (wrapped_aligned linked) loaded executable
  rw [if_neg (show s.reg 19 ≠ 0#64 from positive)] at next
  obtain ⟨preparation,endPC⟩ := native_prepare permitted (wrapped_fits linked) (wrapped_aligned linked)
    next (memory.symm ▸ loaded) (memory.symm ▸ executable)
  exact ⟨guardRun.append preparation,endPC.trans (by cases linked <;> rfl)⟩

theorem scheduled_before_digest {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {initial : CPU} {entered machine : RegisterMachine} (linked : LinkedImage) (s : CPU)
    (pc : s.pc = wrappedAddress linked + 34#64) (positive : s.reg 19 ≠ 0)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 156 = true)
    (permitted : ∀ a ∈ prepareAccesses (guardState s), a.permitted (guardState s).mem = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (ready : SystemRegistersAgree entered machine) (permission : SamePermission initial s)
    (metadata : RAMFrame ordinary entered machine) (view : VirtualState layout machine s)
    (schedule : List (Option (PeerWrite layout ordinary))) (ticks : schedule.length = 21)
    (beforeChild : Option (PeerWrite layout ordinary)) :
    ∃ prefixDone child,
      ScheduledLocal layout ordinary linked (wrappedAddress linked) machine schedule
        ([guard] ++ prepareBlock linked) (wrapperObservations s ([guard] ++ prepareBlock linked)) prefixDone ∧
      PeerLocalPath layout ordinary prefixDone [beforeChild] [(shaEdge linked).instr] child ∧
      VirtualState layout child (shaEntered linked (guardState s)) ∧
      SamePermission s (shaEntered linked (guardState s)) ∧
      SystemRegistersAgree machine child ∧ RAMFrame ordinary machine child ∧ NativeEffects machine child ∧
      prefixDone.regs.get? .PC = some (wrappedAddress linked + BitVec.ofNat 64 (shaEdge linked).offset) := by
  have ticks' : schedule.length = ([guard] ++ prepareBlock linked).length := by
    rw [ticks]
    cases linked <;> decide +kernel
  obtain ⟨path,atChild⟩ := native_before_digest pc positive loaded executable permitted
  obtain ⟨wrapperLive,wrapperExec,localPerm⟩ := path.keeps_image loaded executable
  obtain ⟨pre,ran,mapped,system,ram⟩ := path.scheduled platform view ready permission metadata schedule ticks'
  have pos : (staged linked (guardState s)).pc =
      wrappedAddress linked + BitVec.ofNat 64 (shaEdge linked).offset := by
    exact atChild.trans (by cases linked <;> rfl)
  have explicit : shaEdge linked ∈ sites linked := member linked .sha
  obtain ⟨even,fetch⟩ := localFetchPermissions explicit pos (wrapped_fits linked)
    (wrapped_aligned linked) wrapperLive wrapperExec
  obtain ⟨child,jump,out,sysEnd,ramEnd,effects⟩ := enter_scheduled_child platform linked .sha atChild
    wrapperLive mapped (ready.trans system) (fun a => (permission a).trans (localPerm a))
    (metadata.trans ram) fetch even beforeChild
  refine ⟨pre,child,ran,jump,out,localPerm,system.trans sysEnd,ram.trans ramEnd,?_,
    mapped.regs.pc.trans (congrArg some pos)⟩
  exact ran.effects.trans ((Discv5.Reseed.RISCV64.applyPeer_effects _ _).trans effects)

end Discv5.Random.RISCV64
