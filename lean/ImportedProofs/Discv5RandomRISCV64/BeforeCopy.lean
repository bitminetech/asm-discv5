import ImportedProofs.Discv5RandomRISCV64.BeforeDigest

namespace Discv5.Random.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite SamePermission
  NativeEffects PeerLocalPath applyPeer_effects)

set_option maxRecDepth 1000000
set_option maxHeartbeats 3500000

theorem clamped_preserves (s : CPU) (r : Reg) (nz : r ≠ 0) (other : r ≠ 12) :
    (clamped s).reg r = s.reg r := by
  have after : (afterClamp s).reg r = (afterLimit s).reg r :=
    congrArg (fun values => ({s with regs := values} : CPU).reg r) (afterClamp_fields s).2.1
  have limit : (afterLimit s).reg r = s.reg r := by
    change ((s.advance 4).put 12 (s.reg 0 + 32#64)).reg r = _
    simp only [reg_put,if_neg nz,if_neg other,reg_advance]
  unfold clamped
  by_cases small : (s.reg 19#5).toNat < 32
  · rw [if_pos small]
    change (((afterClamp s).advance 2).put 12 _).reg r = s.reg r
    rw [reg_put,if_neg nz,if_neg other,reg_advance,after,limit]
  · rw [if_neg small]
    exact after.trans limit

theorem reduced_preserves (s : CPU) (r : Reg) (nz : r ≠ 0) (other : r ≠ 19) :
    (reduced s).reg r = s.reg r := by
  simp only [reduced,reg_put,if_neg nz,if_neg other,reg_advance]

theorem copy_arguments_preserve (linked : LinkedImage) (s : CPU) (r : Reg)
    (nz : r ≠ 0) (otherOut : r ≠ 10) (otherIn : r ≠ 11) :
    (copyPrepared linked s).reg r = s.reg r := by
  unfold copyPrepared
  rw [copyArgumentInstructions]
  change r ≠ 0#5 at nz
  change r ≠ 10#5 at otherOut
  change r ≠ 11#5 at otherIn
  simp (config := {decide := true}) [copyArgumentOps,run,Instruction.step,reg_put,reg_advance,
    if_neg nz,if_neg otherOut,if_neg otherIn]

def copyEntered (linked : LinkedImage) (afterSHA : CPU) : CPU :=
  enteredState linked .copy (copyPrepared linked (reduced (clamped afterSHA)))

theorem copy_geometry (linked : LinkedImage) (s : CPU) :
    (copyEntered linked s).reg 10 = s.reg 18 ∧ (copyEntered linked s).reg 11 = s.reg 2 + 176#64 ∧
    (copyEntered linked s).reg 12 = BitVec.ofNat 64 (portion s) ∧
    (copyEntered linked s).reg 19 = BitVec.ofNat 64 (remaining s - portion s) ∧
    (copyEntered linked s).mem = s.mem := by
  let mid := reduced (clamped s)
  have regs := copyArgumentRegisters linked mid
  have enterReg (r : Reg) (nz : r ≠ 0) (nor : r ≠ 1) :
      (copyEntered linked s).reg r = (copyPrepared linked mid).reg r := by
    change ((copyPrepared linked mid).put 1 (resumePC linked .copy)).reg r = _
    simp only [reg_put,if_neg nz,if_neg nor]
  have dst : mid.reg 18 = s.reg 18 :=
    (reduced_fields _).2.2.1.trans (clamped_preserves s 18 (by decide) (by decide))
  have sp : mid.reg 2 = s.reg 2 :=
    (reduced_fields _).2.2.2.2.1.trans (clamped_preserves s 2 (by decide) (by decide))
  have rest : mid.reg 19 = BitVec.ofNat 64 (remaining s - portion s) := by
    rw [← remaining_reduced s]
    change mid.reg 19 = BitVec.ofNat 64 (mid.reg 19).toNat
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact ⟨(enterReg 10 (by decide) (by decide)).trans (regs.1.trans dst),
    (enterReg 11 (by decide) (by decide)).trans (regs.2.1.trans (congrArg (· + 176#64) sp)),
    (enterReg 12 (by decide) (by decide)).trans (regs.2.2.1.trans (reduced_portion s)),
    (enterReg 19 (by decide) (by decide)).trans ((copy_arguments_preserve linked mid 19
      (by decide) (by decide) (by decide)).trans rest),
    regs.2.2.2.trans ((reduced_fields _).2.2.2.2.2.trans (clamped_fields _).2.2.2)⟩

attribute [local irreducible] clamped reduced copyPrepared

theorem scheduled_before_copy {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {initial : CPU} {entered machine : RegisterMachine} (linked : LinkedImage) (s : CPU)
    (pc : s.pc = wrappedAddress linked + 98#64)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 156 = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (ready : SystemRegistersAgree entered machine) (permission : SamePermission initial s)
    (metadata : RAMFrame ordinary entered machine) (view : VirtualState layout machine s)
    (before : List (Option (PeerWrite layout ordinary))) (beforeTicks : before.length = (clampSites s).length)
    (subtract : Option (PeerWrite layout ordinary))
    (args : List (Option (PeerWrite layout ordinary))) (argsTicks : args.length = 2)
    (beforeChild : Option (PeerWrite layout ordinary)) :
    ∃ clampDone subtractDone argumentsDone child,
      ScheduledLocal layout ordinary linked (wrappedAddress linked) machine before
        (clampSites s) (wrapperObservations s (clampSites s)) clampDone ∧
      PeerLocalPath layout ordinary clampDone [subtract] [subtractSite.instr] subtractDone ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) subtractDone args
        (copyArgumentsBlock linked) (wrapperObservations (reduced (clamped s)) (copyArgumentsBlock linked))
        argumentsDone ∧
      PeerLocalPath layout ordinary argumentsDone [beforeChild] [copyEdge.instr] child ∧
      VirtualState layout child (copyEntered linked s) ∧
      SamePermission s (copyEntered linked s) ∧
      SystemRegistersAgree machine child ∧ RAMFrame ordinary machine child ∧ NativeEffects machine child ∧
      clampDone.regs.get? .PC = some (wrappedAddress linked + BitVec.ofNat 64 subtractSite.offset) ∧
      argumentsDone.regs.get? .PC = some (wrappedAddress linked + BitVec.ofNat 64 copyEdge.offset) := by
  have fit := wrapped_fits linked
  have align := wrapped_aligned linked
  obtain ⟨clampPath,atSubtract⟩ := clamp_stage pc fit align loaded executable
  obtain ⟨clampLive,clampExec,clampPerm⟩ := clampPath.keeps_image loaded executable
  obtain ⟨clampDone,clampRan,clampView,clampSystem,clampRAM⟩ :=
    clampPath.scheduled platform view ready permission metadata before beforeTicks
  have subtractMember : subtractSite ∈ sites linked := by simp only [sites,List.mem_cons]; tauto
  obtain ⟨even,execution⟩ := localFetchPermissions subtractMember atSubtract fit align clampLive clampExec
  have permMid : SamePermission initial (clamped s) := fun a => (permission a).trans (clampPerm a)
  obtain ⟨subDone,subRan,subView,subSystem,subRAM,subEffects⟩ := subtract_scheduled platform atSubtract clampLive
    clampView (ready.trans clampSystem) permMid (metadata.trans clampRAM) execution even subtract
  have atArgs : (reduced (clamped s)).pc = wrappedAddress linked + 112#64 := by
    rw [(reduced_fields _).1,atSubtract,BitVec.add_assoc]
    rfl
  have subMem := (reduced_fields (clamped s)).2.2.2.2.2
  obtain ⟨argPath,atLink⟩ := nativeCopyArgs fit align atArgs (subMem.symm ▸ clampLive) (subMem.symm ▸ clampExec)
  have argCount : args.length = (copyArgumentsBlock linked).length := by
    rw [argsTicks]
    cases linked <;> decide +kernel
  obtain ⟨argsDone,argsRan,argsView,argsSystem,argsRAM⟩ := argPath.scheduled platform subView
    ((ready.trans clampSystem).trans subSystem) (fun a => by rw [subMem]; exact permMid a)
    ((metadata.trans clampRAM).trans subRAM) args argCount
  obtain ⟨argLive,argExec,argPerm⟩ := argPath.keeps_image (subMem.symm ▸ clampLive) (subMem.symm ▸ clampExec)
  have linkPC : (copyPrepared linked (reduced (clamped s))).pc = callPC linked .copy :=
    atLink.trans (by cases linked <;> rfl)
  have linkMember : copyEdge ∈ sites linked := member linked .copy
  obtain ⟨linkEven,linkExec⟩ := localFetchPermissions linkMember atLink fit align argLive argExec
  obtain ⟨child,jump,out,endSystem,endRAM,endEffects⟩ := enter_scheduled_child platform linked .copy linkPC
    argLive argsView (((ready.trans clampSystem).trans subSystem).trans argsSystem)
    (fun a => (by rw [subMem]; exact permMid a : initial.mem.perm a =
      (reduced (clamped s)).mem.perm a).trans (argPerm a))
    (((metadata.trans clampRAM).trans subRAM).trans argsRAM) linkExec linkEven beforeChild
  refine ⟨clampDone,subDone,argsDone,child,clampRan,subRan,argsRan,jump,out,?_,
    ((clampSystem.trans subSystem).trans argsSystem).trans endSystem,
    ((clampRAM.trans subRAM).trans argsRAM).trans endRAM,?_,
    clampView.regs.pc.trans (congrArg some atSubtract), argsView.regs.pc.trans (congrArg some atLink)⟩
  · intro a
    rw [(copy_geometry linked s).2.2.2.2]
  · have earlier := (clampRan.effects.trans ((applyPeer_effects _ _).trans subEffects)).trans argsRan.effects
    exact earlier.trans ((applyPeer_effects _ _).trans endEffects)

end Discv5.Random.RISCV64
