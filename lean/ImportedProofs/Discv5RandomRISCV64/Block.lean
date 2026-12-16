import ImportedProofs.Discv5RandomRISCV64.DigestEffect

namespace Discv5.Random.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite SamePermission
  PeerLocalPath NativeEffects ObservedPeerSHAPath publicSHAObserve ScheduledCopyPath
  CopyObservationGranted nativeCopyObservation KeepsEager run_eager)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

attribute [local irreducible] staged copyEntered

structure BlockSchedule (layout : TranslatedMemory) (ordinary : Addr → Prop) (s : CPU) where
  prepare : List (Option (PeerWrite layout ordinary))
  shaJAL : Option (PeerWrite layout ordinary)
  sha : List (Option (PeerWrite layout ordinary))
  clamp : List (Option (PeerWrite layout ordinary))
  sub : Option (PeerWrite layout ordinary)
  args : List (Option (PeerWrite layout ordinary))
  copyJAL : Option (PeerWrite layout ordinary)
  copy : List (Option (PeerWrite layout ordinary))
  resume : List (Option (PeerWrite layout ordinary))
  prepareTicks : prepare.length = 21
  shaTicks : sha.length = callSteps 40
  clampTicks : clamp.length = (clampSites s).length
  argsTicks : args.length = 2
  copyTicks : copy.length = 7 * portion s + 2
  resumeTicks : resume.length = 2

def BlockSchedule.peers {layout : TranslatedMemory} {ordinary : Addr → Prop} {s : CPU}
    (plan : BlockSchedule layout ordinary s) : List (Option (PeerWrite layout ordinary)) :=
  plan.prepare ++ [plan.shaJAL] ++ plan.sha ++ plan.clamp ++ [plan.sub] ++ plan.args ++
    [plan.copyJAL] ++ plan.copy ++ plan.resume

structure LiveBlock (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (s initial : CPU) (entered : RegisterMachine) : Prop where
  prepare : ∀ a ∈ prepareAccesses (guardState s), a.permitted (guardState s).mem = true
  positive : s.reg 19 ≠ 0
  pc : s.pc = wrappedAddress linked + 34#64
  loaded : WrapperLoaded linked (wrappedAddress linked) s.mem
  execute : s.mem.canExec (wrappedAddress linked) 156 = true
  sha : SHARegionGrant linked (guardState s)
  stateValid : (stateRegion (guardState s)).Valid
  stateFrame : (localFrame (guardState s)).Disjoint (stateRegion (guardState s))
  stateSHA : (stateRegion (guardState s)).Disjoint (callerImage (shaAddress linked))
  stateWrapper : (stateRegion (guardState s)).Disjoint (wrapperRegion linked)
  stackWrapper : (wholeFrame (guardState s)).Disjoint (wrapperRegion linked)
  outputWrapper : ∀ j < (image linked).length, ∀ i < portion s,
    wrappedAddress linked + BitVec.ofNat 64 j ≠ s.reg 18 + BitVec.ofNat 64 i
  placement : ∀ a, ordinary a → p.ordinary a
  copy : ∀ digestOut q, CallResult (shaEntered linked (guardState s)) digestOut (message (guardState s)) →
    FrameResult (shaEntered linked (guardState s)) digestOut →
    VirtualState layout q (copyEntered linked digestOut) → SystemRegistersAgree entered q →
    RAMFrame ordinary entered q → CopyRegionGrant layout p linked (copyEntered linked digestOut) q

structure BlockObservation where
  prepare : List Access
  sha : List Access
  clamp : List Access
  args : List Access
  copy : List Discv5.Copy.RISCV64.Access
  resume : List Access

inductive BlockRun (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (s : CPU) (plan : BlockSchedule layout ordinary s) :
    RegisterMachine → BlockObservation → CPU → RegisterMachine → Prop where
  | intro {before prepared shain shaout clamped sub args copyin copied done : RegisterMachine}
      {out digestOut : CPU} {shaIns : List instruction} {clampTrace argTrace tailTrace : List Access}
      {copyEvents : List Discv5.Copy.RISCV64.Access}
      (prefixRun : ScheduledLocal layout ordinary linked (wrappedAddress linked) before plan.prepare
        ([guard] ++ prepareBlock linked) (wrapperObservations s ([guard] ++ prepareBlock linked)) prepared)
      (logical : LogicalLocalPath linked (wrappedAddress linked) s ([guard] ++ prepareBlock linked)
        (staged linked (guardState s)))
      (shaAdmission : CallerEntry (shaAddress linked) (shaEntered linked (guardState s)) (message (guardState s)) 64)
      (shaJump : PeerLocalPath layout ordinary prepared [plan.shaJAL] [(shaEdge linked).instr] shain)
      (shaRun : ObservedPeerSHAPath layout ordinary (shaAddress linked) shain plan.sha shaIns
        (publicSHAObserve (shaEntered linked (guardState s)) 40) shaout)
      (shaResult : CallResult (shaEntered linked (guardState s)) digestOut (message (guardState s)))
      (shaFrame : FrameResult (shaEntered linked (guardState s)) digestOut)
      (clampRun : ScheduledLocal layout ordinary linked (wrappedAddress linked) shaout plan.clamp
        (clampSites digestOut) clampTrace clamped)
      (subRun : PeerLocalPath layout ordinary clamped [plan.sub] [subtractSite.instr] sub)
      (argsRun : ScheduledLocal layout ordinary linked (wrappedAddress linked) sub plan.args
        (copyArgumentsBlock linked) argTrace args)
      (copyJump : PeerLocalPath layout ordinary args [plan.copyJAL] [copyEdge.instr] copyin)
      (copyRun : ScheduledCopyPath layout ordinary (copyAddress linked) copyin plan.copy copyEvents copied)
      (copyFrame : ∀ permitted, (∀ a, layout.owned a → permitted a) → allowsPeer permitted plan.copy →
        RAMFrame permitted copyin copied)
      (copyTrace : copyEvents = publicTrace (copyAddress linked) (portion s) (s.reg 18) (s.reg 2 + 176#64))
      (copyAccess : ∀ a ∈ copyEvents.flatMap nativeCopyObservation, CopyObservationGranted p (copyAddress linked) copyin a)
      (tailRun : ScheduledLocal layout ordinary linked (wrappedAddress linked) copied plan.resume
        [advanceDestination,loopBranch] tailTrace done)
      (copyEffect : CopyEffect linked digestOut out) :
      BlockRun layout ordinary p linked s plan before
        ⟨wrapperObservations s ([guard] ++ prepareBlock linked),
         publicSHAObserve (shaEntered linked (guardState s)) 40,clampTrace,argTrace,copyEvents,tailTrace⟩ out done

theorem guard_keeps (s : CPU) :
    (guardState s).regs = s.regs ∧ (guardState s).mem = s.mem := by
  unfold guardState
  simp only [Instruction.step]
  split <;> exact ⟨rfl,rfl⟩

theorem guard_reg (s : CPU) (r : Reg) : (guardState s).reg r = s.reg r := by
  unfold CPU.reg
  rw [(guard_keeps s).1]

theorem guard_portion (s : CPU) : portion (guardState s) = portion s := by
  unfold portion remaining
  rw [guard_reg]

theorem guard_clamp_length (s t : CPU) (same : s.reg 19 = t.reg 19) :
    (clampSites s).length = (clampSites t).length := by
  have same' : s.reg 19#5 = t.reg 19#5 := same
  simp only [clampSites,same']

/-- Retain the site and decode information an enclosing caller needs to splice
the actual scheduled path into its own first-return execution. -/
inductive ScheduledSegment (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) → RegisterMachine → Prop where
  | wrapper {m n ws code events}
      (run : ScheduledLocal layout ordinary linked (wrappedAddress linked) m ws code events n) :
      ScheduledSegment layout ordinary linked m ws n
  | single {m n w} {site : Discv5.LogDistance.RISCV64.Site}
      (member : site ∈ sites linked)
      (pc : m.regs.get? .PC = some (wrappedAddress linked + BitVec.ofNat 64 site.offset))
      (run : PeerLocalPath layout ordinary m [w] [site.instr] n) :
      ScheduledSegment layout ordinary linked m [w] n
  | sha {m n ws code events}
      (run : ObservedPeerSHAPath layout ordinary (shaAddress linked) m ws code events n) :
      ScheduledSegment layout ordinary linked m ws n
  | copy {m n ws events}
      (profile : ∀ q, SystemRegistersAgree m q → Discv5.Reseed.RISCV64.UserDecodeProfile q)
      (run : ScheduledCopyPath layout ordinary (copyAddress linked) m ws events n) :
      ScheduledSegment layout ordinary linked m ws n
  | append {m n t xs ys}
      (first : ScheduledSegment layout ordinary linked m xs n)
      (second : ScheduledSegment layout ordinary linked n ys t) :
      ScheduledSegment layout ordinary linked m (xs ++ ys) t

theorem to_digest_fixed (linked : LinkedImage) (s : CPU) :
    FixedPointers s (shaEntered linked (guardState s)) := by
  constructor
  · change ((staged linked (guardState s)).put 1 (resumePC linked .sha)).reg 3 = _
    rw [reg_put,if_neg (by decide),if_neg (by decide),
      staged_preserves _ _ _ (by decide) (by decide) (by decide) (by decide),guard_reg]
  · change ((staged linked (guardState s)).put 1 (resumePC linked .sha)).reg 4 = _
    rw [reg_put,if_neg (by decide),if_neg (by decide),
      staged_preserves _ _ _ (by decide) (by decide) (by decide) (by decide),guard_reg]

theorem run_block {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {linked : LinkedImage} {s initial : CPU} {entered machine : RegisterMachine}
    (grant : LiveBlock layout ordinary p linked s initial entered)
    (platform : PeerPlatform layout ordinary entered initial)
    (ready : SystemRegistersAgree entered machine) (permission : SamePermission initial s)
    (metadata : RAMFrame ordinary entered machine) (view : VirtualState layout machine s)
    (schedule : BlockSchedule layout ordinary s) :
    ∃ final out trace, BlockRun layout ordinary p linked s schedule machine trace out final ∧
      VirtualState layout final out ∧ SystemRegistersAgree machine final ∧
      RAMFrame ordinary machine final ∧ NativeEffects machine final ∧ SamePermission s out ∧ KeepsEager s.mem out.mem ∧
      ScheduledSegment layout ordinary linked machine schedule.peers final ∧ FixedPointers s out := by
  let start := guardState s
  have mem : start.mem = s.mem := (guard_keeps s).2
  obtain ⟨prepared,shaIn,prefixRun,shaJump,shaView,shaPermission,beforeSHA,beforeRAM,beforeEffects,shaPC⟩ :=
    scheduled_before_digest linked s grant.pc grant.positive grant.loaded grant.execute grant.prepare platform
      ready permission metadata view schedule.prepare schedule.prepareTicks schedule.shaJAL
  have admit := sha_geometry_from_regions linked start grant.sha grant.stateValid grant.stateFrame grant.stateSHA
  have apart := scratch_apart grant.sha.top grant.stateValid grant.stateFrame
  have shaEntry := sha_admitted linked start apart admit
  have logical := (native_before_digest grant.pc grant.positive grant.loaded grant.execute grant.prepare).1
  obtain ⟨digestMachine,digestOut,_ins,digestRun,_,digestView,digestResult,digestFrame,digestSystem,
      digestRAM,digestPermissions,digestEager⟩ :=
    scheduled_digest linked start apart admit platform (ready.trans beforeSHA)
      (fun a => (permission a).trans (shaPermission a)) (metadata.trans beforeRAM) shaView
      schedule.sha schedule.shaTicks
  obtain ⟨afterPC,sp,key,dest,count⟩ := sha_saved digestResult
  have digestPermission : SamePermission s digestOut := fun a => (shaPermission a).trans (digestPermissions a)
  have digestExecutable := (Discv5.Reseed.RISCV64.sameExec digestPermission _ _).trans grant.execute
  have digestImage : WrapperLoaded linked (wrappedAddress linked) digestOut.mem := by
    intro j within
    have valid : (wrapperRegion linked).Valid := wrapped_fits linked
    have inCode : (wrapperRegion linked).Contains (wrappedAddress linked + BitVec.ofNat 64 j) :=
      caller_region_contains_offset (wrapperRegion linked) valid j (by change j < 156; rw [image_length] at within; omega)
    have eq := digest_kept_region grant.sha digestFrame grant.stateValid grant.stateFrame
      (wrapperRegion linked) grant.stackWrapper grant.stateWrapper _ inCode
    exact eq.trans (mem.symm ▸ grant.loaded j within)
  have countEq : digestOut.reg 19 = s.reg 19 := count.trans (guard_reg _ _)
  have dstEq : digestOut.reg 18 = s.reg 18 := dest.trans (guard_reg _ _)
  have spEq : digestOut.reg 2 = s.reg 2 := sp.trans (guard_reg _ _)
  have sizeEq : portion digestOut = portion s := by
    unfold portion remaining
    rw [show digestOut.reg 19#5 = s.reg 19#5 from countEq]
  have clampTicks := schedule.clampTicks.trans (guard_clamp_length s digestOut countEq.symm)
  have copyTicks : schedule.copy.length = 7 * portion digestOut + 2 :=
    schedule.copyTicks.trans (congrArg (fun n => 7 * n + 2) sizeEq.symm)
  obtain ⟨clamped,sub,args,copyIn,clampRun,subRun,argsRun,copyJump,copyView,copyPerm,
      afterSystem,afterRAM,afterEffects,subPC,copyPC⟩ := scheduled_before_copy linked digestOut afterPC digestImage
      digestExecutable platform ((ready.trans beforeSHA).trans digestSystem)
      (fun a => (permission a).trans (digestPermission a)) ((metadata.trans beforeRAM).trans digestRAM)
      digestView schedule.clamp clampTicks schedule.sub schedule.args schedule.argsTicks schedule.copyJAL
  have g := grant.copy digestOut copyIn digestResult digestFrame copyView
    (((ready.trans beforeSHA).trans digestSystem).trans afterSystem)
    (((metadata.trans beforeRAM).trans digestRAM).trans afterRAM)
  have separate : ∀ j < (image linked).length, ∀ i < portion digestOut,
      wrappedAddress linked + BitVec.ofNat 64 j ≠ digestOut.reg 18 + BitVec.ofNat 64 i := by
    rw [dstEq,sizeEq]
    exact grant.outputWrapper
  obtain ⟨copied,final,out,events,tailTrace,copyRun,copyFrame,copyTrace,copyAccess,tailRun,last,copyEffect,
      endSystem,endRAM,endEffects,tailFixed⟩ := scheduled_copy_resume linked digestOut g platform
      (((ready.trans beforeSHA).trans digestSystem).trans afterSystem)
      (fun a => ((permission a).trans (digestPermission a)).trans (copyPerm a))
      (((metadata.trans beforeRAM).trans digestRAM).trans afterRAM) copyView grant.placement
      digestImage digestExecutable separate schedule.copy copyTicks schedule.resume schedule.resumeTicks
  have digestFixed : FixedPointers (shaEntered linked start) digestOut :=
    ⟨digestResult.untouched 3 (by decide),digestResult.untouched 4 (by decide)⟩
  have fixed := ((to_digest_fixed linked s).trans digestFixed).trans tailFixed
  rw [sizeEq,dstEq,spEq] at copyTrace
  refine ⟨final,out,_,.intro prefixRun logical shaEntry shaJump digestRun digestResult digestFrame clampRun subRun argsRun
    copyJump copyRun copyFrame copyTrace copyAccess tailRun copyEffect,last,
    ((beforeSHA.trans digestSystem).trans afterSystem).trans endSystem,
    ((beforeRAM.trans digestRAM).trans afterRAM).trans endRAM,
    ((beforeEffects.trans digestRun.nativeEffects).trans afterEffects).trans endEffects,
    fun a => (digestPermission a).trans (copyEffect.permissions a),?_,?_,fixed⟩
  case refine_2 =>
    have branch : subtractSite ∈ sites linked := by simp only [sites,List.mem_cons]; tauto
    have toCopy := ((ready.trans beforeSHA).trans digestSystem).trans afterSystem
    have start : ScheduledSegment layout ordinary linked machine schedule.prepare prepared := .wrapper prefixRun
    have jumped := start.append (.single (member linked .sha) shaPC shaJump)
    have hashed := (jumped.append (.sha digestRun)).append (.wrapper clampRun)
    have arguments := (hashed.append (.single branch subPC subRun)).append (.wrapper argsRun)
    have called := arguments.append (.single (member linked .copy) copyPC copyJump)
    have copied := called.append (.copy (fun _ stable => platform.native _ (toCopy.trans stable)) copyRun)
    exact copied.append (.wrapper tailRun)
  have stagedEager : KeepsEager start.mem (shaEntered linked start).mem := by
    change KeepsEager start.mem (staged linked start).mem
    unfold staged
    exact run_eager _ _
  rw [← mem]
  exact (stagedEager.trans digestEager).trans copyEffect.eager

end Discv5.Random.RISCV64
