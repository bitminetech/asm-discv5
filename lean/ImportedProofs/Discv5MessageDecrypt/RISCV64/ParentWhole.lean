import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentLong

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList gcmAD)
open Crypto.Baseline (CallAccess)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerLocalPath PeerWrite SamePermission ScheduledCopyPath fetchGranules)
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

structure NativeEntry (layout : TranslatedMemory) (ordinary : Addr → Prop) (placement : Placement)
    (linked : LinkedImage) (s : CPU) (start : RegisterMachine) (packet : ByteList)
    (header : Header) (key : AES128Key) (capacity : Nat) : Prop where
  caller : ParentEntry linked s packet header key capacity
  platform : PeerPlatform layout ordinary start s
  view : VirtualState layout start s
  copy : CopyDeployment layout ordinary placement linked s start
  observation : ∀ p, layout.observed p → (parentScope linked s packet capacity).protected p

abbrev PeerPlan (layout : TranslatedMemory) (ordinary : Addr → Prop) := Nat → Option (PeerWrite layout ordinary)

def copyObservation (event : Discv5.Copy.RISCV64.Access) : List Access :=
  event.granules.map (fun (addr, width) => .fetch addr width) ++
  event.read.toList.map (fun addr => .read addr .byte) ++
  event.write.toList.map (fun addr => .write addr .byte)

def observeEdge (linked : LinkedImage) (target : Target) : List Access :=
  fetchGranules (callPC linked target) (edge linked target).encoding.width

def siteFetches (base : Addr) (block : List Site) : List Access :=
  block.flatMap (fun i => fetchGranules (base + BitVec.ofNat 64 i.offset) i.encoding.width)

def prefixEvents (linked : LinkedImage) (s : CPU) : List Access :=
  wrapperObservations s (prologue linked) ++ siteFetches (wrappedAddress linked) (guardSites linked (guardEntry linked s))

def returnEvents (linked : LinkedImage) (ready logicalMid : CPU) : List Access :=
  wrapperObservations ready (restore linked) ++ wrapperObservations logicalMid [finalReturnSite linked]

noncomputable def shortEvents (linked : LinkedImage) (s logicalMid : CPU) : List Access :=
  let g := guardChecked linked s
  wrapperObservations g [rejectStatusSite linked] ++ returnEvents linked (restoreRights s (rejectStatus.step g)) logicalMid

noncomputable def longEvents (linked : LinkedImage) (s copied gcmOut logicalMid : CPU) (packet : ByteList) (header : Header)
    (opening : List (List Access)) : List Access :=
  let g := guardChecked linked s
  let args := copyPreparation linked g
  wrapperObservations g (beforeCopy linked) ++ observeEdge linked .copy ++
    (publicTrace (destination linked .copy) (sealed packet.bytes header).size
      (args.reg 10#5) (args.reg 11#5)).flatMap copyObservation ++
    wrapperObservations copied (beforeOpen linked) ++ observeEdge linked .gcm ++ (opening.flatten.flatMap Discv5.Reseed.RISCV64.nativeObservation) ++
    siteFetches (wrappedAddress linked) (statusSites linked gcmOut) ++
    returnEvents linked (restoreRights s (translateNative gcmOut)) logicalMid

def PrefixRun (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage) (s : CPU)
    (packet : ByteList) (header : Header) (start : RegisterMachine) (schedule : PeerPlan layout ordinary)
    (tick : Nat) (afterGuard : RegisterMachine) : Prop :=
  ∃ mid, ScheduledLocal layout ordinary linked (wrappedAddress linked) start (peerSpan schedule tick 20)
      (prologue linked) (wrapperObservations s (prologue linked)) mid ∧
    PeerLocalPath layout ordinary mid (peerSpan schedule (tick+20) (guardTicks packet header))
      ((guardSites linked (guardEntry linked s)).map Site.instr) afterGuard

def ShortRun (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage) (s : CPU)
    (schedule : PeerPlan layout ordinary) (tick : Nat) (afterGuard final : RegisterMachine) (observations : List Access) : Prop :=
  let g := guardChecked linked s
  ∃ rejected mid logicalMid,
    ScheduledLocal layout ordinary linked (wrappedAddress linked) afterGuard [schedule tick]
      [rejectStatusSite linked] (wrapperObservations g [rejectStatusSite linked]) rejected ∧
    ScheduledLocal layout ordinary linked (wrappedAddress linked) rejected (peerSpan schedule (tick+1) 14)
      (restore linked) (wrapperObservations (restoreRights s (rejectStatus.step g)) (restore linked)) mid ∧
    ScheduledLocal layout ordinary linked (wrappedAddress linked) mid [schedule (tick+15)] [finalReturnSite linked]
      (wrapperObservations logicalMid [finalReturnSite linked]) final ∧
    observations = shortEvents linked s logicalMid

def LongRun (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage) (s : CPU)
    (packet : ByteList) (header : Header) (key : AES128Key) (capacity : Nat)
    (schedule : PeerPlan layout ordinary) (tick : Nat) (afterGuard final : RegisterMachine)
    (observations : List Access) : Prop :=
  let g := guardChecked linked s
  let args := copyPreparation linked g
  let openTick := tick + 12 + copyTicks packet header
  let calleeTick := openTick + 6
  ∃ target copyEntry copyExit opening entered returned,
    ∃ (copied gcmOut : CPU) (asts : List instruction) (call : Open.Invocation (gcmBase linked)) (events : List (List Access)),
      ScheduledLocal layout ordinary linked (wrappedAddress linked) afterGuard (peerSpan schedule tick 11)
        (beforeCopy linked) (wrapperObservations g (beforeCopy linked)) target ∧
      PeerLocalPath layout ordinary target [schedule (tick+11)] [(edge linked .copy).instr] copyEntry ∧
      ScheduledCopyPath layout ordinary (destination linked .copy) copyEntry
        (peerSpan schedule (tick+12) (copyTicks packet header))
        (publicTrace (destination linked .copy) (sealed packet.bytes header).size (args.reg 10#5) (args.reg 11#5)) copyExit ∧
      CopyStaged linked s g copied packet header ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) copyExit (peerSpan schedule openTick 5)
        (beforeOpen linked) (wrapperObservations copied (beforeOpen linked)) opening ∧
      PeerLocalPath layout ordinary opening [schedule (openTick+5)] [(edge linked .gcm).instr] entered ∧
      (let cpu := enteredState linked .gcm (openPreparation linked copied)
       OpenRegisters linked s cpu ∧ call.cpu = borrowedOpenCPU linked cpu capacity) ∧
      (wrapperOutputCapacity call.cpu).toNat = capacity ∧
      call.inputExtent = 1304 ∧ call.aadExtent = 536 ∧ call.outputExtent = capacity ∧
      call.key = key ∧ call.iv = header.nonce ∧
      call.sealed = sealedList packet.bytes header ∧ call.associated = associatedList header ∧
      call.reference = gcmAD key header.nonce (sealedList packet.bytes header) (associatedList header) capacity ∧
      Open.InvocationTrace call events ∧ events.length ≤ Open.budget call ∧
      (∀ group ∈ events, ∀ a ∈ group, ∀ e ∈ Discv5.Reseed.RISCV64.nativeObservation a,
        CallAccess call.scope (memoryEvent e)) ∧
      PeerLocalPath layout ordinary entered (peerSpan schedule calleeTick events.length) asts returned ∧
      gcmOut.reg 10#5 = BitVec.ofNat 64 call.reference.1 ∧
      ∃ translated mid logicalMid,
        let statusTick := calleeTick + events.length
        PeerLocalPath layout ordinary returned (peerSpan schedule statusTick (statusSites linked gcmOut).length)
          ((statusSites linked gcmOut).map Site.instr) translated ∧
        ScheduledLocal layout ordinary linked (wrappedAddress linked) translated
          (peerSpan schedule (statusTick+(statusSites linked gcmOut).length) 14) (restore linked)
          (wrapperObservations (restoreRights s (translateNative gcmOut)) (restore linked)) mid ∧
        ScheduledLocal layout ordinary linked (wrappedAddress linked) mid
          [schedule (statusTick+(statusSites linked gcmOut).length+14)] [finalReturnSite linked]
          (wrapperObservations logicalMid [finalReturnSite linked]) final ∧
        (translateNative gcmOut).reg 2#5 = privateStack s ∧
        observations = longEvents linked s copied gcmOut logicalMid packet header events

def WholeRun (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage) (s : CPU)
    (packet : ByteList) (header : Header) (key : AES128Key) (capacity : Nat) (start : RegisterMachine)
    (schedule : PeerPlan layout ordinary) (tick : Nat) (events : List Access) (final : RegisterMachine) : Prop :=
  ∃ afterGuard tail, PrefixRun layout ordinary linked s packet header start schedule tick afterGuard ∧
    events = prefixEvents linked s ++ tail ∧
    if (sealed packet.bytes header).size < 17 then
      ShortRun layout ordinary linked s schedule (tick+24) afterGuard final tail
    else LongRun layout ordinary linked s packet header key capacity schedule (tick+26) afterGuard final tail

theorem run_long_tail {layout : TranslatedMemory} {ordinary : Addr → Prop} {placement : Placement}
    {linked : LinkedImage} {s : CPU} {start afterGuard : RegisterMachine}
    {packet : ByteList} {header : Header} {key : AES128Key} {capacity : Nat}
    (native : NativeEntry layout ordinary placement linked s start packet header key capacity)
    (enough : 17 ≤ (sealed packet.bytes header).size) (view : VirtualState layout afterGuard (guardChecked linked s))
    (sys : SystemRegistersAgree start afterGuard) (frame : RAMFrame ordinary start afterGuard)
    (perms : SamePermission s (guardChecked linked s)) (schedule : PeerPlan layout ordinary) (tick : Nat) :
    ∃ events final out,
      LongRun layout ordinary linked s packet header key capacity schedule tick afterGuard final events ∧
      VirtualState layout final out ∧ SystemRegistersAgree start final ∧ RAMFrame ordinary start final ∧
      FinalResult linked s out packet header key capacity := by
  let gate := parent_gate native.caller
  let prepared := copy_prepare_ready native.caller gate enough
  obtain ⟨target, copyEntry, copyExit, copied, _, prep, callCopy, copyPath, staged, copiedView, copySys, copyRAM, rfl⟩ :=
    run_copy_stage native.caller gate prepared enough native.copy native.platform view sys perms frame schedule tick
  let openTick := tick + 12 + copyTicks packet header
  let calleeTick := openTick + 6
  obtain ⟨opening, entered, openPrep, openCall, regs, reached, childView, childPerm, childSys, childRAM⟩ :=
    run_open_entry native.caller staged native.platform copiedView copySys copyRAM schedule openTick
  obtain ⟨call, events, exactCPU, input, aadSize, output, keyEq, ivEq, sealedEq, aadEq, ref, shape, bound, access, run⟩ :=
    call_native_open native.caller regs reached native.platform childView childSys childPerm childRAM native.observation calleeTick
  obtain ⟨modelOut, gcmOut, returned, asts, retired, result, exactOut, resultView, resultPerm, preserved⟩ :=
    run (peerSpan schedule calleeTick events.length) (peerSpan_length _ _ _)
  obtain ⟨saves, outside, reserved⟩ := staged_open_frames staged (guard_registers linked s)
  have post := open_result native.caller enough regs saves outside reserved call exactCPU output sealedEq ref
    result exactOut resultPerm preserved
  obtain ⟨translated,u,out,mid,final,translatedPath,restorePath,returnPath,exited,finalSys,finalRAM,outcome⟩ :=
    run_status_return native.caller post native.platform resultView (childSys.trans result.system)
      resultPerm (childRAM.trans result.physical) (schedule := schedule) (tick := calleeTick + events.length)
  have status : gcmOut.reg 10#5 = BitVec.ofNat 64 call.reference.1 := exactOut.symm ▸ result.status
  have cap : (wrapperOutputCapacity call.cpu).toNat = capacity := by rw [exactCPU]; exact reached.capacityValue
  exact ⟨longEvents linked s copied gcmOut u packet header events,final,out,
    ⟨target,copyEntry,copyExit,opening,entered,returned,copied,gcmOut,asts,call,events,
    prep,callCopy,copyPath,staged,openPrep,openCall,⟨regs,exactCPU⟩,cap,input,aadSize,output,keyEq,ivEq,sealedEq,aadEq,ref,
    shape,bound,access,retired,status,translated,mid,u,translatedPath,restorePath,returnPath,post.ready.sp,rfl⟩,
    exited,finalSys,finalRAM,outcome⟩

theorem execute_wrapper {layout : TranslatedMemory} {ordinary : Addr → Prop} {placement : Placement}
    {linked : LinkedImage} {s : CPU} {start : RegisterMachine} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat}
    (native : NativeEntry layout ordinary placement linked s start packet header key capacity)
    (schedule : PeerPlan layout ordinary) (tick : Nat) :
    ∃ events final out,
      WholeRun layout ordinary linked s packet header key capacity start schedule tick events final ∧
      VirtualState layout final out ∧ SystemRegistersAgree start final ∧ RAMFrame ordinary start final ∧
      FinalResult linked s out packet header key capacity := by
  let gate := parent_gate native.caller
  obtain ⟨mid, after, prologuePath, guardPath, guardView, guardSys, guardRAM, guardPerm⟩ :=
    run_gate gate native.platform native.view schedule tick
  by_cases short : (sealed packet.bytes header).size < 17
  · obtain ⟨rejected,restored,final,u,out,code,restore,finish,view,sys,ram,result⟩ :=
      run_short_tail native.caller gate short (guard_registers linked s) native.platform
        guardView guardSys guardPerm guardRAM schedule (tick+24)
    exact ⟨_,final,out,⟨after,shortEvents linked s u,⟨mid,prologuePath,guardPath⟩,rfl,
      if_pos short ▸ ⟨rejected,restored,u,code,restore,finish,rfl⟩⟩,view,sys,ram,result⟩
  · obtain ⟨events,final,out,run,view,sys,ram,result⟩ := run_long_tail native (Nat.le_of_not_lt short) guardView
      guardSys guardRAM guardPerm schedule (tick+26)
    exact ⟨_,final,out,⟨after,events,⟨mid,prologuePath,guardPath⟩,rfl,if_neg short ▸ run⟩,view,sys,ram,result⟩

#print axioms execute_wrapper
end Discv5.MessageDecrypt.RISCV64
