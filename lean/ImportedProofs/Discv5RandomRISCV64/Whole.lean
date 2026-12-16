import ImportedProofs.Discv5RandomRISCV64.Admission
import ImportedProofs.Discv5ReseedRISCV64.MemoryFrame

namespace Discv5.Random.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform SamePermission NativeEffects
  frame saveLocations saved_slot sameExec)

set_option maxRecDepth 20000
set_option maxHeartbeats 3800000

def entered (linked : LinkedImage) (s : CPU) : CPU :=
  run ((entryBlock linked).filterMap projectedInstruction) s

def exited (linked : LinkedImage) (s : CPU) : CPU :=
  (⟨.ret,2⟩ : Instruction).step (run ((restoreBlock linked).filterMap projectedInstruction) s)

def ticks (linked : LinkedImage) (s : CPU) : Nat :=
  (entryBlock linked).length + loopBudget (remaining (entered linked s)) +
  (restoreBlock linked ++ [returnSite]).length

structure EntryGrant (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (s : CPU) (machine : RegisterMachine) : Prop where
  view : VirtualState layout machine s
  platform : PeerPlatform layout ordinary machine s
  pc : s.pc = wrappedAddress linked
  loaded : WrapperLoaded linked (wrappedAddress linked) s.mem
  exec : s.mem.canExec (wrappedAddress linked) 156 = true
  slotsWrite : ∀ slot ∈ saveLocations,
    (Access.write (frame s + BitVec.ofNat 64 slot.2) .double).permitted s.mem = true
  slotsRead : ∀ slot ∈ saveLocations,
    (entered linked s).mem.canRead (frame s + BitVec.ofNat 64 slot.2) 8 = true
  returnEven : (s.reg 1).toNat % 2 = 0
  separate : BlockRegions (entered linked s)
  deployment : DeploymentGrant layout ordinary p linked (entered linked s) machine

inductive WrapperRun (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (s : CPU) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) → List Access → RegisterMachine → Prop where
  | intro {before top done after entryPeers body suffix stop observed}
      (enter : ScheduledLocal layout ordinary linked (wrappedAddress linked) before entryPeers
        (entryBlock linked) (wrapperObservations s (entryBlock linked)) top)
      (entryPath : LogicalLocalPath linked (wrappedAddress linked) s (entryBlock linked) (entered linked s))
      (loop : LoopRun layout ordinary p linked (entered linked s) top body observed stop done)
      (restorePath : LogicalLocalPath linked (wrappedAddress linked) stop
        (restoreBlock linked ++ [returnSite]) (exited linked stop))
      (leave : ScheduledLocal layout ordinary linked (wrappedAddress linked) done suffix
        (restoreBlock linked ++ [returnSite])
        (wrapperObservations stop (restoreBlock linked ++ [returnSite])) after) :
      WrapperRun layout ordinary p linked s before (entryPeers ++ body ++ suffix)
        (wrapperObservations s (entryBlock linked) ++ observed ++
          wrapperObservations stop (restoreBlock linked ++ [returnSite])) after

structure WrapperEffect (linked : LinkedImage) (s out : CPU) : Prop where
  ret : out.pc = s.reg 1
  stack : out.reg 2 = s.reg 2
  abi : ∀ slot ∈ saveLocations, slot.1 ≠ 0 → out.reg slot.1 = s.reg slot.1
  counter : out.mem.read64 (s.reg 10 + 144#64) =
    Reference.finalCounter (s.mem.read64 (s.reg 10 + 144#64)) (s.reg 12).toNat
  output : ∀ i < (s.reg 12).toNat,
    out.mem.read8 (s.reg 11 + BitVec.ofNat 64 i) =
      (Reference.outputByte
        (fun j : Fin 32 => s.mem.read8 (s.reg 10 + BitVec.ofNat 64 (112 + j.val)))
        (s.mem.read64 (s.reg 10 + 144#64)) i).toBitVec
  frame : ∀ a, ¬ (wholeFrame (entered linked s)).Contains a → ¬ (counterRegion (entered linked s)).Contains a →
    ¬ (outputRegion (entered linked s)).Contains a → out.mem.read8 a = s.mem.read8 a

theorem entered_frame {linked : LinkedImage} {s : CPU} (low : 480 ≤ ((entered linked s).reg 2).toNat)
    (high : ((entered linked s).reg 2).toNat + 208 ≤ 2^64) (a : Addr)
    (outside : ¬ (wholeFrame (entered linked s)).Contains a) :
    (entered linked s).mem.read8 a = s.mem.read8 a := by
  have stack : (entered linked s).reg 2 = frame s := (entry_registers linked s).1
  have transfer (act) (h : act ∈ Discv5.Reseed.RISCV64.dataTrace
      ((entryBlock linked).filterMap projectedInstruction) s) :
      ¬ Discv5.Reseed.RISCV64.writesAddress a act := by
    rw [entry_accesses] at h
    obtain ⟨slot,inside,rfl⟩ := List.mem_map.mp h
    rintro ⟨i,hi,eq⟩
    have slotFit : ∀ slot ∈ saveLocations, slot.2 + 8 ≤ 104 := by decide +kernel
    have hit := caller_region_contains_offset (localFrame (entered linked s)) high (slot.2 + i)
      (by change slot.2 + i < 208; have := slotFit slot inside; change i < 8 at hi; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at hit
    change (localFrame (entered linked s)).Contains ((entered linked s).reg 2 + _ + _) at hit
    rw [stack] at hit
    exact outside (eq.symm ▸ stack_region_inside _ low _ hit)
  unfold Arm64.Memory.read8 entered
  rw [Discv5.Reseed.RISCV64.local_frame _ _ _ transfer]

theorem local_fixed (code : List Instruction) (s : CPU)
    (test : code.all (fun i => i.op.destination != some 3 && i.op.destination != some 4) = true) :
    FixedPointers s (run code s) := by
  constructor
  · apply run_reg_unchanged
    intro i hi
    simpa using (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp test i hi)).1
  · apply run_reg_unchanged
    intro i hi
    simpa using (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp test i hi)).2

theorem enter_fixed (linked : LinkedImage) (s : CPU) : FixedPointers s (entered linked s) := by
  unfold entered
  rw [entry_instructions]
  apply local_fixed
  decide +kernel

theorem leave_fixed (linked : LinkedImage) (s : CPU) : FixedPointers s (exited linked s) := by
  have stable : FixedPointers s (run Discv5.Reseed.RISCV64.restoreOps s) :=
    local_fixed _ _ (by decide +kernel)
  rw [← restore_instructions linked,Discv5.Reseed.RISCV64.run_append] at stable
  exact stable

theorem run_wrapper_fixed {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {linked : LinkedImage} {s : CPU} {machine : RegisterMachine} (g : EntryGrant layout ordinary p linked s machine)
    (peers : List (Option (PeerWrite layout ordinary))) (length : peers.length = ticks linked s) :
    ∃ final out trace, WrapperRun layout ordinary p linked s machine peers trace final ∧
      WrapperEffect linked s out ∧ VirtualState layout final out ∧
      SystemRegistersAgree machine final ∧ RAMFrame ordinary machine final ∧ NativeEffects machine final ∧
      ScheduledSegment layout ordinary linked machine peers final ∧ FixedPointers s out := by
  let start := entered linked s
  have access : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace
      ((entryBlock linked).filterMap projectedInstruction) s, a.permitted s.mem = true := by
    rw [entry_accesses]
    intro a h
    obtain ⟨slot,seen,rfl⟩ := List.mem_map.mp h
    exact g.slotsWrite slot seen
  obtain ⟨entryPath,startPC⟩ := LogicalLocalPath.entry (wrapped_fits linked) (wrapped_aligned linked)
    g.pc g.loaded g.exec access
  have lay : peers.length = (entryBlock linked).length +
      (loopBudget (remaining start) + (restoreBlock linked ++ [returnSite]).length) := by
    rw [length,ticks,Nat.add_assoc]
  obtain ⟨entryPeers,later,l₁,ls,merge₁⟩ := split_exact peers lay
  obtain ⟨body,suffix,l₂,l₃,merge₂⟩ := split_exact later ls
  obtain ⟨top,enter,topView,topSystem,topRAM⟩ := entryPath.scheduled g.platform g.view
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) entryPeers l₁
  obtain ⟨startCode,startExec,startPerm⟩ := entryPath.keeps_image g.loaded g.exec
  obtain ⟨done,stop,observed,loop,effects,stopView,stopSystem,stopRAM,stopEffects,stopPerm,eager,segment,bodyFixed⟩ :=
    run_loop (g.deployment.loopAdmission startPerm) g.platform start top g.separate rfl rfl
      (fun _ h => h) (fun _ _ _ _ => rfl) startPC startCode startExec topSystem startPerm
      (fun _ h => h) topRAM topView body l₂
  obtain ⟨initialSP,root,cursor,count,mem⟩ := entry_registers linked s
  change start.reg 2 = frame s at initialSP
  change start.reg 9 = s.reg 10 at root
  change start.reg 18 = s.reg 11 at cursor
  change start.reg 19 = s.reg 12 at count
  change start.mem = Discv5.Reseed.RISCV64.savedMemory s at mem
  have sp : stop.reg 2 = frame s := effects.stack.trans initialSP
  have stackAlign : (stop.reg 2).toNat % 16 = 0 := by rw [effects.stack]; exact g.deployment.sha.aligned
  have stopCode : WrapperLoaded linked (wrappedAddress linked) stop.mem := by
    intro j hj
    let a := wrappedAddress linked + BitVec.ofNat 64 j
    have hit : (wrapperRegion linked).Contains a :=
      caller_region_contains_offset (wrapperRegion linked) (wrapped_fits linked) j
        (by change j < 156; rw [image_length] at hj; omega)
    exact (effects.frame a (fun h => g.deployment.wrapperStack a ⟨hit,h⟩)
      (fun h => g.deployment.wrapperState a ⟨hit,counter_inside_state g.separate.state a h⟩)
      (fun h => g.deployment.wrapperOutput a ⟨hit,h⟩)).trans (startCode j hj)
  have slotRead (slot) (seen : slot ∈ saveLocations) :
      stop.mem.canRead (stop.reg 2 + BitVec.ofNat 64 slot.2) 8 = true := by
    rw [sp]
    exact permission_canRead stopPerm eager _ _ (g.slotsRead slot seen)
  have slotValue (slot) (seen : slot ∈ saveLocations) :
      stop.mem.read64 (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
    have inFrame : ∀ slot ∈ saveLocations, slot.2 + 8 ≤ 104 := by decide +kernel
    have kept := effects.saved slot.2 (inFrame slot seen)
    rw [initialSP,mem] at kept
    exact kept.trans (saved_slot s slot seen)
  have restore := LogicalLocalPath.restore (wrapped_fits linked) (wrapped_aligned linked)
    effects.pc stopCode ((sameExec stopPerm _ _).trans startExec) stackAlign slotRead
  obtain ⟨final,leave,lastView,lastSystem,lastRAM⟩ := restore.scheduled g.platform stopView
    (topSystem.trans stopSystem) (fun a => (startPerm a).trans (stopPerm a))
    (topRAM.trans stopRAM) suffix l₃
  have abi := restore_registers linked s stop sp g.returnEven slotValue
  obtain ⟨ret,outSP,regs,outMem⟩ := abi
  have footprint (a : Addr) (outside : ¬ (wholeFrame start).Contains a) :
      start.mem.read8 a = s.mem.read8 a := entered_frame g.deployment.sha.bottom g.deployment.sha.top a outside
  have stateByte (a : Addr) (h : (stateRegion start).Contains a) :
      start.mem.read8 a = s.mem.read8 a := footprint a (fun hit => g.separate.stateStack a ⟨h,hit⟩)
  have startKey : keyBytes start =
      (fun j : Fin 32 => s.mem.read8 (s.reg 10 + BitVec.ofNat 64 (112 + j.val))) := by
    funext j
    unfold keyBytes keyAddress
    have hit := state_offset g.separate.state j.val (by have := j.isLt; omega)
    rw [← root]
    change start.mem.read8 (start.reg 9 + BitVec.ofNat 64 112 + BitVec.ofNat 64 j.val) = _
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact stateByte _ hit
  have startCounter : goldWord start 32 = s.mem.read64 (s.reg 10 + 144#64) := by
    change start.mem.read64 (start.reg 9 + 144#64) = s.mem.read64 _
    rw [← root]
    apply Discv5.Reseed.RISCV64.read64_of_bytes
    intro j
    apply stateByte
    change (stateRegion start).Contains (start.reg 9 + BitVec.ofNat 64 (112 + 32) + BitVec.ofNat 64 j.val)
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]
    exact state_offset g.separate.state _ (by have := j.isLt; omega)
  have startCount : remaining start = (s.reg 12).toNat := congrArg BitVec.toNat count
  refine ⟨final,exited linked stop,wrapperObservations s (entryBlock linked) ++ observed ++
    wrapperObservations stop (restoreBlock linked ++ [returnSite]),?_,⟨ret,outSP,regs,?_,?_,?_⟩,lastView,
    (topSystem.trans stopSystem).trans lastSystem,
    (topRAM.trans stopRAM).trans lastRAM,(enter.effects.trans stopEffects).trans leave.effects,?_,
    ((enter_fixed linked s).trans bodyFixed).trans (leave_fixed linked stop)⟩
  · have path := WrapperRun.intro enter entryPath loop restore leave
    rw [List.append_assoc,merge₂,merge₁] at path
    exact path
  · have h := effects.counter
    change stop.mem.read64 (stop.reg 9 + 144#64) = _ at h
    rw [effects.state,root,startCounter,startCount] at h
    exact (congrArg (fun m : Memory => m.read64 (s.reg 10 + 144#64)) outMem).trans h
  · intro i hi
    have h := effects.bytes i (startCount.symm ▸ hi)
    rw [cursor,startKey,startCounter] at h
    exact (congrArg (fun m : Memory => m.read8 (s.reg 11 + BitVec.ofNat 64 i)) outMem).trans h
  · intro a hs hc ho
    exact (congrArg (fun m : Memory => m.read8 a) outMem).trans ((effects.frame a hs hc ho).trans (footprint a hs))
  · have head : ScheduledSegment layout ordinary linked machine entryPeers top := .wrapper enter
    have full := (head.append segment).append (.wrapper leave)
    rw [List.append_assoc,merge₂,merge₁] at full
    exact full

theorem run_wrapper_traced {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {linked : LinkedImage} {s : CPU} {machine : RegisterMachine} (g : EntryGrant layout ordinary p linked s machine)
    (peers : List (Option (PeerWrite layout ordinary))) (length : peers.length = ticks linked s) :
    ∃ final out trace, WrapperRun layout ordinary p linked s machine peers trace final ∧
      WrapperEffect linked s out ∧ VirtualState layout final out ∧
      SystemRegistersAgree machine final ∧ RAMFrame ordinary machine final ∧ NativeEffects machine final ∧
      ScheduledSegment layout ordinary linked machine peers final := by
  obtain ⟨final,out,trace,run,effect,view,stable,ram,eff,segment,_⟩ := run_wrapper_fixed g peers length
  exact ⟨final,out,trace,run,effect,view,stable,ram,eff,segment⟩

theorem run_wrapper {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {linked : LinkedImage} {s : CPU} {machine : RegisterMachine} (g : EntryGrant layout ordinary p linked s machine)
    (peers : List (Option (PeerWrite layout ordinary))) (length : peers.length = ticks linked s) :
    ∃ final out trace, WrapperRun layout ordinary p linked s machine peers trace final ∧
      WrapperEffect linked s out ∧ VirtualState layout final out ∧
      SystemRegistersAgree machine final ∧ RAMFrame ordinary machine final ∧ NativeEffects machine final := by
  obtain ⟨final,out,trace,run,effect,view,stable,ram,eff,_⟩ := run_wrapper_traced g peers length
  exact ⟨final,out,trace,run,effect,view,stable,ram,eff⟩

end Discv5.Random.RISCV64
