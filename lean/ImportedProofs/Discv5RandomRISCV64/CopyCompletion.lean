import ImportedProofs.Discv5RandomRISCV64.Physical

namespace Discv5.Random.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite SamePermission
  ScheduledCopyPath projectedCPU projectedMemory projected_reg projected_permissions_rwx
  copy_virtual_state applyHistory_regs applyHistory_view applyHistory_system applyHistory_frame
  copy_system_stable frame_widen NativeEffects CopyObservationGranted nativeCopyObservation copyObservation_safe
  applyHistory KeepsEager projection_eager)
open Discv5.Copy.RISCV64 (Placement Entry Call Kept pointer sourcePointer link output publicTrace)

set_option maxRecDepth 1000000
set_option maxHeartbeats 2700000

attribute [local irreducible] copyEntered copyReturned

structure CopyEffect (linked : LinkedImage) (s out : CPU) : Prop where
  pc : out.pc = wrappedAddress linked + 34#64
  stack : out.reg 2 = s.reg 2
  key : out.reg 9 = s.reg 9
  cursor : out.reg 18 = s.reg 18 + BitVec.ofNat 64 (portion s)
  remainder : remaining out = remaining s - portion s
  copied : ∀ i < portion s, out.mem.read8 (s.reg 18 + BitVec.ofNat 64 i) =
    s.mem.read8 (s.reg 2 + 176#64 + BitVec.ofNat 64 i)
  outside : ∀ a, (∀ i < portion s, a ≠ s.reg 18 + BitVec.ofNat 64 i) → out.mem.read8 a = s.mem.read8 a
  permissions : SamePermission s out
  eager : KeepsEager s.mem out.mem

/-- The ELF global and thread pointers are fixed across every random block. -/
def FixedPointers (before after : CPU) : Prop :=
  after.reg 3 = before.reg 3 ∧ after.reg 4 = before.reg 4

theorem FixedPointers.trans {a b c : CPU} (h : FixedPointers a b) (k : FixedPointers b c) :
    FixedPointers a c := ⟨k.1.trans h.1,k.2.trans h.2⟩

theorem copy_fixed_pointers {layout : TranslatedMemory} {linked : LinkedImage}
    {machine out : RegisterMachine} {s : CPU}
    (view : VirtualState layout machine (copyEntered linked s)) (keep : Kept machine out) :
    FixedPointers s (jumpToGuard (copyReturned layout out (copyEntered linked s))) := by
  constructor
  · have h : machine.regs.get? .x3 = some ((copyEntered linked s).reg 3) := by
      simpa only [Option.map_id] using
        (show (machine.regs.get? .x3).map id = _ from view.regs.gprs 3)
    rw [guard_return_keeps _ 3 (by decide) (by decide)]
    unfold copyReturned
    rw [projected_reg]
    change ((out.regs.get? .x3).map id).getD 0 = _
    rw [keep.protectedRegisters .x3 rfl,h]
    exact copy_entered_preserves linked s 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · have h : machine.regs.get? .x4 = some ((copyEntered linked s).reg 4) := by
      simpa only [Option.map_id] using
        (show (machine.regs.get? .x4).map id = _ from view.regs.gprs 4)
    rw [guard_return_keeps _ 4 (by decide) (by decide)]
    unfold copyReturned
    rw [projected_reg]
    change ((out.regs.get? .x4).map id).getD 0 = _
    rw [keep.protectedRegisters .x4 rfl,h]
    exact copy_entered_preserves linked s 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

theorem scheduled_copy_resume {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {initial : CPU} {entered machine : RegisterMachine} (linked : LinkedImage)
    (s : CPU) (g : CopyRegionGrant layout p linked (copyEntered linked s) machine)
    (platform : PeerPlatform layout ordinary entered initial)
    (ready : SystemRegistersAgree entered machine) (permission : SamePermission initial (copyEntered linked s))
    (metadata : RAMFrame ordinary entered machine) (view : VirtualState layout machine (copyEntered linked s))
    (ordinaryMap : ∀ a, ordinary a → p.ordinary a)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 156 = true)
    (outputDisjoint : ∀ j < (image linked).length, ∀ i < portion s,
      wrappedAddress linked + BitVec.ofNat 64 j ≠ s.reg 18 + BitVec.ofNat 64 i)
    (peers : List (Option (PeerWrite layout ordinary))) (copyTicks : peers.length = 7 * portion s + 2)
    (resume : List (Option (PeerWrite layout ordinary))) (resumeTicks : resume.length = 2) :
    ∃ copied final out events trace,
      ScheduledCopyPath layout ordinary (copyAddress linked) machine peers events copied ∧
      (∀ permitted, (∀ a, layout.owned a → permitted a) → allowsPeer permitted peers →
        RAMFrame permitted machine copied) ∧
      events = publicTrace (copyAddress linked) (portion s) (s.reg 18) (s.reg 2 + 176#64) ∧
      (∀ a ∈ events.flatMap nativeCopyObservation, CopyObservationGranted p (copyAddress linked) machine a) ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) copied resume
        [advanceDestination,loopBranch] trace final ∧
      VirtualState layout final out ∧ CopyEffect linked s out ∧
      SystemRegistersAgree machine final ∧ RAMFrame ordinary machine final ∧ NativeEffects machine final ∧
      FixedPointers s out := by
  have regs := native_copy_registers view
  have geom := copy_geometry linked s
  have amount : (output machine).size = portion s := by
    rw [regs.2.2.1,geom.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    unfold portion
    omega
  obtain ⟨canonical,copied,events,call,ran,trace,kept,_,cop,_,_,_,frame⟩ :=
    scheduled_output_copy g.entry g.owned (g.peer ordinaryMap) peers (by rw [amount]; exact copyTicks)
  let serial := copyReturned layout canonical (copyEntered linked s)
  have serialView : VirtualState layout canonical serial := by
    unfold serial copyReturned
    exact copy_virtual_state g.entry call view
  have copiedView : VirtualState layout copied serial := cop.symm ▸ applyHistory_view _ serialView
  have copySystem : SystemRegistersAgree machine copied :=
    cop.symm ▸ (copy_system_stable kept).trans (applyHistory_system _ canonical)
  have copyFrame : RAMFrame ordinary machine copied :=
    cop.symm ▸ (frame_widen frame platform.ownsOrdinary).trans (applyHistory_frame _ canonical)
  obtain ⟨pc,cursor,sp,key,length⟩ := returned_registers g view call kept
  have mem : (copyEntered linked s).mem = s.mem := geom.2.2.2.2
  have held : SamePermission s serial := by
    intro a
    have h := returned_permission layout canonical (copyEntered linked s) a
    rwa [mem] at h
  have reopened : WrapperLoaded linked (wrappedAddress linked) serial.mem := by
    intro j within
    rw [show serial = copyReturned layout canonical (copyEntered linked s) from rfl]
    rw [copy_kept_byte g call view _ (by
      rw [amount,regs.1,geom.1]
      exact outputDisjoint j within),mem]
    exact loaded j within
  have exec : serial.mem.canExec (wrappedAddress linked) 156 = true :=
    (Discv5.Reseed.RISCV64.sameExec held _ _).trans executable
  obtain ⟨tail,atGuard,cursorDone,unchanged⟩ := resume_stage pc (wrapped_fits linked) (wrapped_aligned linked) reopened exec
  obtain ⟨final,tailRan,finalView,lastSystem,lastFrame⟩ := tail.scheduled platform copiedView
    (ready.trans copySystem) (fun a => (permission a).trans (returned_permission layout canonical _ a))
    (metadata.trans copyFrame) resume resumeTicks
  have resumeStack := (guard_return_keeps serial 2 (by decide) (by decide)).trans sp
  have resumeKey := (guard_return_keeps serial 9 (by decide) (by decide)).trans key
  have resumeSize : remaining (jumpToGuard serial) = remaining s - portion s := by
    unfold remaining at length ⊢
    rw [show (jumpToGuard serial).reg 19#5 = serial.reg 19#5 from
      guard_return_keeps serial 19 (by decide) (by decide)]
    exact length
  have result := resumed_memory g view call
  refine ⟨copied,final,jumpToGuard serial,events,_,ran,?_,?_,copyObservation_safe g.entry call,tailRan,finalView,
    ⟨atGuard,resumeStack,resumeKey,cursorDone.trans cursor,resumeSize,result.1,result.2,?_,?_⟩,
    copySystem.trans lastSystem,copyFrame.trans lastFrame,ran.nativeEffects.trans tailRan.effects,
    copy_fixed_pointers view kept⟩
  · intro permitted lease exterior
    exact cop.symm ▸ (frame_widen frame lease).trans
      (history_frame canonical peers.reverse (fun p h => exterior p (List.mem_reverse.mp h)))
  · rwa [amount,regs.1,geom.1,regs.2.1,geom.2.1] at trace
  · intro a
    rw [unchanged]
    exact held a
  · rw [unchanged]
    unfold copyReturned
    change KeepsEager s.mem (projectedMemory layout canonical (copyEntered linked s).mem)
    rw [mem]
    exact projection_eager _ _ _

end Discv5.Random.RISCV64
