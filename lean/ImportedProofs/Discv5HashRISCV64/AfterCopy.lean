import ImportedProofs.Discv5HashRISCV64.ByteList
import ImportedProofs.Discv5ReseedRISCV64.Eager

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projectedCPU projectedMemory projected_reg
  copy_virtual_state copy_output_cell copy_preserved_cell projected_permissions_rwx
  read64_of_bytes writesAddress local_frame PeerWrite CopyPeerAuthority ScheduledCopyPath applyHistory
  NativeEffects applyPeer applyPeer_view applyPeer_sys applyPeer_frame SamePermission)
open Discv5.Copy.RISCV64 (Placement Entry Call outputBacking)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.Reseed.RISCV64 (KeepsEager run_eager projection_eager)

set_option maxHeartbeats 1300000
attribute [local irreducible] prefixState copyEntered headerMemory
set_option maxRecDepth 1000000

structure CopyProjection (layout : TranslatedMemory) (p : Placement) (linked : LinkedImage)
    (s : CPU) (m : RegisterMachine) : Prop where
  mapping : ∀ a, p.physical a = layout.backing a
  source : ∀ i < (s.reg 11).toNat, layout.observed (s.reg 10 + BitVec.ofNat 64 i)
  destination : ∀ i < (s.reg 11).toNat, layout.observed (wrapperFrame s + 136#64 + BitVec.ofNat 64 i)
  sourceImmutable : ∀ i < (s.reg 11).toNat, ∀ a ∈ prefixWrites s,
    ¬writesAddress (s.reg 10 + BitVec.ofNat 64 i) a
  headerPreserved : ∀ j < 136, ¬outputBacking p m (layout.backing (wrapperFrame s + BitVec.ofNat 64 j)).toNat
  wrapperPreserved : ∀ j < 102, ¬outputBacking p m (layout.backing (wrappedAddress linked + BitVec.ofNat 64 j)).toNat

theorem copy_args_of_view {layout : TranslatedMemory} {linked : LinkedImage} {s : CPU} {m : RegisterMachine}
    (view : VirtualState layout m (copyEntered linked s)) :
    CopyArguments m (s.reg 10) (wrapperFrame s) (s.reg 11) := by
  obtain ⟨sp,_,_,dst,src,n,_⟩ := copyEntered_input linked s
  have d := view.regs.gprs 10
  have e := view.regs.gprs 11
  have count := view.regs.gprs 12
  have stack := view.regs.gprs 2
  rw [dst] at d
  rw [src] at e
  rw [n] at count
  rw [sp] at stack
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl, Option.map_id] at d
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl, Option.map_id] at e
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl, Option.map_id] at count
  rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl, Option.map_id] at stack
  exact ⟨d,e,count,stack⟩

theorem copied_header {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage} {s : CPU}
    {m out : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p (destination linked .copy) m) (call : Call (destination linked .copy) m out events)
    (view : VirtualState layout m (copyEntered linked s))
    (g : CopyProjection layout p linked s m) {slot : Nat} (fit : slot + 8 ≤ 136) :
    (copiedState layout out s).mem.read64 (wrapperFrame s + BitVec.ofNat 64 slot) =
      (headerMemory s).read64 (wrapperFrame s + BitVec.ofNat 64 slot) := by
  apply read64_of_bytes
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have gone := copy_preserved_cell entry call view (wrapperFrame s + BitVec.ofNat 64 (slot+(i : Fin 8).val))
    (g.headerPreserved _ (by have := i.isLt; omega))
  change (projectedMemory layout out (copyEntered linked s).mem).read8 _ = _ at gone
  rwa [copyEntered_memory] at gone

theorem copied_payload {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage} {s : CPU}
    {m out : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p (destination linked .copy) m) (call : Call (destination linked .copy) m out events)
    (view : VirtualState layout m (copyEntered linked s))
    (g : CopyProjection layout p linked s m) (i : Nat) (inside : i < (s.reg 11).toNat) :
    (copiedState layout out s).mem.read8 (wrapperFrame s + 136#64 + BitVec.ofNat 64 i) =
      s.mem.read8 (s.reg 10 + BitVec.ofNat 64 i) := by
  have args := copy_args_of_view view
  have dst : Discv5.Copy.RISCV64.pointer m = wrapperFrame s + 136#64 := by
    simp [Discv5.Copy.RISCV64.pointer, args.output]
  have src : Discv5.Copy.RISCV64.sourcePointer m = s.reg 10 := by
    simp [Discv5.Copy.RISCV64.sourcePointer, args.input]
  have count : (Discv5.Copy.RISCV64.output m).size = (s.reg 11).toNat := by
    simp [Discv5.Copy.RISCV64.output, Discv5.Copy.RISCV64.count, args.count]
  have d : layout.observed (Discv5.Copy.RISCV64.pointer m + BitVec.ofNat 64 i) := dst.symm ▸ g.destination i inside
  have e : layout.observed (Discv5.Copy.RISCV64.sourcePointer m + BitVec.ofNat 64 i) := src.symm ▸ g.source i inside
  have copied := copy_output_cell entry call view g.mapping i (count.symm ▸ inside) d e
  rw [dst,src,copyEntered_memory] at copied
  have retained := copy_memory_live linked s _ (g.sourceImmutable i inside)
  rw [copyEntered_memory] at retained
  exact copied.trans retained

theorem copied_byteList {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage} {s : CPU}
    {m out : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p (destination linked .copy) m) (call : Call (destination linked .copy) m out events)
    (view : VirtualState layout m (copyEntered linked s))
    (g : CopyProjection layout p linked s m) :
    EncodedByteList (copiedState layout out s).mem (wrapperFrame s + 112#64) (hashMessage s) := by
  have header := headers s
  refine ⟨(copied_header entry call view g (slot := 112) (by decide)).trans header.1,
    ?_,?_,?_⟩
  · change (copiedState layout out s).mem.read64 (wrapperFrame s + 112#64 + 8#64) = 24#64
    rw [BitVec.add_assoc]
    exact (copied_header entry call view g (slot := 120) (by decide)).trans header.2.1
  · change (copiedState layout out s).mem.read64 (wrapperFrame s + 112#64 + 16#64) =
      BitVec.ofNat 64 (hashMessage s).bytes.size
    rw [BitVec.add_assoc, message_size, BitVec.ofNat_toNat]
    exact (copied_header entry call view g (slot := 128) (by decide)).trans header.2.2
  · intro i
    have bounded : i.val < (s.reg 11).toNat := by simpa only [message_size] using i.isLt
    have bytes := copied_payload entry call view g i.val bounded
    have get := message_byte s ⟨i.val,bounded⟩
    change (copiedState layout out s).mem.read8 (wrapperFrame s + 112#64 +
      BitVec.ofNat 64 ((hashMessage s).offset+(i.val : Nat))) = ( (hashMessage s).bytes[i.val]!).toBitVec
    rw [show (hashMessage s).offset = 24 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [BitVec.add_assoc (wrapperFrame s) 112#64 24#64, show 112#64 + 24#64 = 136#64 from rfl]
    exact bytes.trans get.symm

theorem copied_register {layout : TranslatedMemory} {linked : LinkedImage} {s : CPU}
    {m out : RegisterMachine} (view : VirtualState layout m (copyEntered linked s))
    (kept : Discv5.Copy.RISCV64.Kept m out) (r : Reg) (native : Register) (h : RegisterType native = Addr)
    (protectedReg : Discv5.Copy.RISCV64.WritableRegister native = false)
    (lookup : ∀ q : RegisterMachine, readGpr q r = (q.regs.get? native).map (cast h)) :
    (copiedState layout out s).reg r = (copyEntered linked s).reg r := by
  change (projectedCPU out _).reg r = _
  rw [projected_reg, lookup, kept.protectedRegisters native protectedReg, ← lookup, view.regs.gprs]
  rfl

theorem copied_registers {layout : TranslatedMemory} {linked : LinkedImage} {s : CPU}
    {m out : RegisterMachine} (view : VirtualState layout m (copyEntered linked s))
    (kept : Discv5.Copy.RISCV64.Kept m out) :
    (copiedState layout out s).reg 2 = wrapperFrame s ∧
    (copiedState layout out s).reg 9 = s.reg 12 ∧ (copiedState layout out s).reg 18 = s.reg 13 := by
  obtain ⟨sp,digest,selector,_⟩ := copyEntered_input linked s
  exact ⟨(copied_register view kept 2 .x2 rfl rfl (fun _ => rfl)).trans sp,
    (copied_register view kept 9 .x9 rfl rfl (fun _ => rfl)).trans digest,
    (copied_register view kept 18 .x18 rfl rfl (fun _ => rfl)).trans selector⟩

theorem copied_live_image {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage} {s : CPU}
    {m out : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p (destination linked .copy) m) (call : Call (destination linked .copy) m out events)
    (view : VirtualState layout m (copyEntered linked s)) (g : CopyProjection layout p linked s m)
    (loaded : WrapperLoaded linked (wrappedAddress linked) (copyEntered linked s).mem) :
    WrapperLoaded linked (wrappedAddress linked) (copiedState layout out s).mem := by
  intro j within
  have old := loaded j within
  rw [copyEntered_memory] at old
  rw [byte_extents] at within
  let address := wrappedAddress linked + BitVec.ofNat 64 j
  have stable := copy_preserved_cell entry call view address (g.wrapperPreserved j within)
  rw [copyEntered_memory] at stable
  exact stable.trans old

theorem copied_saved {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage} {s : CPU}
    {m out : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p (destination linked .copy) m) (call : Call (destination linked .copy) m out events)
    (view : VirtualState layout m (copyEntered linked s)) (g : CopyProjection layout p linked s m)
    (slot : Reg × Nat) (member : slot ∈ saveLocations) :
    (copiedState layout out s).mem.read64 (wrapperFrame s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
  have span : ∀ x ∈ saveLocations, x.2 + 8 ≤ 136 := by decide +kernel
  exact (copied_header entry call view g (span slot member)).trans (saved_slot s slot member)

theorem copy_prefix_permissions {linked : LinkedImage} (s : CPU) :
    SamePermission s (copyEntered linked s) := by
  intro a
  rw [copyEntered_memory, ← prefix_mem linked s]
  have preserves (code : List Instruction) (initial : CPU) :
      initial.mem.perm a = (run code initial).mem.perm a := by
    induction code generalizing initial with
    | nil => rfl
    | cons head tail ih =>
      rw [Discv5.Reseed.RISCV64.run_cons, ← ih]
      exact Discv5.Reseed.RISCV64.step_keeps_permissions _ _ _
  rw [prefixState]
  exact preserves (prefixOps linked) s

theorem copied_keeps_eager (layout : Discv5.Reseed.RISCV64.TranslatedMemory)
    (out : RegisterMachine) (s : CPU) : KeepsEager s.mem (copiedState layout out s).mem := by
  apply KeepsEager.trans (b := (headerMemory s))
  · rw [← prefix_mem .runner,prefixState]
    exact run_eager _ _
  · exact projection_eager _ _ _

theorem copy_stage {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {linked : LinkedImage} {s : CPU} {m : RegisterMachine}
    (entry : Entry p (destination linked .copy) m)
    (view : VirtualState layout m (copyEntered linked s))
    (geometry : CopyProjection layout p linked s m)
    (loaded : WrapperLoaded linked (wrappedAddress linked) (copyEntered linked s).mem)
    (owned : ∀ a, outputBacking p m a.toNat → ordinary a)
    (permits : ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p (destination linked .copy) m peer)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = 7 * (s.reg 11).toNat + 2) :
    ∃ native logical events,
      ScheduledCopyPath layout ordinary (destination linked .copy) m peers events native ∧
      events = Discv5.Copy.RISCV64.publicTrace (destination linked .copy) (s.reg 11).toNat
        (wrapperFrame s + 136#64) (s.reg 10) ∧
      VirtualState layout native logical ∧
      EncodedByteList logical.mem (wrapperFrame s + 112#64) (hashMessage s) ∧
      logical.pc = resumePC linked .copy ∧ logical.reg 2 = wrapperFrame s ∧
      logical.reg 9 = s.reg 12 ∧ logical.reg 18 = s.reg 13 ∧
      WrapperLoaded linked (wrappedAddress linked) logical.mem ∧ SamePermission s logical ∧
      (∀ slot ∈ saveLocations, logical.mem.read64 (wrapperFrame s + BitVec.ofNat 64 slot.2) = s.reg slot.1) ∧
      (∀ a, ¬outputBacking p m (layout.backing a).toNat → logical.mem.read8 a = (headerMemory s).read8 a) ∧
      KeepsEager s.mem logical.mem ∧
      SystemRegistersAgree m native ∧ RAMFrame ordinary m native ∧ NativeEffects m native := by
  obtain ⟨out,events,call,ran,trace,_,pc,kept,_⟩ :=
    actual_hash_copy entry (copy_args_of_view view) peers permits ticks
  have canonical := copy_virtual_state entry call view
  rw [copyEntered_memory] at canonical
  have canonicalView : VirtualState layout out (copiedState layout out s) := canonical
  have transport (l : List (Option (PeerWrite layout ordinary))) :
      VirtualState layout (applyHistory l out) (copiedState layout out s) ∧
      SystemRegistersAgree out (applyHistory l out) ∧ RAMFrame ordinary out (applyHistory l out) ∧
      NativeEffects out (applyHistory l out) := by
    induction l with
    | nil => exact ⟨canonicalView, fun _ _ => rfl, RAMFrame.refl _ _, NativeEffects.refl _⟩
    | cons peer rest ih =>
      obtain ⟨mapped,stable,frame,effects⟩ := ih
      have unchanged : NativeEffects (applyHistory rest out) (applyPeer (applyHistory rest out) peer) := by
        cases peer <;> exact ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨applyPeer_view mapped peer,stable.trans (applyPeer_sys _ _),
        frame.trans (applyPeer_frame _ _),effects.trans unchanged⟩
  obtain ⟨mapped,stable,threadFrame,peerEffects⟩ := transport peers.reverse
  obtain ⟨sp,digest,selector⟩ := copied_registers view kept
  refine ⟨_,_,events,ran,trace,mapped,copied_byteList entry call view geometry,?_,sp,digest,selector,
    copied_live_image entry call view geometry loaded,?_,copied_saved entry call view geometry,?_,copied_keeps_eager layout out s,?_,?_,?_⟩
  · have next := view.regs.gprs 1
    rw [(copyEntered_input linked s).2.2.2.2.2.2,
      show readGpr m 1 = (m.regs.get? .x1).map id from rfl, Option.map_id] at next
    change m.regs.get? .x1 = some (resumePC linked .copy) at next
    rw [Discv5.Copy.RISCV64.link,next] at pc
    exact Option.some.inj (mapped.regs.pc.symm.trans pc)
  · intro a
    have saved := copy_prefix_permissions (linked := linked) s a
    rw [copyEntered_memory] at saved
    exact saved.trans (projected_permissions_rwx layout out (headerMemory s) a).symm
  · intro a outside
    have saved := copy_preserved_cell entry call view a outside
    rw [copyEntered_memory] at saved
    exact saved
  · have unchanged : SystemRegistersAgree m out := by
      intro r sys
      apply kept.protectedRegisters
      cases r <;> first | rfl | exact False.elim (sys.1 rfl) | exact False.elim (sys.2.1 rfl) | cases sys.2.2
    exact unchanged.trans stable
  · have safety := _root_.RISCV64.discv5_copy.equal.memorySafety p (destination linked .copy) m out events entry call
    obtain ⟨_,_,_,frame,ram⟩ := safety
    have stableMem : RAMFrame ordinary m out := ⟨fun a apart => frame _ (fun h => apart (owned a h)),ram.present⟩
    exact stableMem.trans threadFrame
  · exact (show NativeEffects m out from ⟨kept.effects,kept.tags,kept.choice,kept.counter⟩).trans peerEffects

#print axioms copy_stage

end Discv5.Hash.RISCV64
