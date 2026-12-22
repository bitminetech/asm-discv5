import ImportedProofs.Secp256k1Sign.CopyRISCV64
import ImportedProofs.Secp256k1Sign.ArgumentsRISCV64
import ImportedProofs.Discv5ReseedRISCV64.Eager

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Entry Call pointer sourcePointer output outputBacking WritableRegister)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite applyHistory applyPeer_view
  projectedCPU projectedMemory copy_virtual_state copy_output_cell copy_preserved_cell
  CopyPeerAuthority ScheduledCopyPath SamePermission NativeEffects applyPeer applyPeer_sys
  applyPeer_frame projected_permissions_rwx actualCopyTrace applyHistory_regs KeepsEager projection_eager)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

private theorem history_view {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m : RegisterMachine} {s : CPU} (view : VirtualState layout m s)
    (history : List (Option (PeerWrite layout ordinary))) :
    VirtualState layout (applyHistory history m) s := by
  induction history generalizing m with
  | nil => exact view
  | cons peer prior ih =>
    exact applyPeer_view (ih view) peer

theorem CopyEdge.project_return (copy : CopyEdge) {linked : LinkLayout} {base : Addr}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {m out : RegisterMachine} {s : CPU} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p (copy.address linked base) m)
    (call : Call (copy.address linked base) m out events)
    (view : VirtualState layout m s)
    (mapping : ∀ a, p.physical a = layout.backing a)
    (count : (output m).size = copy.size)
    (observedDestination : ∀ i < copy.size, layout.observed (pointer m + BitVec.ofNat 64 i))
    (observedSource : ∀ i < copy.size, layout.observed (sourcePointer m + BitVec.ofNat 64 i))
    (history : List (Option (PeerWrite layout ordinary))) :
    let after := projectedCPU out (projectedMemory layout out s.mem)
    VirtualState layout (applyHistory history out) after ∧
      (∀ i < copy.size, after.mem.read8 (pointer m + BitVec.ofNat 64 i) =
        s.mem.read8 (sourcePointer m + BitVec.ofNat 64 i)) ∧
      (∀ a, ¬outputBacking p m (layout.backing a).toNat → after.mem.read8 a = s.mem.read8 a) := by
  refine ⟨history_view (copy_virtual_state entry call view) history, ?_, ?_⟩
  · intro i inside
    exact copy_output_cell entry call view mapping i (count.symm ▸ inside)
      (observedDestination i inside) (observedSource i inside)
  · exact copy_preserved_cell entry call view

theorem CopyEdge.entered_arguments (copy : CopyEdge) {linked : LinkLayout} {base : Addr}
    {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m (copy.edge.entryState linked base (copy.edge.prepare s))) :
    pointer m = (copy.edge.argumentValues s).1 ∧
      sourcePointer m = (copy.edge.argumentValues s).2.1 ∧
      (output m).size = copy.size ∧
      Discv5.Copy.RISCV64.link m = (copy.edge.entryState linked base (copy.edge.prepare s)).reg 1 := by
  have dst := view.regs.gprs 10
  have src := view.regs.gprs 11
  have n := view.regs.gprs 12
  have link := view.regs.gprs 1
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl, Option.map_id] at dst
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl, Option.map_id] at src
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl, Option.map_id] at n
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl, Option.map_id] at link
  simp only [id_eq] at dst src n link
  have arguments := congrArg (fun values : Addr × Addr × Addr × Addr =>
    (values.1, values.2.1, values.2.2.1)) (copy.edge.arguments_effect s).1
  have computedCount : (copy.edge.argumentValues s).2.2.1.toNat = copy.size := by
    cases copy <;> rfl
  have args10 := congrArg Prod.fst arguments
  have args11 := congrArg (fun values => values.2.1) arguments
  have args12 := congrArg (fun values => values.2.2) arguments
  refine ⟨?_, ?_, ?_, by simp [Discv5.Copy.RISCV64.link, link]⟩
  · simpa (config := {decide := true}) [pointer, dst, Edge.entryState, CPU.put, CPU.reg] using args10
  · simpa (config := {decide := true}) [sourcePointer, src, Edge.entryState, CPU.put, CPU.reg] using args11
  · simp (config := {decide := true}) [output, Discv5.Copy.RISCV64.count, n, Edge.entryState,
      CPU.put, CPU.reg] at ⊢
    simpa only [CPU.reg] using (congrArg BitVec.toNat args12).trans computedCount

theorem copy_peer_authority {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m : RegisterMachine}
    (mapping : ∀ a, p.physical a = layout.backing a)
    (ordinaryRAM : ∀ a, ordinary a → p.ordinary a)
    (code : ∀ a, (Discv5.Copy.RISCV64.codeRegion base).Contains a → layout.observed a)
    (source : ∀ a, (Discv5.Copy.RISCV64.input m).Contains a → layout.observed a)
    (destination : ∀ i < (output m).size, layout.observed (pointer m + BitVec.ofNat 64 i))
    (peer : PeerWrite layout ordinary) :
    CopyPeerAuthority p base m peer := by
  refine ⟨ordinaryRAM _ peer.writable, ?_, ?_, ?_⟩
  · intro a within
    rw [mapping]
    exact peer.apart a (code a within)
  · intro a within
    rw [mapping]
    exact peer.apart a (source a within)
  · rintro ⟨i, within, hit⟩
    rw [mapping] at hit
    exact peer.apart _ (destination i within) (BitVec.eq_of_toNat_eq hit.symm)

theorem copy_outside_backing {layout : TranslatedMemory} {p : Placement} {m : RegisterMachine}
    {backing a : Addr} (mapping : ∀ q, p.physical q = layout.backing q)
    (destination : layout.StoreSpan (pointer m) backing (output m).size)
    (observed : layout.observed a)
    (outside : ∀ i < (output m).size, a ≠ pointer m + BitVec.ofNat 64 i) :
    ¬outputBacking p m (layout.backing a).toNat := by
  rintro ⟨i, within, hit⟩
  have actual : layout.backing a = backing + BitVec.ofNat 64 i := by
    rw [mapping, destination.consecutive i within] at hit
    exact BitVec.eq_of_toNat_eq hit
  exact outside i within (destination.exclusive i within a observed actual)

structure CopySaved (s after : CPU) : Prop where
  key : after.reg 9 = s.reg 9
  header : after.reg 18 = s.reg 18
  challenge : after.reg 19 = s.reg 19
  ephemeral : after.reg 20 = s.reg 20
  destination : after.reg 21 = s.reg 21
  output : after.reg 22 = s.reg 22
  gp : after.reg 3 = s.reg 3
  tp : after.reg 4 = s.reg 4
  s8 : after.reg 24 = s.reg 24
  s9 : after.reg 25 = s.reg 25

theorem CopyEdge.run_stage (copy : CopyEdge) {linked : LinkLayout} {base : Addr}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {m : RegisterMachine} {s : CPU}
    (entry : Entry p (copy.address linked base) m)
    (view : VirtualState layout m (copy.edge.entryState linked base (copy.edge.prepare s)))
    (pc : (copy.edge.prepare s).pc = base + BitVec.ofNat 64 (copy.edge.site linked).offset)
    (mapping : ∀ a, p.physical a = layout.backing a)
    (observedDestination : ∀ i < copy.size,
      layout.observed ((copy.edge.argumentValues s).1 + BitVec.ofNat 64 i))
    (observedSource : ∀ i < copy.size,
      layout.observed ((copy.edge.argumentValues s).2.1 + BitVec.ofNat 64 i))
    (owned : ∀ a, outputBacking p m a.toNat → ordinary a)
    (peers : List (Option (PeerWrite layout ordinary)))
    (permits : ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p (copy.address linked base) m peer)
    (ticks : peers.length = 7 * copy.size + 2) :
    ∃ out events after,
      Call (copy.address linked base) m out events ∧
      ScheduledCopyPath layout ordinary (copy.address linked base) m peers events (applyHistory peers.reverse out) ∧
      VirtualState layout (applyHistory peers.reverse out) after ∧
      after.pc = base + copy.resume ∧ after.reg 2 = s.reg 2 ∧ CopySaved s after ∧
      after.reg 10 = (copy.edge.argumentValues s).1 + BitVec.ofNat 64 copy.size ∧
      events = Discv5.Copy.RISCV64.publicTrace (copy.address linked base) copy.size
        (copy.edge.argumentValues s).1 (copy.edge.argumentValues s).2.1 ∧
      (∀ i < copy.size, after.mem.read8 ((copy.edge.argumentValues s).1 + BitVec.ofNat 64 i) =
        s.mem.read8 ((copy.edge.argumentValues s).2.1 + BitVec.ofNat 64 i)) ∧
      (∀ a, ¬outputBacking p m (layout.backing a).toNat → after.mem.read8 a = s.mem.read8 a) ∧
      SamePermission s after ∧ KeepsEager s.mem after.mem ∧ SystemRegistersAgree m (applyHistory peers.reverse out) ∧
      RAMFrame ordinary m (applyHistory peers.reverse out) ∧ NativeEffects m (applyHistory peers.reverse out) ∧
      (∀ r, WritableRegister r = false → (applyHistory peers.reverse out).regs.get? r = m.regs.get? r) := by
  obtain ⟨dst, src, count, link⟩ := copy.entered_arguments view
  obtain ⟨out, events, ran, scheduled, returned, effects⟩ :=
    copy.completed entry pc count link peers permits ticks
  have projection := copy.project_return entry ran view mapping count
    (by simpa only [dst] using observedDestination) (by simpa only [src] using observedSource) peers.reverse
  obtain ⟨afterView, copied, frame⟩ := projection
  have unchanged : (copy.edge.entryState linked base (copy.edge.prepare s)).mem = s.mem :=
    (copy.edge.arguments_effect s).2.2
  have transport (history : List (Option (PeerWrite layout ordinary))) :
      SystemRegistersAgree out (applyHistory history out) ∧ RAMFrame ordinary out (applyHistory history out) ∧
      NativeEffects out (applyHistory history out) := by
    induction history with
    | nil => exact ⟨fun _ _ => rfl, RAMFrame.refl _ _, NativeEffects.refl _⟩
    | cons peer prior ih =>
      obtain ⟨stable, frame, native⟩ := ih
      have peerEffects : NativeEffects (applyHistory prior out) (applyPeer (applyHistory prior out) peer) := by
        cases peer <;> exact ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨stable.trans (applyPeer_sys _ _), frame.trans (applyPeer_frame _ _), native.trans peerEffects⟩
  obtain ⟨stable, peerFrame, peerEffects⟩ := transport peers.reverse
  have kept := effects.2.2.1
  have serialFrame := effects.2.2.2.1
  have stableRegisters (r : Register) (saved : WritableRegister r = false) :
      (applyHistory peers.reverse out).regs.get? r = m.regs.get? r := by
    rw [applyHistory_regs]
    exact kept.protectedRegisters r saved
  refine ⟨out, events, _, ran, scheduled, afterView, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, stableRegisters⟩
  · exact Option.some.inj (afterView.regs.pc.symm.trans returned)
  · have getStack (q : RegisterMachine) : readGpr q 2 = (q.regs.get? .x2).map id := rfl
    have left := afterView.regs.gprs 2
    have right := view.regs.gprs 2
    rw [getStack, Option.map_id] at left right
    have stack := left.symm.trans (effects.1.trans right)
    have prepared := (copy.edge.arguments_effect s).2.1 2 (by decide) (by decide) (by decide) (by decide)
    refine (Option.some.inj stack).trans ?_
    simpa (config := {decide := true}) [Edge.entryState, CPU.put, CPU.reg] using prepared
  · have preserved (r : Reg) (native : Register) (type : RegisterType native = Addr)
        (saved : WritableRegister native = false)
        (lookup : ∀ q : RegisterMachine, readGpr q r = (q.regs.get? native).map (cast type))
        (linkReg : r ≠ 1) (a : r ≠ 10) (b : r ≠ 11) (c : r ≠ 12) (d : r ≠ 13) :
        (projectedCPU out (projectedMemory layout out
          (copy.edge.entryState linked base (copy.edge.prepare s)).mem)).reg r = s.reg r := by
      have old := view.regs.gprs r
      have new := afterView.regs.gprs r
      rw [lookup] at old new
      have regs := congrArg (Option.map (cast type)) (stableRegisters native saved)
      have before := (copy.edge.arguments_effect s).2.1 r a b c d
      have other : (1 : Nat) ≠ r.toNat := fun h => linkReg (BitVec.eq_of_toNat_eq h.symm)
      have entering : (copy.edge.entryState linked base (copy.edge.prepare s)).reg r = (copy.edge.prepare s).reg r := by
        simp [Edge.entryState, CPU.put, CPU.reg, other]
      exact (Option.some.inj (new.symm.trans (regs.trans old))).trans (entering.trans before)
    constructor
    · exact preserved 9 .x9 rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact preserved 18 .x18 rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact preserved 19 .x19 rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact preserved 20 .x20 rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact preserved 21 .x21 rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact preserved 22 .x22 rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact preserved 3 .x3 rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact preserved 4 .x4 rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact preserved 24 .x24 rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact preserved 25 .x25 rfl rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have cursor := afterView.regs.gprs 10
    rw [show readGpr (applyHistory peers.reverse out) 10 =
      ((applyHistory peers.reverse out).regs.get? .x10).map id from rfl, Option.map_id, id_eq] at cursor
    have length : Discv5.Copy.RISCV64.count m = BitVec.ofNat 64 copy.size := by
      simpa only [output, BitVec.ofNat_toNat] using congrArg (BitVec.ofNat 64) count
    exact (Option.some.inj (cursor.symm.trans effects.2.1)).trans (by rw [dst, length])
  · simpa only [count, dst, src] using actualCopyTrace entry ran
  · simpa only [dst, src, unchanged] using copied
  · simpa only [unchanged] using frame
  · intro a
    change s.mem.perm a = (projectedMemory layout out
      (copy.edge.entryState linked base (copy.edge.prepare s)).mem).perm a
    rw [unchanged, projected_permissions_rwx]
  · simpa only [unchanged] using projection_eager layout out (copy.edge.entryState linked base (copy.edge.prepare s)).mem
  · have serial : SystemRegistersAgree m out := by
      intro r system
      apply kept.protectedRegisters
      cases r <;> first | rfl | exact False.elim (system.1 rfl) |
        exact False.elim (system.2.1 rfl) | cases system.2.2
    exact serial.trans stable
  · have present := (_root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ entry ran).2.2.2.2.present
    have ram : RAMFrame ordinary m out :=
      ⟨fun a apart => serialFrame _ (fun h => apart (owned a h)),present⟩
    exact ram.trans peerFrame
  · exact (show NativeEffects m out from ⟨kept.effects, kept.tags, kept.choice, kept.counter⟩).trans peerEffects

end Discv5.IDSign.RISCV64
