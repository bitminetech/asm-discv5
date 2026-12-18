import ImportedProofs.Discv5SendWhoareyouRISCV64.Children
import ImportedProofs.Discv5ReseedRISCV64.PostCopy
import ImportedProofs.Discv5ReseedRISCV64.CopySchedule

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

theorem copy_peer_authority {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Discv5.Copy.RISCV64.Placement} {base : Addr} {m : RegisterMachine}
    (mapping : ∀ a, p.physical a = layout.backing a)
    (ordinaryRAM : ∀ a, ordinary a → p.ordinary a)
    (code : ∀ a, (Discv5.Copy.RISCV64.codeRegion base).Contains a → layout.observed a)
    (input : ∀ a, (Discv5.Copy.RISCV64.input m).Contains a → layout.observed a)
    (output : ∀ i < (Discv5.Copy.RISCV64.output m).size,
      layout.observed (Discv5.Copy.RISCV64.pointer m + BitVec.ofNat 64 i))
    (peer : PeerWrite layout ordinary) : CopyPeerAuthority p base m peer := by
  refine ⟨ordinaryRAM _ peer.writable, ?_, ?_, ?_⟩
  · intro a inside
    simpa only [mapping] using peer.apart a (code a inside)
  · intro a inside
    simpa only [mapping] using peer.apart a (input a inside)
  · rintro ⟨i, inside, collision⟩
    rw [mapping] at collision
    exact peer.apart _ (output i inside) (BitVec.eq_of_toNat_eq collision.symm)

theorem history_view {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m : RegisterMachine} {s : CPU} (view : VirtualState layout m s)
    (history : List (Option (PeerWrite layout ordinary))) :
    VirtualState layout (applyHistory history m) s := by
  induction history with
  | nil => exact view
  | cons p tail ih => exact applyPeer_view ih p

theorem history_system {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (m : RegisterMachine) (history : List (Option (PeerWrite layout ordinary))) :
    SystemRegistersAgree m (applyHistory history m) := by
  induction history with
  | nil => exact fun _ _ => rfl
  | cons p tail ih => exact ih.trans (applyPeer_sys _ p)

theorem history_frame {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (m : RegisterMachine) (history : List (Option (PeerWrite layout ordinary))) :
    RAMFrame ordinary m (applyHistory history m) := by
  induction history with
  | nil => exact RAMFrame.refl _ _
  | cons p tail ih => exact ih.trans (applyPeer_frame _ p)

theorem linked_copy_stage {binary : Binary} {base : Addr} {call : Callee} {s : CPU}
    {layout : TranslatedMemory} {before child : RegisterMachine}
    (linked : LinkedCall binary base call s layout before child)
    {p : Discv5.Copy.RISCV64.Placement} {ordinary : Addr → Prop}
    (entry : Discv5.Copy.RISCV64.Entry p (call.target binary base) child)
    (mapping : ∀ a, p.physical a = layout.backing a)
    (permits : ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p (call.target binary base) child peer) :
    ∃ out events,
      let result := projectedCPU out (projectedMemory layout out s.mem)
      Discv5.Copy.RISCV64.Call (call.target binary base) child out events ∧
      result.pc = call.resume base ∧ VirtualState layout out result ∧
      events.length = 7 * (Discv5.Copy.RISCV64.output child).size + 2 ∧
      RAMFrame p.ordinary child out ∧ SystemRegistersAgree child out ∧
      (∀ i < (Discv5.Copy.RISCV64.output child).size,
        layout.observed (Discv5.Copy.RISCV64.pointer child + BitVec.ofNat 64 i) →
        layout.observed (Discv5.Copy.RISCV64.sourcePointer child + BitVec.ofNat 64 i) →
        result.mem.read8 (Discv5.Copy.RISCV64.pointer child + BitVec.ofNat 64 i) =
          s.mem.read8 (Discv5.Copy.RISCV64.sourcePointer child + BitVec.ofNat 64 i)) ∧
      (∀ x, ¬Discv5.Copy.RISCV64.outputBacking p child (layout.backing x).toNat →
        result.mem.read8 x = s.mem.read8 x) ∧
      (∀ x, result.mem.rawPerm x = s.mem.rawPerm x) ∧
      result.reg 10 = Discv5.Copy.RISCV64.pointer child + Discv5.Copy.RISCV64.count child ∧
      (∀ r ∈ ([1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg),
        result.reg r = s.reg r ∨ r = 1) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ScheduledCopyPath layout ordinary (call.target binary base) child peers events
          (applyHistory peers.reverse out) := by
  obtain ⟨out, events, run, cost, pc, kept, frame, _, result⟩ := linked_copy linked entry
  have view := copy_virtual_state entry run linked.afterView
  have ret : (projectedCPU out (projectedMemory layout out s.mem)).reg 10 =
      Discv5.Copy.RISCV64.pointer child + Discv5.Copy.RISCV64.count child := by
    rw [projected_reg, show readGpr out 10 = (out.regs.get? .x10).map id from rfl, result]
    rfl
  refine ⟨out, events, run, ?_, ?_, cost, frame, copy_system_stable kept, ?_, ?_, ?_, ret, ?_, ?_⟩
  · change (out.regs.get? .PC).getD 0 = _
    rw [pc]
    rfl
  · exact view
  · intro i inside dst src
    exact copy_output_cell entry run linked.afterView mapping i inside dst src
  · intro x outside
    exact copy_preserved_cell entry run linked.afterView x outside
  · exact projected_permissions layout out s.mem
  · intro r present
    have safe : (readGpr out r) = (readGpr child r) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        unfold readGpr
        simp (config := {decide := true}) only [if_false]
        rw [kept.protectedRegisters _ rfl]
    by_cases link : r = 1#5
    · exact .inr link
    · left
      rw [projected_reg, safe, linked.afterView.regs.gprs]
      change (s.put 1#5 (call.resume base)).reg r = s.reg r
      rw [reg_put]
      by_cases zero : r = 0
      · subst r
        simpa using (reg_zero s).symm
      · rw [if_neg zero, if_neg link]
  · intro peers ticks
    exact scheduledCopy entry run permits peers ticks

end Discv5.SendWhoareyou.RISCV64
