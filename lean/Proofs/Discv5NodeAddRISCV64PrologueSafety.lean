import Proofs.Discv5NodeAddRISCV64RootPeer
import Proofs.Discv5NodeAddRISCV64SafetyReplay

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access observe)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem spill_immediate_value (i : Nat) (fit : i < 13) :
    (BitVec.ofNat 12 (8 * i)).signExtend 64 = BitVec.ofNat 64 (8 * i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => omega

private theorem spill_address {s t : Machine} (i : SiteIndex) (n : Nat) (fit : n < 13)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (op : (siteAt i).scalar = .STORE (BitVec.ofNat 12 (8*n), .Regidx (saveIndex n), .Regidx 2, 8)) :
    effectiveAddress t (siteAt i) = savedSlot s n := by
  unfold effectiveAddress
  rw [op]
  change (t.regs.get? .x2).getD 0 + (BitVec.ofNat 12 (8*n)).signExtend 64 = savedSlot s n
  rw [sp,spill_immediate_value n fit]
  rfl

theorem prologue_safe {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (n : Nat) (fit : n ≤ 13) :
    SafeReplay p s base s (prologueTrace p s base n fit) (pushState p s base n) ∧
    PeerReplay p s base s (prologueTrace p s base n fit) (pushState p s base n) := by
  have safeSpills (j : Nat) (hj : j ≤ 13) : SafeAt p s (pushState p s base j) :=
    ⟨stack_at_depth entry (n := 144) (by decide) (push_sp p s base j),prologue_frame entry j hj⟩
  induction n with
  | zero =>
    let i : SiteIndex := ⟨0,by decide⟩
    have pc : s.regs.get? .PC = some (sitePC base i) := by
      change s.regs.get? .PC = some (base + 0#64)
      simpa only [BitVec.add_zero] using entry.pc
    have initial : stackSafe s s := by
      have sp : s.regs.get? .x2 = some (stackPointer s - BitVec.ofNat 64 0) := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] using entry.stackReg
      exact stack_at_depth entry (n := 0) (by decide) sp
    refine ⟨.next ⟨initial,Frame.refl _ _⟩
      (granted_caller entry i (fun _ _ impossible => by cases impossible) (fun _ _ impossible => by cases impossible))
      (caller_running entry i pc) (allocate entry) (.done (safeSpills 0 (by decide))), ?_⟩
    exact PeerReplay.callerLocal entry i (Frame.refl _ _) pc rfl rfl (allocate entry) (.done _)
  | succ n ih =>
    let i : SiteIndex := ⟨n+1,by have : sites.length = 125 := rfl; omega⟩
    let t := pushState p s base n
    obtain ⟨off,_,op⟩ := spill_opcode n (by omega) i rfl
    have address : effectiveAddress t (siteAt i) = savedSlot s n := spill_address i n (by omega) (push_sp p s base n) op
    have site : sitePC base i = slotPC base n := by unfold sitePC; rw [off]; rfl
    have pc : t.regs.get? .PC = some (sitePC base i) := site.symm ▸ push_pc p s base n
    have granted : EventGranted p s base (observed t (sitePC base i) (siteAt i)) := by
      apply granted_caller entry i
      · intro a w unavailable
        unfold observed observe at unavailable
        rw [op] at unavailable
        contradiction
      · intro a w seen
        unfold observed observe at seen
        rw [op] at seen
        change some (effectiveAddress t (siteAt i),8) = some (a,w) at seen
        rw [address] at seen
        cases seen
        intro j hj
        exact ⟨stack s,by simp [writeRegions],(spill_slot entry n (by omega)).1 j hj⟩
    have stepped := spill_one entry n (by omega)
    rw [← site] at stepped
    have single : SafeReplay p s base t [observed t (slotPC base n) (siteAt i)] (pushState p s base (n+1)) := by
      rw [← site]
      exact .next (safeSpills n (by omega)) granted (caller_running entry i pc) stepped (.done (safeSpills _ fit))
    have wordAligned : WordEventAligned (observed t (sitePC base i) (siteAt i)) := by
      constructor
      · intro a unavailable
        unfold observed observe at unavailable
        rw [op] at unavailable
        contradiction
      · intro a seen
        unfold observed observe at seen
        rw [op] at seen
        change some (effectiveAddress t (siteAt i),8) = some (a,8) at seen
        rw [address] at seen
        have target : savedSlot s n = a := congrArg Prod.fst (Option.some.inj seen)
        rw [← target]
        exact (spill_slot entry n (by omega)).2
    have one : PeerReplay p s base t [observed t (slotPC base n) (siteAt i)] (pushState p s base (n+1)) := by
      rw [← site]
      exact .next stepped (root_peer_step entry (safeSpills n (by omega)).2 i pc granted wordAligned stepped) (.done _)
    obtain ⟨safeBefore,peersBefore⟩ := ih (by omega)
    exact ⟨safeBefore.append single, peersBefore.append one⟩

end Discv5.NodeAdd.RISCV64
