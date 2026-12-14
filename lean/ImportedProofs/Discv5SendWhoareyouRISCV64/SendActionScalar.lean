import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerStep

namespace Discv5.SendWhoareyou.RISCV64.NativeAction

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe view)
open Discv5.RISCV64.LinuxRAM
open Discv5.Action.RISCV64
open Discv5.SendPacket.RISCV64 (actionPC action_entry actionStart)
open Discv5.SetEndpoint.RISCV64 (decodeGPR)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite applyHistory applyPeer applyHistory_regs)

set_option maxRecDepth 17000
set_option maxHeartbeats 3800000

theorem supported {site : Site} (inside : site ∈ sites) :
    QueueScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals first | exact .immediate _ _ _ _ | exact .binary _ _ _ _ | exact .upper _ _ |
    exact .jump _ _ | exact .branch _ _ _ _ | exact .resume _ _ _ |
    exact .load _ _ _ | exact .store _ _ _


theorem destination {site : Site} (inside : site ∈ sites) :
    queueDestination site.scalar = true := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals rfl

theorem scalar_action {site : Site} (inside : site ∈ sites) :
    Discv5.Action.RISCV64.execute site.instr = Discv5.SendPacket.RISCV64.executeScalar site.scalar := by
  rw [scalar_of_site inside]
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals rfl

theorem body_execute_before_retire {s t : Machine} {base : Address}
    {site : Site} (known : site ∈ sites)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t) :
    ∃ exec next,
      (Discv5.SendPacket.RISCV64.executeScalar site.scalar).run (put s .nextPC (base + BitVec.ofNat 64 site.offset +
        BitVec.ofNat 64 site.encoding.width)) = .ok (.Retire_Success ()) exec ∧
      exec.regs.get? .nextPC = some next ∧ t = put exec .PC next := by
  let pc := base + BitVec.ofNat 64 site.offset
  have fetchPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded, run_bind, fetchPC, run_next_pc, scalar_action known] at retired
  cases effect : (Discv5.SendPacket.RISCV64.executeScalar site.scalar).run (put s .nextPC (pc + BitVec.ofNat 64 site.encoding.width)) with
  | error e state => simp [effect] at retired
  | ok value exec =>
    rw [effect] at retired
    cases value <;> simp only [run_pure] at retired
    all_goals try (simp at retired; done)
    case Retire_Success success =>
      cases success
      cases nextAt : exec.regs.get? .nextPC with
      | none =>
        have readNext : (readReg .nextPC).run exec = .error .Unreachable exec := by
          unfold LeanRV64D.readReg Sail.ConcurrencyInterfaceV1.PreSail.readReg
          rw [run_bind]
          have getState : (get : SailM Machine).run exec = .ok exec exec := rfl
          simp only [getState, nextAt]
          rfl
        simp [tick_pc, readNext] at retired
      | some next =>
        simp only [run_bind, run_tick _ _ nextAt, run_pure] at retired
        exact ⟨exec, next, rfl, nextAt, (EStateM.Result.ok.inj retired).2.symm⟩


theorem step_state {p : Placement} {initial s t : Machine} {actual : Nat}
    {root : Address} {site : Site}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual initial root)
    (state : QueueState p initial s) (inside : site ∈ sites)
    (pc : s.regs.get? .PC = some (actionPC root + BitVec.ofNat 64 site.offset))
    (grant : QueueSiteGrant p initial s (actionPC root) site)
    (retire : (retireDecoded site.encoding.width site.instr).run s = .ok true t) :
    QueueState p initial t := by
  obtain ⟨exec, next, effect, _, rfl⟩ := body_execute_before_retire inside pc retire
  exact state.scalarStep entry pc grant (destination inside) (supported inside) effect

theorem retire_peer {p : Placement} {initial s t : Machine} {actual : Nat}
    {root peer : Address} {site : Site}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual initial root)
    (state : Discv5.SendPacket.RISCV64.Stable p initial s) (inside : site ∈ sites)
    (pc : s.regs.get? .PC = some (actionPC root + BitVec.ofNat 64 site.offset))
    (grant : QueueSiteGrant p initial s (actionPC root) site)
    (retire : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (ordinary : p.ordinary peer)
    (outside : ∀ a, Discv5.SendPacket.RISCV64.Protected p initial root a → p.physical a ≠ peer)
    (byte : BitVec 8) :
    (retireDecoded site.encoding.width site.instr).run (patchRAM s peer byte) =
      .ok true (patchRAM t peer byte) := by
  obtain ⟨exec, next, effect, atNext, rfl⟩ := body_execute_before_retire inside pc retire
  have after := scalar_peer_effect entry state (supported inside) pc grant ordinary outside byte exec effect
  have read : (get_arch_pc ()).run (patchRAM s peer byte) =
      .ok (actionPC root + BitVec.ofNat 64 site.offset) (patchRAM s peer byte) := run_read _ _ _ pc
  have atNext' : (patchRAM exec peer byte).regs.get? .nextPC = some next := atNext
  simp only [retireDecoded, run_bind, read, run_next_pc, scalar_action inside,
    Discv5.SetEndpoint.RISCV64.put_patch, after, run_tick _ _ atNext', run_pure]

end Discv5.SendWhoareyou.RISCV64.NativeAction
