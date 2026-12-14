import ImportedProofs.Discv5SendWhoareyouRISCV64.PacketRun
import Proofs.Discv5NodeAddRISCV64PeerData
import Proofs.Discv5NodeAddRISCV64PeerRegister

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_patch assignGPR assignGPR_patch
  load_word_result store_word_result put_patch)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem load_word_peer {s t : Machine} {place : Placement} {src dst : regidx} {imm : BitVec 12}
    (peer : Address) (byte : BitVec 8) (address : Address)
    (orig : (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view place s) address 8)) s)
    (shifted : (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run (patchRAM s peer byte) =
      .ok (.Ok (mappedBytes (view place s) address 8)) (patchRAM s peer byte))
    (effect : (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t) :
    (execute_LOAD imm src dst false 8).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  have old := load_word_result imm src dst _ orig
  have new := load_word_result imm src dst _ shifted
  have result := (EStateM.Result.ok.inj (effect.symm.trans old)).2
  rw [result]
  exact new.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
    (assignGPR_patch s dst _ peer byte))

theorem store_word_peer {s t : Machine} {src dst : regidx} {imm : BitVec 12}
    {base physical value : Address} (peer : Address) (byte : BitVec 8)
    (source : decodeGPR s src = some value) (target : decodeGPR s dst = some base)
    (aligned : (base + imm.signExtend 64).toNat % 8 = 0)
    (orig : OrdinaryWordWrite s (base + imm.signExtend 64) physical)
    (shifted : OrdinaryWordWrite (patchRAM s peer byte) (base + imm.signExtend 64) physical)
    (apart : ∀ i < 8, physical + BitVec.ofNat 64 i ≠ peer)
    (effect : (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t) :
    (execute_STORE imm src dst 8).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  have old := store_word_result src dst imm orig aligned target source rfl
  have new := store_word_result src dst imm shifted aligned
    ((decodeGPR_patch s dst peer byte).trans target)
    ((decodeGPR_patch s src peer byte).trans source) rfl
  have result := (EStateM.Result.ok.inj (effect.symm.trans old)).2
  rw [result]
  exact new.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
    (Discv5.NodeAdd.RISCV64.writeRAM_patch s physical peer byte 8 value apart))

open Discv5.SendPacket.RISCV64 in
theorem body_execute_before_retire {s t : Machine} {base : Address}
    {site : Site} (known : site ∈ sites)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t) :
    ∃ exec next,
      (executeScalar site.scalar).run (put s .nextPC (base + BitVec.ofNat 64 site.offset +
        BitVec.ofNat 64 site.encoding.width)) = .ok (.Retire_Success ()) exec ∧
      exec.regs.get? .nextPC = some next ∧ t = put exec .PC next := by
  let pc := base + BitVec.ofNat 64 site.offset
  have fetchPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded, run_bind, fetchPC, run_next_pc, scalar_of_site known] at retired
  cases effect : (executeScalar site.scalar).run (put s .nextPC (pc + BitVec.ofNat 64 site.encoding.width)) with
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

inductive QueueScalar : instruction → Prop where
  | immediate (imm : BitVec 12) (src dst : regidx) (op : iop) :
      QueueScalar (.ITYPE (imm, src, dst, op))
  | binary (a b dst : regidx) (op : rop) : QueueScalar (.RTYPE (b, a, dst, op))
  | upper (imm : BitVec 20) (dst : regidx) : QueueScalar (.UTYPE (imm, dst, .LUI))
  | jump (imm : BitVec 21) (dst : regidx) : QueueScalar (.JAL (imm, dst))
  | branch (imm : BitVec 13) (a b : regidx) (op : bop) : QueueScalar (.BTYPE (imm, b, a, op))
  | resume (imm : BitVec 12) (src dst : regidx) : QueueScalar (.JALR (imm, src, dst))
  | load (imm : BitVec 12) (src dst : regidx) : QueueScalar (.LOAD (imm, src, dst, false, 8))
  | store (imm : BitVec 12) (value address : regidx) : QueueScalar (.STORE (imm, value, address, 8))

open Discv5.SendPacket.RISCV64 in
theorem queue_scalar_supported {site : Site} (inside : site ∈ sites) :
    QueueScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals first | exact .immediate _ _ _ _ | exact .binary _ _ _ _ | exact .upper _ _ |
    exact .jump _ _ | exact .branch _ _ _ _ | exact .resume _ _ _ |
    exact .load _ _ _ | exact .store _ _ _

theorem queue_scalar_peer {s t : Machine} {pc next peer : Address} {op : instruction}
    (supported : QueueScalar op) (byte : BitVec 8)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (patchedZca : (currentlyEnabled .Ext_Zca).run (patchRAM s peer byte) = .ok true (patchRAM s peer byte))
    (elp : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (patchedELP : (currentlyEnabled .Ext_Zicfilp).run (patchRAM s peer byte) =
      .ok false (patchRAM s peer byte))
    (jumpAligned : ∀ imm dst, op = .JAL (imm, dst) →
      Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (branchAligned : ∀ imm a b kind, op = .BTYPE (imm, b, a, kind) →
      Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (load : ∀ imm src dst, op = .LOAD (imm, src, dst, false, 8) →
      ∃ (addr : Address) (p : Placement),
        (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
          .ok (.Ok (mappedBytes (view p s) addr 8)) s ∧
        (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run
          (patchRAM s peer byte) = .ok (.Ok (mappedBytes (view p s) addr 8)) (patchRAM s peer byte))
    (store : ∀ imm src dst, op = .STORE (imm, src, dst, 8) →
      ∃ base physical value, decodeGPR s src = some value ∧ decodeGPR s dst = some base ∧
        (base + imm.signExtend 64).toNat % 8 = 0 ∧
        OrdinaryWordWrite s (base + imm.signExtend 64) physical ∧
        OrdinaryWordWrite (patchRAM s peer byte) (base + imm.signExtend 64) physical ∧
        (∀ i < 8, physical + BitVec.ofNat 64 i ≠ peer))
    (effect : (Discv5.SendPacket.RISCV64.executeScalar op).run s = .ok (.Retire_Success ()) t) :
    (Discv5.SendPacket.RISCV64.executeScalar op).run (patchRAM s peer byte) =
      .ok (.Retire_Success ()) (patchRAM t peer byte) := by
  cases supported with
  | immediate => exact Discv5.NodeAdd.RISCV64.immediate_patch peer byte effect
  | binary => exact Discv5.NodeAdd.RISCV64.register_binary_patch peer byte effect
  | upper => exact Discv5.NodeAdd.RISCV64.lui_patch peer byte effect
  | jump imm dst =>
    exact Discv5.SetEndpoint.RISCV64.jal_patch peer byte atPC atNext
      (jumpAligned imm dst rfl) zca patchedZca effect
  | branch imm a b kind =>
    exact Discv5.SetEndpoint.RISCV64.branch_patch peer byte atPC
      (branchAligned imm a b kind rfl) zca patchedZca effect
  | resume =>
    exact Discv5.SetEndpoint.RISCV64.jalr_patch peer byte atNext zca elp patchedZca patchedELP effect
  | load imm src dst =>
    obtain ⟨addr, p, old, new⟩ := load imm src dst rfl
    exact load_word_peer (place := p) peer byte addr old new effect
  | store imm src dst =>
    obtain ⟨_, _, _, read, address, align, old, new, apart⟩ := store imm src dst rfl
    exact store_word_peer peer byte read address align old new apart effect

open Discv5.SendPacket.RISCV64 in
theorem body_peer_retirement {s t : Machine} {base peer : Address} {site : Site}
    (known : site ∈ sites)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (byte : BitVec 8)
    (commute : ∀ exec, let start := put s .nextPC (base + BitVec.ofNat 64 site.offset +
        BitVec.ofNat 64 site.encoding.width)
      (executeScalar site.scalar).run start = .ok (.Retire_Success ()) exec →
      (executeScalar site.scalar).run (patchRAM start peer byte) =
        .ok (.Retire_Success ()) (patchRAM exec peer byte)) :
    (retireDecoded site.encoding.width site.instr).run (patchRAM s peer byte) =
      .ok true (patchRAM t peer byte) := by
  obtain ⟨exec, next, ran, beforeNext, rfl⟩ := body_execute_before_retire known atPC retired
  have nextPC : (patchRAM exec peer byte).regs.get? .nextPC = some next := beforeNext
  have patched : (patchRAM s peer byte).regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := atPC
  exact retire_at known patched (commute exec ran) nextPC

open Discv5.SendPacket.RISCV64 in
theorem observed_patch {s : Machine} {base physical : Address} {site : Site} (byte : BitVec 8) :
    observed (patchRAM s physical byte) base site = observed s base site := by
  unfold observed effectiveAddress
  split <;> rfl

end Discv5.SendWhoareyou.RISCV64
