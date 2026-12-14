import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerAlignment
import ImportedProofs.Discv5ReseedRISCV64.CopyPlan

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM
open Discv5.SendPacket.RISCV64
open Discv5.Reseed.RISCV64 (Populated put_populated)
open Discv5.SetEndpoint.RISCV64 (decodeGPR assignGPR regNumber numberedReg
  assignGPR_run read_gpr_known load_word_result store_word_result)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

/-- The live queue state keeps the caller frame and every architectural GPR.
    The latter is needed to recover the source of each effective address. -/
structure QueueState (p : Placement) (initial s : Machine) : Prop where
  frame : Frame p initial s
  live : Populated s

theorem QueueState.present {p : Placement} {initial s : Machine} (state : QueueState p initial s)
    (src : regidx) : ∃ value, decodeGPR s src = some value := by
  apply Option.isSome_iff_exists.mp
  cases src with
  | Regidx n =>
    have h := state.live n
    unfold Crypto.RISCV64.SailPort.readGpr at h
    split at h
    · subst n
      rfl
    rw [Option.isSome_map] at h
    split_gpr n <;> first | rfl | exact h

theorem QueueState.putReg {p : Placement} {initial s : Machine} (state : QueueState p initial s)
    (r : Register) (val : RegisterType r) (allowed : volatile r = true) :
    QueueState p initial (put s r val) :=
  ⟨state.frame.put _ _ allowed, put_populated _ _ _ state.live⟩

def queueWritable (dst : regidx) : Bool :=
  regNumber dst == 0 || volatile (numberedReg (regNumber dst))

theorem QueueState.assign {p : Placement} {initial s : Machine} (state : QueueState p initial s)
    (dst : regidx) (value : Address) (allowed : queueWritable dst = true) :
    QueueState p initial (assignGPR s dst value) := by
  cases dst with
  | Regidx n =>
    split_gpr n <;> simp [queueWritable, regNumber, numberedReg] at allowed <;>
      first | exact state | exact state.putReg _ value allowed

def queueDestination : instruction → Bool
  | .ITYPE (_, _, dst, _) | .RTYPE (_, _, dst, _) | .UTYPE (_, dst, _)
  | .JAL (_, dst) | .JALR (_, _, dst) | .LOAD (_, _, dst, _, _) => queueWritable dst
  | .STORE _ | .BTYPE _ => true
  | _ => false

theorem queue_destination {site : Site} (inside : site ∈ sites) :
    queueDestination site.scalar = true := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals rfl

theorem QueueState.immediate {p : Placement} {initial s t : Machine}
    {imm : BitVec 12} {src dst : regidx} {op : iop} (state : QueueState p initial s)
    (allowed : queueWritable dst = true)
    (effect : (execute_ITYPE imm src dst op).run s = .ok (.Retire_Success ()) t) :
    QueueState p initial t := by
  obtain ⟨v, known⟩ := state.present src
  cases op <;>
    simp [execute_ITYPE, read_gpr_known _ _ _ known,
      assignGPR_run, RETIRE_SUCCESS] at effect <;>
    rw [← effect] <;> exact state.assign _ _ allowed

theorem QueueState.binary {p : Placement} {initial s t : Machine}
    {a b dst : regidx} {op : rop} (state : QueueState p initial s)
    (allowed : queueWritable dst = true)
    (effect : (execute_RTYPE b a dst op).run s = .ok (.Retire_Success ()) t) :
    QueueState p initial t := by
  obtain ⟨x, left⟩ := state.present a
  obtain ⟨y, right⟩ := state.present b
  cases op <;>
    simp [execute_RTYPE, read_gpr_known _ _ _ left,
      read_gpr_known _ _ _ right, assignGPR_run, RETIRE_SUCCESS] at effect <;>
    rw [← effect] <;> exact state.assign _ _ allowed

end Discv5.SendWhoareyou.RISCV64
