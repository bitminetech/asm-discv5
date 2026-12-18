import ImportedProofs.Discv5SendWhoareyouRISCV64.Middle

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendPacket.RISCV64 (Transcript TextLoan)
open Crypto.AES128CTR.RISCV64 (wrapperSuccessEvents)
open Discv5.Baseline (Region)

set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
attribute [local irreducible] Fragment.run Fragment.events Arm64.Memory.read64 Arm64.Memory.read8

variable {g : Program} {s t : CPU} {m n : RegisterMachine} {actual : Nat} {challenge : Challenge}

structure Observation where
  front : FrontTrace
  middle : MiddleTrace
  queue : Transcript
  leave : List (List Access)

/-- Five JAL retirements are fixed by the two linked images. All other
    lengths count retired instructions, including the nested queue calls. -/
def Observation.length (tr : Observation) : Nat :=
  tr.front.setup.length + tr.front.header.length + tr.front.arguments.length + tr.front.mask.length +
    tr.middle.init.length + tr.middle.iv.length + tr.middle.shift.length + tr.middle.ciphertext.length +
    tr.middle.send.length + tr.queue.length + tr.leave.length + 5

def Observation.cost (scalar : List Access → Nat) (copy : Discv5.Copy.RISCV64.Access → Nat)
    (queue : Transcript → Nat) (base : Addr) (tr : Observation) : Nat :=
  let localCost := fun xs : List (List Access) => (xs.map scalar).sum
  let copyCost := fun xs : List Discv5.Copy.RISCV64.Access => (xs.map copy).sum
  let jump := fun call : Callee => scalar [.fetch (base + BitVec.ofNat 64 call.site) 4]
  localCost tr.front.setup + jump .copyHeader + copyCost tr.front.header +
    localCost tr.front.arguments + jump .ctr + localCost tr.front.mask +
    localCost tr.middle.init + jump .copyIV + copyCost tr.middle.iv +
    localCost tr.middle.shift + jump .copyMasked + copyCost tr.middle.ciphertext +
    localCost tr.middle.send + jump .sendPacket + queue tr.queue + localCost tr.leave

/-- The CTR subpath consumes exactly the success schedule of its linked
    47-byte input. The other child paths end at their actual first returns. -/
def Execution (plan : Schedule g) (s : CPU) (actual : Nat) (challenge : Challenge)
    (m n : RegisterMachine) (tr : Observation) : Prop :=
  ∃ masked start jump epilogue,
    FrontPath plan s m masked tr.front ∧
    (∃ h, HeaderSite g s h challenge ∧
      tr.front.mask.length = (wrapperSuccessEvents (maskCPU g h)).length) ∧
    MiddlePath plan s masked start tr.middle ∧
    TailPath g.binary g.base g.layout g.place s actual plan.tail start jump
      tr.queue epilogue tr.leave n

structure TraceShape (g : Program) (s : CPU) (actual : Nat) (challenge : Challenge)
    (tr : Observation) : Prop where
  header : FrontShape g s challenge tr.front
  packet : MiddleShape g s tr.middle
  tail : TailFacts g.binary g.base s actual g.place tr.queue tr.leave
  bound : tr.queue.length ≤ 18000

def Restored (m n : RegisterMachine) : Prop :=
  n.regs.get? .PC = readGpr m 1 ∧ readGpr n 2 = readGpr m 2 ∧
    ∀ u ∈ saveLocations, u.1 ≠ 0 → readGpr n u.1 = readGpr m u.1

theorem execute_platform (entry : NativeEntry g s m actual challenge) (plan : Schedule g) :
    ∃ n tr, Execution plan s actual challenge m n tr ∧ TraceShape g s actual challenge tr ∧
      Restored m n ∧ SystemRegistersAgree m n ∧ RAMFrame g.place.ordinary m n ∧
      (∀ r : Reg, r = 3 ∨ r = 4 → readGpr n r = readGpr m r) ∧
      QueueResult g.place s actual challenge n := by
  obtain ⟨masked, maskCPUOut, headTrace, first, headShape, mask⟩ := front_run entry plan
  obtain ⟨start, callCPU, middleTrace, second, middleShape, call⟩ := middle_run entry plan mask
  obtain ⟨final, returned, jump, queue, ops, leave, tail, tailShape, bound, out, sys, frame,
      pc, sp, regs, fixed, result⟩ :=
    linked_tail entry.platform call.view call.system call.frame call.rights entry.space entry.isolation
      entry.queue entry.even call.pre call.packet plan.tail
  refine ⟨final, ⟨headTrace, middleTrace, queue, leave⟩, ⟨masked, start, jump, ops, first,
    ?_, second, tail⟩, ⟨headShape, middleShape, tailShape, bound⟩,
    ⟨?_, ?_, ?_⟩, sys, frame, ?_, result⟩
  · obtain ⟨h, site, _, _, _, same⟩ := headShape
    exact ⟨h, site, congrArg List.length same⟩
  · rw [out.regs.pc, pc, entry.initial.regs.gprs]
  · rw [out.regs.gprs, sp, entry.initial.regs.gprs]
  · intro slot hit nz
    rw [out.regs.gprs, regs slot hit nz, entry.initial.regs.gprs]
  · intro r hr
    rw [out.regs.gprs, fixed r hr, call.fixed r hr, entry.initial.regs.gprs]

theorem execute (entry : NativeEntry g s m actual challenge) (plan : Schedule g) :
    ∃ n tr, Execution plan s actual challenge m n tr ∧ TraceShape g s actual challenge tr ∧
      Restored m n ∧ SystemRegistersAgree m n ∧ RAMFrame g.place.ordinary m n ∧
      QueueResult g.place s actual challenge n := by
  obtain ⟨n,tr,path,shape,restored,sys,frame,_,result⟩ := execute_platform entry plan
  exact ⟨n,tr,path,shape,restored,sys,frame,result⟩

end Discv5.SendWhoareyou.RISCV64
