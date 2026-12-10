import Proofs.Discv5ShellSendARM64LinuxSyscall
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (site_advance)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

def checkReply (s t : State) (c : Completion) :=
  ((replyState s t c).setPState (AddWithCarry64 (reply c) 4095#64 false).2).setPC (sitePC s.pc 32)

def checkedReply (s t : State) (c : Completion) (site : Nat) :=
  (checkReply s t c).setPC (sitePC s.pc site)

def normalizedError (s t : State) (c : Completion) :=
  regAt s 35 9 (-(reply c)) (checkedReply s t c 34)

private theorem carry (x : Address) :
    (AddWithCarry64 x 4095#64 false).2.c = decide (2 ^ 64 ≤ x.toNat + 4095) := by
  let sum : BitVec 65 := (4095#64).zeroExtend 65 + x.zeroExtend 65
  have sumNat : sum.toNat = 4095 + x.toNat := by
    have bound := x.isLt
    simp only [sum, BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change (0#65 + sum).msb = _
  rw [BitVec.zero_add, BitVec.msb_eq_decide, sumNat, Nat.add_comm]

private theorem replyCarryAccepted {count : Nat} (bound : count ≤ 1280) :
    (AddWithCarry64 (reply (.accepted count)) 4095#64 false).2.c = false := by
  rw [carry, decide_eq_false_iff_not]
  change ¬ 2 ^ 64 ≤ (BitVec.ofNat 64 count).toNat + 4095
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : count < 2 ^ 64)]
  omega

private theorem replyCarryRejected {errno : UInt32} (positive : 0 < errno.toNat) (bound : errno.toNat ≤ 4095) :
    (AddWithCarry64 (reply (.rejected errno)) 4095#64 false).2.c = true := by
  rw [carry, decide_eq_true_eq]
  change 2 ^ 64 ≤ (-errno.toBitVec.zeroExtend 64).toNat + 4095
  rw [BitVec.toNat_neg]
  have small : (errno.toBitVec.zeroExtend 64).toNat = errno.toNat := by
    simp [BitVec.zeroExtend]
  rw [small, Nat.mod_eq_of_lt]
  · omega
  · omega

theorem retireCheckReply {table socket act s t} (entry : Entry table socket act s)
    (c : Completion) (stable : MemoryFrame s t) (live : t.status = .Running) :
    Replay c s.pc (continuation s) (replyState s t c) [.ordinary ⟨sitePC s.pc 31, none, none⟩] []
      (checkReply s t c) := by
  have step : (program s.pc c).evalInst instructions[31]! (replyState s t c) = checkReply s t c := by
    change ((replyState s t c).setPState (AddWithCarry64 (reply c) 4095#64 false).2).setPC
      (sitePC s.pc 31 + 4#64) = _
    rw [show sitePC s.pc 31 + 4#64 = sitePC s.pc 32 from site_advance _ 31]
    rfl
  exact retire entry c (u := replyState s t c) ⟨31, by decide⟩ stable live rfl step

theorem retireAccept {table socket act s t} (entry : Entry table socket act s) (count : Nat)
    (bound : count ≤ 1280) (stable : MemoryFrame s t) (live : t.status = .Running) :
    Replay (.accepted count) s.pc (continuation s) (checkReply s t (.accepted count))
      [.ordinary ⟨sitePC s.pc 32, none, none⟩, .ordinary ⟨sitePC s.pc 33, none, none⟩] []
      (checkedReply s t (.accepted count) 36) := by
  have eval32 : (program s.pc (.accepted count)).evalInst instructions[32]!
      (checkReply s t (.accepted count)) = checkedReply s t (.accepted count) 33 := by
    change (if (AddWithCarry64 (reply (.accepted count)) 4095#64 false).2.c then _
      else (checkReply s t (.accepted count)).advancePC) = _
    rw [replyCarryAccepted bound]
    change (checkReply s t (.accepted count)).setPC (sitePC s.pc 32 + 4#64) = _
    rw [show sitePC s.pc 32 + 4#64 = sitePC s.pc 33 from site_advance _ 32]
    rfl
  have eval33 : (program s.pc (.accepted count)).evalInst instructions[33]!
      (checkedReply s t (.accepted count) 33) = checkedReply s t (.accepted count) 36 := by
    change (checkReply s t (.accepted count)).setPC (sitePC s.pc 33 + (12 : Address)) = _
    have jump : sitePC s.pc 33 + (12 : Address) = sitePC s.pc 36 := by
      unfold sitePC
      rw [BitVec.add_assoc]
      rfl
    rw [jump]
    rfl
  exact (retire entry (.accepted count) (u := checkReply s t (.accepted count)) ⟨32, by decide⟩
    stable live rfl eval32).append
    (retire entry (.accepted count) (u := checkedReply s t (.accepted count) 33) ⟨33, by decide⟩
      stable live rfl eval33)

theorem retireReject {table socket act s t} (entry : Entry table socket act s) (errno : UInt32)
    (positive : 0 < errno.toNat) (bound : errno.toNat ≤ 4095) (stable : MemoryFrame s t)
    (live : t.status = .Running) :
    Replay (.rejected errno) s.pc (continuation s) (checkReply s t (.rejected errno))
      [.ordinary ⟨sitePC s.pc 32, none, none⟩, .ordinary ⟨sitePC s.pc 34, none, none⟩] []
      (normalizedError s t (.rejected errno)) := by
  have eval32 : (program s.pc (.rejected errno)).evalInst instructions[32]!
      (checkReply s t (.rejected errno)) = checkedReply s t (.rejected errno) 34 := by
    change (if (AddWithCarry64 (reply (.rejected errno)) 4095#64 false).2.c then
      (checkReply s t (.rejected errno)).setPC (sitePC s.pc 32 + (8 : Address)) else _) = _
    rw [replyCarryRejected positive bound]
    have jump : sitePC s.pc 32 + (8 : Address) = sitePC s.pc 34 := by
      unfold sitePC
      rw [BitVec.add_assoc]
      rfl
    rw [jump]
    rfl
  have eval34 : (program s.pc (.rejected errno)).evalInst instructions[34]!
      (checkedReply s t (.rejected errno) 34) = normalizedError s t (.rejected errno) := by
    refine (Discv5.Action.ARM64.sub_gpr s.pc (checkedReply s t (.rejected errno) 34) (.gpr 9) .xzr .x0).trans ?_
    exact (reg_next s (checkedReply s t (.rejected errno) 34) 34 9 _ rfl).trans (by
      change regAt s 35 9 (0#64 - reply (.rejected errno)) _ = _
      rw [BitVec.zero_sub]
      rfl)
  exact (retire entry (.rejected errno) (u := checkReply s t (.rejected errno)) ⟨32, by decide⟩
    stable live rfl eval32).append
    (retire entry (.rejected errno) (u := checkedReply s t (.rejected errno) 34) ⟨34, by decide⟩
      stable live rfl eval34)

theorem writeStatus {table socket act s t} (entry : Entry table socket act s) (reply : Completion)
    (stable : MemoryFrame s t) (live : t.status = .Running) (pc : t.pc = sitePC s.pc 35)
    (event : t.readReg64 (.gpr 21) = (eventStorage s).base) (error : Address)
    (errorRegister : t.readReg64 (.gpr 9) = error) :
    Replay reply s.pc (continuation s) t
      [.ordinary ⟨sitePC s.pc 35, none, some ((eventStorage s).base + 16, 8)⟩] []
      (eventAt s 36 16 error t) := by
  have walk := retireEvent entry reply stable ⟨35, by decide⟩ (.gpr 9) 16 (by decide)
    live pc rfl event
  rw [pc, errorRegister] at walk
  exact walk

end Discv5.ShellSend.ARM64.Linux
