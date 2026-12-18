import Proofs.Discv5ENREndpointX86_64Memory
import Proofs.Discv5ShellOpenX86_64WindowsAcquire

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

open Discv5.ShellClose.Windows (ResourceState cleanupOutcome)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellReceive.X86_64.Linux (lea load store)
variable {owner : Nat} {r : ResourceState} {old : Option UInt32}

set_option maxRecDepth 5000

open Discv5.Bucket.X86_64 (readN_bit read_written_byte writeN_outside)
open Discv5.ENREndpoint.X86_64 (readN_congr)

theorem storedLow (m : Mem) (a x : Val) :
    ((m.writeSize .q a x).readSize .d a).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 4 := by omega
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  change ((m.writeN a x 8).readN a 4).getLsbD i = x.getLsbD i
  calc
    ((m.writeN a x 8).readN a 4).getLsbD i =
        ((m.writeN a x 8).readN a 4).getLsbD (8 * (i / 8) + i % 8) := by rw [h]
    _ = x.getLsbD i := by
      rw [readN_bit _ _ 4 _ _ b (by omega) (by omega), read_written_byte _ _ _ 8 _ (by omega) (by decide),
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp [show i % 8 < 8 by omega, h]

theorem pushedByte (m : Mem) (base link : Val) {off i : Nat} (fit : off + i < 600) :
    (m.writeSize .q (base - 8) link).read (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      m.read (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  change (off+i) % 2^64 = (18446744073709551608 + j % 2^64) % 2^64 at same
  omega

theorem pushedDword (m : Mem) (base link : Val) (off : Nat) (fit : off + 4 ≤ 600) :
    (m.writeSize .q (base - 8) link).readSize .d (base + BitVec.ofNat 64 off) =
      m.readSize .d (base + BitVec.ofNat 64 off) :=
  readN_congr _ 4 (fun _ hi => pushedByte _ _ _ (by omega))

theorem optionWord (m : Mem) (base : Val) :
    (m.writeSize .q (base + 32#64) 4).readSize .d (base + 180#64) = m.readSize .d (base + 180#64) := by
  apply readN_congr _ 4
  intro i hi
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  rw [BitVec.add_assoc, BitVec.add_assoc] at eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  change (180 + i % 2^64) % 2^64 = (32 + j % 2^64) % 2^64 at same
  omega

theorem fifth (p : Path ep s c flags t v 56 n log) (e : Entry g ep s) :
    Path ep s c flags (stored t (localBase s + 32#64) 4 9) v 57 (n+1) log := by
  refine p.advance e 57 ⟨store .q .rsp 32 (.imm 4), 9⟩ rfl ?_
    (p.work.confined e p.work.live rfl rfl rfl rfl
      (confinedStore e (off := 32) (width := 8) (by decide) _ _)) (p.stride 57 9 rfl) ?_ ?_ rfl rfl
  · simp [stored, store, Discv5.ShellSend.X86_64.memoryOperand, step, Cpu.stopped, p.work.live,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, Regs.get, p.work.stack]
  · change Access.mk t.rip 9 none (some (t.regs.rsp + 0#64 + 32#64, 8)) = _
    rw [p.pc, BitVec.add_zero, p.work.stack]; rfl
  · exact AccessWithin.writeOnly rfl rfl (stackWrite e 32 8 (by decide))

end Discv5.ShellOpen.X86_64.Windows
