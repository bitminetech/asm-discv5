import Proofs.Discv5ShellOpenX86_64WindowsSockaddr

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

theorem bindCall (e : Entry g ep s) (p : Path ep s c flags t v 71 n log)
    (dest : Destination s t ep) (fd : t.regs.r13 = (allocated c.replies).fd) :
    ∃ u, Path ep s c flags u v 75 (n+6) (log ++ [entryReceipt s ep c .bind])
        (errorOf c.replies.bind) ∧ u.regs.r13 = (allocated c.replies).fd ∧
      u.regs.rax.truncate 32 = (status c.replies.bind).truncate 32 := by
  have len := p.move e 72 (.mov .d (.reg .r8) (.reg .rax)) 3 .r8 _ rfl
    (moveLow t p.work.live .r8)
  have handle := len.move e 73 (.mov .q (.reg .rcx) (.reg .r13)) 3 .rcx _ rfl
    (moveRegister _ len.work.live _ _ _)
  have ptr := handle.move e 74 (lea .rdx .rsp 48) 5 .rdx _ rfl
    (moveAddress _ handle.work.live _ _ _ _)
  refine ⟨_, Path.issue .bind ptr e ?_, fd, Site.low .bind⟩
  let count := ((t.regs.rax.truncate 32).zeroExtend 64).truncate 32
  let m := t.mem.writeSize .q (t.regs.rsp - 8) (pcAt s.rip 75)
  change Call.bind t.regs.r13 (t.regs.rsp + 48#64) count
    ((List.range count.toNat).map fun i =>
      UInt8.ofBitVec (m.read (t.regs.rsp + 48#64 + BitVec.ofNat 64 i))) = _
  have size : (bindBytes .windows ep).length ≤ 28 := by rw [bindExtent]; split <;> decide
  have short : count = BitVec.ofNat 32 (bindBytes .windows ep).length := by
    unfold count
    rw [dest.1, bindExtent]
    split <;> rfl
  unfold m
  rw [fd, p.work.stack, short, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine congrArg (Call.bind (allocated c.replies).fd (scratch s).address
    (BitVec.ofNat 32 (bindBytes .windows ep).length)) (Eq.trans ?_ dest.2)
  apply List.map_congr_left
  intro i hi
  rw [pushedByte _ _ _ (off := 48) (i := i) (by have := List.mem_range.mp hi; omega)]


end Discv5.ShellOpen.X86_64.Windows
