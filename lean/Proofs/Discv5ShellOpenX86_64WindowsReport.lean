import Proofs.Discv5ShellOpenX86_64WindowsTest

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

def started (ep : UDPEndpoint) := putCell (initialized ep) .life 1

def Complete (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers)
    (out : Output) (log : List Receipt) : Prop :=
  ∃ t, Path ep s c flags t (resultView ep out) 107 200 log

def Done (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers) : Prop :=
  Complete ep s c flags (reference .windows ep c.replies).output (nativeTrace (scratch s) ep c)

theorem report (e : Entry g ep s) (p : Path ep s c flags t v 106 n log)
    (err : Val) (value : t.regs.r14 = err) (fit : n + 1 ≤ 200) {out : Output}
    (view : putCell v .error err = resultView ep out) :
    Complete ep s c flags out log := by
  have done := p.storeCell e 107 .error .r12 16 (.reg .r14) 5 err rfl rfl rfl
    (by change t.regs.r14 &&& BitVec.allOnes 64 = _; rw [BitVec.and_allOnes, value])
    (congrArg (· + _) p.work.event) rfl rfl rfl rfl rfl rfl
  rw [view] at done
  exact ⟨_, done.weaken fit⟩

theorem error_low (err : UInt32) : (errorWord err).truncate 32 = err.toBitVec := by
  simp only [errorWord, BitVec.truncate, BitVec.zeroExtend,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

theorem Path.keepError (p : Path ep s c flags t v i n log) (e : Entry g ep s) (j : Slot)
    (err : UInt32) (raw : t.regs.rax.truncate 32 = err.toBitVec)
    (meaning : instruction i = ⟨.mov .d (.reg .r14) (.reg .rax), 3⟩ := by rfl)
    (offset : offsets[i.val]! + 3 = offsets[j.val]! := by rfl)
    (width : widths[i.val]! = 3 := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = none := by rfl)
    (user : regular i.val = true := by rfl)
    (succ : next (layout ep s) c.replies i.val = j.val := by rfl) :
    Path ep s c flags (moved t .r14 (errorWord err) 3) v j (n+1) log := by
  have copy := moveLow t p.work.live .r14
  rw [raw] at copy
  exact p.move e j _ 3 .r14 _ meaning copy offset (by rw [width]; rfl) rfl rfl rfl rfl rd wr user succ

theorem validate (e : Entry g ep s) (c : Exchange) (flags : Clobbers) :
    ∃ t, Path ep s c flags t (initialized ep) 28 18 [] := by
  obtain ⟨t, p23, tag⟩ := initializedPath e c flags
  have p24 := p23.move e 24 (.mov .d (.reg .r14) (.imm 10047)) 6 .r14 10047 rfl
    (moveImmediate _ p23.work.live _ _ _ rfl)
  have p25 := p24.compare e 25 4 4 rfl
  cases ep with
  | ipv4 addr port =>
    have p28 := p25.branch e 28 .e 10 2 true rfl
      (by rw [Cc.eval, comparedZero]; change decide (t.regs.rax = 4#64) = true; rw [tag]; rfl) rfl
    exact ⟨_, p28.weaken (by decide)⟩
  | ipv6 addr port =>
    have p26 := p25.branch e 26 .e 10 2 false rfl
      (by rw [Cc.eval, comparedZero]; change decide (t.regs.rax = 4#64) = false; rw [tag]; rfl) rfl
    have p27 := p26.compare e 27 6 4 rfl
    have p28 := p27.branch e 28 .ne 362 6 false rfl
      (by rw [Cc.eval, comparedZero]; change (!decide (t.regs.rax = 6#64)) = false; rw [tag]; rfl) rfl
    exact ⟨_, p28⟩

end Discv5.ShellOpen.X86_64.Windows
