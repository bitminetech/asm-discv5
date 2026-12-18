import Proofs.Discv5ShellOpenX86_64MacOSSockaddr

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellOpen.Linux (allocated)

variable {owner : Nat} {r : ResourceState}

open Discv5.ShellSend.X86_64.Windows (lowWord_mask)

omit host in
theorem sizeArg (t : Cpu) (live : t.ms = none) :
    step ⟨.mov .d (.reg .rdx) (.reg .rax), 2⟩ t =
      moved t .rdx ((t.regs.rax.truncate 32).zeroExtend 64) 2 := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand,
    Cpu.getReg, Regs.get, moved, Cpu.setReg, Value.writeView, Value.trunc, Size.mask,
    lowWord_mask]

theorem bindArgs (e : Entry g ep s) (w : Working s u v)
    (dest : Destination s t ep) (fd : t.regs.r13 = (allocated c.replies).fd)
    (a : u.regs.rdi = (t.regs.r13.truncate 32).zeroExtend 64) (b : u.regs.rsi = localBase s)
    (d : u.regs.rdx = (t.regs.rax.truncate 32).zeroExtend 64) (mem : u.mem = t.mem) :
    arguments (gate s u flags .bind) .bind = asked s ep c .bind := by
  let len := (bindBytes .macos ep).length
  have size : len ≤ 28 := by unfold len; rw [bindExtent]; split <;> decide
  have count : u.regs.rdx.truncate 32 = BitVec.ofNat 32 len := by
    rw [d, dest.1]
    simp [BitVec.truncate,BitVec.zeroExtend,len,BitVec.setWidth_setWidth_of_le]
  have small : (BitVec.ofNat 32 len).toNat = len := Nat.mod_eq_of_lt (by omega)
  have bytes : (List.range len).map (fun i =>
      UInt8.ofBitVec ((gate s u flags .bind).mem.read (localBase s + BitVec.ofNat 64 i))) =
      bindBytes .macos ep := by
    refine Eq.trans ?_ dest.2
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [gate_byte e w flags .bind (by omega),mem]
  rw [arguments,gate_rdi,gate_rsi,gate_rdx,a,b,count,small,bytes,fd]
  simp [asked,request,scratch,BitVec.zeroExtend,BitVec.truncate,BitVec.setWidth_setWidth_of_le,len]

theorem bindCall (e : Entry g ep s) (p52 : Path ep s c flags t v 52 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd) (dest : Destination s t ep) (tls : TLS t)
    (unused : .bind ∉ visited log) :
    ∃ u, Path ep s c flags u v 56 (n+12) (log ++ [record s ep c .bind]) ∧
      u.regs.r13 = (allocated c.replies).fd ∧ TLS u ∧
      u.regs.rax.truncate 32 = (returned c .bind).truncate 32 ∧ Errno u = errno c .bind := by
  have p53 := p52.move e 53 (.mov .d (.reg .rdx) (.reg .rax)) 2 .rdx _ rfl
    (sizeArg _ p52.work.live)
  have p54 := p53.move e 54 (.mov .d (.reg .rdi) (.reg .r13)) 3 .rdi _ rfl
    (descriptorArg _ p53.work.live)
  have p55 := p54.move e 55 (.mov .q (.reg .rsi) (.reg .rsp)) 3 .rsi _ rfl
    (moveRegister _ p54.work.live _ _ _)
  have call := p55.issue .bind e unused (bindArgs e p55.work dest fd rfl p52.work.stack rfl rfl)
  exact ⟨_,call,(gate_r13 s _ flags .bind).trans fd,(gate_r15 s _ flags .bind).trans tls,
    low _ _ _ _ _,readTLS _ _ _ _ _⟩

end Discv5.ShellOpen.X86_64.MacOS
