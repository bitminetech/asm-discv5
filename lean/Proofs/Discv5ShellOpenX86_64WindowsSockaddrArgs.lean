import Proofs.Discv5ShellOpenX86_64WindowsConfigure

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellReceive.X86_64.Linux (load)
open Discv5.ShellSockaddr (sockaddr)
open Discv5.ShellSockaddr.X86_64 (Result)

theorem readFamily (p : Path ep s c flags t (started ep) 68 n log) (e : Entry g ep s) :
    Path ep s c flags (moved t .rsi (family ep).toBitVec 4) (started ep) 69 (n+1) log := by
  have tag : t.mem.readSize .q (s.regs.rsi + 8#64) = (family ep).toBitVec := congrFun p.work.output Cell.tag
  refine p.advance e 69 ⟨load .q .rsi .rbp 8, 4⟩ rfl ?_
    (p.work.same (u := moved t .rsi (family ep).toBitVec 4) p.work.live rfl rfl rfl rfl rfl)
    (p.stride 69 4 rfl) ?_ ?_ rfl rfl
  · simp [step, Cpu.stopped, p.work.live, wellFormed2, Operand.isMem, Cpu.writeOperand,
      Cpu.readOperand, moved, load, Discv5.ShellSend.X86_64.memoryOperand,
      Ea.addr, Ea.offset, Regs.get, p.work.ctx, Cpu.readMem, tag]
  · change Access.mk t.rip 4 (some (t.regs.rbp + 0#64 + 8#64, 8)) none = _
    rw [p.pc, BitVec.add_zero, p.work.ctx]; rfl
  · exact AccessWithin.readOnly (p := s.regs.rsi + 8#64) (n := 8) rfl rfl (contextSpan e)

theorem prepareSockaddr (p67 : Path ep s c flags t (started ep) 67 n log) (e : Entry g ep s) :
    ∃ u, Path ep s c flags u (started ep) 70 (n+3) log ∧
      u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = (family ep).toBitVec ∧
      u.regs.rdx = localBase s + 48#64 ∧ u.regs.r13 = t.regs.r13 := by
  have p68 := p67.move e 68 (.mov .q (.reg .rdi) (.reg .rbx)) 3 .rdi _ rfl
    (moveRegister _ p67.work.live _ _ _)
  have p69 := readFamily p68 e
  have p70 := p69.move e 70 (Discv5.ShellReceive.X86_64.Linux.lea .rdx .rsp 48) 5 .rdx _ rfl
    (moveAddress _ p69.work.live _ _ _ _)
  exact ⟨_, p70, p67.work.input, rfl, congrArg (· + 48#64) p67.work.stack, rfl⟩

def Destination (s u : Cpu) (ep : UDPEndpoint) : Prop :=
  u.regs.rax = BitVec.ofNat 64 (bindBytes .windows ep).length ∧
    ((List.range (bindBytes .windows ep).length).map fun i =>
      UInt8.ofBitVec (u.mem.read (localBase s + 48#64 + BitVec.ofNat 64 i))) = bindBytes .windows ep

theorem destinationBytes {child : Cpu} (dst : child.regs.rdx = localBase s + 48#64)
    (tag : child.regs.rsi = (family ep).toBitVec) (payload : Result .windows child u ep) :
    Destination s u ep := by
  have fam : UInt64.ofNat (Discv5.ShellSockaddr.X86_64.family child).toNat = family ep := by
    rw [Discv5.ShellSockaddr.X86_64.family, tag]; exact UInt64.ofNat_toNat
  unfold Result at payload
  rw [fam, Discv5.ShellSockaddr.X86_64.output, dst] at payload
  let data := sockaddr .windows (family ep) ep
  have small : data.length ≤ 32 := by
    unfold data
    cases ep <;> exact of_decide_eq_true rfl
  have count : (bindBytes .windows ep).length = data.length := by
    unfold bindBytes
    rw [List.length_take, Discv5.ShellSockaddr.sockaddr_length]
    exact Nat.min_eq_left small
  unfold Destination
  rw [count]
  refine ⟨payload.1, ?_⟩
  change _ = ((List.range 32).map data.byte).take data.length
  rw [← List.map_take, List.take_range, Nat.min_eq_left small]
  apply List.map_congr_left
  intro i hi
  exact (congrArg UInt8.ofBitVec (payload.2 i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) small))).trans rfl

end Discv5.ShellOpen.X86_64.Windows
