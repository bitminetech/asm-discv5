import Proofs.Discv5ShellOpenX86_64MacOSInvoke

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellReceive.X86_64.Linux (load)
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)

theorem tagStep (p : Path ep s c flags t v 22 n log) (e : Entry g ep s) :
    ∃ u, Path ep s c flags u v 23 (n + 1) log ∧ u.regs.rax = (family ep).toBitVec ∧ u.regs.r15 = t.regs.r15 := by
  let a := s.regs.rdi + 8#64
  have inside : ∀ j < 8, (input s).Contains (a + BitVec.ofNat 64 j) := by
    intro j hj
    change (input s).Contains ((input s).base + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (e.regionsValid _ (by simp)) (by change 8 + j < 32; omega)
  have tag : t.mem.readSize .q a = (family ep).toBitVec := by
    rw [read_word_unchanged (b := s.mem) a
      (fun j h => p.work.frame _ (e.inputApart (input s) (by simp) _ (inside j h)))]
    have orig := e.encoded
    cases ep <;> exact orig.2.1
  let u := moved t .rax (t.mem.readSize .q a) 4
  refine ⟨u, ?_, tag,rfl⟩
  refine p.advance e 23 ⟨load .q .rax .rbx 8, 4⟩ rfl ?_
    (p.work.same (u := u) p.work.live rfl rfl rfl rfl rfl) (p.stride 23 4 rfl) ?_ ?_ rfl rfl (fun _ _ => rfl)
  · simp [step, Cpu.stopped, p.work.live, wellFormed2, Operand.isMem, Cpu.writeOperand,
      Cpu.readOperand, u, moved, load, Discv5.ShellSend.X86_64.memoryOperand,
      Ea.addr, Ea.offset, Regs.get, p.work.input, Cpu.readMem, a]
  · change Access.mk t.rip 4 (some (t.regs.rbx + 0#64 + 8#64, 8)) none = _
    rw [p.pc, BitVec.add_zero, p.work.input]
    rfl
  · exact AccessWithin.readOnly (p := a) (n := 8) rfl rfl
      (fun j h => .inr (.inr (.inr (.inl (inside j h)))))

def TLS (t : Cpu) := t.regs.r15 = host.tls

theorem initializedPath (e : Entry g ep s) (c : Exchange) (flags : Clobbers) (tls : c.tls = host.tls) :
    ∃ t, Path ep s c flags t (initialized ep) 24 22 [record s ep c .errnoAddress] ∧
      t.regs.rax = (family ep).toBitVec ∧ TLS t := by
  obtain ⟨t, p20⟩ := header e c flags
  have p21 := p20.issue .errnoAddress e (by simp [visited]) rfl
  have p22 := p21.move e 22 (.mov .q (.reg .r15) (.reg .rax)) 3 .r15 c.tls rfl
    (moveRegister _ p21.work.live _ _ _)
  obtain ⟨u,p23,tag,keep⟩ := tagStep p22 e
  have p24 := p23.storeCell e 24 .tag .rbp 8 (.reg .rax) 4 (family ep).toBitVec rfl rfl rfl
    (by change u.regs.rax &&& BitVec.allOnes 64 = _; rw [BitVec.and_allOnes, tag])
    (congrArg (· + _) p23.work.ctx)
    rfl rfl rfl rfl rfl rfl
  have eq : putCell (putCell (initialized ep) .tag (inspect s (savedEvent s) .tag)) .tag
      (family ep).toBitVec = initialized ep := by funext i; cases i <;> rfl
  rw [eq] at p24
  exact ⟨_, p24, tag, keep.trans tls⟩

end Discv5.ShellOpen.X86_64.MacOS
