import Proofs.Discv5ShellSendX86_64WindowsPermissions
import Proofs.Discv5ShellSendX86_64WindowsAmbient
import Proofs.Discv5ShellSendX86_64LinuxCommute

import Proofs.Discv5ShellSendX86_64WindowsPrefix

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.ShellSend.X86_64.Linux (readBytes actionRegion patch patchMemory patch_outside patch_readN
  patch_writeN patch_readBytes ReadOutside WriteOutside)
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def Peer (api : APIs) (g : Discv5.Zero.X86_64.Grants) (s : Cpu) (act : Action) (a : Val) : Prop :=
  ¬ CodeAt s a ∧ ¬ (childCode s.rip).Contains a ∧
    ¬ ReadableAt api s act a ∧ ¬ mayWrite api s a ∧ g.writable a ∧ canonical a = true

private theorem observe_shared (s : Cpu) (instr : Instr) (h : readsIndirectTarget instr = false) :
    observe s instr = Linux.observe s instr := by
  obtain ⟨op, len⟩ := instr
  cases op <;> try rfl
  case mov sz dst src =>
    cases dst <;> cases src <;> try simp [observe, Linux.observe]
    rename_i r high address
    cases high <;> rfl
  case bin k sz dst src => cases k <;> cases dst <;> cases src <;> rfl
  case call target =>
    cases target <;> try rfl
    case indirect operand => cases operand <;> first | rfl | cases h
  case jmp target =>
    cases target <;> try rfl
    case indirect operand => cases operand <;> first | rfl | cases h

theorem patch_user (i : WrapperSite) (s : Cpu) (a : Val) (byte : BitVec 8)
    (live : s.ms = none) (rd : ReadOutside a (observe s (siteInstr i)))
    (wr : WriteOutside a (observe s (siteInstr i))) :
    observe (patch s a byte) (siteInstr i) = observe s (siteInstr i) ∧
      step (siteInstr i) (patch s a byte) = patch (step (siteInstr i) s) a byte := by
  rcases instruction_cases i with ⟨same, direct⟩ | other
  · rw [observe_shared _ _ direct] at rd wr ⊢
    rw [observe_shared _ _ direct]
    exact Linux.patch_user (sharedSite i) s (siteInstr i) a byte same live rd wr
  · obtain ⟨op, member, same⟩ := List.any_eq_true.mp other
    have sameInstruction : siteInstr i = op := of_decide_eq_true same
    rw [sameInstruction] at rd wr ⊢
    simp only [distinctInstructions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at rd wr ⊢
    all_goals
      refine ⟨rfl, ?_⟩
      have read (p k) (eq : (observe s _).read = some (p,k)) :
          (patchMemory s.mem a byte).readN p k = s.mem.readN p k :=
        patch_readN _ _ _ _ _ (rd p k eq)
      have write (p k) (eq : (observe s _).write = some (p,k)) (v : Val) :
          (patchMemory s.mem a byte).writeN p v k = patchMemory (s.mem.writeN p v k) a byte :=
        patch_writeN _ _ _ _ _ _ (wr p k eq)
      simp [observe, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read write
      simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip,
        Cpu.setReg, Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand,
        Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get,
        Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt,
        patch, Mem.readSize, Mem.writeSize, Size.bytes, read, write]
      <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, patch]) | rfl)

theorem peer_read {api g initial act a obs}
    (peer : Peer api g initial act a)
    (grant : ∀ p n, obs.read = some (p, n) → BytesGranted (ReadableAt api initial act) g.readable p n) :
    ReadOutside a obs :=
  fun p n eq i fit same => peer.2.2.1 (same ▸ (grant p n eq i fit).1)

theorem peer_write {api g initial act a obs}
    (peer : Peer api g initial act a)
    (grant : ∀ p n, obs.write = some (p, n) → BytesGranted (mayWrite api initial) g.writable p n) :
    WriteOutside a obs :=
  fun p n eq i fit same => peer.2.2.2.1 (same ▸ (grant p n eq i fit).1)

theorem patch_fetch {api g initial act a byte s} {site : Site}
    (peer : Peer api g initial act a)
    (inside : ∀ i < site.bytes.length, CodeAt initial (s.rip + BitVec.ofNat 64 i)) :
    fetch (patch s a byte) site = fetch s site := by
  apply List.map_congr_left
  intro i member
  exact congrArg UInt8.ofBitVec (patch_outside _ _ _ _ (fun eq => peer.1 (eq ▸ inside i (List.mem_range.mp member))))

private theorem patch_child_fetch {api g initial act a byte s}
    (peer : Peer api g initial act a) (valid : (childCode initial.rip).Valid) :
    Discv5.ShellSockaddr.X86_64.fetch .windows (childPC initial.rip) (patch s a byte) =
      Discv5.ShellSockaddr.X86_64.fetch .windows (childPC initial.rip) s := by
  have same : Discv5.ShellSockaddr.X86_64.memoryImage .windows (childPC initial.rip) (patchMemory s.mem a byte) =
      Discv5.ShellSockaddr.X86_64.memoryImage .windows (childPC initial.rip) s.mem := by
    apply List.map_congr_left
    intro i member
    exact congrArg UInt8.ofBitVec (patch_outside _ _ _ _ (fun eq =>
      peer.2.1 (eq ▸ offset_in valid (List.mem_range.mp member))))
  simp only [Discv5.ShellSockaddr.X86_64.fetch, patch, same]

theorem commute_child {api g table socket initial act a s t events}
    (byte : BitVec 8) (peer : Peer api g initial act a) (valid : (childCode initial.rip).Valid)
    (run : ChildSegment initial s events t)
    (allowed : ∀ o ∈ events, Granted api g table socket initial act (.child o)) :
    ChildSegment initial (patch s a byte) events (patch t a byte) := by
  induction run with
  | nil => exact .nil _
  | @next s t instr events live running fetched _ ih =>
    have grant := allowed _ (List.mem_cons_self ..)
    have same := (patch_child_fetch (s := s) (byte := byte) peer valid).trans fetched
    unfold Discv5.ShellSockaddr.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obs, stepEq⟩ := Linux.patch_child_instruction s instr a byte _ fetched live
        (peer_read peer grant.2.1) (peer_write peer grant.2.2)
      have tail := ih (fun o member => allowed o (List.mem_cons_of_mem _ member))
      rw [← stepEq] at tail
      have run := Discv5.ShellSockaddr.X86_64.Segment.next (s := patch s a byte) live running same tail
      rwa [obs] at run
    · cases fetched

theorem patch_stack {api g initial act a byte s}
    (peer : Peer api g initial act a) (stack : ReturnStack g initial s.regs.rsp) :
    (patch s a byte).mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply patch_readN
  intro i fit same
  exact peer.2.2.2.1 (.inl (same ▸ (stack i fit).1))

theorem patch_thunk (name : Import) (s : Cpu) (a : Val) (byte : BitVec 8)
    (live : s.ms = none) (rd : ReadOutside a (observe s (thunkInstr name))) :
    observe (patch s a byte) (thunkInstr name) = observe s (thunkInstr name) ∧
      step (thunkInstr name) (patch s a byte) = patch (step (thunkInstr name) s) a byte := by
  refine ⟨rfl, ?_⟩
  have read (p k) (eq : (observe s (thunkInstr name)).read = some (p,k)) :
      (patchMemory s.mem a byte).readN p k = s.mem.readN p k :=
    patch_readN _ _ _ _ _ (rd p k eq)
  simp [observe, thunkInstr, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read
  simp [step, live, Cpu.stopped, Cpu.setRip, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset,
    Cpu.setRipChecked, Cpu.halt, patch, Mem.readSize, Size.bytes, thunkInstr, read]
  all_goals split <;> simp_all [Cpu.setRip, Cpu.halt]

end Discv5.ShellSend.X86_64.Windows
