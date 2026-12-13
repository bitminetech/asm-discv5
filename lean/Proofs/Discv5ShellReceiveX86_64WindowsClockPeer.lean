import Proofs.Discv5ShellReceiveX86_64WindowsNativePeer
import Proofs.Discv5ShellNowX86_64WindowsConcurrency
import Proofs.Discv5ShellNowX86_64WindowsPublic
import Proofs.Discv5ShellNowX86_64WindowsDeterminism
import Proofs.Discv5ShellReceiveX86_64WindowsEndpoint

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_readN patch_writeN)
open Discv5.ShellNow.X86_64.Windows (Grants Completion text importCode importSlot continuation called called_mem returned
    returned_memory returned_pc finished released divided divisor cleared loaded runTrace trace_public
    finished_unique run_finished Finished)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem child_return_apart {g api table socket deadline owner a} {s : Cpu}
    (entry : Entry g api table socket deadline owner) (peer : Peer api owner a)
    (sp : s.regs.rsp = localBase owner - 8) : ∀ i < 8, a ≠ s.regs.rsp + BitVec.ofNat 64 i := by
  obtain ⟨valid, subset⟩ := input_region entry 48 8 (by decide) (by decide)
  have base : s.regs.rsp = (stack owner).base + BitVec.ofNat 64 48 := by
    rw [sp]
    change owner.regs.rsp - 248 - 8 = owner.regs.rsp - 304 + 48
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  intro i fit equal
  exact peer.1 (stack owner) (by simp [ownerWrites])
    (subset a (equal ▸ (show (⟨(stack owner).base + BitVec.ofNat 64 48, 8⟩ : Region).Contains
      (s.regs.rsp + BitVec.ofNat 64 i) by rw [base]; exact Discv5.Bucket.X86_64.offset_in valid fit)))

theorem child_return_peer {g api table socket deadline owner a} {s : Cpu}
    (entry : Entry g api table socket deadline owner) (peer : Peer api owner a)
    (sp : s.regs.rsp = localBase owner - 8) (byte : BitVec 8) :
    resume (patch s a byte) = resume s :=
  patch_readN _ _ _ _ 8 (child_return_apart entry peer sp)

theorem clock_frame_apart {g api table socket deadline owner a} {s : Cpu}
    (entry : Entry g api table socket deadline owner) (peer : Peer api owner a)
    (sp : s.regs.rsp = localBase owner - 8) :
    ∀ i < 48, a ≠ (s.regs.rsp - 48) + BitVec.ofNat 64 i := by
  have base : s.regs.rsp - 48 = (stack owner).base := by
    rw [sp]
    change owner.regs.rsp - 248 - 8 - 48 = owner.regs.rsp - 304
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [base]
  exact fun i fit => peer_region peer (r := stack owner) (by simp [ownerWrites])
    (entry.regionsValid _ (by simp [ownerWrites])) i (by change i < 304; omega)

private theorem clock_entry_peer {g api table socket deadline owner a} {s : Cpu}
    (entry : Entry g api table socket deadline owner) (peer : Peer api owner a)
    (pc : s.rip = clockPC owner.rip) (sp : s.regs.rsp = localBase owner - 8)
    (native : Discv5.ShellNow.X86_64.Windows.Entry g api.clock s) (byte : BitVec 8) :
    Discv5.ShellNow.X86_64.Windows.Entry g api.clock (patch s a byte) := by
  have main : text s.rip ∈ linkedCode owner := by simp [pc, linkedCode]
  have thunk : importCode s.rip ∈ linkedCode owner := by simp [pc, linkedCode]
  have slot : importSlot s.rip ∈ stableData owner := by simp [pc, stableData]
  have ret : continuation (patch s a byte) = continuation s := child_return_peer entry peer sp byte
  refine { native with
    main := loaded_patch native.main (peer_region peer (by simp [main]) native.codeValid) byte
    imported := loaded_patch native.imported (peer_region peer (by simp [thunk]) native.importValid) byte
    slotValue := (patch_readN _ _ _ _ 8
      (peer_region peer (by simp [slot]) native.slotValid)).trans native.slotValue
    resume := by simpa only [ret] using native.resume
    apiOutside := by simpa only [ret] using native.apiOutside
    returnOutside := by simpa only [ret] using native.returnOutside }

private theorem clock_outside_slice {s : Cpu} {a : Val}
    (away : ∀ i < 48, a ≠ s.regs.rsp - 48 + BitVec.ofNat 64 i)
    (offset n : Nat) (fit : offset + n ≤ 48) :
    ∀ i < n, a ≠ s.regs.rsp - 48 + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
  intro i bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact away _ (by omega)

private theorem clock_returned_patch {g : Grants} {api : Val} {s : Cpu} {a : Val}
    (entry : Discv5.ShellNow.X86_64.Windows.Entry g api s)
    (patched : Discv5.ShellNow.X86_64.Windows.Entry g api (patch s a byte))
    (c : Completion) (away : ∀ i < 48, a ≠ s.regs.rsp - 48 + BitVec.ofNat 64 i) :
    returned api c (patch s a byte) = patch (returned api c s) a byte := by
  have callMemory : (called (patch s a byte)).mem = patchMemory (called s).mem a byte := by
    rw [called_mem, called_mem]
    exact patch_writeN _ _ _ _ _ 8 (fun i fit => away i (by omega))
  have call : called (patch s a byte) = patch (called s) a byte := by
    suffices called (patch s a byte) =
        { called s with mem := (called (patch s a byte)).mem } by
      rw [callMemory] at this
      exact this
    rfl
  have home : c.writeHome (s.regs.rsp - 48) (patchMemory (called s).mem a byte) =
      patchMemory (c.writeHome (s.regs.rsp - 48) (called s).mem) a byte :=
    writeHome_peer c (clock_outside_slice away 8 32 (by decide))
  have outAway : ∀ i < 8, a ≠ s.regs.rsp - 8 + BitVec.ofNat 64 i := by
    have base : s.regs.rsp - 48 + BitVec.ofNat 64 40 = s.regs.rsp - 8 := by bv_decide
    simpa only [base] using clock_outside_slice away 40 8 (by decide)
  have mem : (returned api c (patch s a byte)).mem = patchMemory (returned api c s).mem a byte := by
    rw [returned_memory, returned_memory, callMemory]
    rw [show (patch s a byte).regs.rsp = s.regs.rsp from rfl, home]
    exact patch_writeN _ _ _ _ _ 8 outAway
  have rip : (returned api c (patch s a byte)).rip = (returned api c s).rip := by
    rw [returned_pc, returned_pc]
    rfl
  unfold returned at mem rip ⊢
  rw [call] at mem rip ⊢
  simp only [Completion.finish, Cpu.setRip, patch] at mem rip ⊢
  rw [mem, rip]

local macro "commute_register" : tactic =>
  `(tactic| (
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked,
      Operand.isMem, wellFormed2, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true, Cpu.readOperand,
      Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setMdPair, Cpu.getReg, Cpu.mdHi,
      Regs.set, Regs.get, patch]
    split <;> try rfl
    all_goals (repeat first | (split <;> simp_all [Cpu.halt, Cpu.stopped]) | rfl)
  ))

private theorem clock_xor_patch (s : Cpu) (a : Val) (byte : BitVec 8) :
    step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (patch s a byte) =
      patch (step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s) a byte := by
  commute_register

private theorem clock_mov_patch (s : Cpu) (a : Val) (byte : BitVec 8) :
    step ⟨.mov .d (.reg .rcx) (.imm 10000), 5⟩ (patch s a byte) =
      patch (step ⟨.mov .d (.reg .rcx) (.imm 10000), 5⟩ s) a byte := by
  commute_register

private theorem clock_div_patch (s : Cpu) (a : Val) (byte : BitVec 8) :
    step ⟨.muldiv .div .q (.reg .rcx), 3⟩ (patch s a byte) =
      patch (step ⟨.muldiv .div .q (.reg .rcx), 3⟩ s) a byte := by
  commute_register

private theorem clock_finished_patch {g : Grants} {api : Val} {s : Cpu} {a : Val}
    (entry : Discv5.ShellNow.X86_64.Windows.Entry g api s)
    (patched : Discv5.ShellNow.X86_64.Windows.Entry g api (patch s a byte))
    (c : Completion) (away : ∀ i < 48, a ≠ s.regs.rsp - 48 + BitVec.ofNat 64 i)
    (ret : continuation (patch s a byte) = continuation s) :
    finished api c (patch s a byte) = patch (finished api c s) a byte := by
  have returnedEq := clock_returned_patch entry patched c away
  unfold finished released divided divisor cleared loaded
  rw [returnedEq, ret]
  have loadEq : ((patch (returned api c s) a byte).setReg .q .rax c.value).setRip (s.rip + 19) =
      patch (loaded api c s) a byte := rfl
  rw [show (patch s a byte).rip = s.rip from rfl, loadEq, clock_xor_patch, clock_mov_patch, clock_div_patch]
  rfl

theorem clock_child_peer {g api table socket deadline owner a t trace} {s : Cpu}
    (entry : Entry g api table socket deadline owner) (peer : Peer api owner a)
    (pc : s.rip = clockPC owner.rip) (sp : s.regs.rsp = localBase owner - 8)
    (native : Discv5.ShellNow.X86_64.Windows.Entry g api.clock s) (c : Completion)
    (byte : BitVec 8) (run : Finished api.clock c s t trace) :
    Discv5.ShellNow.X86_64.Windows.Entry g api.clock (patch s a byte) ∧
      Finished api.clock c (patch s a byte) (patch t a byte) trace := by
  have patched := clock_entry_peer entry peer pc sp native byte
  have ret : continuation (patch s a byte) = continuation s := child_return_peer entry peer sp byte
  obtain ⟨rfl, rfl⟩ := finished_unique native c run
  refine ⟨patched, ?_⟩
  have sameTrace := trace_public (c := c) (d := c) patched native ⟨rfl, rfl, ret, rfl, rfl, rfl⟩
  have finishedRun := run_finished patched c
  rw [sameTrace, clock_finished_patch native patched c (clock_frame_apart entry peer sp) ret] at finishedRun
  exact finishedRun.1

end Discv5.ShellReceive.X86_64.Windows
