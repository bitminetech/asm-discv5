import Proofs.Discv5ShellSendX86_64WindowsReply
import Proofs.Discv5ShellSendX86_64WindowsReject

namespace Discv5.ShellSend.X86_64.Windows

open X86

theorem send_reply_reached {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s) (c : Completion)
    (live : v.ms = none) (pc : v.rip = api.sendto)
    (permitted : SendPermitted g v) (descriptor : (asRequest v socket).descriptor = socket.descriptor)
    (valid : c.Valid .windows (asRequest v socket)) :
    Edge api g table socket s.rip (continuation s) .idle v
      [.send v.rip (arguments v) v.regs.rsp (api.sendVolatile.homeWrites.map fun w => w.1.val)]
      [(asRequest v socket, c)] (Phase.reply c) (api.sendReturn c v) := by
  have away : v.rip ≠ continuation s := by
    rw [pc]
    intro same
    have distinct := entry.distinctReturns
    simp [same] at distinct
  exact .send away ⟨live, pc, permitted, .issue entry.owns descriptor rfl, .complete entry.owns valid, rfl⟩

def lastErrorTrace (api : APIs) (s : Cpu) : List Observation :=
  importTrace s .lastError ++
    [.error api.lastError (s.regs.rsp - 240) (api.errorVolatile.homeWrites.map fun w => w.1.val),
     ordinaryAt s 138 3]

def saveError (v : Cpu) : Cpu :=
  {v with regs := {v.regs with r13 := (v.regs.rax.truncate 32).zeroExtend 64}
          rip := v.rip + 3}

theorem save_error_effect (v : Cpu) (live : v.ms = none) :
    step (siteInstr ⟨34, by decide⟩) v = saveError v := by
  change step ⟨.mov .d (.reg .r13) (.reg .rax), 3⟩ v = _
  rw [step_mov_reg_reg .d .r13 .rax live]
  simp [saveError, Regs.get, Regs.set, Value.writeView, Cpu.getReg, Value.trunc, Size.mask]
  rw [BitVec.and_assoc, BitVec.and_self, Discv5.ShellReceive.X86_64.Windows.lowWord_mask]

theorem last_error_replay {api g table socket act s u}
    (entry : ScopedEntry api g table socket act s) (code : UInt32)
    (pc : u.rip = s.rip + 133) (live : u.ms = none) (sp : u.regs.rsp = localSP s)
    (stable : Frame api s u) (saved : Linux.Saved s u) (event : Linux.encodeEvent s u {})
    (pointer : u.regs.r12 = s.regs.rdx) :
    ∃ t, Replay api g table socket s.rip (continuation s) (.errorPending code) u
      (lastErrorTrace api s) [] .errorRead t ∧
      t.ms = none ∧ t.rip = s.rip + 141 ∧ t.regs.rsp = localSP s ∧ t.regs.r12 = s.regs.rdx ∧
      UInt64.ofBitVec t.regs.r13 = UInt64.ofNat code.toNat ∧
      Frame api s t ∧ Linux.Saved s t ∧ Linux.encodeEvent s t {} := by
  let v := transfer u s.rip api .lastError
  obtain ⟨call, stack, ret, keep, unchanged⟩ :=
    transfer_replay entry .lastError (.errorPending code) live stable pc sp
  have away : v.rip ≠ continuation s := by
    change api.lastError ≠ continuation s
    intro same
    have distinct := entry.distinctReturns
    simp [same] at distinct
  let w := api.errorReturn code v
  have getError : Edge api g table socket s.rip (continuation s) (.errorPending code) v
      [.error v.rip v.regs.rsp (api.errorVolatile.homeWrites.map fun x => x.1.val)]
      [] .errorRead w :=
    .error away ⟨live, rfl, native_return_slot entry stack ret, rfl⟩
  have changed : Unchanged s u w :=
    unchanged.trans (home_unchanged entry stack api.errorVolatile code.toBitVec)
  obtain ⟨wFrame, wSaved, wEvent⟩ := changed.preserved entry stable saved event
  have resume : w.rip = s.rip + 138 := by
    change v.mem.readSize .q v.regs.rsp = _
    exact ret.trans (by simp [returnPC, callOffset, BitVec.add_assoc])
  have store := entry.userStep wFrame (.wrapper ⟨34, by decide⟩) resume live
    (save_error_effect w live) .errorRead
  have history := call.append (.extend getError (.extend store (.empty _ _)))
  refine ⟨saveError w, ?_, live, ?_, native_sp_back stack, pointer, ?_, wFrame, wSaved, wEvent⟩
  · have addr : v.rip = api.lastError := rfl
    have obs : observe w (Site.wrapper ⟨34, by decide⟩).instruction = ⟨w.rip, 3, none, none⟩ := rfl
    rw [addr, show v.regs.rsp = s.regs.rsp - 240 from stack, obs, resume] at history
    exact history
  · change w.rip + 3 = _
    rw [resume, BitVec.add_assoc]
    rfl
  · have result : w.regs.rax.truncate 32 = code.toBitVec := native_result _ _ _
    change UInt64.ofBitVec ((w.regs.rax.truncate 32).zeroExtend 64) = _
    rw [result]
    apply UInt64.toNat_inj.mp
    change (code.toBitVec.setWidth 64).toNat = (BitVec.ofNat 64 code.toNat).toNat
    rw [BitVec.toNat_setWidth_of_le (by decide), UInt32.toNat_toBitVec, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by have := code.toBitVec.isLt; rw [UInt32.toNat_toBitVec] at this; omega)).symm

end Discv5.ShellSend.X86_64.Windows
