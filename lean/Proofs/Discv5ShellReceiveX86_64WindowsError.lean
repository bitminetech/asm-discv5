import Proofs.Discv5ShellReceiveX86_64WindowsWinsock
import Proofs.Discv5ShellReceiveX86_64WindowsClock

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.Bucket.X86_64 (read_word_unchanged spillAddress)
open Discv5.ShellNow.X86_64.Windows (Completion homeWrites_frame)

set_option maxRecDepth 4096

private def saveError : Instr := ⟨.mov .d (.reg .r13) (.reg .rax), 3⟩

private theorem save_error (s : Cpu) (live : s.ms = none) :
    step saveError s = {s with
      regs := {s.regs with r13 := (s.regs.rax.truncate 32).zeroExtend 64}
      rip := s.rip + 3} := by
  simp [saveError, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask]
  rw [BitVec.and_assoc, BitVec.and_self, lowWord_mask]

theorem publish_native_error {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner)
    (pc : s.rip = (Site.wrapper ⟨68, by decide⟩).pc owner.rip)
    (output : s.regs.r12 = (event owner).base) (saved : SavedRegisters owner s)
    (error : UInt32) (valid : validError .windows error) (registers : Completion) :
    ∃ out trace, Replay g api owner socket s (some error) trace [.lastError error registers] out none ∧
      trace.length = 16 ∧ Returned owner out ∧ out.mem.readSize .q (event owner).base = 24 ∧
      out.mem.readSize .q ((event owner).base + 8) = 8 ∧
      out.mem.readSize .q ((event owner).base + 16) = error.toBitVec.zeroExtend 64 := by
  let child := enterCallState s (errorPC owner.rip) (owner.rip + 0x11c)
  let apiState := child.setRip api.error
  obtain ⟨call, apiLive, atApi, apiSP, link, apiFrame, home, callMem⟩ :=
    winsock_call (pending := some error) entry stable .error live sp pc
  change apiState.regs.rsp = localBase owner - 8#64 at apiSP
  change Frame owner apiState at apiFrame
  let ret := nativeReturn registers error.toBitVec apiState.mem apiState
  have systemStep : Replay g api owner socket apiState (some error)
      [.lastError apiState.rip (homeOffsets registers)] [.lastError error registers] ret none :=
    .lastError registers error valid apiLive atApi link apiSP home (.done _ _)
  have retLive : ret.ms = none := apiLive
  have retPC : ret.rip = (Site.wrapper ⟨69, by decide⟩).pc owner.rip := link
  have retSP : ret.regs.rsp = localBase owner := by
    change apiState.regs.rsp + 8#64 = _
    rw [apiSP]
    exact BitVec.sub_add_cancel _ _
  have retOutput : ret.regs.r12 = (event owner).base := output
  have retError : (ret.regs.rax.truncate 32).zeroExtend 64 = error.toBitVec.zeroExtend 64 := by
    change ((registers.rax.extractLsb' 32 32 ++ error.toBitVec).truncate 32).zeroExtend 64 = _
    generalize registers.rax.extractLsb' 32 32 = hi
    generalize error.toBitVec = lo
    bv_decide
  have retFrame : Frame owner ret := by
    intro a outside
    change (registers.writeHome apiState.regs.rsp apiState.mem).read a = _
    rw [homeWrites_frame]
    · exact apiFrame a outside
    · intro j same
      obtain ⟨region, member, covers⟩ := home.2.1 j.val j.isLt
      exact outside _ member (same ▸ covers)
  have retSaved : SavedRegisters owner ret := by
    intro k kf
    apply Eq.trans _ (saved k kf)
    apply read_word_unchanged
    intro j jf
    let a := spillAddress owner (k + 1) + BitVec.ofNat 64 j
    have high := saved_above_call entry (child := apiState) apiSP kf jf
    change apiState.regs.rsp.toNat + 40 ≤ a.toNat at high
    have lower : apiState.regs.rsp.toNat = owner.regs.rsp.toNat - 256 := by
      rw [apiSP, localBase, BitVec.sub_sub]
      change (owner.regs.rsp - 256#64).toNat = _
      exact BitVec.toNat_sub_of_le (by change 256 ≤ owner.regs.rsp.toNat; have := entry.stackRoom; omega)
    have room := entry.stackRoom
    have limit := owner.regs.rsp.isLt
    rw [show ret.mem = registers.writeHome apiState.regs.rsp apiState.mem from rfl, homeWrites_frame]
    · exact callMem a (by
        intro hit
        have lt := hit.2
        change a.toNat < (localBase owner - 8#64).toNat + 8 at lt
        rw [← apiSP] at lt
        change a.toNat < apiState.regs.rsp.toNat + 8 at lt
        omega)
    · intro byte eq
      have jRange := byte.isLt
      have natural := congrArg BitVec.toNat eq
      have jNat : (BitVec.ofNat 64 byte.val).toNat = byte.val := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change a.toNat = (apiState.regs.rsp + 8#64 + BitVec.ofNat 64 byte.val).toNat at natural
      have offset : (8#64 + BitVec.ofNat 64 byte.val).toNat = 8 + byte.val := by
        rw [BitVec.toNat_add, jNat]
        change (8 + byte.val) % 2^64 = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.add_assoc, BitVec.toNat_add apiState.regs.rsp, lower, offset,
        Nat.mod_eq_of_lt (by omega)] at natural
      rw [lower] at high
      omega
  have body : (⟨owner.rip, Windows.body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
  have action := retire_wrapper (error := none) entry
    (stable_loaded entry retFrame body entry.wrapper) ⟨69, by decide⟩ retLive retPC
    (show decode (Site.wrapper ⟨69, by decide⟩).encoding = some saveError from by decide +kernel)
    (by constructor <;> intro p n seen <;> contradiction)
  have after := save_error ret retLive
  let idle := step saveError ret
  have idleFrame : Frame owner idle := by
    intro a outside
    change (step saveError ret).mem.read a = _
    rw [after]
    exact retFrame a outside
  have idleSaved : SavedRegisters owner idle := by
    intro k kf
    change (step saveError ret).mem.readSize .q _ = _
    rw [after]
    exact retSaved k kf
  have idleLive : idle.ms = none := by dsimp only [idle]; rw [after]; exact retLive
  have idleOutput : idle.regs.r12 = (event owner).base := by dsimp only [idle]; rw [after]; exact retOutput
  have idleSP : idle.regs.rsp = localBase owner := by dsimp only [idle]; rw [after]; exact retSP
  have idlePC : idle.rip = owner.rip + 0x11f := by
    dsimp only [idle]
    rw [after]
    change ret.rip + 3#64 = _
    rw [retPC]
    change owner.rip + 0x11c#64 + 3#64 = owner.rip + 0x11f#64
    rw [BitVec.add_assoc]
    rfl
  have diagnostic : idle.regs.r13 = error.toBitVec.zeroExtend 64 := by
    dsimp only [idle]
    rw [after]
    exact retError
  obtain ⟨out, tail, close, size, abi, _, bytes, tag, payload⟩ :=
    publish_idle_and_return entry idleFrame idleLive idleOutput idlePC idleSaved idleSP
  rw [idleOutput] at bytes tag
  rw [idleOutput, diagnostic] at payload
  exact ⟨out, _, (((call.append systemStep).append action).append close),
    by simp [size], abi, bytes, tag, payload⟩

end Discv5.ShellReceive.X86_64.Windows
