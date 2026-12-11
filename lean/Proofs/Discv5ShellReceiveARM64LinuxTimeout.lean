import Proofs.Discv5ShellReceiveARM64LinuxDeadline

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def timeoutSeconds (ms : Address) : Address := ms / 1000#64

def timeoutRemainder (ms : Address) : Address :=
  ms - timeoutSeconds ms * 1000#64

def timeoutNanoseconds (ms : Address) : Address := timeoutRemainder ms * 1000000#64

theorem timeout_seconds (ms : Address) : (timeoutSeconds ms).toNat = ms.toNat / 1000 := by
  rw [timeoutSeconds, BitVec.toNat_udiv]
  rfl

theorem timeout_product (ms : Address) :
    (timeoutSeconds ms * 1000#64).toNat = ms.toNat / 1000 * 1000 := by
  rw [BitVec.toNat_mul, timeout_seconds]
  change (ms.toNat / 1000 * 1000) % 2^64 = _
  have le := Nat.div_mul_le_self ms.toNat 1000
  have fits := ms.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem timeout_remainder (ms : Address) : (timeoutRemainder ms).toNat = ms.toNat % 1000 := by
  unfold timeoutRemainder
  rw [BitVec.toNat_sub_of_le (by change (timeoutSeconds ms * 1000#64).toNat ≤ ms.toNat; rw [timeout_product]; exact Nat.div_mul_le_self _ _), timeout_product]
  have := Nat.mod_add_div ms.toNat 1000
  omega

theorem timeout_nanoseconds (ms : Address) : (timeoutNanoseconds ms).toNat = ms.toNat % 1000 * 1000000 := by
  rw [timeoutNanoseconds, BitVec.toNat_mul, timeout_remainder]
  change (ms.toNat % 1000 * 1000000) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)


def timeoutSaved (s : State) : State :=
  (s.writeReg64 (.gpr 22) (s.readReg64 (.gpr 9))).advancePC

def timeoutDivisor (s : State) : State :=
  ((timeoutSaved s).writeReg64 (.gpr 10) 1000).advancePC

def timeoutQuotient (s : State) : State :=
  ((timeoutDivisor s).writeReg64 (.gpr 11) (timeoutSeconds (s.readReg64 (.gpr 9)))).advancePC

def timeoutResidual (s : State) : State :=
  ((timeoutQuotient s).writeReg64 (.gpr 12) (timeoutRemainder (s.readReg64 (.gpr 9)))).advancePC

def timeoutScaleLow (s : State) : State :=
  ((timeoutResidual s).writeReg64 (.gpr 10) 16960).advancePC

def timeoutScale (s : State) : State :=
  ((timeoutScaleLow s).writeReg64 (.gpr 10) 1000000).advancePC

def timeoutWords (s : State) : State :=
  ((timeoutScale s).writeReg64 (.gpr 12) (timeoutNanoseconds (s.readReg64 (.gpr 9)))).advancePC

theorem pc_step {base : Address} {i : Slot} {off : Nat} (adjacent : i.val * 4 + 4 = off) :
    pcAt base i + 4#64 = base + BitVec.ofNat 64 off := by
  rw [pcAt, BitVec.add_assoc]
  change base + (BitVec.ofNat 64 (i.val * 4) + BitVec.ofNat 64 4) = _
  rw [← BitVec.ofNat_add, adjacent]

theorem prepare_timeout_words {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (position : t.pc = pcAt s.pc 12) :
    ∃ trace, Replay s t trace [] (timeoutWords t) ∧ trace.length = 7 := by
  have p13 : (timeoutSaved t).pc = pcAt s.pc 13 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have p14 : (timeoutDivisor t).pc = pcAt s.pc 14 := by
    change (timeoutSaved t).pc + 4#64 = _
    rw [p13]
    exact pc_step (by decide)
  have p15 : (timeoutQuotient t).pc = pcAt s.pc 15 := by
    change (timeoutDivisor t).pc + 4#64 = _
    rw [p14]
    exact pc_step (by decide)
  have p16 : (timeoutResidual t).pc = pcAt s.pc 16 := by
    change (timeoutQuotient t).pc + 4#64 = _
    rw [p15]
    exact pc_step (by decide)
  have p17 : (timeoutScaleLow t).pc = pcAt s.pc 17 := by
    change (timeoutResidual t).pc + 4#64 = _
    rw [p16]
    exact pc_step (by decide)
  have op12 : (userProgram s.pc).evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 9) .LSL 0) t =
      timeoutSaved t :=
    Discv5.Action.ARM64.move_gpr s.pc t (.gpr 22) (.gpr 9)
  have op13 : (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 1000 0) (timeoutSaved t) =
      timeoutDivisor t := rfl
  have op14 : (userProgram s.pc).evalInst (.dataProc2 .W64 .UDIV (.gpr 11) (.gpr 9) (.gpr 10)) (timeoutDivisor t) =
      timeoutQuotient t := rfl
  have op15 : (userProgram s.pc).evalInst (.dataProc3 .W64 .MSUB (.gpr 12) (.gpr 11) (.gpr 10) (.gpr 9))
      (timeoutQuotient t) = timeoutResidual t := rfl
  have op16 : (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 16960 0) (timeoutResidual t) =
      timeoutScaleLow t := rfl
  have op17 : (userProgram s.pc).evalInst (.moveWide .W64 .MOVK (.gpr 10) 15 16) (timeoutScaleLow t) =
      timeoutScale t := by
    change ((timeoutScaleLow t).writeReg64 (.gpr 10)
      ((16960#64 &&& ~~~(0xffff#64 <<< (16 : Nat))) ||| (15#64 <<< (16 : Nat)))).advancePC = _
    have mask : ((16960#64 &&& ~~~(0xffff#64 <<< (16 : Nat))) ||| (15#64 <<< (16 : Nat))) =
        1000000#64 := by decide +kernel
    rw [mask]
    rfl
  have op18 : (userProgram s.pc).evalInst (.dataProc3 .W64 .MADD (.gpr 12) (.gpr 12) (.gpr 10) .xzr)
      (timeoutScale t) = timeoutWords t := by
    change ((timeoutScale t).writeReg64 (.gpr 12)
      (0#64 + timeoutRemainder (t.readReg64 (.gpr 9)) * 1000000#64)).advancePC = _
    rw [BitVec.zero_add]
    rfl
  have p18 : (timeoutScale t).pc = pcAt s.pc 18 := by
    change (timeoutScaleLow t).pc + 4#64 = _
    rw [p17]
    exact pc_step (by decide)
  have r12 := retire e (i := 12) stable position running (by decide +kernel) (by decide) op12
  have r13 := retire e (i := 13) (u := timeoutSaved t) stable p13 running (by decide +kernel) (by decide) op13
  have r14 := retire e (i := 14) (u := timeoutDivisor t) stable p14 running (by decide +kernel) (by decide) op14
  have r15 := retire e (i := 15) (u := timeoutQuotient t) stable p15 running (by decide +kernel) (by decide) op15
  have r16 := retire e (i := 16) (u := timeoutResidual t) stable p16 running (by decide +kernel) (by decide) op16
  have r17 := retire e (i := 17) (u := timeoutScaleLow t) stable p17 running (by decide +kernel) (by decide) op17
  have r18 := retire e (i := 18) (u := timeoutScale t) stable p18 running (by decide +kernel) (by decide) op18
  exact ⟨_, ((((((r12.append r13).append r14).append r15).append r16).append r17).append r18), rfl⟩


def storedTimeout (s t : State) : State :=
  let first := t.mem.write64 (localBase s + 208)
    (t.readReg64 (.gpr 11))
  let second := first.write64 (localBase s + 208 + 8)
    (t.readReg64 (.gpr 12))
  (t.setMem second).advancePC

def finiteTimeout (s t : State) : State :=
  ((storedTimeout s t).writeReg64 .x2 (localBase s + 208)).advancePC

private theorem timeout_store_effect {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (stack : t.sp = localBase s) :
    (userProgram s.pc).evalInst (.stp .W64 (.gpr 11) (.gpr 12) (.Offset .sp 208)) t = storedTimeout s t := by
  have aligned : t.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    change t.sp.toNat % 16 = 0
    rw [stack]
    exact local_aligned e
  have granted₀ : t.mem.canWrite (t.sp + (208 : Address)) 8 = true := by
    change t.mem.canWrite (t.sp + (208 : Address)) 8 = true
    rw [stack]
    exact local_writable e stable (off := 208) (width := 8) (by decide)
  have granted₁ : t.mem.canWrite (t.sp + (208 : Address) + (8 : Address)) 8 = true := by
    change t.mem.canWrite (t.sp + (208 : Address) + (8 : Address)) 8 = true
    rw [stack, BitVec.add_assoc]
    exact local_writable e stable (off := 216) (width := 8) (by decide)
  have effect : (userProgram s.pc).evalInst (.stp .W64 (.gpr 11) (.gpr 12) (.Offset .sp 208)) t =
      storedTimeout s t := by
    have executed := Discv5.Bucket.ARM64.save_offset s.pc t 208 (.gpr 11) (.gpr 12)
      aligned granted₀ granted₁
    change (userProgram s.pc).evalInst (.stp .W64 (.gpr 11) (.gpr 12) (.Offset .sp 208)) t =
      _ at executed
    rw [executed]
    unfold Discv5.Bucket.ARM64.savePair
    change (t.setMem
      ((t.mem.write64 (t.sp + (208 : Address)) (t.readReg64 (.gpr 11))).write64
        (t.sp + (208 : Address) + (8 : Address)) (t.readReg64 (.gpr 12)))).advancePC = _
    rw [stack]
    rfl
  exact effect

private theorem timeout_store_frame {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) : Frame s (storedTimeout s t) := by
  let addr := localBase s + (208 : Address)
  let first := t.setMem (t.mem.write64 addr (t.readReg64 (.gpr 11)))
  have owned₀ : ∀ j < 8, Writable s (addr + BitVec.ofNat 64 j) := by
    intro j fit
    exact ⟨frame s, by simp [writableRegions], local_span e (off := 208) (width := 8) (by decide) j fit⟩
  have f₀ : Frame s first := frame_write (s := s) (t := t) stable addr (t.readReg64 (.gpr 11)) owned₀
  have owned₁ : ∀ j < 8, Writable s (addr + (8 : Address) + BitVec.ofNat 64 j) := by
    intro j fit
    refine ⟨frame s, by simp [writableRegions], ?_⟩
    change (frame s).Contains ((localBase s + (208 : Address)) + (8 : Address) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc (localBase s)]
    exact local_span e (off := 216) (width := 8) (by decide) j fit
  let second := first.setMem (first.mem.write64 (addr + 8) (t.readReg64 (.gpr 12)))
  have written : Frame s second :=
    frame_write (s := s) (t := first) f₀ (addr + 8) (t.readReg64 (.gpr 12)) owned₁
  have memory : second.mem = (storedTimeout s t).mem := by
    dsimp only [storedTimeout, second, first, addr, State.setMem, State.advancePC]
  exact frame_same_memory memory written

private theorem save_timeout_pair {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (position : t.pc = pcAt s.pc 19) :
    ∃ trace, Replay s t trace [] (storedTimeout s t) ∧
      trace.length = 1 ∧ Frame s (storedTimeout s t) := by
  have effect := timeout_store_effect e stable stack
  have step := retire e (u := t) (i := 19) stable position running
    (by decide +kernel) (by decide) effect (by
      change WriteLoan s t (t.sp + 208) 16
      rw [stack]
      exact local_write_loan e stable (off := 208) (by decide))
  exact ⟨_, step, rfl, timeout_store_frame e stable⟩

theorem store_timeout {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (position : t.pc = pcAt s.pc 19) :
    ∃ trace, Replay s t trace [] (finiteTimeout s t) ∧
      trace.length = 2 ∧ Frame s (finiteTimeout s t) := by
  obtain ⟨trace, step, len, f₁⟩ := save_timeout_pair e stable running stack position
  have next : (storedTimeout s t).pc = pcAt s.pc 20 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have pointer : (userProgram s.pc).evalInst (.addSubImm .W64 .ADD .x2 .sp 208 false) (storedTimeout s t) =
      finiteTimeout s t := by
    have addition := Discv5.Bucket.ARM64.add_imm s.pc (storedTimeout s t) .x2 .sp 208
    change (userProgram s.pc).evalInst (.addSubImm .W64 .ADD .x2 .sp 208 false) (storedTimeout s t) = _ at addition
    rw [addition]
    change ((storedTimeout s t).writeReg64 .x2 (t.sp + (208 : Address))).advancePC = _
    rw [stack]
    rfl
  have address := retire e (u := storedTimeout s t) (i := 20) f₁ next running
    (by decide +kernel) (by decide) pointer
  exact ⟨_, step.append address, by rw [List.length_append, len]; rfl, f₁⟩

end Discv5.ShellReceive.ARM64.Linux
