import ImportedProofs.Discv5ReseedARM64.WrapperFetch

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported
abbrev Addr := BitVec 64

-- The restoring-load proof follows asm-crypto 0e78dcd's HMACSHA256 ARM64
-- frame proof. Here the return instruction is fetched separately.
def restoreCode (frame : Addr) : List Arm64.Instr := [
  .ldp .W64 false .x27 .x28 (.Offset .sp 80#64),
  .ldp .W64 false .x25 .x26 (.Offset .sp 64#64),
  .ldp .W64 false .x23 .x24 (.Offset .sp 48#64),
  .ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
  .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
  .ldp .W64 false .x29 .lr (.PostIndex .sp frame)]

def restoreRegs (s : Arm64.State) : Arm64.State :=
  let load (st : Arm64.State) (reg : Arm64.Reg) (disp : Addr) :=
    st.writeReg64 reg (s.mem.read64 (s.sp + disp))
  let st := load (load s .x27 80#64) .x28 88#64
  let st := load (load st .x25 64#64) .x26 72#64
  let st := load (load st .x23 48#64) .x24 56#64
  let st := load (load st .x21 32#64) .x22 40#64
  let st := load (load st .x19 16#64) .x20 24#64
  load (load st .x29 0#64) .lr 8#64

def restoreState (s : Arm64.State) (frame : Addr) : Arm64.State :=
  ((restoreRegs s).writeReg64 .sp (s.sp + frame)).setPC (s.pc + 24#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem return_code (s : Arm64.State) (frame : Addr)
    (aligned : s.spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded (restoreCode frame) s = restoreState s frame := by
  have r0 : s.mem.canRead s.sp 8 = true := by simpa using canRead ⟨0, by decide⟩
  have r1 : s.mem.canRead (s.sp + 8#64) 8 = true := canRead ⟨1, by decide⟩
  have r2 : s.mem.canRead (s.sp + 16#64) 8 = true := canRead ⟨2, by decide⟩
  have r3 : s.mem.canRead (s.sp + 24#64) 8 = true := canRead ⟨3, by decide⟩
  have r4 : s.mem.canRead (s.sp + 32#64) 8 = true := canRead ⟨4, by decide⟩
  have r5 : s.mem.canRead (s.sp + 40#64) 8 = true := canRead ⟨5, by decide⟩
  have r6 : s.mem.canRead (s.sp + 48#64) 8 = true := canRead ⟨6, by decide⟩
  have r7 : s.mem.canRead (s.sp + 56#64) 8 = true := canRead ⟨7, by decide⟩
  have r8 : s.mem.canRead (s.sp + 64#64) 8 = true := canRead ⟨8, by decide⟩
  have r9 : s.mem.canRead (s.sp + 72#64) 8 = true := canRead ⟨9, by decide⟩
  have r10 : s.mem.canRead (s.sp + 80#64) 8 = true := canRead ⟨10, by decide⟩
  have r11 : s.mem.canRead (s.sp + 88#64) 8 = true := canRead ⟨11, by decide⟩
  simp (config := { decide := true, maxDischargeDepth := 64 }) [restoreCode, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.State.writeReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, BitVec.add_assoc,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29, Arm64.Reg.lr,
    aligned, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, restoreState, restoreRegs]
  simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.advancePC, BitVec.add_assoc,
    Arm64.State.writeReg64, Arm64.RegFile.write]


def restoreWords (branch : BitVec 32) : List (BitVec 32) :=
  ((words branch).toList.drop 26).take 7

def releaseInstruction : Instr := .addSubImm .W64 .ADD .sp .sp 96#12 false

def releaseState (s : State) : State := (s.writeReg64 .sp (s.sp + 96#64)).advancePC

theorem release_runs (s : State) : execInstWithSvc noSyscalls releaseInstruction s = releaseState s := by
  simp [releaseInstruction, releaseState, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
    evalAddSub, addWithCarry64_add]

theorem restore_encode (branch : BitVec 32) :
    (restoreWords branch).mapM decode = some (releaseInstruction :: restoreCode 96#64) := rfl

theorem restore_runs (branch : BitVec 32) (s : State)
    (aligned : (releaseState s).spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead ((releaseState s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runWords (restoreWords branch) s = some (restoreState (releaseState s) 96#64) := by
  rw [runWords_decode, restore_encode]
  change some (runDecoded (restoreCode 96#64) (execInstWithSvc noSyscalls releaseInstruction s)) = _
  rw [release_runs, return_code _ _ aligned canRead]

def restored (s : State) : State := restoreState (releaseState s) 96#64

def returned (s : State) : State :=
  (restored s).setPC ((restored s).readReg64 .x30)

theorem restore_independent (branch : BitVec 32) : restoreWords branch = restoreWords 0#32 := rfl

theorem restore_sequential (branch : BitVec 32) : SequentialWords (restoreWords branch) := by
  rw [restore_independent]
  apply sequentialWords_of_all
  decide +kernel

theorem restore_identity (branch : BitVec 32) (i : Nat) (inside : i < (restoreWords branch).length) :
    (restoreWords branch)[i] = (words branch)[26 + i]! := by
  have index : 26 + i < (words branch).size := by
    have bound : (restoreWords branch).length = 7 := rfl
    rw [bound] at inside
    change 26 + i < 34
    omega
  simp only [restoreWords, List.getElem_take, List.getElem_drop, Array.getElem_toList]
  rw [getElem!_pos (words branch) (26 + i) index]

theorem wrapper_steps_trans {prog : Program} {a b c : State}
    (left : Steps prog a b) (right : Steps prog b c) : Steps prog a c := by
  induction left with
  | refl _ => exact right
  | step step _ ih => exact .step step (ih right)

theorem restore_steps (base : Word) (branch : BitVec 32) (s : State)
    (loaded : (wrapper base branch).CodeLoaded s.mem) (pc : s.pc = base + 104#64)
    (running : s.status = .Running) (aligned : (releaseState s).spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead ((releaseState s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Steps (wrapper base branch) s (returned s) := by
  have ran : runWords (restoreWords branch) s = some (restored s) :=
    restore_runs branch s aligned canRead
  have alive : (restored s).status = .Running := running
  obtain ⟨steps, finalPC⟩ := wrapper_sequential base branch (restoreWords branch) s (restored s) 26
    (restore_sequential branch) (by change 26 + 7 ≤ 34; decide) (restore_identity branch) pc loaded ran alive
  have fetched : (wrapper base branch).fetch (restored s).pc = some (.ret .lr) := by
    rw [finalPC]
    exact (wrapper_fetch base branch ⟨33, by decide⟩).trans (by change decode 0xd65f03c0#32 = _; decide +kernel)
  have next : Step (wrapper base branch) (restored s) (returned s) := by
    exact .exec alive (loaded_fetch_of_fetch loaded fetched)
  exact wrapper_steps_trans steps (.step next (.refl _))

theorem restored_memory (s : State) : (returned s).mem = s.mem := rfl

theorem restored_status (s : State) : (returned s).status = s.status := rfl

theorem restored_sp (s : State) : (returned s).sp = s.sp + 192#64 := by
  change s.sp + 96#64 + 96#64 = _
  rw [BitVec.add_assoc]
  rfl

theorem restored_pc (s : State) : (returned s).pc = s.mem.read64 ((releaseState s).sp + 8#64) := rfl

theorem restored_x0 (s : State) : (returned s).readReg64 .x0 = s.readReg64 .x0 := by
  simp (config := { decide := true }) [returned, restored, restoreState, restoreRegs, releaseState,
    Reg.x0, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27,
    Reg.x28, Reg.x29, Reg.lr]

set_option maxHeartbeats 4000000 in
theorem restored_nonvolatile (s before : State)
    (x18 : s.readReg64 .x18 = before.readReg64 .x18)
    (saved : ∀ i : Fin 12, s.mem.read64 ((releaseState s).sp + BitVec.ofNat 64 (8 * i.val)) =
      before.readReg64 (savedRegister i.val)) :
    nonvolatile (returned s) = nonvolatile before := by
  funext i
  rcases i with ⟨i, bound⟩
  interval_cases i
  all_goals simp (config := { decide := true }) [returned, restored, restoreState,
    restoreRegs, nonvolatile, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23,
    Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28, Reg.x29, Reg.lr]
  · exact x18
  · exact saved ⟨2, by decide⟩
  · exact saved ⟨3, by decide⟩
  · exact saved ⟨4, by decide⟩
  · exact saved ⟨5, by decide⟩
  · exact saved ⟨6, by decide⟩
  · exact saved ⟨7, by decide⟩
  · exact saved ⟨8, by decide⟩
  · exact saved ⟨9, by decide⟩
  · exact saved ⟨10, by decide⟩
  · exact saved ⟨11, by decide⟩
  · have zero := saved ⟨0, by decide⟩
    change s.mem.read64 ((releaseState s).sp + 0#64) = before.readReg64 .x29 at zero
    simpa only [BitVec.add_zero] using zero
  · exact saved ⟨1, by decide⟩

end Discv5.Reseed.ARM64
