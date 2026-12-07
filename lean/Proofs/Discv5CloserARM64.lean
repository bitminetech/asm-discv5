import Models.Discv5CloserARM64

namespace Discv5.Model.Closer.ARM64

open Arm64 Discv5.Baseline

theorem decode_image : Image.arm64Words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_at {base : Address} {memory : Memory} (loaded : ImageLoaded base memory)
    (site : Fin 17) :
    (program base).fetchMem memory (sitePC base site) = some instructions[site.val]! := by
  obtain ⟨aligned, executable, contents⟩ := loaded site
  have instructionBound : site.val < instructions.length := site.isLt
  have imageBound : site.val < Image.arm64Words.length := site.isLt
  have decoded := congrArg (fun sequence : List (Option Instr) => sequence[site.val]?) decode_image
  simp only [List.getElem?_map, List.getElem?_eq_getElem imageBound,
    List.getElem?_eq_getElem instructionBound, Option.map_some] at decoded
  have codeWord : decode Image.arm64Words[site.val]! = some instructions[site.val]! := by
    simpa [getElem!_pos, imageBound, instructionBound] using Option.some.inj decoded
  have noHook : (program base).externAt? (sitePC base site) = none := rfl
  simp only [Program.fetchMem, noHook, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, executable, Bool.not_true, contents, codeWord]

theorem Replay.trans {base : Address} {a b c : State} {first second : List Observation}
    (head : Replay base a first b) (tail : Replay base b second c) :
    Replay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next site here live fetch _ ih => exact .next site here live fetch (ih tail)

theorem Preserves.refl (s : State) : Preserves s s :=
  ⟨rfl, fun _ _ => rfl⟩

theorem Preserves.trans {a b c : State} (first : Preserves a b) (tail : Preserves b c) :
    Preserves a c :=
  ⟨tail.ambientEq.trans first.ambientEq, fun i allowed =>
    (tail.registers i allowed).trans (first.registers i allowed)⟩

theorem Preserves.memory {a b : State} (frame : Preserves a b) : b.mem = a.mem := by
  have h := congrArg State.mem frame.ambientEq
  exact h

theorem Preserves.live {a b : State} (frame : Preserves a b) : b.status = a.status := by
  have h := congrArg State.status frame.ambientEq
  exact h

def writeAt (s : State) (reg : BitVec 5) (value pc : Address) : State :=
  (s.writeReg64 (.gpr reg) value).setPC pc

theorem preserves_write (s : State) (reg : BitVec 5) (value pc : Address)
    (scratch : clobbered reg) : Preserves s (writeAt s reg value pc) := by
  refine ⟨rfl, ?_⟩
  intro i kept
  have distinct : i ≠ reg := fun same => kept (same.symm ▸ scratch)
  have integerReg : reg ≠ 31#5 := by
    intro invalid
    subst reg
    simp [clobbered] at scratch
  simp [writeAt, State.setPC, State.writeReg64, RegFile.read, RegFile.write, integerReg, distinct]

theorem preserves_pc (s : State) (pc : Address) : Preserves s (s.setPC pc) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem preserves_flags (s : State) (flags : PState) (pc : Address) :
    Preserves s ((s.setPState flags).setPC pc) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem replay_at {base : Address} {s t : State} (site : Fin 17)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (here : s.pc = sitePC base site)
    (effect : (program base).evalInst instructions[site.val]! s = t) :
    Replay base s [observe instructions[site.val]! s] t := by
  have run := Replay.next site here live (here.symm ▸ fetch_at loaded site) (Replay.done _)
  exact effect ▸ run

theorem rev_xor (a b : BitVec 64) : rev64 (a ^^^ b) = rev64 a ^^^ rev64 b := by
  simp only [rev64, BitVec.extractLsb'_xor]
  repeat rw [BitVec.xor_append]

def compareFlags (a b : BitVec 64) : PState :=
  (AddWithCarry64 a (~~~b) true).2

private theorem subtract (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem compare_zero (a b : BitVec 64) :
    (compareFlags a b).z = decide (a = b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [subtract]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro same
    have restored := congrArg (· + b) same
    change a - b + b = 0#64 + b at restored
    rwa [BitVec.sub_add_cancel, BitVec.zero_add] at restored
  · intro same
    simp [same]

theorem compare_carry (a b : BitVec 64) :
    (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem add_exact (a b : BitVec 64) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

theorem load_effect (s : State) (src dst : BitVec 5) (address index : Address)
    (pointer : s.readReg64 (.gpr src) = address) (offsetEq : s.readReg64 (.gpr 3#5) = index)
    (readable : s.mem.canRead (address + index) 8 = true) :
    let load := Instr.ldr .W64 .X64 false (.gpr dst) (.RegOffset (.gpr src) (.gpr 3) .UXTX 0)
    execInstWithSvc noSyscalls load s =
      writeAt s dst (s.mem.read64 (address + index)) (s.pc + 4#64) ∧
    observe load s = (s.pc, some (address + index, 8)) := by
  simp [execInstWithSvc, evalAddrMode, extendVal, pointer, offsetEq, readable, observe,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, MemWidth.bytes, Memory.readSized,
    State.writeReg, State.advancePC, writeAt, State.setPC]
  by_cases dest : dst = 31#5 <;> simp [State.writeReg64, dest]

end Discv5.Model.Closer.ARM64
