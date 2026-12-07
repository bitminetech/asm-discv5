import Proofs.Discv5PrefixEqualARM64Loop

namespace Discv5.Model.PrefixEqual.ARM64

open Arm64

theorem Replay.trans {base : BitVec 64} {a b c : State} {first second : List Observation}
    (head : Replay base a first b) (tail : Replay base b second c) :
    Replay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next site here running fetched _ ih => exact .next site here running fetched (ih tail)

def stepAt (site : Fin 20) (state : State) : State :=
  execInstWithSvc (evalSvc noSyscalls) instructions[site.val]! state

private theorem replayAt {base : BitVec 64} {s : State} (site : Fin 20)
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (here : s.pc = base + BitVec.ofNat 64 (4 * site.val)) :
    Replay base s [observe instructions[site.val]! s] (stepAt site s) := by
  exact .next site here running (here.symm ▸ fetch_instruction image site.val site.isLt) (.done _)

private theorem next_pc {base pc offset : BitVec 64} (here : pc = base + offset) :
    pc + 4#64 = base + (offset + 4#64) := by
  rw [here, BitVec.add_assoc]

theorem setup_run {base : BitVec 64} {s : State}
    (image : ImageLoaded base s.mem) (running : s.status = .Running) (here : s.pc = base) :
    Replay base s [(base, none)] (execute [setup] s) := by
  obtain h := replayAt 0 image running (by simpa using here)
  change Replay base s [(s.pc, none)] (execute [setup] s) at h
  rwa [here] at h

theorem guard_run {base : BitVec 64} {s : State}
    (image : ImageLoaded base s.mem) (running : s.status = .Running) (here : s.pc = base + 4#64) :
    Replay base s [(base + 4#64, none), (base + 8#64, none)] (execute guard s) := by
  have h₁ := replayAt 1 image running here
  have h₂ := replayAt 2 (s := checked s) image running (next_pc here)
  change Replay base s [(s.pc, none)] (checked s) at h₁
  change Replay base (checked s) [((checked s).pc, none)] (execute guard s) at h₂
  rw [here] at h₁
  rw [show (checked s).pc = base + 8#64 from next_pc here] at h₂
  exact h₁.trans h₂

private theorem load_left (s : State) (v : s.mem.canRead (s.regs.read 0#5) 1 = true) :
    stepAt 3 s =
      ((s.writeReg64 (.gpr 0) (s.regs.read 0#5 + 1)).writeReg64 (.gpr 3)
        ((s.mem.read8 (s.regs.read 0#5)).zeroExtend 64)).advancePC := by
  change execLdr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 0) 1) s = _
  simp [execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, State.readReg64, State.writeReg, Memory.readSized, v]

private theorem load_right (s : State) (v : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    stepAt 4 s =
      ((s.writeReg64 (.gpr 1) (s.regs.read 1#5 + 1)).writeReg64 (.gpr 4)
        ((s.mem.read8 (s.regs.read 1#5)).zeroExtend 64)).advancePC := by
  change execLdr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1) s = _
  simp [execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, State.readReg64, State.writeReg, Memory.readSized, v]

def bodyTrace (base left right : BitVec 64) : List Observation :=
  [(base + 12, some left), (base + 16, some right), (base + 20, none),
   (base + 24, none), (base + 28, none), (base + 32, none)]

theorem body_run {base : BitVec 64} {s : State}
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (here : s.pc = base + 12#64)
    (readA : s.mem.canRead (s.regs.read 0#5) 1 = true)
    (readB : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    Replay base s (bodyTrace base (s.regs.read 0#5) (s.regs.read 1#5)) (execute body s) := by
  let a := stepAt 3 s
  let b := stepAt 4 a
  let xor := stepAt 5 b
  let acc := stepAt 6 xor
  let dec := stepAt 7 acc
  have aEq : a = _ := load_left s readA
  have aMem : a.mem = s.mem := by rw [aEq]; rfl
  have aStatus : a.status = .Running := by rw [aEq]; exact running
  have aRight : a.regs.read 1#5 = s.regs.read 1#5 := by rw [aEq]; rfl
  have aPC : a.pc = base + 16#64 := by rw [aEq]; exact next_pc here
  have bEq : b = _ := load_right a (by rwa [aMem, aRight])
  have bMem : b.mem = s.mem := by rw [bEq]; exact aMem
  have bStatus : b.status = .Running := by rw [bEq]; exact aStatus
  have bPC : b.pc = base + 20#64 := by rw [bEq]; exact next_pc aPC
  have xorPC : xor.pc = base + 24#64 := next_pc bPC
  have accPC : acc.pc = base + 28#64 := next_pc xorPC
  have decPC : dec.pc = base + 32#64 := next_pc accPC
  have h₁ := replayAt 3 image running here
  have h₂ := replayAt 4 (aMem.symm ▸ image) aStatus aPC
  have h₃ := replayAt 5 (bMem.symm ▸ image) bStatus bPC
  have h₄ := replayAt 6 (s := xor) (bMem.symm ▸ image) bStatus xorPC
  have h₅ := replayAt 7 (s := acc) (bMem.symm ▸ image) bStatus accPC
  have h₆ := replayAt 8 (s := dec) (bMem.symm ▸ image) bStatus decPC
  change Replay base s [(s.pc, some (s.regs.read 0#5))] a at h₁
  change Replay base a [(a.pc, some (a.regs.read 1#5))] b at h₂
  change Replay base b [(b.pc, none)] xor at h₃
  change Replay base xor [(xor.pc, none)] acc at h₄
  change Replay base acc [(acc.pc, none)] dec at h₅
  change Replay base dec [(dec.pc, none)] (execute body s) at h₆
  rw [here] at h₁
  rw [aPC, aRight] at h₂
  rw [bPC] at h₃
  rw [xorPC] at h₄
  rw [accPC] at h₅
  rw [decPC] at h₆
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))

theorem remainder_guard_run {base : BitVec 64} {s : State}
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (here : s.pc = base + 36#64) :
    Replay base s [(base + 36#64, none)] (execute [remainderGuard] s) := by
  obtain h := replayAt 9 image running here
  change Replay base s [(s.pc, none)] (execute [remainderGuard] s) at h
  rwa [here] at h

private theorem tail_left (s : State) (v : s.mem.canRead (s.regs.read 0#5) 1 = true) :
    stepAt 10 s =
      (s.writeReg64 (.gpr 3) ((s.mem.read8 (s.regs.read 0#5)).zeroExtend 64)).advancePC := by
  change execLdr .W32 .B8 false (.gpr 3) (.Offset (.gpr 0) 0) s = _
  simp [execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, State.readReg64, State.writeReg, Memory.readSized, v]

private theorem tail_right (s : State) (v : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    stepAt 11 s =
      (s.writeReg64 (.gpr 4) ((s.mem.read8 (s.regs.read 1#5)).zeroExtend 64)).advancePC := by
  change execLdr .W32 .B8 false (.gpr 4) (.Offset (.gpr 1) 0) s = _
  simp [execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, State.readReg64, State.writeReg, Memory.readSized, v]

def remainderTrace (base left right : BitVec 64) : List Observation :=
  [(base + 40, some left), (base + 44, some right), (base + 48, none),
   (base + 52, none), (base + 56, none), (base + 60, none), (base + 64, none)]

theorem remainder_run {base : BitVec 64} {s : State}
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (here : s.pc = base + 40#64)
    (readA : s.mem.canRead (s.regs.read 0#5) 1 = true)
    (readB : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    Replay base s (remainderTrace base (s.regs.read 0#5) (s.regs.read 1#5)) (execute remainderBody s) := by
  let a := stepAt 10 s
  let b := stepAt 11 a
  let xor := stepAt 12 b
  let eight := stepAt 13 xor
  let shift := stepAt 14 eight
  let masked := stepAt 15 shift
  have aEq : a = _ := tail_left s readA
  have aMem : a.mem = s.mem := by rw [aEq]; rfl
  have aStatus : a.status = .Running := by rw [aEq]; exact running
  have aRight : a.regs.read 1#5 = s.regs.read 1#5 := by rw [aEq]; rfl
  have aPC : a.pc = base + 44#64 := by rw [aEq]; exact next_pc here
  have bEq : b = _ := tail_right a (by rwa [aMem, aRight])
  have bMem : b.mem = s.mem := by rw [bEq]; exact aMem
  have bStatus : b.status = .Running := by rw [bEq]; exact aStatus
  have bPC : b.pc = base + 48#64 := by rw [bEq]; exact next_pc aPC
  have xorPC : xor.pc = base + 52#64 := next_pc bPC
  have eightPC : eight.pc = base + 56#64 := next_pc xorPC
  have shiftPC : shift.pc = base + 60#64 := next_pc eightPC
  have maskedPC : masked.pc = base + 64#64 := next_pc shiftPC
  have h₁ := replayAt 10 image running here
  have h₂ := replayAt 11 (aMem.symm ▸ image) aStatus aPC
  have h₃ := replayAt 12 (bMem.symm ▸ image) bStatus bPC
  have h₄ := replayAt 13 (s := xor) (bMem.symm ▸ image) bStatus xorPC
  have h₅ := replayAt 14 (s := eight) (bMem.symm ▸ image) bStatus eightPC
  have h₆ := replayAt 15 (s := shift) (bMem.symm ▸ image) bStatus shiftPC
  have h₇ := replayAt 16 (s := masked) (bMem.symm ▸ image) bStatus maskedPC
  have obs₁ : observe instructions[10]! s = (s.pc, some (s.regs.read 0#5)) := by
    simp [instructions, guard, body, remainderBody, observe, leftLoad, evalAddrMode, State.readReg64]
  have obs₂ : observe instructions[11]! a = (a.pc, some (a.regs.read 1#5)) := by
    simp [instructions, guard, body, remainderBody, observe, rightLoad, evalAddrMode, State.readReg64]
  change Replay base s [observe instructions[10]! s] a at h₁
  rw [obs₁, here] at h₁
  change Replay base a [observe instructions[11]! a] b at h₂
  rw [obs₂, aPC, aRight] at h₂
  change Replay base b [(b.pc, none)] xor at h₃
  change Replay base xor [(xor.pc, none)] eight at h₄
  change Replay base eight [(eight.pc, none)] shift at h₅
  change Replay base shift [(shift.pc, none)] masked at h₆
  change Replay base masked [(masked.pc, none)] (execute remainderBody s) at h₇
  rw [bPC] at h₃
  rw [xorPC] at h₄
  rw [eightPC] at h₅
  rw [shiftPC] at h₆
  rw [maskedPC] at h₇
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))

theorem finish_run {base : BitVec 64} {s : State}
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (here : s.pc = base + 68#64) :
    Replay base s [(base + 68#64, none), (base + 72#64, none), (base + 76#64, none)]
      (execute finish s) := by
  let cmp := stepAt 17 s
  let cset := stepAt 18 cmp
  have cmpPC : cmp.pc = base + 72#64 := next_pc here
  have csetPC : cset.pc = base + 76#64 := next_pc cmpPC
  have h₁ := replayAt 17 image running here
  have h₂ := replayAt 18 (s := cmp) image running cmpPC
  have h₃ := replayAt 19 (s := cset) image running csetPC
  change Replay base s [(s.pc, none)] cmp at h₁
  change Replay base cmp [(cmp.pc, none)] cset at h₂
  change Replay base cset [(cset.pc, none)] (execute finish s) at h₃
  rw [here] at h₁
  rw [cmpPC] at h₂
  rw [csetPC] at h₃
  exact h₁.trans (h₂.trans h₃)

end Discv5.Model.PrefixEqual.ARM64
