import ImportedProofs.Discv5ENRDecode.ARM64DispatchNames
import ImportedProofs.Discv5ENRDecode.ARM64LinkedBytes

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.EntrySet.ARM64 (flags32 flags32_zero)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def secpNamePrefix (base : BitVec 64) (s : State) : State :=
  let key := s.mem.read64 (s.readReg64 .x14)
  let name := s.mem.read64 (s.readReg64 .x16 + 24#64)
  let a := (s.writeReg64 .x9 key).writeReg64 .x8 name
  (a.setPState (AddWithCarry64 key (~~~name) true).2).setPC
    (base + if key = name then 0x380 else 0x3b0)

theorem secpNamePrefix_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x370) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readKey : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (readName : s.mem.canRead (s.readReg64 .x16 + 24#64) 8 = true) :
    Steps (program base target) s (secpNamePrefix base s) := by
  let key := s.mem.read64 (s.readReg64 .x14)
  let name := s.mem.read64 (s.readReg64 .x16 + 24#64)
  let a := (s.writeReg64 .x9 key).advancePC
  let b := (a.writeReg64 .x8 name).advancePC
  let c := (b.setPState (AddWithCarry64 key (~~~name) true).2).advancePC
  have wa : instruction base target 220 = some (.ldr .W64 .X64 false .x9 (.Offset .x14 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 221 = some (.ldr .W64 .X64 false .x8 (.Offset .x16 24)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 222 = some (.addSubShift .W64 .SUBS .xzr .x9 .x8 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 223 = some (.bCond .NE 0x34) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x374 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x378 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x37c := by simp [c, bpc, State.setPState, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    change s.mem.canRead (s.readReg64 (.gpr 14#5)) 8 = true at readKey
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
      Reg.x14, Reg.x9, readKey, a, key] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have reg16 : a.readReg64 .x16 = s.readReg64 .x16 := by simp [a, Reg.x9, Reg.x16]
    have grant : a.mem.canRead (s.readReg64 .x16 + 24#64) 8 = true := readName
    have data : a.mem.read64 (s.readReg64 .x16 + 24#64) = name := rfl
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
      reg16, Reg.x8, grant, data, b] using stepLoaded (by decide) wb apc loaded live
  have sc : Step (program base target) b c := by
    have b9 : b.readReg64 .x9 = key := by simp [b, a, Reg.x8, Reg.x9]
    have b8 : b.readReg64 .x8 = name := by simp [b, Reg.x8]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, b9, b8, c] using stepLoaded (by decide) wc bpc loaded live
  have sd : Step (program base target) c (secpNamePrefix base s) := by
    have shape : secpNamePrefix base s = c.setPC (base + if key = name then 0x380 else 0x3b0) := rfl
    rw [shape]
    have z : c.pstate.z = (key == name) := subZero _ _
    have step := stepLoaded (by decide) wd cpc loaded live
    by_cases matchName : key = name
    · have next : c.pc + 4#64 = base + 0x380 := by rw [cpc, BitVec.add_assoc]; rfl
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, matchName, State.advancePC, next] using step
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, matchName, cpc, BitVec.add_assoc] using step
  exact .step sa (.step sb (.step sc (.step sd (.refl _))))

def secpNameSuffix (base : BitVec 64) (s : State) : State :=
  let key := s.mem.read8 (s.readReg64 .x14 + 8#64)
  let name := s.mem.read8 (s.readReg64 .x16 + 32#64)
  let a := (s.writeReg64 .x9 (key.zeroExtend 64)).writeReg64 .x8 (name.zeroExtend 64)
  (a.setPState (flags32 (key.zeroExtend 32) (name.zeroExtend 32))).setPC
    (base + if key = name then 0x390 else 0x3b0)

theorem secpNameSuffix_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x380) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readKey : s.mem.canRead (s.readReg64 .x14 + 8#64) 1 = true)
    (readName : s.mem.canRead (s.readReg64 .x16 + 32#64) 1 = true) :
    Steps (program base target) s (secpNameSuffix base s) := by
  let key := s.mem.read8 (s.readReg64 .x14 + 8#64)
  let name := s.mem.read8 (s.readReg64 .x16 + 32#64)
  let a := (s.writeReg64 .x9 (key.zeroExtend 64)).advancePC
  let b := (a.writeReg64 .x8 (name.zeroExtend 64)).advancePC
  let c := (b.setPState (flags32 (key.zeroExtend 32) (name.zeroExtend 32))).advancePC
  have wa : instruction base target 224 = some (.ldr .W32 .B8 false .x9 (.Offset .x14 8)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 225 = some (.ldr .W32 .B8 false .x8 (.Offset .x16 32)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 226 = some (.addSubShift .W32 .SUBS .xzr .x9 .x8 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 227 = some (.bCond .NE 0x24) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x384 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x388 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x38c := by simp [c, bpc, State.setPState, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
      Reg.x14, Reg.x9, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, readKey, a, key] using
      stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have reg16 : a.readReg64 .x16 = s.readReg64 .x16 := by simp [a, Reg.x9, Reg.x16]
    have grant : a.mem.canRead (s.readReg64 .x16 + 32#64) 1 = true := readName
    have data : a.mem.read8 (s.readReg64 .x16 + 32#64) = name := rfl
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
      reg16, Reg.x8, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, grant, data, b] using
      stepLoaded (by decide) wb apc loaded live
  have sc : Step (program base target) b c := by
    have b9 : b.readReg32 .x9 = key.zeroExtend 32 := by
      change (b.readReg64 .x9).truncate 32 = _
      simp [b, a, Reg.x8, Reg.x9, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
    have b8 : b.readReg32 .x8 = name.zeroExtend 32 := by
      change (b.readReg64 .x8).truncate 32 = _
      simp [b, Reg.x8, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift32, State.readReg,
      State.writeReg, State.setPState, State.writeReg64, flags32, b9, b8, c] using
      stepLoaded (by decide) wc bpc loaded live
  have sd : Step (program base target) c (secpNameSuffix base s) := by
    have shape : secpNameSuffix base s = c.setPC (base + if key = name then 0x390 else 0x3b0) := rfl
    rw [shape]
    have extend : key.zeroExtend 32 = name.zeroExtend 32 ↔ key = name := by
      constructor
      · intro equal
        have short := congrArg (BitVec.truncate 8) equal
        simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend] using short
      · exact congrArg (BitVec.zeroExtend 32)
    have z : c.pstate.z = decide (key = name) := by
      change (flags32 _ _).z = _
      simp only [flags32_zero, extend]
    have step := stepLoaded (by decide) wd cpc loaded live
    by_cases matchName : key = name
    · have next : c.pc + 4#64 = base + 0x390 := by rw [cpc, BitVec.add_assoc]; rfl
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, matchName, State.advancePC, next] using step
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, matchName, cpc, BitVec.add_assoc] using step
  exact .step sa (.step sb (.step sc (.step sd (.refl _))))

private theorem secpNamePrefix_frame (base : BitVec 64) (s : State) :
    NameDispatchFrame s (secpNamePrefix base s) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro r n8 n9
  simp [secpNamePrefix, State.setPC, State.setPState, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write, n8, n9]

private theorem secpNameSuffix_frame (base : BitVec 64) (s : State) :
    NameDispatchFrame s (secpNameSuffix base s) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro r n8 n9
  simp [secpNameSuffix, State.setPC, State.setPState, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write, n8, n9]

/-- At width nine, recognize the linked secp256k1 name. The final byte is
loaded only when the preceding eight bytes match. -/
theorem dispatchSecpName {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x370) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (table : KeyTableLoaded base s.mem) (x16 : s.readReg64 .x16 = keyTableAddress base)
    (read : s.mem.canRead (s.readReg64 .x14) 9 = true) :
    ∃ t, Steps (program base target) s t ∧ NameDispatchFrame s t ∧
      t.pc = (base + if s.mem.read64 (s.readReg64 .x14) = 0x6b36353270636573 ∧
        s.mem.read8 (s.readReg64 .x14 + 8#64) = 0x31 then 0x390 else 0x3b0) := by
  let a := secpNamePrefix base s
  let b := secpNameSuffix base a
  have reads := (Bool.and_eq_true_iff.mp
    ((Discv5.Copy.ARM64.canRead_split s.mem (s.readReg64 .x14) 8 1) ▸ read))
  have prefixRead : s.mem.canRead (s.readReg64 .x16 + 24#64) 8 = true := by
    rw [x16]; exact table.canRead 24 8 (by decide)
  have sa : Steps (program base target) s a := secpNamePrefix_steps pc live loaded reads.1 prefixRead
  have af := secpNamePrefix_frame base s
  have prefixName : s.mem.read64 (s.readReg64 .x16 + 24#64) = 0x6b36353270636573 := by
    rw [x16]; exact table.names.2.2.2.2.2.2.1
  have apc : a.pc = (base + if s.mem.read64 (s.readReg64 .x14) = 0x6b36353270636573
      then 0x380 else 0x3b0) := by
    change base + (if s.mem.read64 (s.readReg64 .x14) = s.mem.read64 (s.readReg64 .x16 + 24#64)
      then 0x380 else 0x3b0) = _
    rw [prefixName]
  by_cases matchPrefix : s.mem.read64 (s.readReg64 .x14) = 0x6b36353270636573
  · rw [if_pos matchPrefix] at apc
    have a14 := af.regs 14#5 (by decide) (by decide)
    have a16 := (af.regs 16#5 (by decide) (by decide)).trans x16
    have keyRead : a.mem.canRead (a.readReg64 .x14 + 8#64) 1 = true := by
      rw [af.memory, a14]; exact reads.2
    have tableRead : a.mem.canRead (a.readReg64 .x16 + 32#64) 1 = true := by
      rw [af.memory, a16]; exact table.canRead 32 1 (by decide)
    have sb : Steps (program base target) a b := secpNameSuffix_steps apc live loaded keyRead tableRead
    have bf := secpNameSuffix_frame base a
    refine ⟨b, appendSteps sa sb,
      ⟨bf.memory.trans af.memory, bf.stack.trans af.stack, bf.status.trans af.status,
        fun r n8 n9 => (bf.regs r n8 n9).trans (af.regs r n8 n9)⟩, ?_⟩
    change base + (if a.mem.read8 (a.readReg64 .x14 + 8#64) = a.mem.read8 (a.readReg64 .x16 + 32#64)
      then 0x390 else 0x3b0) = _
    rw [a14, a16, af.memory, table.names.2.2.2.2.2.2.2]
    simp [matchPrefix]
  · refine ⟨a, sa, af, ?_⟩
    rw [if_neg (fun h => matchPrefix h.1)]
    exact apc.trans (congrArg (base + ·) (if_neg matchPrefix))

def secpValueWidth (base : BitVec 64) (s : State) : State :=
  let size := s.readReg64 .x11
  (s.setPState (AddWithCarry64 size (~~~33#64) true).2).setPC
    (base + if size = 33 then 0x398 else 0x494)

/-- The compressed-key value is required and must occupy exactly 33 bytes. -/
theorem secpValueWidth_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x390) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (secpValueWidth base s) := by
  let size := s.readReg64 .x11
  let a := (s.setPState (AddWithCarry64 size (~~~33#64) true).2).advancePC
  have wa : instruction base target 228 = some (.addSubImm .W64 .SUBS .xzr .x11 33 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 229 = some (.bCond .NE 0x100) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x394 := by simp [a, State.setPState, pc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, size, a] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a (secpValueWidth base s) := by
    have eq : secpValueWidth base s = a.setPC (base + if size = 33#64 then 0x398 else 0x494) := rfl
    rw [eq]
    have z : a.pstate.z = (size == 33#64) := subZero _ _
    have step := stepLoaded (by decide) wb apc loaded live
    by_cases fit : size = 33#64
    · have next : a.pc + 4#64 = base + 0x398 := by rw [apc, BitVec.add_assoc]; rfl
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, fit, State.advancePC, next] using step
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, fit, apc, BitVec.add_assoc] using step
  exact .step sa (.step sb (.refl _))

def secpCopyEntry (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : State :=
  let a := s.writeReg64 .x0 (s.readReg64 .x21 + 32)
  let b := a.writeReg64 .x1 (s.readReg64 .x10)
  let c := b.writeReg64 .x2 33
  (c.writeReg64 .lr (base + 0x3a8)).setPC (target .copy)

theorem secpCopyEntry_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x398) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .copy - (base + 0x3a4) = imm.signExtend 64 <<< 2) :
    Steps (program base target) s (secpCopyEntry base target s) := by
  let a := (s.writeReg64 .x0 (s.readReg64 .x21 + 32)).advancePC
  let b := (a.writeReg64 .x1 (s.readReg64 .x10)).advancePC
  let c := (b.writeReg64 .x2 33).advancePC
  let t := (c.writeReg64 .lr (c.pc + 4)).setPC (target .copy)
  have wa : instruction base target 230 = some (.addSubImm .W64 .ADD .x0 .x21 32 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 231 = some (.logicalShift .W64 .ORR .x1 .xzr .x10 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 232 = some (.moveWide .W64 .MOVZ .x2 33 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x39c := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x3a0 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x3a4 := by simp [c, bpc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have a10 : a.readReg64 .x10 = s.readReg64 .x10 := by simp [a, Reg.x10, Reg.x0]
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a10, b] using stepLoaded (by decide) wb apc loaded live
  have sc : Step (program base target) b c := stepLoaded (by decide) wc bpc loaded live
  have st : Step (program base target) c t :=
    stepLinked (i := 233) (by decide) (by decide) (by decide) disp cpc loaded live
  have next : c.pc + 4#64 = base + 0x3a8 := by rw [cpc, BitVec.add_assoc]; rfl
  have eq : t = secpCopyEntry base target s :=
    congrArg (fun link => (c.writeReg64 .lr link).setPC (target .copy)) next
  exact eq ▸ .step sa (.step sb (.step sc (.step st (.refl _))))

def markSecpKey (base : BitVec 64) (s : State) : State :=
  ((s.writeReg64 .x28 (s.readReg64 .x28 ||| 2)).writeReg64 .x0 4).setPC (base + 0x3b0)

theorem markSecpKey_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x3a8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (markSecpKey base s) := by
  let a := (s.writeReg64 .x28 (s.readReg64 .x28 ||| 2)).advancePC
  let b := (a.writeReg64 .x0 4).advancePC
  have wa : instruction base target 234 = some (.logicalImm .W64 .ORR .x28 .x28 2) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 235 = some (.moveWide .W64 .MOVZ .x0 4 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x3ac := by simp [a, pc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg,
      State.writeReg, a, Reg.x28] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := stepLoaded (by decide) wb apc loaded live
  have next : a.pc + 4#64 = base + 0x3b0 := by rw [apc, BitVec.add_assoc]; rfl
  have eq : b = markSecpKey base s := by
    change (a.writeReg64 .x0 4).setPC (a.pc + 4#64) = _
    rw [next]
    rfl
  exact eq ▸ .step sa (.step sb (.refl _))

/-- Publish all 33 compressed-key bytes using the checked copy, then
mark the key as present. The writes are restricted to its ENR output slot. -/
theorem publishSecpKey {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x398) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .copy - (base + 0x3a4) = imm.signExtend 64 <<< 2)
    (entry : Discv5.Copy.ARM64.Cursor (target .copy) (base + 0x3a8)
      (secpCopyEntry base target s) 33)
    (apart : ∀ i < (program base target).code.length,
      ¬ Discv5.Zero.ARM64.Within (s.readReg64 .x21 + 32#64) 33 (base + BitVec.ofNat 64 i)) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x3b0 ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.readReg64 .x0 = 4 ∧
      t.readReg64 .x28 = (s.readReg64 .x28 ||| 2#64) ∧
      t.mem = s.mem.writeBytes (s.readReg64 .x21 + 32#64)
        (Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 .x10) 33) ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 →
        r ≠ 28#5 → r ≠ 30#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let a := secpCopyEntry base target s
  have sa : Steps (program base target) s a := secpCopyEntry_steps pc live loaded disp
  have a0 : a.readReg64 .x0 = s.readReg64 .x21 + 32#64 := by simp [a, secpCopyEntry, Reg.x0, Reg.x1, Reg.x2, Reg.lr]
  have a1 : a.readReg64 .x1 = s.readReg64 .x10 := by simp [a, secpCopyEntry, Reg.x1, Reg.x2, Reg.lr]
  have alr : a.readReg64 .lr = base + 0x3a8 := by simp [a, secpCopyEntry, Reg.lr]
  have call : Discv5.Copy.ARM64.Cursor (target .copy) (a.readReg64 .lr) a 33 := alr.symm ▸ entry
  obtain ⟨b, _, sb, _, bpc, keep, copy, _⟩ := copyRunsInCaller (base := base) (target := target) rfl call
  have bm : b.mem = s.mem.writeBytes (s.readReg64 .x21 + 32#64)
      (Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 .x10) 33) := by
    rw [copy, a0, a1]
    rfl
  have bLoaded : (program base target).CodeLoaded b.mem := by
    obtain ⟨readAlign, extent, bytes⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp loaded
    refine Crypto.ARM64.Imported.codeLoaded_iff.mpr ⟨readAlign, extent, ?_⟩
    intro i bound
    have outside := apart i bound
    have same := Discv5.Copy.ARM64.writeBytes_outside s.mem _ (base + BitVec.ofNat 64 i)
      (Discv5.Copy.ARM64.readBytes s.mem (s.readReg64 .x10) 33)
      (by rwa [Discv5.Copy.ARM64.readBytes_length])
    simpa only [bm, show (program base target).base = base from rfl,
      Memory.read8, Memory.perm, Memory.isLazyFree, same] using bytes i bound
  have bLive := (Discv5.Copy.ARM64.kept_status keep).trans live
  let t := markSecpKey base b
  have sc : Steps (program base target) b t := markSecpKey_steps (bpc.trans alr) bLive bLoaded
  have preserved (r : BitVec 5) (n0 : r ≠ 0#5) (n1 : r ≠ 1#5) (n2 : r ≠ 2#5)
      (n3 : r ≠ 3#5) (n30 : r ≠ 30#5) : b.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    have wr := congrArg (fun u : State => u.readReg64 (.gpr r)) keep
    have old : (Discv5.Copy.ARM64.kept b).readReg64 (.gpr r) = b.readReg64 (.gpr r) := by
      simp [Discv5.Copy.ARM64.kept, State.readReg64, RegFile.read, n0, n1, n2, n3]
    have args : (Discv5.Copy.ARM64.kept a).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      simp [a, secpCopyEntry, Discv5.Copy.ARM64.kept, State.setPC,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n0, n1, n2, n3, n30]
    exact old.symm.trans (wr.trans args)
  have keptSP : (Discv5.Copy.ARM64.kept b).sp = (Discv5.Copy.ARM64.kept a).sp := congrArg State.sp keep
  have bsp : b.sp = s.sp := keptSP
  refine ⟨t, appendSteps (appendSteps sa sb) sc, rfl, bLive, bsp,
    by simp [t, markSecpKey, Reg.x0], ?_, bm, ?_⟩
  · have bx : b.readReg64 .x28 = s.readReg64 .x28 :=
      preserved 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [t, markSecpKey, Reg.x0, Reg.x28]
    exact congrArg (· ||| 2#64) bx
  · intro r n0 n1 n2 n3 n28 n30
    have same : t.readReg64 (.gpr r) = b.readReg64 (.gpr r) := by
      simp [t, markSecpKey, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n0, n28]
    exact same.trans (preserved r n0 n1 n2 n3 n30)

end Discv5.ENRDecode.ARM64
