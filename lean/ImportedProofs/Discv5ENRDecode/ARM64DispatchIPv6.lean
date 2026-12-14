import ImportedProofs.Discv5ENRDecode.ARM64DispatchNames

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def ipv6ValueWidth (base : BitVec 64) (s : State) : State :=
  let size := s.readReg64 .x11
  (s.setPState (AddWithCarry64 size (~~~16#64) true).2).setPC
    (base + if size = 16 then 0x300 else 0x3b0)

/-- An optional IPv6 value is consumed only at its exact 16-byte width. -/
theorem ipv6ValueWidth_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x2f8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (ipv6ValueWidth base s) := by
  let size := s.readReg64 .x11
  let a := (s.setPState (AddWithCarry64 size (~~~16#64) true).2).advancePC
  have wa : instruction base target 190 = some (.addSubImm .W64 .SUBS .xzr .x11 16 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 191 = some (.bCond .NE 0xb4) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x2fc := by simp [a, State.setPState, pc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, size, a] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a (ipv6ValueWidth base s) := by
    have eq : ipv6ValueWidth base s = a.setPC (base + if size = 16#64 then 0x300 else 0x3b0) := rfl
    rw [eq]
    have z : a.pstate.z = (size == 16#64) := subZero _ _
    have step := stepLoaded (by decide) wb apc loaded live
    by_cases fit : size = 16#64
    · have next : a.pc + 4#64 = base + 0x300 := by rw [apc, BitVec.add_assoc]; rfl
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, fit, State.advancePC, next] using step
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, fit, apc, BitVec.add_assoc] using step
  exact .step sa (.step sb (.refl _))

/-- The IPv6 branch copies two native words in wire order and sets the
IPv6 presence bit after both stores. -/
theorem publishIPv6_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x300) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readLow : s.mem.canRead (s.readReg64 .x10) 8 = true)
    (readHigh : s.mem.canRead (s.readReg64 .x10 + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (s.readReg64 .x21 + 96#64) 8 = true)
    (writeHigh : s.mem.canWrite (s.readReg64 .x21 + 104#64) 8 = true)
    (readHas : s.mem.canRead (s.readReg64 .x21 + 120#64) 8 = true)
    (writeHas : s.mem.canWrite (s.readReg64 .x21 + 120#64) 8 = true)
    (apartIP : ∀ i < (program base target).code.length, ∀ j < 16,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 96#64 + BitVec.ofNat 64 j)
    (apartHas : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 120#64 + BitVec.ofNat 64 j) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x3b0 ∧ t.status = .Running ∧
      t.sp = s.sp ∧
      (∀ r : BitVec 5, r ≠ 8#5 → r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.mem = ((s.mem.write64 (s.readReg64 .x21 + 96#64) (s.mem.read64 (s.readReg64 .x10))).write64
        (s.readReg64 .x21 + 104#64) (s.mem.read64 (s.readReg64 .x10 + 8#64))).write64
        (s.readReg64 .x21 + 120#64) (s.mem.read64 (s.readReg64 .x21 + 120#64) ||| 4) := by
  let low := s.mem.read64 (s.readReg64 .x10)
  let high := s.mem.read64 (s.readReg64 .x10 + 8#64)
  let out := s.readReg64 .x21
  let ip := out + 96#64
  let ipHigh := out + 104#64
  let has := out + 120#64
  let present := s.mem.read64 has
  let m := (s.mem.write64 ip low).write64 ipHigh high
  let n := m.write64 has (present ||| 4#64)
  let a := ((s.writeReg64 .x8 low).writeReg64 .x9 high).advancePC
  let b := (a.setMem m).advancePC
  let c := (b.writeReg64 .x9 present).advancePC
  let d := (c.writeReg64 .x9 (present ||| 4#64)).advancePC
  let e := (d.setMem n).advancePC
  let t := e.setPC (base + 0x3b0)
  have wa : instruction base target 192 = some (.ldp .W64 false .x8 .x9 (.Offset .x10 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 193 = some (.stp .W64 .x8 .x9 (.Offset .x21 96)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 194 = some (.ldr .W64 .X64 false .x9 (.Offset .x21 120)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 195 = some (.logicalImm .W64 .ORR .x9 .x9 4) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 196 = some (.str .X64 .x9 (.Offset .x21 120)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 197 = some (.b 0x9c) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x304 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x308 := by simp [b, apc, State.setMem, BitVec.add_assoc]
  have cpc : c.pc = base + 0x30c := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x310 := by simp [d, cpc, BitVec.add_assoc]
  have epc : e.pc = base + 0x314 := by simp [e, dpc, State.setMem, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    change s.mem.canRead (s.readReg64 (.gpr 10#5)) 8 = true at readLow
    change s.mem.canRead (s.readReg64 (.gpr 10#5) + 8#64) 8 = true at readHigh
    simpa [Program.evalInst, execInstWithSvc, execLdp, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
      Reg.x10, readLow, readHigh, a, low, high] using stepLoaded (by decide) wa pc loaded live
  have a21 : a.readReg64 .x21 = out := by
    simp (config := {decide := true}) [a, out, Reg.x8, Reg.x9, Reg.x21]
  have sb : Step (program base target) a b := by
    have addr : a.readReg64 .x21 + 96#64 = ip := congrArg (· + 96#64) a21
    have next : ip + 8#64 = ipHigh := by simp [ip, ipHigh, BitVec.add_assoc]
    have lo : a.readReg64 .x8 = low := by simp [a, Reg.x8, Reg.x9]
    have hi : a.readReg64 .x9 = high := by simp [a, Reg.x9]
    have writeLo : a.mem.canWrite ip 8 = true := writeLow
    have writeHi : a.mem.canWrite ipHigh 8 = true := writeHigh
    have eval : (program base target).evalInst (.stp .W64 .x8 .x9 (.Offset .x21 96)) a = b := by
      simp [Program.evalInst, execInstWithSvc, execStp, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized,
        addr, next, lo, hi, writeLo, writeHi, b, m]
      rfl
    exact eval ▸ stepLoaded (by decide) wb apc loaded live
  have apartLow : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ ip + BitVec.ofNat 64 j := by
    intro i bound j small
    exact apartIP i bound j (by omega)
  have apartHigh : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ ipHigh + BitVec.ofNat 64 j := by
    intro i bound j small
    have next : ipHigh + BitVec.ofNat 64 j = ip + BitVec.ofNat 64 (8 + j) := by
      rw [BitVec.ofNat_add]
      simp only [ip, ipHigh, BitVec.add_assoc]
      rw [← BitVec.add_assoc (96#64) (8#64)]
      rfl
    rw [next]
    exact apartIP i bound _ (by omega)
  have lb : (program base target).CodeLoaded b.mem :=
    loadedAfterWordStore (loadedAfterWordStore loaded apartLow) apartHigh
  have disjoint (k j : Nat) (hk : k < 8) (hj : j < 8) (first : Nat)
      (range : first = 96 ∨ first = 104) :
      has + BitVec.ofNat 64 j ≠ out + BitVec.ofNat 64 first + BitVec.ofNat 64 k := by
    intro equal
    have sum : 120#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 first + BitVec.ofNat 64 k := by
      change out + 120#64 + BitVec.ofNat 64 j = out + BitVec.ofNat 64 first + BitVec.ofNat 64 k at equal
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm out, BitVec.add_comm out] at equal
      have canceled := congrArg (fun v : BitVec 64 => v - out) equal
      simpa only [BitVec.add_sub_cancel] using canceled
    have size := congrArg BitVec.toNat sum
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at size
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show first < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 120 + j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show first + k < 2 ^ 64 by omega)] at size
    omega
  have same : ∀ j < 8, b.mem.cells (has + BitVec.ofNat 64 j) = s.mem.cells (has + BitVec.ofNat 64 j) := by
    intro j small
    have hi := writeWord_outside (s.mem.write64 ip low) ipHigh (has + BitVec.ofNat 64 j)
      (value := high) (fun k bound => disjoint k j bound small 104 (Or.inr rfl))
    have lo := writeWord_outside s.mem ip (has + BitVec.ofNat 64 j)
      (value := low) (fun k bound => disjoint k j bound small 96 (Or.inl rfl))
    exact hi.trans lo
  have sc : Step (program base target) b c := by
    have step := stepLoaded (by decide) wc bpc lb live
    have br : b.mem.canRead has 8 = true :=
      (Discv5.ENREndpoint.ARM64.canRead_same has 8 same).trans readHas
    have bv : b.mem.read64 has = present := Discv5.ENREndpoint.ARM64.read64_same has same
    have addr : b.readReg64 .x21 + 120#64 = has := congrArg (· + 120#64) a21
    have exec : (program base target).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x21 120)) b = c := by
      simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
        addr, br, bv, c]
    exact exec ▸ step
  have sd : Step (program base target) c d := by
    have c9 : c.readReg64 .x9 = present := by simp [c, Reg.x9]
    have step := stepLoaded (by decide) wd cpc lb live
    change Step (program base target) c ((c.writeReg64 .x9 (c.readReg64 .x9 ||| 4)).advancePC) at step
    rw [c9] at step
    exact step
  have se : Step (program base target) d e := by
    have dw : d.mem.canWrite has 8 = true := by
      unfold Memory.canWrite at writeHas ⊢
      exact (Discv5.ENREndpoint.ARM64.allPerm_same _ has 8 same).trans writeHas
    have d21 : d.readReg64 .x21 = out := by
      have regs : d.regs = ((a.writeReg64 .x9 present).writeReg64 .x9 (present ||| 4)).regs := rfl
      change d.regs.read 21#5 = out
      rw [regs]
      have ax : a.regs.read 21#5 = out := a21
      simpa (config := {decide := true}) [State.writeReg64, RegFile.read, RegFile.write] using ax
    have addr : d.readReg64 .x21 + 120#64 = has := congrArg (· + 120#64) d21
    have d9 : d.readReg64 .x9 = present ||| 4 := by simp [d, Reg.x9]
    have step := stepLoaded (by decide) we dpc lb live
    have exec : (program base target).evalInst (.str .X64 .x9 (.Offset .x21 120)) d = e := by
      simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, addr, d9, e, n, dw]
      rfl
    exact exec ▸ step
  have post : (program base target).CodeLoaded e.mem := loadedAfterWordStore lb apartHas
  have st : Step (program base target) e t := by
    have step := stepLoaded (by decide) wt epc post live
    simpa [Program.evalInst, execInstWithSvc, t, epc, BitVec.add_assoc] using step
  refine ⟨t, .step sa (.step sb (.step sc (.step sd (.step se (.step st (.refl t)))))), rfl,
    live, rfl, ?_, rfl⟩
  intro r n8 n9
  let regsState := (((s.writeReg64 .x8 low).writeReg64 .x9 high).writeReg64 .x9 present).writeReg64
    .x9 (present ||| 4)
  have regs : t.regs = regsState.regs := rfl
  simp [State.readReg64, regs, regsState, State.writeReg64, RegFile.read, RegFile.write, n8, n9]

end Discv5.ENRDecode.ARM64
