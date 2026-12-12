import ImportedProofs.Discv5PacketDecode.X86_64.ScalarEffects

namespace Discv5.PacketDecode.X86_64

open X86

def locateHeader : Instr := pointer .r15 .rsp 544 8
def locateProtocol : Instr := ⟨.lea .q .rax {ripRel := true, disp := 1489}, 7⟩
def protocolBytes : List UInt8 := [0x64, 0x69, 0x73, 0x63, 0x76, 0x35]

def firstLoad : Instr := ⟨.mov .d (.reg .rcx) (.mem (adr .r15 0)), 3⟩
def firstCompare : Instr := ⟨.bin .cmp .d (.reg .rcx) (.mem (adr .rax 0)), 2⟩
def firstReject : Instr := ⟨.jcc .ne 518, 6⟩
def secondCompare : Instr := ⟨.bin .cmp .w (.reg .rcx) (.mem (adr .rax 4)), 4⟩
def secondReject : Instr := ⟨.jcc .ne 503, 6⟩

set_option maxRecDepth 9000 in
theorem protocol_decodes :
    [192, 200, 207, 210, 212, 218, 223, 227].map (decode archiveTemplate) =
      [locateHeader, locateProtocol, firstLoad, firstCompare, firstReject, wordLoad,
        secondCompare, secondReject].map some := by
  decide +kernel

private theorem step_protocol_address (s : Cpu) (live : s.ms = none) :
    step locateProtocol s = {s with
      regs := s.regs.set .rax (s.rip + 1496#64)
      rip := s.rip + 7#64} := by
  rw [locateProtocol, step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView, BitVec.add_assoc]

set_option maxRecDepth 10000 in
theorem protocol_addresses (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 192#64) :
    let out := runLinear [locateHeader, locateProtocol] s
    out.rip = base + 207#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs = (s.regs.set .r15 (s.regs.get .rsp + 544#64)).set .rax
      (base + BitVec.ofNat 64 protocolOffset) := by
  simp [runLinear, locateHeader, step_pointer, step_protocol_address, live, pc,
    BitVec.add_assoc, protocolOffset]

theorem first_loaded (s : Cpu) (live : s.ms = none) :
    step firstLoad s = {s with
      regs := s.regs.set .rcx (Value.writeView .d (s.regs.get .rcx) (s.mem.readSize .d (s.regs.get .r15)))
      rip := s.rip + 3#64} := by
  rw [firstLoad, step_mov_reg_mem _ _ _ live rfl]
  simp [adr, Ea.addr, Ea.offset]

theorem compared (s : Cpu) (live : s.ms = none) (size : Size) (disp : Val) (len : Nat) :
    step ⟨.bin .cmp size (.reg .rcx) (.mem (adr .rax disp)), len⟩ s = {s with
      flags := Flags.sub size (s.getReg size .rcx) (s.mem.readSize size (s.regs.get .rax + disp)) s.flags
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked, Cpu.readOperand,
    adr, Ea.addr, Ea.offset, Cpu.setFlags, Cpu.setRip, Cpu.readMem]

theorem second_loaded (s : Cpu) (live : s.ms = none) :
    step wordLoad s = {s with
      regs := s.regs.set .rcx (Value.writeView .d (s.regs.get .rcx)
        (Value.zext .w (s.mem.readSize .w (s.regs.get .r15 + 4#64))))
      rip := s.rip + 5#64} := by
  rw [wordLoad, step_movx_memsrc _ _ _ _ _ live rfl]
  simp [adr, Ea.addr, Ea.offset, Cpu.readMem]

def protocolLow (s : Cpu) : Flags :=
  let lhs := s.mem.readSize .d (s.regs.get .r15)
  let rhs := s.mem.readSize .d (s.regs.get .rax)
  Flags.sub .d (Value.trunc .d (Value.writeView .d (s.regs.get .rcx) lhs)) rhs s.flags

private def protocolHigh (s : Cpu) : Flags :=
  let lhs := s.mem.readSize .w (s.regs.get .r15 + 4#64)
  let rhs := s.mem.readSize .w (s.regs.get .rax + 4#64)
  Flags.sub .w (Value.trunc .w (Value.writeView .d (s.regs.get .rcx) (Value.zext .w lhs))) rhs (protocolLow s)

def protocolRejected (s : Cpu) : Bool :=
  Cc.ne.eval (protocolLow s) || Cc.ne.eval (protocolHigh s)

def protocolGuard (s : Cpu) : Cpu :=
  let lo := runLinear [firstLoad, firstCompare, firstReject] s
  if Cc.ne.eval (protocolLow s) then lo else runLinear [wordLoad, secondCompare, secondReject] lo


theorem protocol_low_state (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 207#64) (reject : canonical (base + 736#64) = true) :
    let out := runLinear [firstLoad, firstCompare, firstReject] s
    out.rip = (if Cc.ne.eval (protocolLow s) then base + 736#64 else base + 218#64) ∧
    out.ms = none ∧ out.mem = s.mem ∧ out.regs.get .r15 = s.regs.get .r15 ∧ out.regs.get .rax = s.regs.get .rax := by
  let comparedLow := runLinear [firstLoad, firstCompare] s
  have state : comparedLow = {s with
      regs := s.regs.set .rcx (Value.writeView .d (s.regs.get .rcx) (s.mem.readSize .d (s.regs.get .r15)))
      flags := protocolLow s
      rip := base + 212#64} := by
    simp only [comparedLow, runLinear, List.foldl_cons, List.foldl_nil]
    rw [first_loaded _ live, firstCompare, compared] <;> try exact live
    simp [protocolLow, Cpu.getReg, pc, BitVec.add_assoc]
  have running : comparedLow.ms = none := by rw [state]; exact live
  have allowed : canonical (comparedLow.rip + 6#64 + 518#64) = true := by
    rw [state]
    simpa only [BitVec.add_assoc] using reject
  have effect := branch_state comparedLow running .ne 518#64 allowed
  change step firstReject comparedLow = _ at effect
  rw [show runLinear [firstLoad, firstCompare, firstReject] s = step firstReject comparedLow from rfl,
    effect, state]
  simp [BitVec.add_assoc, live, Regs.get_set_ne]

set_option maxRecDepth 12000 in
theorem protocol_guard_state (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 207#64) (reject : canonical (base + 736#64) = true) :
    let out := protocolGuard s
    out.rip = (if protocolRejected s then base + 736#64 else base + 233#64) ∧
    out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r15 = s.regs.get .r15 ∧
    out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .r14 = s.regs.get .r14 := by
  let first := runLinear [firstLoad, firstCompare] s
  have firstEq : first = {s with
    regs := s.regs.set .rcx (Value.writeView .d (s.regs.get .rcx) (s.mem.readSize .d (s.regs.get .r15)))
    flags := protocolLow s
    rip := base + 212#64} := by
    simp only [first, runLinear, List.foldl_cons, List.foldl_nil]
    rw [first_loaded _ live, firstCompare, compared] <;> try exact live
    simp [protocolLow, Cpu.getReg, pc, BitVec.add_assoc]
  have firstLive : first.ms = none := by rw [firstEq]; exact live
  have firstTarget : canonical (first.rip + 6#64 + 518#64) = true := by
    rw [firstEq]
    simpa only [BitVec.add_assoc] using reject
  have firstBranch := step_jcc (s := first) (len := 6) .ne 518 firstLive (fun _ => firstTarget)
  change step firstReject first = _ at firstBranch
  have firstPath : runLinear [firstLoad, firstCompare, firstReject] s = step firstReject first := rfl
  by_cases low : Cc.ne.eval (protocolLow s) = true
  · rw [protocolGuard, firstPath, firstBranch, firstEq]
    simp [protocolRejected, low, BitVec.add_assoc, live]
  · let mid := step firstReject first
    have midEq : mid = {first with rip := base + 218#64} := by
      simp only [mid, firstBranch, firstEq, low, BitVec.add_assoc]
      rfl
    let second := runLinear [wordLoad, secondCompare] mid
    have secondEq : second = {s with
      regs := s.regs.set .rcx (Value.writeView .d (s.regs.get .rcx)
        (Value.zext .w (s.mem.readSize .w (s.regs.get .r15 + 4#64))))
      flags := protocolHigh s
      rip := base + 227#64} := by
      simp only [second, runLinear, List.foldl_cons, List.foldl_nil]
      rw [second_loaded, secondCompare, compared] <;> try (rw [midEq, firstEq]; exact live)
      rw [midEq, firstEq]
      simp [protocolHigh, Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc, Value.writeView]
    have secondLive : second.ms = none := by rw [secondEq]; exact live
    have secondTarget : canonical (second.rip + 6#64 + 503#64) = true := by
      rw [secondEq]
      simpa only [BitVec.add_assoc] using reject
    have secondBranch := step_jcc (s := second) (len := 6) .ne 503 secondLive (fun _ => secondTarget)
    change step secondReject second = _ at secondBranch
    simp only [protocolGuard, firstPath, if_neg low, ← show mid = step firstReject first from rfl]
    have secondPath : runLinear [wordLoad, secondCompare, secondReject] mid = step secondReject second := rfl
    rw [secondPath, secondBranch, secondEq]
    simp [protocolRejected, low, BitVec.add_assoc, live]

private theorem trunc_nat (size : Size) (v : Val) :
    (Value.trunc size v).toNat = v.toNat % 2^size.bits := by
  have mask : size.mask.toNat = 2^size.bits - 1 := by cases size <;> decide
  rw [Value.trunc, BitVec.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod]

private theorem lowSubZero (size : Size) (a b : Val) :
    Value.trunc size (a - b) = 0#64 ↔ Value.trunc size a = Value.trunc size b := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, trunc_nat, trunc_nat, trunc_nat, BitVec.toNat_sub]
  have aBound := a.isLt
  have bBound := b.isLt
  cases size <;> simp only [Size.bits, BitVec.toNat_zero] <;> omega

theorem compare_rejects (size : Size) (a b : Val) (flags : Flags) :
    Cc.ne.eval (Flags.sub size a b flags) = decide (Value.trunc size a ≠ Value.trunc size b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero]
  have truncated : Value.trunc size (Value.trunc size (a - b)) = Value.trunc size (a - b) := by
    simp only [Value.trunc, BitVec.and_assoc, BitVec.and_self]
  rw [truncated]
  by_cases equal : Value.trunc size a = Value.trunc size b
  · simp [equal, (lowSubZero size a b).mpr equal]
  · have different : Value.trunc size (a - b) ≠ 0#64 := fun h => equal ((lowSubZero size a b).mp h)
    simp [equal, different]

theorem protocol_word_tests (s : Cpu) :
    protocolRejected s =
      (decide (Value.trunc .d (s.mem.readSize .d (s.regs.get .r15)) ≠
        Value.trunc .d (s.mem.readSize .d (s.regs.get .rax))) ||
       decide (Value.trunc .w (s.mem.readSize .w (s.regs.get .r15 + 4#64)) ≠
        Value.trunc .w (s.mem.readSize .w (s.regs.get .rax + 4#64)))) := by
  have masks : Size.d.mask &&& Size.w.mask = Size.w.mask := by decide
  simp [protocolRejected, protocolLow, protocolHigh, compare_rejects,
    Value.writeView, Value.zext, Value.trunc, BitVec.and_assoc, masks]

end Discv5.PacketDecode.X86_64
