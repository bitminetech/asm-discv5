import Proofs.Discv5SetEndpointRISCV64SitePeer

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000

/-- The only two writes to SP in each nonleaf image are its fixed allocation
and matching deallocation. The linked leaves do not write SP. -/
def callerStackMotion (base : Address) (e : Access) : Option Int :=
  if e.pc = base then some (-128) else if e.pc = base + 200#64 then some 128 else none

def entryStackMotion (base : Address) (e : Discv5.EntrySet.RISCV64.Access) : Option Int :=
  if e.pc = base then some (-112) else if e.pc = base + 250#64 then some 112 else none

def stackMotion (base : Address) : Event → Option Int
  | .caller e => callerStackMotion base e
  | .entrySet e => entryStackMotion (entrySetPC base) e
  | .storeBE _ => none

def stackDifference (delta : Option Int) (value : Option Address) : Option Address :=
  value.map (fun sp => sp + BitVec.ofInt 64 (delta.getD 0))

private def stackOpcode (allocate release : Nat) (size : Int) (site : Site) : Prop :=
  if site.offset = allocate then site.scalar = .ITYPE (BitVec.ofInt 12 (-size),.Regidx 2,.Regidx 2,.ADDI)
  else if site.offset = release then site.scalar = .ITYPE (BitVec.ofInt 12 size,.Regidx 2,.Regidx 2,.ADDI)
  else (scalarDst site.scalar).map regNumber ≠ some 2

private def matchingStackOpcode (allocate release : Nat) (size : Int) (site : Site) : Bool :=
  let expected (imm : BitVec 12) := match site.scalar with
    | .ITYPE (off,.Regidx src,.Regidx dst,.ADDI) => off == imm && src == 2 && dst == 2
    | _ => false
  if site.offset = allocate then expected (BitVec.ofInt 12 (-size))
  else if site.offset = release then expected (BitVec.ofInt 12 size)
  else (scalarDst site.scalar).map regNumber != some 2

private theorem match_stack_opcode {allocate release : Nat} {size : Int} {site : Site}
    (checked : matchingStackOpcode allocate release size site = true) :
    stackOpcode allocate release size site := by
  have decode (imm : BitVec 12) (scalar : instruction)
      (h : (match scalar with
        | .ITYPE (off,.Regidx src,.Regidx dst,.ADDI) => off == imm && src == 2 && dst == 2
        | _ => false) = true) :
      scalar = .ITYPE (imm,.Regidx 2,.Regidx 2,.ADDI) := by
    cases scalar <;> try contradiction
    case ITYPE args =>
      rcases args with ⟨off,⟨src⟩,⟨dst⟩,op⟩
      cases op <;> simp at h
      obtain ⟨⟨rfl,srcEq⟩,dstEq⟩ := h
      have hs : src = 2#5 := eq_of_beq srcEq
      have hd : dst = 2#5 := eq_of_beq dstEq
      subst src
      subst dst
      rfl
  by_cases allocateHit : site.offset = allocate
  · simp only [matchingStackOpcode,stackOpcode,if_pos allocateHit] at checked ⊢
    exact decode _ _ checked
  · by_cases releaseHit : site.offset = release
    · simp only [matchingStackOpcode,stackOpcode,if_neg allocateHit,if_pos releaseHit] at checked ⊢
      exact decode _ _ checked
    · simpa [matchingStackOpcode,stackOpcode,allocateHit,releaseHit] using checked

private theorem caller_sp_opcode (i : SiteIndex) : stackOpcode 0 200 128 (siteAt i) :=
  match_stack_opcode ((by decide +kernel : ∀ j : SiteIndex, matchingStackOpcode 0 200 128 (siteAt j) = true) i)

private theorem entry_sp_opcode (i : Discv5.EntrySet.RISCV64.SiteIndex) :
    stackOpcode 0 250 112 (Discv5.EntrySet.RISCV64.siteAt i) :=
  match_stack_opcode ((by decide +kernel : ∀ j : Discv5.EntrySet.RISCV64.SiteIndex,
    matchingStackOpcode 0 250 112 (Discv5.EntrySet.RISCV64.siteAt j) = true) i)

private theorem adjust_stack_exact {s t : Machine} {site : Site} {pc : Address} {imm : BitVec 12}
    (atPC : s.regs.get? .PC = some pc)
    (expanded : execute site.instr = executeScalar site.scalar)
    (opcode : site.scalar = .ITYPE (imm,.Regidx 2,.Regidx 2,.ADDI))
    (retire : (retireDecoded site.encoding.width site.instr).run s = .ok true t) :
    t.regs.get? .x2 = (s.regs.get? .x2).map (fun sp => sp + imm.signExtend 64) := by
  obtain ⟨u,next,effect,atNext,rfl⟩ := execute_before_retire atPC retire
  rw [expanded,opcode] at effect
  change (execute_ITYPE imm (.Regidx 2) (.Regidx 2) .ADDI).run _ = _ at effect
  obtain ⟨v,base,rfl⟩ := addi_form effect
  rw [decodeGPR_put_pc] at base
  change s.regs.get? .x2 = some v at base
  rw [base,read_put_other _ _ _ _ (by decide),assignGPR_stack]
  rfl

private theorem keep_stack {p : Placement} {initial s t : Machine} {base : Address} {site : Site}
    (result : SiteResult p initial s t base site)
    (no : (scalarDst site.scalar).map regNumber ≠ some 2) :
    t.regs.get? .x2 = s.regs.get? .x2 := by
  apply result.registers .x2 (by decide) (by decide)
  intro dst h
  rw [h] at no
  cases dst with
  | Regidx n =>
    split_gpr n <;> simp [regNumber,numberedReg] at no ⊢

private theorem stack_motion_for_site {p : Placement} {initial s t : Machine} {base start : Address}
    {site : Site} {release : Nat} {size : Int}
    (atPC : s.regs.get? .PC = some (start + BitVec.ofNat 64 site.offset))
    (result : SiteResult p initial s t base site)
    (expanded : execute site.instr = executeScalar site.scalar)
    (retire : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (fit : site.offset < 2^64) (releaseFit : release < 2^64)
    (rules : stackOpcode 0 release size site)
    (allocExtend : (BitVec.ofInt 12 (-size)).signExtend 64 = BitVec.ofInt 64 (-size))
    (releaseExtend : (BitVec.ofInt 12 size).signExtend 64 = BitVec.ofInt 64 size) :
    t.regs.get? .x2 = stackDifference (if start + BitVec.ofNat 64 site.offset = start then some (-size)
      else if start + BitVec.ofNat 64 site.offset = start + BitVec.ofNat 64 release then some size else none)
      (s.regs.get? .x2) := by
  have zero : start + BitVec.ofNat 64 site.offset = start ↔ site.offset = 0 := by
    constructor
    · intro h
      have h' := (BitVec.add_right_inj start).mp (h.trans (BitVec.add_zero start).symm)
      have eq := congrArg BitVec.toNat h'
      simpa [Nat.mod_eq_of_lt fit] using eq
    · intro h; simp [h]
  have restore : start + BitVec.ofNat 64 site.offset = start + BitVec.ofNat 64 release ↔ site.offset = release := by
    constructor
    · intro h
      have eq := congrArg BitVec.toNat ((BitVec.add_right_inj start).mp h)
      simpa [Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt releaseFit] using eq
    · intro h; rw [h]
  by_cases allocate : site.offset = 0
  · simp only [stackOpcode,if_pos allocate] at rules
    rw [if_pos (zero.mpr allocate),adjust_stack_exact atPC expanded rules retire,allocExtend]
    rfl
  · by_cases releaseHit : site.offset = release
    · simp only [stackOpcode,if_neg allocate,if_pos releaseHit] at rules
      rw [if_neg (fun h => allocate (zero.mp h)),if_pos (restore.mpr releaseHit),
        adjust_stack_exact atPC expanded rules retire,releaseExtend]
      rfl
    · simp only [stackOpcode,if_neg allocate,if_neg releaseHit] at rules
      rw [if_neg (fun h => allocate (zero.mp h)),if_neg (fun h => releaseHit (restore.mp h)),
        keep_stack result rules]
      cases s.regs.get? .x2 <;> simp [stackDifference]

theorem caller_stack_motion {p : Placement} {initial s t : Machine} {base : Address} {i : SiteIndex}
    (atPC : s.regs.get? .PC = some (sitePC base i))
    (result : SiteResult p initial s t base (siteAt i))
    (retire : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t) :
    t.regs.get? .x2 = stackDifference (stackMotion base (.caller (observation s base i))) (s.regs.get? .x2) :=
  stack_motion_for_site atPC result (scalar_of_site (listed i)) retire
    ((by decide +kernel : ∀ j : SiteIndex, (siteAt j).offset < 2^64) i) (by decide)
    (caller_sp_opcode i) rfl rfl

theorem entry_stack_motion {p : Placement} {initial s t : Machine} {base : Address}
    {i : Discv5.EntrySet.RISCV64.SiteIndex}
    (atPC : s.regs.get? .PC = some (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i))
    (result : SiteResult p initial s t base (Discv5.EntrySet.RISCV64.siteAt i))
    (retire : (Discv5.EntrySet.RISCV64.retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
      (Discv5.EntrySet.RISCV64.siteAt i).instr).run s = .ok true t) :
    t.regs.get? .x2 = stackDifference (stackMotion base (.entrySet
      (Discv5.EntrySet.RISCV64.observation s (entrySetPC base) i))) (s.regs.get? .x2) := by
  let site := Discv5.EntrySet.RISCV64.siteAt i
  have same : retireDecoded site.encoding.width site.instr = Discv5.EntrySet.RISCV64.retireDecoded site.encoding.width site.instr := by
    simp only [retireDecoded,Discv5.EntrySet.RISCV64.retireDecoded,site,entry_execute (Discv5.EntrySet.RISCV64.listed i)]
    rfl
  exact stack_motion_for_site atPC result (entry_site_expanded (Discv5.EntrySet.RISCV64.listed i))
    (same ▸ retire) ((by decide +kernel : ∀ j : Discv5.EntrySet.RISCV64.SiteIndex,
      (Discv5.EntrySet.RISCV64.siteAt j).offset < 2^64) i) (by decide) (entry_sp_opcode i) rfl rfl

end Discv5.SetEndpoint.RISCV64
