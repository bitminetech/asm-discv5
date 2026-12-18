import Proofs.Discv5ShellOpenRISCV64LinuxCursor

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}

theorem tagAt (e : Entry place ep s) (p : Cursor ep c place s rf state slot v log bound) :
    WordAt place state.machine ((input s).base + 8#64) (family ep).toBitVec := by
  apply WordAt.immutable e (region := input s) (by simp [stableRegions]) p.reached.frame
    (region_span (e.valid (input s) (by simp [stableRegions])) (offset := 8) (by change 8 + 8 ≤ 32; decide))
  have encoded := e.encoded
  cases ep <;> exact encoded.2.1

theorem header (e : Entry place ep s) (c : Exchange) (known : agrees s rf) :
    ∃ state, Cursor ep c place s rf state 24 (initialized ep) [] 24 ∧
      state.registers .t0 = (family ep).toBitVec := by
  obtain ⟨s11, start⟩ := preambleReached c e rf known
  have p11 : Cursor ep c place s rf s11 11 (inspect place s s11.machine) [] 11 :=
    ⟨start.reached, start.stack, start.source, start.context, start.event, start.saved,
      start.tail, rfl, start.noEffects, Nat.le_of_eq start.traceLength⟩
  obtain ⟨s12, p12, r12, _⟩ := p11.advance e 12
    (by change pc s + 22#64 + 4#64 = pc s + 26#64; rw [BitVec.add_assoc]; rfl)
  have value12 : s12.registers .t0 = 56 := by
    rw [r12]
    change s11.registers .zero + (56 : Address) = _
    rw [p11.zero, BitVec.zero_add]
  obtain ⟨s13, p13, r13⟩ := p12.store e 13 .size .t0 .s3 0 56
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 26#64 + 4#64 = pc s + 30#64; rw [BitVec.add_assoc]; rfl)
    value12 p12.event rfl
  obtain ⟨s14, p14, r14, _⟩ := p13.advance e 14
    (by change pc s + 30#64 + 2#64 = pc s + 32#64; rw [BitVec.add_assoc]; rfl)
  have value14 : s14.registers .t0 = 6 := by
    rw [r14]
    change s13.registers .zero + (6 : Address) = _
    rw [p13.zero, BitVec.zero_add]
  obtain ⟨s15, p15, r15⟩ := p14.store e 15 .kind .t0 .s3 8 6
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 32#64 + 4#64 = pc s + 36#64; rw [BitVec.add_assoc]; rfl)
    value14 p14.event rfl
  obtain ⟨s16, p16, r16⟩ := p15.store e 16 .error .zero .s3 16 0
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 36#64 + 4#64 = pc s + 40#64; rw [BitVec.add_assoc]; rfl)
    p15.zero p15.event rfl
  obtain ⟨s17, p17, r17⟩ := p16.store e 17 .port .zero .s3 24 0
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 40#64 + 4#64 = pc s + 44#64; rw [BitVec.add_assoc]; rfl)
    p16.zero p16.event rfl
  obtain ⟨s18, p18, r18⟩ := p17.store e 18 .family .zero .s3 32 0
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 44#64 + 4#64 = pc s + 48#64; rw [BitVec.add_assoc]; rfl)
    p17.zero p17.event rfl
  obtain ⟨s19, p19, r19⟩ := p18.store e 19 .low .zero .s3 40 0
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 48#64 + 4#64 = pc s + 52#64; rw [BitVec.add_assoc]; rfl)
    p18.zero p18.event rfl
  obtain ⟨s20, p20, r20⟩ := p19.store e 20 .high .zero .s3 48 0
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 52#64 + 4#64 = pc s + 56#64; rw [BitVec.add_assoc]; rfl)
    p19.zero p19.event rfl
  obtain ⟨s21, p21, r21, _⟩ := p20.advance e 21
    (by change pc s + 56#64 + 2#64 = pc s + 58#64; rw [BitVec.add_assoc]; rfl)
  have value21 : s21.registers .s4 = (-1) := by
    rw [r21]
    change s20.registers .zero + ((-1) : Address) = _
    rw [p20.zero, BitVec.zero_add]
  obtain ⟨s22, p22, r22⟩ := p21.store e 22 .fd .s4 .s2 0 (-1)
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 58#64 + 4#64 = pc s + 62#64; rw [BitVec.add_assoc]; rfl)
    value21 p21.ctx rfl
  have load : LoadGranted s ((operation 22).readAddress s22.registers) := by
    change LoadGranted s (some (s22.registers .s1 + 8#64))
    rw [p22.source]
    exact readWordGrant e (region := input s) (by simp [readableRegions]) (e.loanAlignment _ (by simp))
      (offset := 8) (by decide) (by change 8 + 8 ≤ 32; decide)
  obtain ⟨s23, p23, r23, _⟩ := p22.advance e 23
    (by change pc s + 62#64 + 4#64 = pc s + 66#64; rw [BitVec.add_assoc]; rfl)
    (loads := load) (shape := p22.source)
  have value23 : s23.registers .t0 = (family ep).toBitVec := by
    rw [r23]
    change mappedBytes (memoryView place s22.machine) (s22.registers .s1 + 8#64) 8 = _
    rw [p22.source]
    exact tagAt e p22
  obtain ⟨s24, p24, r24⟩ := p23.store e 24 .tag .t0 .s2 8 (family ep).toBitVec
    rfl (by intro h; cases h) (by decide)
    (by change pc s + 66#64 + 4#64 = pc s + 70#64; rw [BitVec.add_assoc]; rfl)
    value23 p23.ctx rfl
  have out : putCell (putCell (putCell (putCell (putCell (putCell (putCell (putCell (putCell (inspect place s s11.machine) .size 56) .kind 6) .error 0) .port 0)
      .family 0) .low 0) .high 0) .fd (-1)) .tag (family ep).toBitVec = initialized ep := by
    funext cell
    cases cell <;> rfl
  rw [out] at p24
  exact ⟨s24, p24, by rw [r24]; exact value23⟩

end Discv5.ShellOpen.RISCV64.Linux
