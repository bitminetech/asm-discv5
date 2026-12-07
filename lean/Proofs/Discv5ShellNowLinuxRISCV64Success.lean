import Proofs.Discv5ShellNowLinuxRISCV64Readback
import Proofs.Discv5ShellNowLinuxRISCV64Branch

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)

set_option linter.unusedSimpArgs false

theorem stackBaseNat {place : Placement} {s : Machine} (e : Entry place s) :
    (timespec (sp s)).base.toNat = (sp s).toNat - 16 := by
  change (sp s - 16#64).toNat = _
  exact BitVec.toNat_sub_of_le (show 16#64 ≤ sp s from e.stackRoom)

theorem stackLoan {place : Placement} {s : Machine} (entry : Entry place s) (off : Nat)
    (fits : off + 8 ≤ 16) (align : off % 8 = 0) :
    Span (timespec (sp s)) ((timespec (sp s)).base + BitVec.ofNat 64 off) 8 ∧
      ((timespec (sp s)).base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  refine ⟨region_span entry.stackExtent fits, ?_⟩
  have room := entry.stackRoom
  have base := stackBaseNat entry
  have aligned := entry.stackAlignment
  have mod8 : (sp s).toNat % 8 = 0 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), align, base]
  omega

private theorem step_load {place : Placement} {c : ClockCompletion} {initial s : Machine}
    (entry : Entry place initial) (i j : Slot) (rf : Registers) (live : Cursor place initial i rf s)
    (ordinary : i ≠ 4) (edge : straight (pc initial) i = sitePC (pc initial) j)
    (dst : GPR) (scratch : dst ≠ .ra) (off : BitVec 12)
    (opcode : (siteAt i).scalar = .LOAD (off, .Regidx 2#5, .Regidx dst.number, false, 8))
    (stack : rf .stack = (timespec (sp initial)).base)
    (grant : Span (timespec (sp initial)) ((timespec (sp initial)).base + off.signExtend 64) 8)
    (align : ((timespec (sp initial)).base + off.signExtend 64).toNat % 8 = 0)
    (value : Address) (bytes : mappedBytes (stackView place s) ((timespec (sp initial)).base + off.signExtend 64) 8 = value) :
    let t := put (dst.write (put s .nextPC (straight (pc initial) i)) value) .PC (sitePC (pc initial) j)
    Cursor place initial j (setReg rf dst value) t ∧ t.mem = s.mem ∧
    Replay place c (pc initial) (sp initial) (link initial) s
      [plainObservation (pc initial) i (some ((timespec (sp initial)).base + off.signExtend 64, 8))] t := by
  intro t
  let ready := put s .nextPC (straight (pc initial) i)
  have stable := live.stable.trans (put_stable s .nextPC (straight (pc initial) i) rfl)
  have loc : rf .stack + off.signExtend 64 = (timespec (sp initial)).base + off.signExtend 64 := by rw [stack]
  have effect := run_word entry.ram stable rf (putNext_agrees live.known _) dst .stack off
    (loc ▸ grant) (loc ▸ align)
  have actual : mappedBytes (stackView place ready) (rf .stack + off.signExtend 64) 8 = value := by
    rw [loc]
    exact bytes
  have concrete : (executeScalar (siteAt i).scalar).run ready = .ok (.Retire_Success ()) (dst.write ready value) := by
    rw [opcode, ← actual]
    exact effect
  obtain ⟨next, same, replay⟩ := step_register (c := c) entry i j rf live ordinary edge dst value scratch concrete
  have sameStack : sp s = (timespec (sp initial)).base := by
    have read : s.regs.get? .x2 = some (rf .stack) := live.known .stack
    simp only [sp, read, Option.getD_some, stack]
  have observation : ordinaryObservation (pc initial) i s =
      plainObservation (pc initial) i (some ((timespec (sp initial)).base + off.signExtend 64, 8)) := by
    simp [ordinaryObservation, plainObservation, opcode, sameStack]
  exact ⟨next, same, observation ▸ replay⟩

def successTrace (base stack : Address) : List Observation :=
  [plainObservation base 8 (some ((timespec stack).base, 8)),
    plainObservation base 9 (some ((timespec stack).base + 8#64, 8)),
    plainObservation base 10, plainObservation base 11, plainObservation base 12,
    plainObservation base 13, plainObservation base 14, plainObservation base 15]

theorem run_success {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (c : ClockCompletion) (sample : Timespec) (rf : Registers) (live : Cursor place initial 8 rf s)
    (zero : rf .zero = 0#64) (stack : rf .stack = (timespec (sp initial)).base) (saved : rf .ra = link initial)
    (seconds : mappedBytes (stackView place s) (timespec (sp initial)).base 8 = sample.seconds)
    (nanoseconds : mappedBytes (stackView place s) ((timespec (sp initial)).base + 8#64) 8 = sample.nanoseconds) :
    ∃ t after, Cursor place initial 16 after t ∧ after .stack = (timespec (sp initial)).base ∧
      after .ra = link initial ∧ after .a0 = reference (.time sample) ∧ t.mem = s.mem ∧
      Replay place c (pc initial) (sp initial) (link initial) s (successTrace (pc initial) (sp initial)) t := by
  have loan0 := stackLoan entry 0 (by decide) (by decide)
  have initialRead : mappedBytes (stackView place s) ((timespec (sp initial)).base + (0#12).signExtend 64) 8 =
      sample.seconds := by simpa using seconds
  obtain ⟨at9, mem8, step8⟩ := step_load (c := c) entry 8 9 rf live (by decide)
    (straight_to _ _ _ rfl) .t0 (by decide) 0 rfl stack loan0.1 loan0.2 _ initialRead
  have loan8 := stackLoan entry 8 (by decide) (by decide)
  have x2 : (setReg rf .t0 sample.seconds) .stack = (timespec (sp initial)).base := by simp [setReg, stack]
  have secondRead :
      mappedBytes (stackView place
        (put (GPR.t0.write (put s .nextPC (straight (pc initial) 8)) sample.seconds) .PC (sitePC (pc initial) 9)))
        ((timespec (sp initial)).base + 8#64) 8 = sample.nanoseconds := by
    unfold stackView at nanoseconds ⊢
    rw [mem8]
    exact nanoseconds
  obtain ⟨at10, mem9, step9⟩ := step_load (c := c) entry 9 10 _ at9 (by decide)
    (straight_to _ _ _ rfl) .t1 (by decide) 8 rfl x2 loan8.1 loan8.2 _ secondRead
  obtain ⟨at11, mem10, step10⟩ := step_register (c := c) entry 10 11 _ at10 (by decide)
    (straight_to _ _ _ rfl) .t2 (_ + 1000#64) (by decide)
    (run_add _ _ (putNext_agrees at10.known _) .t2 .zero 1000)
  obtain ⟨at12, mem11, step11⟩ := step_register (c := c) entry 11 12 _ at11 (by decide)
    (straight_to _ _ _ rfl) .a0 (_ * _) (by decide)
    (run_mul _ _ (putNext_agrees at11.known _) .a0 .t0 .t2)
  obtain ⟨at13, mem12, step12⟩ := step_register (c := c) entry 12 13 _ at12 (by decide)
    (straight_to _ _ _ rfl) .t2 ((244#20 ++ 0#12).signExtend 64) (by decide)
    (run_upper _ .t2 244)
  obtain ⟨at14, mem13, step13⟩ := step_register (c := c) entry 13 14 _ at13 (by decide)
    (straight_to _ _ _ rfl) .t2 (_ + 576#64) (by decide)
    (run_add _ _ (putNext_agrees at13.known _) .t2 .t2 576)
  have million : _ = 1000000#64 := (rfl : ((244#20 ++ 0#12).signExtend 64) + 576#64 = 1000000#64)
  obtain ⟨at15, mem14, step14⟩ := step_register (c := c) entry 14 15 _ at14 (by decide)
    (straight_to _ _ _ rfl) .t1 _ (by decide)
    (run_divu_million _ _ (putNext_agrees at14.known _) .t1 .t1 .t2 million)
  obtain ⟨at16, mem15, step15⟩ := step_register (c := c) entry 15 16 _ at15 (by decide)
    (straight_to _ _ _ rfl) .a0 (_ + _) (by decide)
    (run_binaryAdd _ _ (putNext_agrees at15.known _) .a0 .a0 .t1)
  refine ⟨_, _, at16, ?_, ?_, ?_,
    mem15.trans (mem14.trans (mem13.trans (mem12.trans (mem11.trans (mem10.trans (mem9.trans mem8)))))), ?_⟩
  · simp [setReg, stack]
  · simp [setReg, saved]
  · simp [setReg, zero, reference, BitVec.ofNat_add, BitVec.ofNat_mul]
  · have series := step8.append (step9.append (step10.append (step11.append
      (step12.append (step13.append (step14.append step15))))))
    simpa only [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl, show (8 : BitVec 12).signExtend 64 = 8#64 from rfl, BitVec.add_zero] using series

end Discv5.ShellNow.LinuxRISCV64
