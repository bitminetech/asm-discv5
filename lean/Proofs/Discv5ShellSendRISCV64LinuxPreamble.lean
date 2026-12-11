import Proofs.Discv5ShellSendRISCV64LinuxWords
import Proofs.Discv5ShellSendRISCV64LinuxTrace

namespace Discv5.ShellSend.RISCV64.Linux

set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem noLoad (initial : Machine) (action : Action) : LoadGranted initial action none :=
  by intro _ impossible; contradiction

private theorem noStore (initial : Machine) : StoreGranted initial none :=
  by intro _ impossible; contradiction

private theorem initialFrame {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    (rf : Registers) (known : agrees initial rf) :
    rf .stack + (-192#64) = (frame initial).base := by
  have read : initial.regs.get? .x2 = some (rf .stack) := known .stack
  have initialStack : rf .stack = Discv5.ShellNow.LinuxRISCV64.sp initial := by
    simp only [Discv5.ShellNow.LinuxRISCV64.sp, read, Option.getD_some]
  change rf .stack + (-192#64) = Discv5.ShellNow.LinuxRISCV64.sp initial - 192#64
  rw [initialStack]
  apply BitVec.eq_of_toNat_eq
  have lower := entry.stackLower
  have upper := (Discv5.ShellNow.LinuxRISCV64.sp initial).isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (show 192#64 ≤ Discv5.ShellNow.LinuxRISCV64.sp initial from lower)]
  change ((Discv5.ShellNow.LinuxRISCV64.sp initial).toNat + 18446744073709551424) %
      18446744073709551616 = (Discv5.ShellNow.LinuxRISCV64.sp initial).toNat - 192
  omega

private theorem linear {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} {completion : Completion} {before : RunState}
    (entry : Entry place table socket action initial) (slot target : Slot)
    (reached : Reached place completion initial action before (sitePC (pc initial) slot))
    (ordinary : slot ≠ 33) (scalar : ordinaryInstruction (operation slot).lower = true)
    (notReturn : slot ≠ 49)
    (load : LoadGranted initial action ((operation slot).readAddress before.registers))
    (store : StoreGranted initial ((operation slot).writeAddress before.registers))
    (edge : nextPC (pc initial) slot before.registers = sitePC (pc initial) target) :
    ∃ state, Continued place completion initial action slot before state (sitePC (pc initial) target) :=
  continueAt entry slot reached ordinary scalar load store (fun impossible => (notReturn impossible).elim) edge

def kindWord : Action → Address
  | .other kind => kind.toBitVec
  | .send _ _ => 1#64

def savedRegister : Fin 7 → GPR
  | ⟨0, _⟩ => .ra
  | ⟨1, _⟩ => .s1
  | ⟨2, _⟩ => .s2
  | ⟨3, _⟩ => .s3
  | ⟨4, _⟩ => .s4
  | ⟨5, _⟩ => .s5
  | ⟨6, _⟩ => .s6

def SavedFrame (place : Placement) (initial active : Machine) (rf : Registers) : Prop :=
  ∀ i : Fin 7, WordAt place active ((frame initial).base + BitVec.ofNat 64 (8 * i.val))
    (rf (savedRegister i))

structure Preamble (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (rf : Registers) (state : RunState) : Prop where
  reached : Reached place completion initial action state (sitePC (pc initial) 19)
  stack : state.registers .stack = (frame initial).base
  context : state.registers .s1 = contextAddress initial
  actionAddress : state.registers .s2 = Discv5.ShellSend.RISCV64.Linux.actionAddress initial
  event : state.registers .s3 = eventAddress initial
  kind : state.registers .t0 = kindWord action
  one : state.registers .t1 = 1#64
  error : state.registers .s4 = 22#64
  zero : state.registers .zero = 0#64
  frame : SavedFrame place initial state.machine rf
  eventSize : WordAt place state.machine (eventAddress initial) 24#64
  eventKind : WordAt place state.machine (eventAddress initial + 8#64) 7#64
  eventError : WordAt place state.machine (eventAddress initial + 16#64) 0#64
  trace : state.trace = nativePlan initial [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  count : state.trace.length = 19
  effects : state.effects = []

theorem preambleReached {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    (completion : Completion) (rf : Registers) (known : agrees initial rf) :
    ∃ state, Preamble place completion initial action rf state := by
  let base := pc initial
  let s0 := begin initial rf
  have r0 : Reached place completion initial action s0 (sitePC base 0) := by
    change Reached place completion initial action s0 (base + 0#64)
    rw [BitVec.add_zero]
    exact start known entry.initialPC
  have zero : rf .zero = 0#64 := (Option.some.inj (known .zero)).symm
  have contextInitial : rf .a0 = contextAddress initial := by
    have read : initial.regs.get? .x10 = some (rf .a0) := known .a0
    simp only [contextAddress, read, Option.getD_some]
  have eventInitial : rf .a2 = eventAddress initial := by
    have read : initial.regs.get? .x12 = some (rf .a2) := known .a2
    simp only [eventAddress, read, Option.getD_some]
  have actionInitial : rf .a1 = actionAddress initial := by
    have read : initial.regs.get? .x11 = some (rf .a1) := known .a1
    simp only [actionAddress, read, Option.getD_some]
  have edge0 : nextPC base 0 s0.registers = sitePC base 1 := by
    change base + 0#64 + 2#64 = base + 2#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s1, e1⟩ :=
    linear entry 0 1 r0 (by decide) rfl (by decide) (noLoad initial action) (noStore initial) edge0
  have stack1 : s1.registers .stack = (frame initial).base := by
    rw [e1.registers]
    exact initialFrame entry rf known
  have st1 : StoreGranted initial ((operation 1).writeAddress s1.registers) := by
    change StoreGranted initial (some (s1.registers .stack + 0#64))
    rw [stack1]
    exact frameStoreGrant entry (offset := 0) (by decide) (by decide)
  have edge1 : nextPC base 1 s1.registers = sitePC base 2 := by
    change base + 2#64 + 2#64 = base + 4#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s2, e2⟩ :=
    linear entry 1 2 e1.reached (by decide) rfl (by decide) (noLoad initial action) st1 edge1
  have stack2 : s2.registers .stack = (frame initial).base := by
    rw [e2.registers]
    exact stack1
  have st2 : StoreGranted initial ((operation 2).writeAddress s2.registers) := by
    change StoreGranted initial (some (s2.registers .stack + 8#64))
    rw [stack2]
    exact frameStoreGrant entry (offset := 8) (by decide) (by decide)
  have edge2 : nextPC base 2 s2.registers = sitePC base 3 := by
    change base + 4#64 + 2#64 = base + 6#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s3, e3⟩ :=
    linear entry 2 3 e2.reached (by decide) rfl (by decide) (noLoad initial action) st2 edge2
  have stack3 : s3.registers .stack = (frame initial).base := by
    rw [e3.registers]
    exact stack2
  have st3 : StoreGranted initial ((operation 3).writeAddress s3.registers) := by
    change StoreGranted initial (some (s3.registers .stack + 16#64))
    rw [stack3]
    exact frameStoreGrant entry (offset := 16) (by decide) (by decide)
  have edge3 : nextPC base 3 s3.registers = sitePC base 4 := by
    change base + 6#64 + 2#64 = base + 8#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s4, e4⟩ :=
    linear entry 3 4 e3.reached (by decide) rfl (by decide) (noLoad initial action) st3 edge3
  have stack4 : s4.registers .stack = (frame initial).base := by
    rw [e4.registers]
    exact stack3
  have st4 : StoreGranted initial ((operation 4).writeAddress s4.registers) := by
    change StoreGranted initial (some (s4.registers .stack + 24#64))
    rw [stack4]
    exact frameStoreGrant entry (offset := 24) (by decide) (by decide)
  have edge4 : nextPC base 4 s4.registers = sitePC base 5 := by
    change base + 8#64 + 2#64 = base + 10#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s5, e5⟩ :=
    linear entry 4 5 e4.reached (by decide) rfl (by decide) (noLoad initial action) st4 edge4
  have stack5 : s5.registers .stack = (frame initial).base := by
    rw [e5.registers]
    exact stack4
  have st5 : StoreGranted initial ((operation 5).writeAddress s5.registers) := by
    change StoreGranted initial (some (s5.registers .stack + 32#64))
    rw [stack5]
    exact frameStoreGrant entry (offset := 32) (by decide) (by decide)
  have edge5 : nextPC base 5 s5.registers = sitePC base 6 := by
    change base + 10#64 + 2#64 = base + 12#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s6, e6⟩ :=
    linear entry 5 6 e5.reached (by decide) rfl (by decide) (noLoad initial action) st5 edge5
  have stack6 : s6.registers .stack = (frame initial).base := by
    rw [e6.registers]
    exact stack5
  have st6 : StoreGranted initial ((operation 6).writeAddress s6.registers) := by
    change StoreGranted initial (some (s6.registers .stack + 40#64))
    rw [stack6]
    exact frameStoreGrant entry (offset := 40) (by decide) (by decide)
  have edge6 : nextPC base 6 s6.registers = sitePC base 7 := by
    change base + 12#64 + 2#64 = base + 14#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s7, e7⟩ :=
    linear entry 6 7 e6.reached (by decide) rfl (by decide) (noLoad initial action) st6 edge6
  have stack7 : s7.registers .stack = (frame initial).base := by
    rw [e7.registers]
    exact stack6
  have st7 : StoreGranted initial ((operation 7).writeAddress s7.registers) := by
    change StoreGranted initial (some (s7.registers .stack + 48#64))
    rw [stack7]
    exact frameStoreGrant entry (offset := 48) (by decide) (by decide)
  have edge7 : nextPC base 7 s7.registers = sitePC base 8 := by
    change base + 14#64 + 2#64 = base + 16#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s8, e8⟩ :=
    linear entry 7 8 e7.reached (by decide) rfl (by decide) (noLoad initial action) st7 edge7
  have edge8 : nextPC base 8 s8.registers = sitePC base 9 := by
    change base + 16#64 + 2#64 = base + 18#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s9, e9⟩ :=
    linear entry 8 9 e8.reached (by decide) rfl (by decide) (noLoad initial action) (noStore initial) edge8
  have edge9 : nextPC base 9 s9.registers = sitePC base 10 := by
    change base + 18#64 + 2#64 = base + 20#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s10, e10⟩ :=
    linear entry 9 10 e9.reached (by decide) rfl (by decide) (noLoad initial action) (noStore initial) edge9
  have incomingAction : s9.registers .a1 = rf .a1 := by
    rw [e9.registers, e8.registers, e7.registers, e6.registers,
      e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
    rfl
  have act10 : s10.registers .s2 = actionAddress initial := by
    rw [e10.registers]
    exact incomingAction.trans actionInitial
  have edge10 : nextPC base 10 s10.registers = sitePC base 11 := by
    change base + 20#64 + 2#64 = base + 22#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s11, e11⟩ :=
    linear entry 10 11 e10.reached (by decide) rfl (by decide) (noLoad initial action) (noStore initial) edge10
  have incomingEvent : s10.registers .a2 = rf .a2 := by
    rw [e10.registers, e9.registers, e8.registers, e7.registers, e6.registers,
      e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
    rfl
  have event11 : s11.registers .s3 = eventAddress initial := by
    rw [e11.registers]
    exact incomingEvent.trans eventInitial
  have act11 : s11.registers .s2 = actionAddress initial := by
    rw [e11.registers]
    exact act10
  have edge11 : nextPC base 11 s11.registers = sitePC base 12 := by
    change base + 22#64 + 2#64 = base + 24#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s12, e12⟩ :=
    linear entry 11 12 e11.reached (by decide) rfl (by decide) (noLoad initial action) (noStore initial) edge11
  have event12 : s12.registers .s3 = eventAddress initial := by
    rw [e12.registers]
    exact event11
  have act12 : s12.registers .s2 = actionAddress initial := by
    rw [e12.registers]
    exact act11
  have st12 : StoreGranted initial ((operation 12).writeAddress s12.registers) := by
    change StoreGranted initial (some (s12.registers .s3 + 0#64))
    rw [event12]
    exact eventStoreGrant entry (offset := 0) (by decide) (by decide)
  have edge12 : nextPC base 12 s12.registers = sitePC base 13 := by
    change base + 24#64 + 4#64 = base + 28#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s13, e13⟩ :=
    linear entry 12 13 e12.reached (by decide) rfl (by decide) (noLoad initial action) st12 edge12
  have event13 : s13.registers .s3 = eventAddress initial := by
    rw [e13.registers]
    exact event12
  have act13 : s13.registers .s2 = actionAddress initial := by
    rw [e13.registers]
    exact act12
  have edge13 : nextPC base 13 s13.registers = sitePC base 14 := by
    change base + 28#64 + 2#64 = base + 30#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s14, e14⟩ :=
    linear entry 13 14 e13.reached (by decide) rfl (by decide) (noLoad initial action) (noStore initial) edge13
  have event14 : s14.registers .s3 = eventAddress initial := by
    rw [e14.registers]
    exact event13
  have act14 : s14.registers .s2 = actionAddress initial := by
    rw [e14.registers]
    exact act13
  have st14 : StoreGranted initial ((operation 14).writeAddress s14.registers) := by
    change StoreGranted initial (some (s14.registers .s3 + 8#64))
    rw [event14]
    exact eventStoreGrant entry (offset := 8) (by decide) (by decide)
  have edge14 : nextPC base 14 s14.registers = sitePC base 15 := by
    change base + 30#64 + 4#64 = base + 34#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s15, e15⟩ :=
    linear entry 14 15 e14.reached (by decide) rfl (by decide) (noLoad initial action) st14 edge14
  have act15 : s15.registers .s2 = actionAddress initial := by
    rw [e15.registers]
    exact act14
  have event15 : s15.registers .s3 = eventAddress initial := by
    rw [e15.registers]
    exact event14
  have st15 : StoreGranted initial ((operation 15).writeAddress s15.registers) := by
    change StoreGranted initial (some (s15.registers .s3 + 16#64))
    rw [event15]
    exact eventStoreGrant entry (offset := 16) (by decide) (by decide)
  have edge15 : nextPC base 15 s15.registers = sitePC base 16 := by
    change base + 34#64 + 4#64 = base + 38#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s16, e16⟩ :=
    linear entry 15 16 e15.reached (by decide) rfl (by decide) (noLoad initial action) st15 edge15
  have act16 : s16.registers .s2 = actionAddress initial := by
    rw [e16.registers]
    exact act15
  have edge16 : nextPC base 16 s16.registers = sitePC base 17 := by
    change base + 38#64 + 2#64 = base + 40#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s17, e17⟩ :=
    linear entry 16 17 e16.reached (by decide) rfl (by decide) (noLoad initial action) (noStore initial) edge16
  have act17 : s17.registers .s2 = actionAddress initial := by
    rw [e17.registers]
    exact act16
  have ld17 : LoadGranted initial action ((operation 17).readAddress s17.registers) := by
    change LoadGranted initial action (some (s17.registers .s2 + 8#64))
    rw [act17]
    have origin : (actionStorage initial action).base = actionAddress initial := by cases action <;> rfl
    rw [← origin]
    refine readWordGrant entry (region := actionStorage initial action) (by simp)
      (entry.loanAlignment _ (by simp)) (offset := 8) (by decide) ?_
    cases action <;> simp [actionStorage] <;> omega
  have edge17 : nextPC base 17 s17.registers = sitePC base 18 := by
    change base + 40#64 + 4#64 = base + 44#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s18, e18⟩ :=
    linear entry 17 18 e17.reached (by decide) rfl (by decide) ld17 (noStore initial) edge17
  have edge18 : nextPC base 18 s18.registers = sitePC base 19 := by
    change base + 44#64 + 2#64 = base + 46#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s19, e19⟩ :=
    linear entry 18 19 e18.reached (by decide) rfl (by decide) (noLoad initial action) (noStore initial) edge18
  have written1 : s2.machine.mem =
      (writeRAM s1.machine (place.backing ((frame initial).base + 0#64)) 8 (rf .ra)).mem := by
    have memory := e2.memory
    change s2.machine.mem = (writeRAM s1.machine
      (place.backing (s1.registers .stack + 0#64)) 8 (s1.registers .ra)).mem at memory
    rw [stack1] at memory
    have source : s1.registers .ra = rf .ra := by
      rw [e1.registers]
      rfl
    exact source ▸ memory
  have grant1 := frameStoreGrant entry
    (offset := 0) (by decide) (by decide)
  have bytes1 := writeWord entry grant1 written1
  have written2 : s3.machine.mem =
      (writeRAM s2.machine (place.backing ((frame initial).base + 8#64)) 8 (rf .s1)).mem := by
    have memory := e3.memory
    change s3.machine.mem = (writeRAM s2.machine
      (place.backing (s2.registers .stack + 8#64)) 8 (s2.registers .s1)).mem at memory
    rw [stack2] at memory
    have source : s2.registers .s1 = rf .s1 := by
      rw [e2.registers, e1.registers]
      rfl
    exact source ▸ memory
  have grant2 := frameStoreGrant entry
    (offset := 8) (by decide) (by decide)
  have bytes2 := writeWord entry grant2 written2
  have written3 : s4.machine.mem =
      (writeRAM s3.machine (place.backing ((frame initial).base + 16#64)) 8 (rf .s2)).mem := by
    have memory := e4.memory
    change s4.machine.mem = (writeRAM s3.machine
      (place.backing (s3.registers .stack + 16#64)) 8 (s3.registers .s2)).mem at memory
    rw [stack3] at memory
    have source : s3.registers .s2 = rf .s2 := by
      rw [e3.registers, e2.registers, e1.registers]
      rfl
    exact source ▸ memory
  have grant3 := frameStoreGrant entry
    (offset := 16) (by decide) (by decide)
  have bytes3 := writeWord entry grant3 written3
  have written4 : s5.machine.mem =
      (writeRAM s4.machine (place.backing ((frame initial).base + 24#64)) 8 (rf .s3)).mem := by
    have memory := e5.memory
    change s5.machine.mem = (writeRAM s4.machine
      (place.backing (s4.registers .stack + 24#64)) 8 (s4.registers .s3)).mem at memory
    rw [stack4] at memory
    have source : s4.registers .s3 = rf .s3 := by
      rw [e4.registers, e3.registers, e2.registers, e1.registers]
      rfl
    exact source ▸ memory
  have grant4 := frameStoreGrant entry
    (offset := 24) (by decide) (by decide)
  have bytes4 := writeWord entry grant4 written4
  have written5 : s6.machine.mem =
      (writeRAM s5.machine (place.backing ((frame initial).base + 32#64)) 8 (rf .s4)).mem := by
    have memory := e6.memory
    change s6.machine.mem = (writeRAM s5.machine
      (place.backing (s5.registers .stack + 32#64)) 8 (s5.registers .s4)).mem at memory
    rw [stack5] at memory
    have source : s5.registers .s4 = rf .s4 := by
      rw [e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
      rfl
    exact source ▸ memory
  have grant5 := frameStoreGrant entry
    (offset := 32) (by decide) (by decide)
  have bytes5 := writeWord entry grant5 written5
  have written6 : s7.machine.mem =
      (writeRAM s6.machine (place.backing ((frame initial).base + 40#64)) 8 (rf .s5)).mem := by
    have memory := e7.memory
    change s7.machine.mem = (writeRAM s6.machine
      (place.backing (s6.registers .stack + 40#64)) 8 (s6.registers .s5)).mem at memory
    rw [stack6] at memory
    have source : s6.registers .s5 = rf .s5 := by
      rw [e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
      rfl
    exact source ▸ memory
  have grant6 := frameStoreGrant entry
    (offset := 40) (by decide) (by decide)
  have bytes6 := writeWord entry grant6 written6
  have written7 : s8.machine.mem =
      (writeRAM s7.machine (place.backing ((frame initial).base + 48#64)) 8 (rf .s6)).mem := by
    have memory := e8.memory
    change s8.machine.mem = (writeRAM s7.machine
      (place.backing (s7.registers .stack + 48#64)) 8 (s7.registers .s6)).mem at memory
    rw [stack7] at memory
    have source : s7.registers .s6 = rf .s6 := by
      rw [e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
      rfl
    exact source ▸ memory
  have grant7 := frameStoreGrant entry
    (offset := 48) (by decide) (by decide)
  have bytes7 := writeWord entry grant7 written7
  have written12 : s13.machine.mem =
      (writeRAM s12.machine (place.backing (eventAddress initial + 0#64)) 8 (24#64)).mem := by
    have memory := e13.memory
    change s13.machine.mem = (writeRAM s12.machine
      (place.backing (s12.registers .s3 + 0#64)) 8 (s12.registers .t0)).mem at memory
    rw [event12] at memory
    have source : s12.registers .t0 = 24#64 := by
      rw [e12.registers, e11.registers, e10.registers, e9.registers, e8.registers, e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
      change rf .zero + 24#64 = 24#64
      rw [zero]
      rfl
    exact source ▸ memory
  have grant12 := eventStoreGrant entry
    (offset := 0) (by decide) (by decide)
  have bytes12 := writeWord entry grant12 written12
  have written14 : s15.machine.mem =
      (writeRAM s14.machine (place.backing (eventAddress initial + 8#64)) 8 (7#64)).mem := by
    have memory := e15.memory
    change s15.machine.mem = (writeRAM s14.machine
      (place.backing (s14.registers .s3 + 8#64)) 8 (s14.registers .t0)).mem at memory
    rw [event14] at memory
    have source : s14.registers .t0 = 7#64 := by
      rw [e14.registers, e13.registers, e12.registers, e11.registers, e10.registers, e9.registers, e8.registers, e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
      change rf .zero + 7#64 = 7#64
      rw [zero]
      rfl
    exact source ▸ memory
  have grant14 := eventStoreGrant entry
    (offset := 8) (by decide) (by decide)
  have bytes14 := writeWord entry grant14 written14
  have written15 : s16.machine.mem =
      (writeRAM s15.machine (place.backing (eventAddress initial + 16#64)) 8 (0#64)).mem := by
    have memory := e16.memory
    change s16.machine.mem = (writeRAM s15.machine
      (place.backing (s15.registers .s3 + 16#64)) 8 (s15.registers .zero)).mem at memory
    rw [event15] at memory
    have source : s15.registers .zero = 0#64 := by
      rw [e15.registers, e14.registers, e13.registers, e12.registers, e11.registers, e10.registers, e9.registers, e8.registers, e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
      change rf .zero = 0#64
      rw [zero]
    exact source ▸ memory
  have grant15 := eventStoreGrant entry
    (offset := 16) (by decide) (by decide)
  have bytes15 := writeWord entry grant15 written15
  have word1At3 := WordAt.otherWrite entry grant2 bytes1
    (grant1 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written2
  have word1At4 := WordAt.otherWrite entry grant3 word1At3
    (grant1 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written3
  have word1At5 := WordAt.otherWrite entry grant4 word1At4
    (grant1 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written4
  have word1At6 := WordAt.otherWrite entry grant5 word1At5
    (grant1 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written5
  have word1At7 := WordAt.otherWrite entry grant6 word1At6
    (grant1 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written6
  have word1At8 := WordAt.otherWrite entry grant7 word1At7
    (grant1 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written7
  have word1At9 := word1At8.sameMemory e9.memory
  have word1At10 := word1At9.sameMemory e10.memory
  have word1At11 := word1At10.sameMemory e11.memory
  have word1At12 := word1At11.sameMemory e12.memory
  have word1At13 := WordAt.otherWrite entry grant12 word1At12
    (grant1 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written12
  have word1At14 := word1At13.sameMemory e14.memory
  have word1At15 := WordAt.otherWrite entry grant14 word1At14
    (grant1 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written14
  have word1At16 := WordAt.otherWrite entry grant15 word1At15
    (grant1 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written15
  have word1At17 := word1At16.sameMemory e17.memory
  have word1At18 := word1At17.sameMemory e18.memory
  have word1At19 := word1At18.sameMemory e19.memory
  have final1 := word1At19
  have word2At4 := WordAt.otherWrite entry grant3 bytes2
    (grant2 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written3
  have word2At5 := WordAt.otherWrite entry grant4 word2At4
    (grant2 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written4
  have word2At6 := WordAt.otherWrite entry grant5 word2At5
    (grant2 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written5
  have word2At7 := WordAt.otherWrite entry grant6 word2At6
    (grant2 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written6
  have word2At8 := WordAt.otherWrite entry grant7 word2At7
    (grant2 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written7
  have word2At9 := word2At8.sameMemory e9.memory
  have word2At10 := word2At9.sameMemory e10.memory
  have word2At11 := word2At10.sameMemory e11.memory
  have word2At12 := word2At11.sameMemory e12.memory
  have word2At13 := WordAt.otherWrite entry grant12 word2At12
    (grant2 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written12
  have word2At14 := word2At13.sameMemory e14.memory
  have word2At15 := WordAt.otherWrite entry grant14 word2At14
    (grant2 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written14
  have word2At16 := WordAt.otherWrite entry grant15 word2At15
    (grant2 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written15
  have word2At17 := word2At16.sameMemory e17.memory
  have word2At18 := word2At17.sameMemory e18.memory
  have word2At19 := word2At18.sameMemory e19.memory
  have final2 := word2At19
  have word3At5 := WordAt.otherWrite entry grant4 bytes3
    (grant3 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written4
  have word3At6 := WordAt.otherWrite entry grant5 word3At5
    (grant3 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written5
  have word3At7 := WordAt.otherWrite entry grant6 word3At6
    (grant3 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written6
  have word3At8 := WordAt.otherWrite entry grant7 word3At7
    (grant3 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written7
  have word3At9 := word3At8.sameMemory e9.memory
  have word3At10 := word3At9.sameMemory e10.memory
  have word3At11 := word3At10.sameMemory e11.memory
  have word3At12 := word3At11.sameMemory e12.memory
  have word3At13 := WordAt.otherWrite entry grant12 word3At12
    (grant3 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written12
  have word3At14 := word3At13.sameMemory e14.memory
  have word3At15 := WordAt.otherWrite entry grant14 word3At14
    (grant3 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written14
  have word3At16 := WordAt.otherWrite entry grant15 word3At15
    (grant3 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written15
  have word3At17 := word3At16.sameMemory e17.memory
  have word3At18 := word3At17.sameMemory e18.memory
  have word3At19 := word3At18.sameMemory e19.memory
  have final3 := word3At19
  have word4At6 := WordAt.otherWrite entry grant5 bytes4
    (grant4 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written5
  have word4At7 := WordAt.otherWrite entry grant6 word4At6
    (grant4 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written6
  have word4At8 := WordAt.otherWrite entry grant7 word4At7
    (grant4 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written7
  have word4At9 := word4At8.sameMemory e9.memory
  have word4At10 := word4At9.sameMemory e10.memory
  have word4At11 := word4At10.sameMemory e11.memory
  have word4At12 := word4At11.sameMemory e12.memory
  have word4At13 := WordAt.otherWrite entry grant12 word4At12
    (grant4 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written12
  have word4At14 := word4At13.sameMemory e14.memory
  have word4At15 := WordAt.otherWrite entry grant14 word4At14
    (grant4 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written14
  have word4At16 := WordAt.otherWrite entry grant15 word4At15
    (grant4 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written15
  have word4At17 := word4At16.sameMemory e17.memory
  have word4At18 := word4At17.sameMemory e18.memory
  have word4At19 := word4At18.sameMemory e19.memory
  have final4 := word4At19
  have word5At7 := WordAt.otherWrite entry grant6 bytes5
    (grant5 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written6
  have word5At8 := WordAt.otherWrite entry grant7 word5At7
    (grant5 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written7
  have word5At9 := word5At8.sameMemory e9.memory
  have word5At10 := word5At9.sameMemory e10.memory
  have word5At11 := word5At10.sameMemory e11.memory
  have word5At12 := word5At11.sameMemory e12.memory
  have word5At13 := WordAt.otherWrite entry grant12 word5At12
    (grant5 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written12
  have word5At14 := word5At13.sameMemory e14.memory
  have word5At15 := WordAt.otherWrite entry grant14 word5At14
    (grant5 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written14
  have word5At16 := WordAt.otherWrite entry grant15 word5At15
    (grant5 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written15
  have word5At17 := word5At16.sameMemory e17.memory
  have word5At18 := word5At17.sameMemory e18.memory
  have word5At19 := word5At18.sameMemory e19.memory
  have final5 := word5At19
  have word6At8 := WordAt.otherWrite entry grant7 bytes6
    (grant6 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written7
  have word6At9 := word6At8.sameMemory e9.memory
  have word6At10 := word6At9.sameMemory e10.memory
  have word6At11 := word6At10.sameMemory e11.memory
  have word6At12 := word6At11.sameMemory e12.memory
  have word6At13 := WordAt.otherWrite entry grant12 word6At12
    (grant6 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written12
  have word6At14 := word6At13.sameMemory e14.memory
  have word6At15 := WordAt.otherWrite entry grant14 word6At14
    (grant6 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written14
  have word6At16 := WordAt.otherWrite entry grant15 word6At15
    (grant6 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written15
  have word6At17 := word6At16.sameMemory e17.memory
  have word6At18 := word6At17.sameMemory e18.memory
  have word6At19 := word6At18.sameMemory e19.memory
  have final6 := word6At19
  have word7At9 := bytes7.sameMemory e9.memory
  have word7At10 := word7At9.sameMemory e10.memory
  have word7At11 := word7At10.sameMemory e11.memory
  have word7At12 := word7At11.sameMemory e12.memory
  have word7At13 := WordAt.otherWrite entry grant12 word7At12
    (grant7 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written12
  have word7At14 := word7At13.sameMemory e14.memory
  have word7At15 := WordAt.otherWrite entry grant14 word7At14
    (grant7 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written14
  have word7At16 := WordAt.otherWrite entry grant15 word7At15
    (grant7 _ rfl).2 (frameEventApart entry (by decide) (by decide)) written15
  have word7At17 := word7At16.sameMemory e17.memory
  have word7At18 := word7At17.sameMemory e18.memory
  have word7At19 := word7At18.sameMemory e19.memory
  have final7 := word7At19
  have word12At14 := bytes12.sameMemory e14.memory
  have word12At15 := WordAt.otherWrite entry grant14 word12At14
    (grant12 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written14
  have word12At16 := WordAt.otherWrite entry grant15 word12At15
    (grant12 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written15
  have word12At17 := word12At16.sameMemory e17.memory
  have word12At18 := word12At17.sameMemory e18.memory
  have word12At19 := word12At18.sameMemory e19.memory
  have final12 := word12At19
  have word14At16 := WordAt.otherWrite entry grant15 bytes14
    (grant14 _ rfl).2 (wordOffsetApart _ (by decide) (by decide) (by decide)) written15
  have word14At17 := word14At16.sameMemory e17.memory
  have word14At18 := word14At17.sameMemory e18.memory
  have word14At19 := word14At18.sameMemory e19.memory
  have final14 := word14At19
  have word15At17 := bytes15.sameMemory e17.memory
  have word15At18 := word15At17.sameMemory e18.memory
  have word15At19 := word15At18.sameMemory e19.memory
  have final15 := word15At19
  have loadedKind : WordAt place s17.machine (actionAddress initial + 8#64) (kindWord action) := by
    have origin : (actionStorage initial action).base = actionAddress initial := by cases action <;> rfl
    have available : 8 + 8 ≤ (actionStorage initial action).size := by
      cases action <;> simp [actionStorage] <;> omega
    have old : WordAt place initial (actionAddress initial + 8#64) (kindWord action) := by
      cases action with
      | other kind => exact entry.actionEncoding
      | send endpoint payload => exact entry.actionEncoding.1
    have span : Span (actionStorage initial action) (actionAddress initial + 8#64) 8 := by
      rw [← origin]
      exact wordSpan (entry.valid _ (by simp [immutable])) available
    exact old.immutable entry (by simp [immutable]) e17.reached.frame span
  refine ⟨s19, e19.reached, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, final14, final15, ?_, ?_, ?_⟩
  · rw [e19.registers, e18.registers, e17.registers, e16.registers, e15.registers, e14.registers, e13.registers, e12.registers, e11.registers, e10.registers, e9.registers, e8.registers, e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
    exact initialFrame entry rf known
  · rw [e19.registers, e18.registers, e17.registers, e16.registers, e15.registers, e14.registers, e13.registers, e12.registers, e11.registers, e10.registers, e9.registers, e8.registers, e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
    exact contextInitial
  · rw [e19.registers, e18.registers]
    exact act17
  · rw [e19.registers, e18.registers, e17.registers, e16.registers]
    exact event15
  · rw [e19.registers, e18.registers]
    change WordAt place s17.machine (s17.registers .s2 + 8#64) (kindWord action)
    rw [act17]
    exact loadedKind
  · rw [e19.registers, e18.registers, e17.registers, e16.registers, e15.registers, e14.registers, e13.registers, e12.registers, e11.registers, e10.registers, e9.registers, e8.registers, e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
    change rf .zero + 1#64 = 1#64
    rw [zero]
    rfl
  · rw [e19.registers, e18.registers, e17.registers, e16.registers, e15.registers, e14.registers, e13.registers, e12.registers, e11.registers, e10.registers, e9.registers, e8.registers, e7.registers, e6.registers, e5.registers, e4.registers, e3.registers, e2.registers, e1.registers]
    change rf .zero + 22#64 = 22#64
    rw [zero]
    rfl
  · exact (Option.some.inj (e19.reached.regs .zero)).symm
  · intro i
    have slots : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
        i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
    rcases i with ⟨i, fits⟩
    dsimp only at slots
    rcases slots with same | same | same | same | same | same | same <;> subst i
    · exact final1
    · exact final2
    · exact final3
    · exact final4
    · exact final5
    · exact final6
    · exact final7
  · simpa only [BitVec.add_zero] using final12
  · have trace1 := e1.plannedTrace r0 (by decide) rfl rfl
    have trace2 := e2.plannedTrace e1.reached (by decide) rfl (by change some (s1.registers .stack + 0#64) = some ((frame initial).base + 0#64); rw [stack1])
    have trace3 := e3.plannedTrace e2.reached (by decide) rfl (by change some (s2.registers .stack + 8#64) = some ((frame initial).base + 8#64); rw [stack2])
    have trace4 := e4.plannedTrace e3.reached (by decide) rfl (by change some (s3.registers .stack + 16#64) = some ((frame initial).base + 16#64); rw [stack3])
    have trace5 := e5.plannedTrace e4.reached (by decide) rfl (by change some (s4.registers .stack + 24#64) = some ((frame initial).base + 24#64); rw [stack4])
    have trace6 := e6.plannedTrace e5.reached (by decide) rfl (by change some (s5.registers .stack + 32#64) = some ((frame initial).base + 32#64); rw [stack5])
    have trace7 := e7.plannedTrace e6.reached (by decide) rfl (by change some (s6.registers .stack + 40#64) = some ((frame initial).base + 40#64); rw [stack6])
    have trace8 := e8.plannedTrace e7.reached (by decide) rfl (by change some (s7.registers .stack + 48#64) = some ((frame initial).base + 48#64); rw [stack7])
    have trace9 := e9.plannedTrace e8.reached (by decide) rfl rfl
    have trace10 := e10.plannedTrace e9.reached (by decide) rfl rfl
    have trace11 := e11.plannedTrace e10.reached (by decide) rfl rfl
    have trace12 := e12.plannedTrace e11.reached (by decide) rfl rfl
    have trace13 := e13.plannedTrace e12.reached (by decide) rfl (by change some (s12.registers .s3 + 0#64) = some (eventAddress initial + 0#64); rw [event12])
    have trace14 := e14.plannedTrace e13.reached (by decide) rfl rfl
    have trace15 := e15.plannedTrace e14.reached (by decide) rfl (by change some (s14.registers .s3 + 8#64) = some (eventAddress initial + 8#64); rw [event14])
    have trace16 := e16.plannedTrace e15.reached (by decide) rfl (by change some (s15.registers .s3 + 16#64) = some (eventAddress initial + 16#64); rw [event15])
    have trace17 := e17.plannedTrace e16.reached (by decide) rfl rfl
    have trace18 := e18.plannedTrace e17.reached (by decide) (by change some (s17.registers .s2 + 8#64) = some (actionAddress initial + 8#64); rw [act17]) rfl
    have trace19 := e19.plannedTrace e18.reached (by decide) rfl rfl
    rw [trace19, trace18, trace17, trace16, trace15, trace14, trace13, trace12, trace11, trace10, trace9, trace8, trace7, trace6, trace5, trace4, trace3, trace2, trace1]
    simp only [s0, begin, nativePlan, List.map_cons, List.map_nil, List.append_assoc, List.nil_append, List.cons_append, List.append_nil]
  · rw [e19.trace, e18.trace, e17.trace, e16.trace, e15.trace, e14.trace, e13.trace, e12.trace, e11.trace, e10.trace, e9.trace, e8.trace, e7.trace, e6.trace, e5.trace, e4.trace, e3.trace, e2.trace, e1.trace]
    simp [s0, begin]
  · rw [e19.effects, e18.effects, e17.effects, e16.effects, e15.effects, e14.effects, e13.effects, e12.effects, e11.effects, e10.effects, e9.effects, e8.effects, e7.effects, e6.effects, e5.effects, e4.effects, e3.effects, e2.effects, e1.effects]
    rfl

end Discv5.ShellSend.RISCV64.Linux
