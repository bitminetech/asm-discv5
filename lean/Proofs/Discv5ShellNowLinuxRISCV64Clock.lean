import Proofs.Discv5ShellNowLinuxRISCV64Steps

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)

private theorem clockWrites_outside (place : Placement) (buffer : Address)
    (writes : List (Fin 16 × BitVec 8)) (mem : Std.ExtHashMap Nat (BitVec 8)) (a : Address)
    (away : ∀ i : Fin 16, place.backing (buffer + BitVec.ofNat 64 i.val) ≠ a) :
    (clockWrites place buffer writes mem)[a.toNat]? = mem[a.toNat]? := by
  induction writes generalizing mem with
  | nil => rfl
  | cons item tail ih =>
    obtain ⟨i, b⟩ := item
    unfold clockWrites
    rw [List.foldl_cons]
    change (clockWrites place buffer tail _)[a.toNat]? = mem[a.toNat]?
    rw [ih]
    have apart : (place.backing (buffer + BitVec.ofNat 64 i.val)).toNat ≠ a.toNat :=
      fun eq => away i (BitVec.eq_of_toNat_eq eq)
    simp [Std.ExtHashMap.getElem?_insert, apart]

theorem completeClock_frame {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (c : ClockCompletion) (resume a : Address) (outside : ¬Owned place (sp initial) a) :
    (completeClock place (timespec (sp initial)).base resume c s).mem[a.toNat]? = s.mem[a.toNat]? := by
  apply clockWrites_outside
  intro i eq
  exact outside ⟨_, offset_in_region entry.stackExtent i.isLt, eq⟩

theorem completeClock_kept (place : Placement) (buffer resume : Address) (c : ClockCompletion) (s : Machine) :
    Kept s (completeClock place buffer resume c s) := by
  let updated := {s with mem := clockWrites place buffer c.bytes s.mem}
  have same : Kept s updated := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  exact ((same.trans (put_keeps updated .x10 c.reply.status rfl)).trans
    (put_keeps _ .nextPC resume rfl)).trans (put_keeps _ .PC resume rfl)

theorem completeClock_stable {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (c : ClockCompletion) (resume : Address) :
    Stable place (pc initial) s (completeClock place (timespec (sp initial)).base resume c s) := by
  refine ⟨completeClock_kept .., ?_, ?_⟩
  · intro a metadata
    apply completeClock_frame entry
    rintro ⟨v, hv, eq⟩
    exact metadata (eq ▸ entry.ram.ordinaryStack v hv)
  · intro v pin
    apply completeClock_frame entry
    rintro ⟨addr, ha, eq⟩
    exact entry.ram.separate addr v ha pin eq

theorem completeClock_agrees {place : Placement} {c : ClockCompletion} {s : Machine} {rf : Registers}
    (known : agrees s rf) (buffer resume : Address) :
    agrees (completeClock place buffer resume c s) (setReg rf .a0 c.reply.status) := by
  let updated := {s with mem := clockWrites place buffer c.bytes s.mem}
  exact putPC_agrees (putNext_agrees (agrees_write (show agrees updated rf from known) .a0 _) _) _

theorem clock_at {place : Placement} {c : ClockCompletion} {initial s : Machine} {rf : Registers}
    (entry : Entry place initial) (atSite : Cursor place initial 4 rf s)
    (number : rf .a7 = 113#64) (clockId : rf .a0 = 1#64)
    (buffer : rf .a1 = (timespec (sp initial)).base) :
    let resume := sitePC (pc initial) 5
    let ready := put s .nextPC (straight (pc initial) 4)
    let t := completeClock place (timespec (sp initial)).base resume c ready
    Cursor place initial 5 (setReg rf .a0 c.reply.status) t ∧
    Replay place c (pc initial) (sp initial) (link initial) s
      [clockObservation (pc initial) ⟨113, 1, (timespec (sp initial)).base⟩ c] t := by
  intro resume ready t
  have native := live_fetch entry.ram atSite.stable entry.image entry.codeExtent entry.codeAlignment 4 atSite.atPC
  have user : s.regs.get? .cur_privilege = some .User :=
    (atSite.stable.1.registers .cur_privilege rfl).trans entry.ram.user
  have atTrap := prepare_clock_trap s _ user atSite.atPC
  have issuedNumber : s.regs.get? .x17 = some 113#64 := number ▸ atSite.known .a7
  have issuedClock : s.regs.get? .x10 = some 1#64 := clockId ▸ atSite.known .a0
  have issuedBuffer : s.regs.get? .x11 = some (timespec (sp initial)).base := buffer ▸ atSite.known .a1
  refine ⟨⟨?_, completeClock_agrees (putNext_agrees atSite.known _) _ _, read_put _ _ _⟩, ?_⟩
  · exact (atSite.stable.trans (put_stable s _ _ rfl)).trans (completeClock_stable entry c resume)
  · exact .clock atSite.atPC (atSite.inside entry) native.1 native.2 atTrap
      issuedNumber issuedClock issuedBuffer (.done _)

end Discv5.ShellNow.LinuxRISCV64
