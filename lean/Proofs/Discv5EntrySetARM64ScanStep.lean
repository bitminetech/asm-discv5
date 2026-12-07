import Proofs.Discv5EntrySetARM64Scalar

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

set_option maxRecDepth 6500
set_option maxHeartbeats 1250000

def scanIndex (s : State) : Nat := (s.readReg64 (.gpr 24)).toNat
def scanCount (s : State) : Nat := (s.readReg64 (.gpr 25)).toNat

theorem scan_bounds {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 14) :
    let compared := s.setPState (compareFlags (s.readReg64 (.gpr 24)) (s.readReg64 (.gpr 25)))
    Replay initial.pc (continuation initial) s [marked initial 14, marked initial 15]
      (compared.setPC (sitePC initial.pc (if scanCount s ≤ scanIndex s then 38 else 16))) := by
  let compared := (s.setPState (compareFlags (s.readReg64 (.gpr 24)) (s.readReg64 (.gpr 25)))).setPC
    (sitePC initial.pc 15)
  have first := compare_at (i := 14) (next := 15) entry loaded live pc 24 25 rfl
    (site_add _ _ _ _ (by decide))
  have branch := retire_branch (u := compared) entry loaded live 15 38 16 rfl .CS 92 rfl
    (site_add _ _ _ _ (by decide)) (site_add _ _ _ _ (by decide))
  have when : ConditionHolds .CS compared.pstate = decide (scanCount s ≤ scanIndex s) :=
    compare_carry _ _
  rw [when] at branch
  simpa only [decide_eq_true_eq] using first.append branch

def reachKey (base : Address) (s : State) : State :=
  let a := writeAt s 9 96 (sitePC base 17)
  let b := writeAt a 9 (s.readReg64 (.gpr 24) * 96) (sitePC base 18)
  let c := writeAt b 10 (s.readReg64 (.gpr 19) + 504) (sitePC base 19)
  let address := s.readReg64 (.gpr 19) + 504 + s.readReg64 (.gpr 24) * 96
  let d := writeAt c 10 address (sitePC base 20)
  let e := writeAt d 11 ((s.mem.read8 address).zeroExtend 64) (sitePC base 21)
  let f := writeAt e 12 (address + 8) (sitePC base 22)
  writeAt f 13 0 (sitePC base 23)

def slotPointer (s : State) : Address := s.readReg64 (.gpr 19) + 504 + s.readReg64 (.gpr 24) * 96

theorem reach_key {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 16)
    (granted : s.mem.canRead (slotPointer s) 1 = true) :
    Replay initial.pc (continuation initial) s
      (([16,17,18,19].map (marked initial)) ++
        [.caller ⟨sitePC initial.pc 20, some (slotPointer s, 1), none⟩, marked initial 21, marked initial 22])
      (reachKey initial.pc s) := by
  let base := initial.pc
  let a := writeAt s 9 96 (sitePC base 17)
  let b := writeAt a 9 (s.readReg64 (.gpr 24) * 96) (sitePC base 18)
  let c := writeAt b 10 (s.readReg64 (.gpr 19) + 504) (sitePC base 19)
  let d := writeAt c 10 (slotPointer s) (sitePC base 20)
  let e := writeAt d 11 ((s.mem.read8 (slotPointer s)).zeroExtend 64) (sitePC base 21)
  let f := writeAt e 12 (slotPointer s + 8) (sitePC base 22)
  have one := constant_at (i := 16) (next := 17) entry loaded live pc 9 96 (by decide) rfl
    (site_add _ _ _ _ (by decide))
  have two := multiply_at (s := a) (i := 17) (next := 18) entry loaded live rfl 9 24 9 rfl
    (site_add _ _ _ _ (by decide))
  have three := add_immediate_at (s := b) (i := 18) (next := 19) entry loaded live rfl 10 19 504 rfl
    (site_add _ _ _ _ (by decide))
  have four := add_register_at (s := c) (i := 19) (next := 20) entry loaded live rfl 10 10 9 rfl
    (site_add _ _ _ _ (by decide))
  have load : (program base).evalInst instructions[20]! d = e := by
    change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 10) 0)) d = _
    have address : d.readReg64 (.gpr 10) + 0 = slotPointer s := by
      change slotPointer s + 0#64 = slotPointer s
      exact BitVec.add_zero _
    have grant : d.mem.canRead (d.readReg64 (.gpr 10) + 0) 1 = true := by
      rw [address]
      exact granted
    rw [eval_byte_at d 11 10 0 grant, address]
    change (d.writeReg64 (.gpr 11) ((d.mem.read8 (slotPointer s)).zeroExtend 64)).setPC (d.pc + 4#64) = _
    have next : d.pc + 4#64 = sitePC base 21 := site_add _ 20 21 4 (by decide)
    rw [next]
    rfl
  have five := retire_body (current := d) entry 20 loaded live rfl load
  change Replay base (continuation initial) d
    [.caller ⟨sitePC base 20, some (slotPointer s + 0#64, 1), none⟩] e at five
  rw [BitVec.add_zero] at five
  have six := add_immediate_at (s := e) (i := 21) (next := 22) entry loaded live rfl 12 10 8 rfl
    (site_add _ _ _ _ (by decide))
  have seven := constant_at (s := f) (i := 22) (next := 23) entry loaded live rfl 13 0 (by decide) rfl
    (site_add _ _ _ _ (by decide))
  exact one.append (two.append (three.append (four.append (five.append (six.append seven)))))

theorem next_key_byte {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 32) :
    Replay initial.pc (continuation initial) s [marked initial 32, marked initial 33]
      (writeAt s 13 (s.readReg64 (.gpr 13) + 1) (sitePC initial.pc 23)) := by
  let u := writeAt s 13 (s.readReg64 (.gpr 13) + 1) (sitePC initial.pc 33)
  have inc := add_immediate_at (i := 32) (next := 33) entry loaded live pc 13 13 1 rfl
    (site_add _ _ _ _ (by decide))
  have jump := jump_at (s := u) (i := 33) (next := 23) entry loaded live rfl (-40) rfl
    (site_add _ _ _ _ (by decide))
  exact inc.append jump

theorem next_slot {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 36) :
    Replay initial.pc (continuation initial) s [marked initial 36, marked initial 37]
      (writeAt s 24 (s.readReg64 (.gpr 24) + 1) (sitePC initial.pc 14)) := by
  let u := writeAt s 24 (s.readReg64 (.gpr 24) + 1) (sitePC initial.pc 37)
  have inc := add_immediate_at (i := 36) (next := 37) entry loaded live pc 24 24 1 rfl
    (site_add _ _ _ _ (by decide))
  have jump := jump_at (s := u) (i := 37) (next := 14) entry loaded live rfl (-92) rfl
    (site_add _ _ _ _ (by decide))
  exact inc.append jump

end Discv5.EntrySet.ARM64
