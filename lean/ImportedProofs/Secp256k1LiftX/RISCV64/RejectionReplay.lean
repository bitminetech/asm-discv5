import ImportedProofs.Secp256k1LiftX.RISCV64.FrameGrants

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
open Crypto.P256.PointLoad.RISCV64 (modulusWordsAt)
open Crypto.Kzg.FrFromDigest (digestWords)

structure FramePermissions (s : CPU) : Prop where
  writes : ∀ slot ∈ frameSlots, (Access.write
    (s.reg 2 - 304#64 + BitVec.ofNat 64 (192 + 8 * slot.index)) .double).permitted s.mem = true
  reads : ∀ slot ∈ frameSlots, (Access.read
    (s.reg 2 - 304#64 + BitVec.ofNat 64 (192 + 8 * slot.index)) .double).permitted s.mem = true
  tag : (Access.read (s.reg 11) .byte).permitted s.mem = true

def frameTrace (s : CPU) : List (List Access) :=
  observations enterCode s ++ observations setup (run enterCode s) ++ observations tagCode (started s)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
theorem frame_replay (s : CPU) (code : Grants s.pc s) (access : FramePermissions s) :
    Replay (images s.pc) s (frameTrace s) (tagged s) := by
  let entered := run enterCode s
  have saved := enter_effect s
  have args := setup_effect entered
  have p0 : s.pc = s.pc + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have phase1 := code.replay (frame_sites_checked s.pc).1 p0 (enter_grants s access.writes)
  have openPC : entered.pc = s.pc + BitVec.ofNat 64 28 := saved.pc
  have phase2 := (code.after phase1).replay (frame_sites_checked s.pc).2.1 openPC (setup_grants entered)
  have phase12 := phase1.append phase2
  have tagPC : (started s).pc = s.pc + BitVec.ofNat 64 42 := by
    change (run setup entered).pc = _
    rw [args.pc, openPC, BitVec.add_assoc]
    rfl
  have input : (started s).reg 18 = s.reg 11 := args.input.trans (saved.registers 11 (by decide))
  have readable : (Access.read ((started s).reg 18) .byte).permitted (started s).mem = true := by
    rw [input]
    exact phase12.keeps_access _ access.tag
  have phase3 := (code.after phase12).replay (tag_site_checked s.pc) tagPC (tag_grants _ readable)
  exact phase12.append phase3

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
theorem malformed_tag_replay (s : CPU) (code : Grants s.pc s) (access : FramePermissions s)
    (separate : 104 ≤ (s.reg 11 - savedBase s).toNat) (even : (s.reg 1).toNat % 2 = 0)
    (invalid : ¬ recognizedTag (s.mem.read8 (s.reg 11))) :
    Replay (images s.pc) s (frameTrace s ++ observations leaveCode (tagged s)) (run leaveCode (tagged s)) ∧
      Rejected s (run leaveCode (tagged s)) := by
  have first := frame_replay s code access
  have outcome := tag_effect s separate
  obtain ⟨exitPC, result⟩ := invalid_tag s separate even invalid
  have reads (slot) (present : slot ∈ frameSlots) :
      (Access.read ((tagged s).reg 2 + BitVec.ofNat 64 (192 + 8 * slot.index)) .double).permitted
        (tagged s).mem = true := by
    rw [outcome.stack]
    exact first.keeps_access _ (access.reads _ present)
  have last := (code.after first).replay (frame_sites_checked s.pc).2.2 exitPC (leave_grants _ reads)
  exact ⟨first.append last, result⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
theorem out_of_range_replay (s : CPU) (code : Grants s.pc s) (access : FramePermissions s)
    (coordinate : DataGrants coordinateCode (tagged s))
    (separate : 104 ≤ (s.reg 11 - savedBase s).toNat) (even : (s.reg 1).toNat % 2 = 0)
    (recognized : recognizedTag (s.mem.read8 (s.reg 11)))
    (range : ¬ (digestWords (tagged s).mem ((tagged s).reg 18 + 1#64)).value <
      (modulusWordsAt (tagged s)).value) :
    Replay (images s.pc) s ((frameTrace s ++ observations coordinateCode (tagged s)) ++
      observations leaveCode (checked s)) (run leaveCode (checked s)) ∧ Rejected s (run leaveCode (checked s)) := by
  have first := frame_replay s code access
  have outcome := tag_effect s separate
  have tagPC : (tagged s).pc = s.pc + BitVec.ofNat 64 0x38 := by rw [outcome.pc, if_pos recognized]
  have parsed := (code.after first).replay (coordinate_site_checked s.pc) tagPC coordinate
  have preExit := first.append parsed
  obtain ⟨exitPC, result⟩ := invalid_range s separate even recognized range
  obtain ⟨_, _, _, _, stack, _, _, _⟩ := coordinate_dispatch (tagged s)
  have reads (slot) (present : slot ∈ frameSlots) :
      (Access.read ((checked s).reg 2 + BitVec.ofNat 64 (192 + 8 * slot.index)) .double).permitted
        (checked s).mem = true := by
    rw [show (checked s).reg 2 = _ from stack.trans outcome.stack]
    exact preExit.keeps_access _ (access.reads _ present)
  have last := (code.after preExit).replay (frame_sites_checked s.pc).2.2 exitPC (leave_grants _ reads)
  exact ⟨preExit.append last, result⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
