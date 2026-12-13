import ImportedProofs.Secp256k1LiftX.RISCV64.EntryResources
import Proofs.P256ModPow.RISCVProductProgress

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.ModPow.RISCV64 (Readable Writable run read_limbs_of_agreement)
open Crypto.P256.PointLoad.RISCV64 (comparisonWords modulusWordsAt)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Kzg.FrFromDigest (digestWords decodeWord)
open AES128GHASH.RV64 (octets)

def coordinateInput (s : CPU) : Words := digestWords s.mem (s.reg 11 + 1#64)

def tagInput (s : CPU) : BitVec 8 := s.mem.read8 (s.reg 11)

def readyToEncode (s : CPU) : CPU := run WriteSite.input.code (checked s)

def startTrace (s : CPU) :=
  frameTrace s ++ observations coordinateCode (tagged s) ++ observations WriteSite.input.code (checked s)

private theorem stable_octets {old new : Arm64.Memory} (r : Region) (valid : r.Valid)
    (same : ∀ p, r.Contains p → new.cells p = old.cells p)
    (off n : Nat) (fits : off + n ≤ r.bytes) :
    octets new (r.base + BitVec.ofNat 64 off) n = octets old (r.base + BitVec.ofNat 64 off) n := by
  unfold octets
  apply List.map_congr_left
  intro i hi
  have bounded := List.mem_range.mp hi
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Arm64.Memory.read8
  rw [same _ (caller_region_contains_offset r valid _ (by omega))]

theorem EntryResources.frame_cells {s : CPU} (c : EntryResources s) (p : Addr)
    (outside : ¬(stackAt s).Contains p) : (tagged s).mem.cells p = s.mem.cells p := by
  rw [(tag_effect s c.input_not_saved).memory]
  exact (enter_effect s).outside p (c.outside_save p outside)

theorem EntryResources.tagged_x {s : CPU} (c : EntryResources s) :
    digestWords (tagged s).mem ((tagged s).reg 18 + 1#64) = coordinateInput s := by
  rw [(tag_effect s c.input_not_saved).input]
  have oct (off n : Nat) (fits : off + n ≤ 33) :
      octets (tagged s).mem ((inputAt s).base + BitVec.ofNat 64 off) n =
        octets s.mem ((inputAt s).base + BitVec.ofNat 64 off) n :=
    stable_octets _ c.inputValid (fun p hit => c.frame_cells p (fun stk => c.stackInput p ⟨stk, hit⟩))
      off n fits
  unfold coordinateInput digestWords decodeWord
  rw [show s.reg 11 + 1#64 + 24#64 = (inputAt s).base + BitVec.ofNat 64 25 from by
      change s.reg 11 + 1#64 + 24#64 = s.reg 11 + 25#64; bv_omega,
    show s.reg 11 + 1#64 + 16#64 = (inputAt s).base + BitVec.ofNat 64 17 from by
      change s.reg 11 + 1#64 + 16#64 = s.reg 11 + 17#64; bv_omega,
    show s.reg 11 + 1#64 + 8#64 = (inputAt s).base + BitVec.ofNat 64 9 from by
      change s.reg 11 + 1#64 + 8#64 = s.reg 11 + 9#64; bv_omega,
    show s.reg 11 + 1#64 = (inputAt s).base + BitVec.ofNat 64 1 from rfl,
    oct 25 8 (by decide), oct 17 8 (by decide), oct 9 8 (by decide), oct 1 8 (by decide)]

theorem EntryResources.tagged_modulus {s : CPU} (c : EntryResources s) :
    modulusWordsAt (tagged s) = readLimbs s.mem (multiplierConfig s).base := by
  have equal : modulusWordsAt (tagged s) = readLimbs (tagged s).mem ((tagged s).reg 27) := rfl
  rw [equal, (tag_effect s c.input_not_saved).modulus]
  change readLimbs (tagged s).mem (multiplierConfig s).base = _
  have fits : 0x1068 + 40 ≤ (imageAt s).bytes := by change _ ≤ 0x11f8; decide
  exact read_limbs_of_agreement _ _ _ (regionSlice_valid _ _ _ c.imageRead.extent fits)
    (by change 32 ≤ 40; decide) (fun p inside =>
      c.frame_cells p (fun hit =>
        c.stackImage p ⟨hit, regionSlice_inside _ _ _ c.imageRead.extent fits p inside⟩))

theorem EntryResources.coordinate_replay {s : CPU} (c : EntryResources s)
    (valid : recognizedTag (tagInput s)) :
    Replay (images s.pc) s (frameTrace s ++ observations coordinateCode (tagged s)) (checked s) := by
  change recognizedTag (s.mem.read8 (s.reg 11)) at valid
  have first := frame_replay s c.ready c.frame
  have atSite : (tagged s).pc = s.pc + BitVec.ofNat 64 0x38 := by
    rw [(tag_effect s c.input_not_saved).pc, if_pos valid]
  exact first.append ((c.ready.after first).replay (coordinate_site_checked s.pc) atSite c.coordinate)

private theorem initial_word_grant {s t : CPU} (c : EntryResources s)
    {events} (path : Replay (images s.pc) s events t) (sp : t.reg 2 = s.reg 2 - 304#64) :
    Crypto.P256.ModAdd.RISCV64.SizedWindows 32 [] [2] t := by
  constructor
  · simp
  · intro reg yes i align fits
    have eq : reg = 2 := by simpa using yes
    subst reg
    rw [sp, ← stackAddress]
    exact path.keeps_access _ (c.stackWrite.window _ (by omega) (by change _ ≤ 512; omega))

structure BodyStarted (s : CPU) : Prop where
  trace : Replay (images s.pc) s (startTrace s) (readyToEncode s)
  pc : (readyToEncode s).pc = s.pc + BitVec.ofNat 64 CallSite.encode.startOffset
  stack : (readyToEncode s).reg 2 = s.reg 2 - 304#64
  out : (readyToEncode s).reg 9 = s.reg 10
  modulus : (readyToEncode s).reg 27 = s.pc + 0x1068#64
  memory : (readyToEncode s).mem = writeLimbs (tagged s).mem (FieldSlot.region s (.work 208)).base (coordinateInput s)

set_option maxRecDepth 16000 in
theorem EntryResources.start {s : CPU} (c : EntryResources s)
    (tag : recognizedTag (tagInput s))
    (modulus : (readLimbs s.mem (multiplierConfig s).base).value = prime)
    (range : (coordinateInput s).value < prime) : BodyStarted s := by
  change recognizedTag (s.mem.read8 (s.reg 11)) at tag
  have first := c.coordinate_replay tag
  have tagEffect := tag_effect s c.input_not_saved
  obtain ⟨atEnd, words, mem, _, sp, pool, _, out⟩ := coordinate_dispatch (tagged s)
  have spChecked : (checked s).reg 2 = s.reg 2 - 304#64 := sp.trans tagEffect.stack
  have pcChecked : (checked s).pc = s.pc + BitVec.ofNat 64 WriteSite.input.offset := by
    change (run coordinateCode (tagged s)).pc = _
    rw [atEnd, c.tagged_x, c.tagged_modulus, modulus, if_pos range, tagEffect.pc, if_pos tag, BitVec.add_assoc]
    rfl
  have writes := WriteSite.input.replay
    (windows := initial_word_grant c first spChecked) pcChecked (c.ready.after first)
  have response := WriteSite.input.register_effect (checked s)
  refine ⟨first.append writes, ?_, response.stack.trans spChecked,
    response.output.trans (out.trans tagEffect.result), response.modulus.trans (pool.trans tagEffect.modulus), ?_⟩
  · change (run WriteSite.input.code (checked s)).pc = _
    rw [response.pc, pcChecked, BitVec.add_assoc]
    rfl
  · change (run WriteSite.input.code (checked s)).mem = _
    rw [WriteSite.input.workspace_effect _ (by decide), WriteSite.writes]
    rw [show (checked s).mem = _ from mem, spChecked, show comparisonWords (checked s) = _ from words, c.tagged_x]
    have base : (FieldSlot.region s (.work 208)).base = s.reg 2 - 304#64 := by
      simpa using stackAddress s 0
    rw [base]

theorem EntryResources.entry_tag {s : CPU} (c : EntryResources s) :
    (readyToEncode s).reg 19 = (tagInput s).zeroExtend 64 := by
  let e := run enterCode s
  have setupRegs := setup_effect e
  have frame := enter_effect s
  have ptr : (started s).reg 18 = s.reg 11 :=
    setupRegs.input.trans (frame.registers 11 (by decide))
  have byte : (started s).mem.read8 ((started s).reg 18) = tagInput s := by
    rw [ptr]
    change (run setup e).mem.read8 (s.reg 11) = _
    rw [setupRegs.memory]
    unfold tagInput Arm64.Memory.read8
    rw [frame.outside _ c.input_not_saved]
  exact (WriteSite.input.register_effect (checked s)).parity.trans
    ((coordinate_keeps_tag (tagged s)).trans
      ((tag_dispatch (started s)).2.1.trans (congrArg (BitVec.zeroExtend 64) byte)))

end Discv5.Imported.Secp256k1LiftX.RISCV64
