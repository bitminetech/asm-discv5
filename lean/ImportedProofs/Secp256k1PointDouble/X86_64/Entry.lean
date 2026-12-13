import ImportedProofs.Secp256k1PointDouble.X86_64.Sequence
import Proofs.P256ModPow.X86CopyAccess
import Proofs.Poly1305.X86MacStart

namespace Discv5.Imported.Secp256k1PointDouble.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView publicEvents)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.Poly1305.X86_64 (callerEnter DataGrants data_grants_append execute_append push_grants)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (copy_grants copy_control empty_grant)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open ARM64 (initialMap)

def captureRegion (s : Cpu) : Region := regionSlice (stack s) 56 96

theorem capture_base (s : Cpu) : (captureRegion s).base = s.regs.get .rsp - 344#64 := by
  change (s.regs.get .rsp - 400#64) + 56#64 = _
  bv_omega

theorem spills_base (s : Cpu) : (spills s).base = savedBase s := by
  change (s.regs.get .rsp - 400#64) + 352#64 = s.regs.get .rsp - 48#64
  bv_omega

theorem capture_valid {base : Val} (inv : Invocation base) : (captureRegion inv.cpu).Valid :=
  regionSlice_valid _ _ _ inv.stackValid (by decide : 56 + 96 ≤ 400)

theorem capture_within {base : Val} (inv : Invocation base) (p : Val) :
    (captureRegion inv.cpu).Contains p → (stack inv.cpu).Contains p :=
  regionSlice_inside _ _ _ inv.stackValid (by decide : 56 + 96 ≤ 400) p

theorem spills_valid {base : Val} (inv : Invocation base) : (spills inv.cpu).Valid :=
  regionSlice_valid _ _ _ inv.stackValid (by decide : 352 + 48 ≤ 400)

theorem spills_within {base : Val} (inv : Invocation base) (p : Val) :
    (spills inv.cpu).Contains p → (stack inv.cpu).Contains p :=
  regionSlice_inside _ _ _ inv.stackValid (by decide : 352 + 48 ≤ 400) p

theorem copied_frame {before after : Mem} {r : Region} (valid : r.Valid) (width : r.bytes = 96)
    (word : Nat → Val) (memory : after = writes before r.base word 12)
    (p : Val) (outside : ¬r.Contains p) : after.read p = before.read p := by
  have distance := caller_outside_delta _ valid p outside
  rw [width] at distance
  have cells : (byteView after).cells p = (byteView before).cells p := by
    rw [memory, writes_byteView]
    exact writeWords_outside _ _ _ _ _ distance
  exact read8_of_cell p cells

theorem copied_value {before after : Mem} {dest src : Val} {offset : Nat}
    (memory : after = writes before dest
      (fun i => before.readSize .q (src + BitVec.ofNat 64 (offset + 8 * i))) 12)
    (wordIndex : Nat) (fits : wordIndex + 4 ≤ 12) :
    ValueAt after (dest + BitVec.ofNat 64 (8 * wordIndex)) =
      ValueAt before (src + BitVec.ofNat 64 (offset + 8 * wordIndex)) := by
  have word (i : Nat) (hi : i < 12) :
      after.readSize .q (dest + BitVec.ofNat 64 (8 * i)) =
        before.readSize .q (src + BitVec.ofNat 64 (offset + 8 * i)) := by
    rw [byteView_read64, memory, writes_byteView]
    exact writeWords_word _ _ _ 12 i hi (by decide)
  have next (i : Nat) (hi : i < 4) :
      after.readSize .q (dest + BitVec.ofNat 64 (8 * wordIndex) + BitVec.ofNat 64 (8 * i)) =
        before.readSize .q (src + BitVec.ofNat 64 (offset + 8 * wordIndex) + BitVec.ofNat 64 (8 * i)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    have combine : 8 * wordIndex + 8 * i = 8 * (wordIndex + i) := by omega
    have combineSrc : offset + 8 * wordIndex + 8 * i = offset + 8 * (wordIndex + i) := by omega
    rw [combineSrc, combine]
    exact word _ (by omega)
  unfold ValueAt readLimbs
  simp only [← byteView_read64]
  rw [word _ (by omega), next 1 (by decide), next 2 (by decide), next 3 (by decide)]

def openedAt (s : Cpu) : Cpu := execute (callerEnter 296 7 ++ setup) s
def enteredAt (s : Cpu) : Cpu := execute entry s

private theorem entry_checked : checkFragment 0 entry = true := by decide +kernel

private theorem opened_grants {base : Val} (inv : Invocation base) :
    DataGrants inv.authority (callerEnter 296 7 ++ setup) inv.cpu := by
  rw [data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ inv.live ?_, ⟨empty_grant rfl, trivial⟩⟩,
    ⟨empty_grant rfl, empty_grant rfl, empty_grant rfl, trivial⟩⟩
  intro i hi j hj _
  have limit : i < 48 := hi
  have dst : inv.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (stack inv.cpu).base + BitVec.ofNat 64 (392 - i + j) := by
    change inv.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      inv.cpu.regs.get .rsp - 400#64 + BitVec.ofNat 64 (392 - i + j)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [dst]
  exact inv.stackWrite _ (caller_region_contains_offset _ inv.stackValid _ (by change 392 - i + j < 400; omega))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem entered {base : Val} (inv : Invocation base) :
    let out := enteredAt inv.cpu
    LinkedReplay (familyAt base) inv.authority inv.cpu (publicEvents entry inv.cpu) out ∧
    BodyState inv out (base + BitVec.ofNat 64 bodyStart) ∧
    LocalView inv.cpu out.mem (initialMap (pointAt inv.cpu.mem (source inv.cpu).base)) ∧
    (∀ p, (spills inv.cpu).Contains p → out.mem.read p = (pushedMemory inv.cpu 6).read p) := by
  let openState := openedAt inv.cpu
  let out := enteredAt inv.cpu
  have h : Opened inv.cpu openState := opened inv.cpu inv.live
  have control : Crypto.P256.ModPow.X86_64.CopyControl openState (execute capture openState) 106#64 :=
    copy_control openState .rsi .rsp 0 0
    (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 4 else 5) 12 h.live (by decide)
  have outSplit : enteredAt inv.cpu = execute capture openState := by
    unfold enteredAt openState openedAt
    rw [entry_shape, execute_append]
  have captAddr : openState.regs.get .rsp = (captureRegion inv.cpu).base := h.stack.trans (capture_base _).symm
  have write : Writable inv.authority (captureRegion inv.cpu) :=
    fun p hit => inv.stackWrite p (capture_within inv p hit)
  have copyWindow := copy_grants (a := inv.authority) openState .rsi .rsp 0 0
    (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 4 else 5) 12 h.live (by decide) (by decide) (by
      constructor <;> intro i bound
      · rw [h.source, Nat.zero_add]
        exact inv.inputRead.window inv.sourceValid (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega)
      · rw [captAddr, Nat.zero_add]
        exact write.window (capture_valid inv) (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega))
  have data : DataGrants inv.authority entry inv.cpu := by
    rw [entry_shape, data_grants_append]
    exact ⟨opened_grants inv, copyWindow⟩
  have live : (enteredAt inv.cpu).ms = none := by
    rw [outSplit]
    exact control.live
  have entryPC : inv.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using inv.pc
  have run : LinkedReplay (familyAt base) inv.authority inv.cpu (publicEvents entry inv.cpu) out :=
    fragment_replay entry_checked entryPC (inv.image .wrapper) (inv.code .wrapper) data live
  have copied := capture_effect openState h.live (by
    intro i hi j
    rw [h.source, captAddr]
    apply caller_outside_delta _ (capture_valid inv)
    intro hit
    have src : (source inv.cpu).Contains
        (inv.cpu.regs.get .rsi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ inv.sourceValid _ (by
        change 8 * i + j.val < 96
        have := j.isLt
        omega)
    exact inv.stackInput _ ⟨capture_within inv _ hit, src⟩)
  have memory : out.mem = writes openState.mem (captureRegion inv.cpu).base
      (fun i => openState.mem.readSize .q ((source inv.cpu).base + BitVec.ofNat 64 (0 + 8 * i))) 12 := by
    change (enteredAt inv.cpu).mem = _
    rw [outSplit, copied.memory, captAddr, h.source, BitVec.add_zero]
    rfl
  have kept (p : Val) (outside : ¬ (captureRegion inv.cpu).Contains p) :=
    copied_frame (capture_valid inv) rfl _ memory p outside
  have afterPush (p : Val) (outside : ¬ (spills inv.cpu).Contains p) :
      openState.mem.read p = inv.cpu.mem.read p := by
    have dist := caller_outside_delta _ (spills_valid inv) p outside
    change 48 ≤ (p - (spills inv.cpu).base).toNat at dist
    rw [spills_base] at dist
    rw [h.memory]
    exact Crypto.P256.ModMul.X86_64.pushed_byte _ _ dist
  have same (offset : Nat) (fits : offset + 32 ≤ 96) :=
    read_value_agree inv.sourceValid offset fits
      (fun p hit => afterPush p (fun spill => inv.stackInput p ⟨spills_within inv p spill, hit⟩))
  have copiedFrom (offset : Fin 3) :
      ValueAt out.mem ((captureRegion inv.cpu).base + BitVec.ofNat 64 (32 * offset.val)) =
      ValueAt inv.cpu.mem ((source inv.cpu).base + BitVec.ofNat 64 (32 * offset.val)) := by
    have eq := copied_value memory (4 * offset.val) (by have := offset.isLt; omega)
    have bytes : 8 * (4 * offset.val) = 32 * offset.val := by omega
    rw [bytes, Nat.zero_add] at eq
    exact eq.trans (same _ (by have := offset.isLt; omega))
  refine ⟨run, ⟨?_, live, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [outSplit, control.pc, h.pc, inv.pc, BitVec.add_assoc]
    rfl
  · rw [outSplit, control.regs _ (by decide)]
    exact h.stack
  · rw [outSplit, control.regs _ (by decide)]
    exact h.destination
  · rw [outSplit, control.regs _ (by decide), h.modulus, inv.pc]
    rfl
  · rw [outSplit, control.regs _ (by decide), h.b3, inv.pc]
    rfl
  · intro p outside
    exact (kept p (fun hit => outside (capture_within inv p hit))).trans
      (afterPush p (fun hit => outside (spills_within inv p hit)))
  · have a := copiedFrom 0
    have b := copiedFrom 1
    have c := copiedFrom 2
    rw [capture_base] at a b c
    intro slot v wanted
    cases slot <;> try contradiction
    all_goals rw [slot_base]
    · change ValueAt (enteredAt inv.cpu).mem (inv.cpu.regs.get .rsp - 344#64 + 0#64) =
        ValueAt inv.cpu.mem ((source inv.cpu).base + 0#64) at a
      rw [show Slot.x.offset = 0 by rfl, a, BitVec.add_zero]
      exact ⟨inv.xReduced, Option.some.inj wanted⟩
    · change ValueAt (enteredAt inv.cpu).mem (inv.cpu.regs.get .rsp - 344#64 + 32#64) = _ at b
      rw [show Slot.y.offset = 32 by rfl, b]
      exact ⟨inv.yReduced, Option.some.inj wanted⟩
    · change ValueAt (enteredAt inv.cpu).mem (inv.cpu.regs.get .rsp - 344#64 + 64#64) = _ at c
      rw [show Slot.z.offset = 64 by rfl, c]
      exact ⟨inv.zReduced, Option.some.inj wanted⟩
  · intro p hit
    refine (kept p ?_).trans (congrArg (fun m : Mem => m.read p) h.memory)
    exact fun cap => regionSlices_disjoint _ 56 96 352 48 inv.stackValid
      (by decide) (by decide : 352 + 48 ≤ 400) p ⟨cap, hit⟩

end Discv5.Imported.Secp256k1PointDouble.X86_64
