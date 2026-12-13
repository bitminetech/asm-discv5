import ImportedProofs.Secp256k1PointDouble.X86_64.Entry
import ImportedProofs.Secp256k1PointAdd.X86_64.Sequence
import Proofs.P256ModPow.X86CopyAccess
import Proofs.Poly1305.X86MacStart

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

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
open Crypto.P256.ModPow.X86_64 (copy_grants copy_control CopyControl copyWidth empty_grant)
open Crypto.X25519.Invert.X86_64 (copy_prefix)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open ARM64 (initialMap)

def captureRegion (s : Cpu) (input : Input) : Region :=
  regionSlice (stack s) (56 + input.offset) 96

theorem capture_base (s : Cpu) (input : Input) :
    (captureRegion s input).base = s.regs.get .rsp - 504#64 + BitVec.ofNat 64 input.offset := by
  change (s.regs.get .rsp - 560#64) + BitVec.ofNat 64 (56 + input.offset) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  bv_omega

theorem spills_base (s : Cpu) : (spills s).base = savedBase s := by
  change (s.regs.get .rsp - 560#64) + 512#64 = s.regs.get .rsp - 48#64
  bv_omega

theorem capture_valid {base : Val} (inv : Invocation base) (input : Input) :
    (captureRegion inv.cpu input).Valid :=
  regionSlice_valid _ _ _ inv.stackValid (by change 56 + input.offset + 96 ≤ 560; cases input <;> decide)

theorem capture_within {base : Val} (inv : Invocation base) (input : Input) (p : Val) :
    (captureRegion inv.cpu input).Contains p → (stack inv.cpu).Contains p :=
  regionSlice_inside _ _ _ inv.stackValid (by change 56 + input.offset + 96 ≤ 560; cases input <;> decide) p

theorem captures_apart {base : Val} (inv : Invocation base) :
    (captureRegion inv.cpu .first).Disjoint (captureRegion inv.cpu .second) :=
  regionSlices_disjoint _ 56 96 152 96 inv.stackValid (by decide) (by decide : 152 + 96 ≤ 560)

theorem spills_valid {base : Val} (inv : Invocation base) : (spills inv.cpu).Valid :=
  regionSlice_valid _ _ _ inv.stackValid (by decide : 512 + 48 ≤ 560)

theorem spills_within {base : Val} (inv : Invocation base) (p : Val) :
    (spills inv.cpu).Contains p → (stack inv.cpu).Contains p :=
  regionSlice_inside _ _ _ inv.stackValid (by decide : 512 + 48 ≤ 560) p

export Secp256k1PointDouble.X86_64 (copied_frame copied_value)

def openedAt (s : Cpu) : Cpu := execute (callerEnter 456 7 ++ setup) s
def enteredAt (s : Cpu) : Cpu := execute entry s

private theorem entry_checked : checkFragment 0 entry = true := by decide +kernel

private theorem opened_grants {base : Val} (inv : Invocation base) :
    DataGrants inv.authority (callerEnter 456 7 ++ setup) inv.cpu := by
  rw [data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ inv.live ?_, ⟨empty_grant rfl, trivial⟩⟩,
    ⟨empty_grant rfl, empty_grant rfl, empty_grant rfl, trivial⟩⟩
  intro i hi j hj _
  have limit : i < 48 := hi
  have dst : inv.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (stack inv.cpu).base + BitVec.ofNat 64 (552 - i + j) := by
    change inv.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      inv.cpu.regs.get .rsp - 560#64 + BitVec.ofNat 64 (552 - i + j)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [dst]
  exact inv.stackWrite _ (caller_region_contains_offset _ inv.stackValid _ (by change 552 - i + j < 560; omega))

def capturedAt (input : Input) (s : Cpu) : Cpu := execute (captureSide input) s

structure Captured {base : Val} (inv : Invocation base) (input : Input) (s t : Cpu) : Prop where
  control : CopyControl s t (copyWidth captureLoads (captureStores input) 12)
  grants : DataGrants inv.authority (captureSide input) s
  frame : ∀ p, ¬ (captureRegion inv.cpu input).Contains p → t.mem.read p = s.mem.read p
  value : ∀ i : Fin 3,
    ValueAt t.mem ((captureRegion inv.cpu input).base + BitVec.ofNat 64 (32 * i.val)) =
    ValueAt s.mem ((source inv.cpu input).base + BitVec.ofNat 64 (32 * i.val))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem capture_side {base : Val} (inv : Invocation base) (input : Input) (s : Cpu)
    (live : s.ms = none) (src : s.regs.get input.register = (source inv.cpu input).base)
    (sp : s.regs.get .rsp = inv.cpu.regs.get .rsp - 504#64) :
    Captured inv input s (capturedAt input s) := by
  have ptr : s.regs.get .rsp + BitVec.ofNat 64 input.offset = (captureRegion inv.cpu input).base := by
    rw [sp, capture_base]
  have srcKept : input.register ≠ .rax := by cases input <;> decide
  have rights := copy_grants (a := inv.authority) s input.register .rsp 0 input.offset
    captureLoads (captureStores input) 12 live srcKept (by decide) (by
      constructor <;> intro i bound
      · rw [src, Nat.zero_add]
        exact (inv.inputRead input).window (inv.sourceValid input) (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega)
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc, ptr]
        exact (show Writable inv.authority (captureRegion inv.cpu input) from
          fun p hit => inv.stackWrite p (capture_within inv input p hit)).window
          (capture_valid inv input) (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega))
  have copied := copy_prefix s input.register .rsp 0 input.offset captureLoads
    (captureStores input) 12 live srcKept (by decide) (by
      intro i hi j
      rw [src, ptr]
      apply caller_outside_delta _ (capture_valid inv input)
      intro hit
      have inside : (source inv.cpu input).Contains
          ((source inv.cpu input).base + BitVec.ofNat 64 (0 + 8 * i) + BitVec.ofNat 64 j.val) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ (inv.sourceValid input) _ (by
          have := j.isLt
          change 0 + 8 * i + j.val < 96
          omega)
      exact inv.stackInput input _ ⟨capture_within inv input _ hit, inside⟩)
  have mem : (capturedAt input s).mem = writes s.mem (captureRegion inv.cpu input).base
      (fun i => s.mem.readSize .q ((source inv.cpu input).base + BitVec.ofNat 64 (0 + 8 * i))) 12 := by
    unfold capturedAt captureSide
    rw [copied.memory, ptr, src]
  refine ⟨copy_control s input.register .rsp 0 input.offset captureLoads (captureStores input)
    12 live (by decide), rights, copied_frame (capture_valid inv input) rfl _ mem, ?_⟩
  intro i
  have eq := copied_value mem (4 * i.val) (by have := i.isLt; omega)
  have bytes : 8 * (4 * i.val) = 32 * i.val := by omega
  rwa [bytes, Nat.zero_add] at eq

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem capture_locals {base : Val} (inv : Invocation base) (m : Mem)
    (firstValues : ∀ i : Fin 3,
      ValueAt m ((captureRegion inv.cpu .first).base + BitVec.ofNat 64 (32 * i.val)) =
      ValueAt inv.cpu.mem ((source inv.cpu .first).base + BitVec.ofNat 64 (32 * i.val)))
    (secondValues : ∀ i : Fin 3,
      ValueAt m ((captureRegion inv.cpu .second).base + BitVec.ofNat 64 (32 * i.val)) =
      ValueAt inv.cpu.mem ((source inv.cpu .second).base + BitVec.ofNat 64 (32 * i.val))) :
    LocalView inv.cpu m (initialMap (pointAt inv.cpu.mem (source inv.cpu .first).base)
      (pointAt inv.cpu.mem (source inv.cpu .second).base)) := by
  intro slot v wanted
  cases slot <;> try contradiction
  all_goals rw [slot_base]
  · have value := firstValues 0
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt m (inv.cpu.regs.get .rsp - 504#64 + 0#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .first).base + 0#64) at value
    rw [show Slot.x1.offset = 0 by rfl, value]
    rw [BitVec.add_zero]
    exact ⟨inv.xReduced .first, Option.some.inj wanted⟩
  · have value := firstValues 1
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt m (inv.cpu.regs.get .rsp - 504#64 + 32#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .first).base + 32#64) at value
    rw [show Slot.y1.offset = 32 by rfl, value]
    exact ⟨inv.yReduced .first, Option.some.inj wanted⟩
  · have value := firstValues 2
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt m (inv.cpu.regs.get .rsp - 504#64 + 64#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .first).base + 64#64) at value
    rw [show Slot.z1.offset = 64 by rfl, value]
    exact ⟨inv.zReduced .first, Option.some.inj wanted⟩
  · have value := secondValues 0
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt m (inv.cpu.regs.get .rsp - 504#64 + 96#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .second).base + 0#64) at value
    rw [show Slot.x2.offset = 96 by rfl, value]
    rw [BitVec.add_zero]
    exact ⟨inv.xReduced .second, Option.some.inj wanted⟩
  · have value := secondValues 1
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt m (inv.cpu.regs.get .rsp - 504#64 + 128#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .second).base + 32#64) at value
    rw [show Slot.y2.offset = 128 by rfl, value]
    exact ⟨inv.yReduced .second, Option.some.inj wanted⟩
  · have value := secondValues 2
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt m (inv.cpu.regs.get .rsp - 504#64 + 160#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .second).base + 64#64) at value
    rw [show Slot.z2.offset = 160 by rfl, value]
    exact ⟨inv.zReduced .second, Option.some.inj wanted⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem entered {base : Val} (inv : Invocation base) :
    let out := enteredAt inv.cpu
    LinkedReplay (familyAt base) inv.authority inv.cpu (publicEvents entry inv.cpu) out ∧
    BodyState inv out (base + BitVec.ofNat 64 bodyStart) ∧
    LocalView inv.cpu out.mem (initialMap (pointAt inv.cpu.mem (source inv.cpu .first).base)
      (pointAt inv.cpu.mem (source inv.cpu .second).base)) ∧
    (∀ p, (spills inv.cpu).Contains p → out.mem.read p = (pushedMemory inv.cpu 6).read p) := by
  let openState := openedAt inv.cpu
  let first := capturedAt .first openState
  let out := enteredAt inv.cpu
  let final := capturedAt .second first
  have h : Opened inv.cpu openState := by
    unfold openState openedAt
    exact opened inv.cpu inv.live
  have a : Captured inv .first openState first := capture_side inv .first openState h.live
    (h.source .first) h.stack
  have b : Captured inv .second first final := capture_side inv .second first a.control.live
    ((a.control.regs .rdx (by decide)).trans (h.source .second))
    ((a.control.regs .rsp (by decide)).trans h.stack)
  have outSplit : enteredAt inv.cpu = final := by
    unfold enteredAt final first capturedAt openState openedAt
    rw [entry_shape, execute_append, capture, execute_append]
  have data : DataGrants inv.authority entry inv.cpu := by
    have copies : DataGrants inv.authority capture openState := by
      rw [capture, data_grants_append]
      exact ⟨a.grants, b.grants⟩
    rw [entry_shape, data_grants_append]
    exact ⟨opened_grants inv, copies⟩
  have live : out.ms = none := by
    change (enteredAt inv.cpu).ms = none
    rw [outSplit]
    exact b.control.live
  have entryPC : inv.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using inv.pc
  have run : LinkedReplay (familyAt base) inv.authority inv.cpu (publicEvents entry inv.cpu) out :=
    fragment_replay entry_checked entryPC (inv.image .wrapper) (inv.code .wrapper) data live
  have afterPush (p : Val) (outside : ¬ (spills inv.cpu).Contains p) :
      openState.mem.read p = inv.cpu.mem.read p := by
    have dist := caller_outside_delta _ (spills_valid inv) p outside
    change 48 ≤ (p - (spills inv.cpu).base).toNat at dist
    rw [spills_base] at dist
    rw [h.memory]
    exact Crypto.P256.ModMul.X86_64.pushed_byte _ _ dist
  have beforeSecond (p : Val) (outside : ¬ (captureRegion inv.cpu .first).Contains p) :
      first.mem.read p = openState.mem.read p := a.frame p outside
  have readOriginal (input : Input) (i : Fin 3) :
      ValueAt openState.mem ((source inv.cpu input).base + BitVec.ofNat 64 (32 * i.val)) =
      ValueAt inv.cpu.mem ((source inv.cpu input).base + BitVec.ofNat 64 (32 * i.val)) :=
    read_value_agree (inv.sourceValid input) _ (by change 32 * i.val + 32 ≤ 96; have := i.isLt; omega)
      (fun p hit => afterPush p (fun spill => inv.stackInput input p ⟨spills_within inv p spill, hit⟩))
  have firstValues (i : Fin 3) :
      ValueAt out.mem ((captureRegion inv.cpu .first).base + BitVec.ofNat 64 (32 * i.val)) =
      ValueAt inv.cpu.mem ((source inv.cpu .first).base + BitVec.ofNat 64 (32 * i.val)) := by
    rw [show out = final from outSplit]
    exact (read_value_agree (capture_valid inv .first) _ (by change 32 * i.val + 32 ≤ 96; have := i.isLt; omega)
      (fun p hit => b.frame p (fun both => captures_apart inv p ⟨hit, both⟩))).trans
      ((a.value i).trans (readOriginal .first i))
  have secondValues (i : Fin 3) :
      ValueAt out.mem ((captureRegion inv.cpu .second).base + BitVec.ofNat 64 (32 * i.val)) =
      ValueAt inv.cpu.mem ((source inv.cpu .second).base + BitVec.ofNat 64 (32 * i.val)) := by
    rw [show out = final from outSplit]
    exact (b.value i).trans ((read_value_agree (inv.sourceValid .second) _
      (by change 32 * i.val + 32 ≤ 96; have := i.isLt; omega)
      (fun p hit => beforeSecond p (fun privateHit =>
        inv.stackInput .second p ⟨capture_within inv .first p privateHit, hit⟩))).trans
      (readOriginal .second i))
  have regs (reg : GPR) (kept : reg ≠ .rax) :
      out.regs.get reg = openState.regs.get reg := by
    rw [show out = final from outSplit]
    exact (b.control.regs reg kept).trans (a.control.regs reg kept)
  refine ⟨run, ⟨?_, live, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [outSplit, b.control.pc, a.control.pc, h.pc, inv.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · exact (regs .rsp (by decide)).trans h.stack
  · exact (regs .rbx (by decide)).trans h.destination
  · rw [regs _ (by decide), h.modulus, inv.pc]
    rfl
  · rw [regs _ (by decide), h.b3, inv.pc]
    rfl
  · intro p outside
    rw [outSplit]
    exact (b.frame p (fun hit => outside (capture_within inv .second p hit))).trans
      ((a.frame p (fun hit => outside (capture_within inv .first p hit))).trans
        (afterPush p (fun hit => outside (spills_within inv p hit))))
  · exact capture_locals inv out.mem firstValues secondValues
  · intro p hit
    rw [outSplit]
    have apart (input : Input) : ¬ (captureRegion inv.cpu input).Contains p := by
      intro near
      have disjoint : (captureRegion inv.cpu input).Disjoint (spills inv.cpu) :=
        regionSlices_disjoint _ (56 + input.offset) 96 512 48 inv.stackValid
          (by cases input <;> decide) (by decide : 512 + 48 ≤ 560)
      exact disjoint p ⟨near, hit⟩
    exact (b.frame p (apart .second)).trans ((a.frame p (apart .first)).trans
      (congrArg (fun m : Mem => m.read p) h.memory))

end Discv5.Imported.Secp256k1PointAdd.X86_64
