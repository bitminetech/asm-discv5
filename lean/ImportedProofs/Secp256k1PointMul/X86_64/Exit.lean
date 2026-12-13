import ImportedProofs.Secp256k1PointMul.X86_64.Entry
import ImportedProofs.Secp256k1PointDouble.X86_64.Exit

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (writes)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset returnSlots popInstruction returnCode
  releaseFrame release_step restoredState restored_stack_and_link restored_register restored_live
  frame_saved_word frame_saved_memory)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted restore_grants)
open Crypto.P256.ModPow.X86_64 (copy_grants copy_control empty_grant read_word_of_agreement)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X25519.Invert.X86_64 (copyPrefix copy_prefix)
open Secp256k1PointDouble.X86_64 (copied_frame copied_value)
open Secp256k1PointAdd.X86_64 (Readable.window Writable.window)

def publish : List Instr :=
  copyPrefix .rsp .rbx 0 0 (fun i => if i = 0 then 4 else 5) (fun i => if i = 0 then 3 else 4) 12

def unwind : List Instr := returnCode 296 7

structure FinishState {base : Val} (inv : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 0x17a#64
  live : s.ms = none
  stack : s.regs.get .rsp = coreSP inv.cpu
  output : s.regs.get .rbx = (destination inv.cpu).base
  readonly : ∀ p, ¬(Discv5.Imported.Secp256k1PointMul.X86_64.stack inv.cpu).Contains p → s.mem.read p = inv.cpu.mem.read p

private theorem has_no_neg {code : List Instr}
    (checked : code.all (fun op => decide (op ≠ negMask)) = true) :
    negMask ∉ code := by
  intro hit
  have impossible := List.all_eq_true.mp checked _ hit
  simp at impossible

def publishedAt (s : Cpu) : Cpu := execute publish s
def returnedAt (s : Cpu) : Cpu := execute unwind s

structure Published {base : Val} (inv : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = base + 0x1e4#64
  live : t.ms = none
  stack : t.regs.get .rsp = coreSP inv.cpu
  frame : ∀ p, ¬ (destination inv.cpu).Contains p → t.mem.read p = s.mem.read p
  values : ∀ i : Fin 3,
    ValueAt t.mem ((destination inv.cpu).base + BitVec.ofNat 64 (32 * i.val)) =
      ValueAt s.mem ((localRegion inv.cpu .accumulator).base + BitVec.ofNat 64 (32 * i.val))

set_option maxRecDepth 16000 in
private theorem publish_checked : checkFragment 0x17a publish = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem published {base : Val} (inv : Invocation base) {s : Cpu}
    (state : FinishState inv s)
    (image : loaded instructions base s) :
    let t := publishedAt s
    LinkedReplay (familyAt base) inv.authority s (wrapperEvents publish s) t ∧ Published inv s t := by
  let t := publishedAt s
  have src : s.regs.get .rsp + 0#64 = (localRegion inv.cpu .accumulator).base := by rw [state.stack, local_base]; rfl
  have write : s.regs.get .rbx = (destination inv.cpu).base := state.output
  have read : Readable inv.authority (localRegion inv.cpu .accumulator) :=
    fun p hp => inv.stackRead p (local_inside inv.stackValid .accumulator p hp)
  have rights := copy_grants (a := inv.authority) s .rsp .rbx 0 0 (fun i => if i = 0 then 4 else 5) (fun i => if i = 0 then 3 else 4)
    12 state.live (by decide) (by decide) (by
      constructor <;> intro i hi
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc, src]
        exact read.window (local_valid inv.stackValid .accumulator) (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega)
      · rw [write, Nat.zero_add]
        exact inv.outputWrite.window inv.destinationValid (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega))
  have copied := copy_prefix s .rsp .rbx 0 0 (fun i => if i = 0 then 4 else 5)
    (fun i => if i = 0 then 3 else 4) 12 state.live (by decide) (by decide) (by
    intro i hi j
    rw [write, BitVec.add_zero]
    apply caller_outside_delta _ inv.destinationValid
    intro hit
    have inStack : (localRegion inv.cpu .accumulator).Contains
        (s.regs.get .rsp + BitVec.ofNat 64 (0 + 8 * i) + BitVec.ofNat 64 j.val) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, src, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (local_valid inv.stackValid .accumulator) _ (by
        change 8 * i + j.val < 96
        have := j.isLt
        omega)
    exact inv.stackOutput _ ⟨local_inside inv.stackValid .accumulator _ inStack, hit⟩)
  have control : Crypto.P256.ModPow.X86_64.CopyControl s (execute publish s) 106#64 :=
    copy_control s .rsp .rbx 0 0 (fun i => if i = 0 then 4 else 5) (fun i => if i = 0 then 3 else 4)
    12 state.live (by decide)
  have memory : t.mem = writes s.mem (destination inv.cpu).base
      (fun i => s.mem.readSize .q ((localRegion inv.cpu .accumulator).base + BitVec.ofNat 64 (0 + 8 * i))) 12 := by
    rw [show t.mem = _ from copied.memory, write, BitVec.add_zero]
    apply congrArg (fun f => writes s.mem (destination inv.cpu).base f 12)
    funext i
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, src, BitVec.zero_add]
  have live : t.ms = none := copied.live
  refine ⟨fragment_replay publish_checked state.pc image (inv.code .wrapper)
      (scalar_grants (has_no_neg (by decide +kernel)) rights) live,
    ⟨?_, live, (copied.regs _ (by decide)).trans state.stack,
      fun p hp => copied_frame inv.destinationValid rfl _ memory p hp, ?_⟩⟩
  · change (execute publish s).rip = _
    rw [control.pc, state.pc, BitVec.add_assoc]
    rfl
  · intro i
    have eq := copied_value memory (4 * i.val) (by have := i.isLt; omega)
    have bytes : 8 * (4 * i.val) = 32 * i.val := by omega
    simpa only [bytes, Nat.zero_add] using eq

private theorem pop_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map popInstruction ++ [returnInstr]) s) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => exact grants
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

private theorem unwind_grants {base : Val} (inv : Invocation base) {s t : Cpu}
    (p : Published inv s t) :
    DataGrants inv.authority unwind t := by
  change DataGrants inv.authority (⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩ ::
    (returnSlots.map popInstruction ++ [returnInstr])) t
  refine ⟨empty_grant rfl, ?_⟩
  rw [release_step _ _ _ p.live]
  apply pop_data
  have saveRead : Readable inv.authority (spill inv.cpu) :=
    fun p hp => inv.stackRead p (spill_inside inv.stackValid p hp)
  have safe : ∀ r ∈ returnSlots, r.1 ≠ GPR.rsp := by decide +kernel
  refine restore_grants returnSlots (spill inv.cpu).base 0 (releaseFrame t 296 7) p.live ?_ safe (by decide) ?_
  · change (t.regs.set .rsp (t.regs.get .rsp + 296#64)).get .rsp = (spill inv.cpu).base + BitVec.ofNat 64 0
    rw [Regs.get_set_same, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, p.stack, coreSP, spill_base, savedBase]
    bv_omega
  · intro j _ aligned extent
    change j + 8 ≤ 56 at extent
    by_cases saved : j + 8 ≤ 48
    · exact saveRead.window (spill_valid inv.stackValid) j 8 saved
    · have onlyLink : j = 48 := by omega
      have addr : (spill inv.cpu).base + BitVec.ofNat 64 j = (link inv.cpu).base := by
        rw [onlyLink, spill_base, savedBase, BitVec.sub_add_cancel]
        rfl
      rw [addr]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        inv.linkRead.window inv.linkValid 0 8 (by decide : 0 + 8 ≤ 8)

structure ReturnedToCaller (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none

private theorem unwind_checked : checkFragment 0x1e4 unwind = true := by decide +kernel

theorem returned {base : Val} (inv : Invocation base) {s t : Cpu}
    (state : FinishState inv s)
    (p : Published inv s t) (image : loaded instructions base t)
    (saved : ∀ addr, (spill inv.cpu).Contains addr → s.mem.read addr = (pushedMemory inv.cpu 6).read addr) :
    let out := returnedAt t
    LinkedReplay (familyAt base) inv.authority t (wrapperEvents unwind t) out ∧
    ReturnedToCaller inv.cpu out ∧ out.mem = t.mem := by
  let out := returnedAt t
  have originalLink : t.mem.readSize .q (inv.cpu.regs.get .rsp) = inv.cpu.mem.readSize .q (inv.cpu.regs.get .rsp) := by
    have bytes (q : Val) (h : (link inv.cpu).Contains q) :
        t.mem.read q = inv.cpu.mem.read q :=
      (p.frame q (fun ho => inv.outputLink q ⟨ho, h⟩)).trans
        (state.readonly q (fun hs => inv.stackLink q ⟨hs, h⟩))
    have h := read_word_of_agreement _ _ (link inv.cpu) inv.linkValid bytes 0 (by decide : 0 + 8 ≤ 8)
    simpa [link] using h
  have addr : t.regs.get .rsp + 344#64 = inv.cpu.regs.get .rsp := by rw [p.stack, coreSP, BitVec.sub_add_cancel]
  have active : canonical (t.mem.readSize .q (t.regs.get .rsp + 344#64)) = true := by
    rw [addr, originalLink]
    exact inv.continuationCanonical
  have effect : returnedAt t = restoredState t 296 7 := Secp256k1PointDouble.X86_64.unwind_effect t p.live active
  have live : (returnedAt t).ms = none := by rw [effect, restored_live, p.live]
  refine ⟨fragment_replay unwind_checked p.pc image (inv.code .wrapper)
    (scalar_grants (has_no_neg (by decide +kernel)) (unwind_grants inv p)) live, ?_⟩
  rw [effect]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link t 296 7
  refine ⟨⟨?_, ?_, ?_, (restored_live _ _ _).trans p.live⟩, memory⟩
  · rw [sp, p.stack, coreSP]
    bv_omega
  · rw [pc]
    have same : t.regs.get .rsp + 296#64 + 48#64 = inv.cpu.regs.get .rsp := by
      rw [BitVec.add_assoc]
      exact addr
    change t.mem.readSize .q (t.regs.get .rsp + 296#64 + 48#64) = _
    rw [same, originalLink]
  · intro i
    rw [restored_register]
    have restoreBase : t.regs.get .rsp + 296#64 = (spill inv.cpu).base := by
      rw [p.stack, coreSP, spill_base, savedBase]
      bv_omega
    change t.mem.readSize .q (t.regs.get .rsp + 296#64 + BitVec.ofNat 64 (savedOffset i)) = _
    rw [restoreBase]
    have offset : savedOffset i + 8 ≤ 48 := by
      change 8 * (5 - i.val) + 8 ≤ 48
      have bound := i.isLt
      omega
    have read := read_word_of_agreement (pushedMemory inv.cpu 6) t.mem _ (spill_valid inv.stackValid)
      (fun q hit => (p.frame q (fun ho => inv.stackOutput q ⟨spill_inside inv.stackValid q hit, ho⟩)).trans
        (saved q hit)) (savedOffset i) offset
    rw [read, spill_base, ← frame_saved_memory .entry inv.cpu]
    exact frame_saved_word .entry inv.cpu i

end Discv5.Imported.Secp256k1PointMul.X86_64
