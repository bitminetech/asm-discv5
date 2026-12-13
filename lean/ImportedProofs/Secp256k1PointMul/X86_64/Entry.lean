import ImportedProofs.Secp256k1PointMul.X86_64.ChildImage
import ImportedProofs.Secp256k1PointDouble.X86_64.Entry
import ImportedProofs.Secp256k1PointAdd.X86_64.Admission

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (writes)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.X25519.Invert.X86_64 (copyPrefix copy_prefix)
open Crypto.Poly1305.X86_64
  (callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state DataGrants
    data_grants_append execute_append push_grants)
open Crypto.P256.ModPow.X86_64 (copy_grants copy_control empty_grant)
open Secp256k1PointAdd.X86_64 (Readable.window Writable.window)
open Secp256k1PointDouble.X86_64 (copied_frame copied_value)

def setup : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.lea .q .r15 {ripRel := true, disp := 0x10ea}, 7⟩]

def openCode : List Instr := callerEnter 296#64 7 ++ setup
def captureCode : List Instr := copyPrefix .rdx .rsp 0 192 (fun i => if i = 0 then 3 else 4) (fun _ => 8) 12

private theorem has_no_neg {code : List Instr}
    (checked : code.all (fun op => decide (op ≠ negMask)) = true) :
    negMask ∉ code := by
  intro hit
  have impossible := List.all_eq_true.mp checked _ hit
  simp at impossible

theorem open_decodes : checkFragment 0 openCode = true := by decide +kernel
theorem capture_decodes : checkFragment 30 captureCode = true := by decide +kernel

structure Opened {base : Val} (inv : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 30#64
  live : s.ms = none
  rsp : s.regs.get .rsp = coreSP inv.cpu
  input : s.regs.get .rdx = (source inv.cpu).base
  output : s.regs.get .rbx = (destination inv.cpu).base
  scalar : s.regs.get .rbp = (scalar inv.cpu).base
  field : s.regs.get .r15 = (modulus base).base
  memory : s.mem = pushedMemory inv.cpu 6

theorem openedEffect {base : Val} (inv : Invocation base) :
    Opened inv (execute openCode inv.cpu) := by
  obtain ⟨live, pc, registers, mem⟩ := entered_caller_state inv.cpu 296#64 7
  let frame := enteredCaller inv.cpu 296#64 7
  unfold openCode setup
  rw [execute_append, caller_enter_execution _ _ _ inv.live]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  have fLive : frame.ms = none := live.trans inv.live
  rw [step_mov_reg_reg .q .rbx .rdi fLive, step_mov_reg_reg .q .rbp .rsi (by exact fLive),
    step_lea .q .r15 _ (by exact fLive) rfl]
  have full (w : Val) : w &&& 0xffffffffffffffff#64 = w := BitVec.and_allOnes
  change frame.regs = _ at registers
  change frame.rip = _ at pc
  change frame.mem = _ at mem
  refine ⟨?_, fLive, ?_, ?_, ?_, ?_, ?_, mem⟩
  all_goals
    simp (config := {decide := true}) [Cpu.getReg, Value.writeView, Value.trunc, Size.mask, full,
      Ea.offset, registers, pc, inv.pc, callerStack, coreSP, BitVec.add_assoc, BitVec.sub_sub,
      source, destination, scalar, modulus, modulusOffset, Regs.get_set_ne]

private theorem openGrants {base : Val} (inv : Invocation base) :
    DataGrants inv.authority openCode inv.cpu := by
  rw [openCode, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ inv.live ?_, ⟨empty_grant rfl, trivial⟩⟩,
    ⟨empty_grant rfl, empty_grant rfl, empty_grant rfl, trivial⟩⟩
  intro i hi j hj _
  have limit : i < 48 := hi
  have dst : inv.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (stack inv.cpu).base + BitVec.ofNat 64 (904 - i + j) := by
    change inv.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      inv.cpu.regs.get .rsp - 912#64 + BitVec.ofNat 64 (904 - i + j)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [dst]
  exact inv.stackWrite _ (caller_region_contains_offset _ inv.stackValid _ (by change 904 - i + j < 912; omega))

theorem open_call {base : Val} (inv : Invocation base) :
    let out := execute openCode inv.cpu
    LinkedReplay (familyAt base) inv.authority inv.cpu (wrapperEvents openCode inv.cpu) out ∧ Opened inv out := by
  have effect := openedEffect inv
  have pc : inv.cpu.rip = base + BitVec.ofNat 64 0 := inv.pc.trans (BitVec.add_zero _).symm
  exact ⟨fragment_replay open_decodes pc (inv.image .wrapper) (inv.code .wrapper)
    (scalar_grants (has_no_neg (by decide +kernel)) (openGrants inv)) effect.live, effect⟩

theorem spill_base (s : Cpu) : (spill s).base = savedBase s := by
  change s.regs.get .rsp - 912#64 + 864#64 = s.regs.get .rsp - 48#64
  bv_omega

theorem spill_valid {s : Cpu} (valid : (stack s).Valid) : (spill s).Valid :=
  regionSlice_valid _ _ _ valid (by decide : 864 + 48 ≤ 912)

theorem spill_inside {s : Cpu} (valid : (stack s).Valid) (p : Val) :
    (spill s).Contains p → (stack s).Contains p :=
  regionSlice_inside _ _ _ valid (by decide : 864 + 48 ≤ 912) p

theorem spill_disjoint_local {s : Cpu} (valid : (stack s).Valid) (slot : Local) :
    (localRegion s slot).Disjoint (spill s) :=
  regionSlices_disjoint _ _ _ _ _ valid (by cases slot <;> decide) (by decide : 864 + 48 ≤ 912)

structure Captured {base : Val} (inv : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 0xad#64
  live : s.ms = none
  rsp : s.regs.get .rsp = coreSP inv.cpu
  output : s.regs.get .rbx = (destination inv.cpu).base
  scalar : s.regs.get .rbp = (scalar inv.cpu).base
  field : s.regs.get .r15 = (modulus base).base
  values : ∀ i : Fin 3,
    ValueAt s.mem ((localRegion inv.cpu .base).base + BitVec.ofNat 64 (32 * i.val)) =
      ValueAt inv.cpu.mem ((source inv.cpu).base + BitVec.ofNat 64 (32 * i.val))
  frame : ∀ p, ¬(localRegion inv.cpu .base).Contains p → s.mem.read p = (pushedMemory inv.cpu 6).read p
  shared : Shared inv s

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem capture_call {base : Val} (inv : Invocation base) :
    let openState := execute openCode inv.cpu
    let out := execute captureCode openState
    LinkedReplay (familyAt base) inv.authority inv.cpu
      (wrapperEvents openCode inv.cpu ++ wrapperEvents captureCode openState) out ∧ Captured inv out := by
  let s := execute openCode inv.cpu
  let out := execute captureCode s
  obtain ⟨first, before⟩ := open_call inv
  have dest : s.regs.get .rsp + BitVec.ofNat 64 192 = (localRegion inv.cpu .base).base := by
    rw [before.rsp, local_base]
    rfl
  have control := copy_control s .rdx .rsp 0 192
    (fun i => if i = 0 then 3 else 4) (fun _ => 8) 12 before.live (by decide)
  have rights := copy_grants (a := inv.authority) s .rdx .rsp 0 192
    (fun i => if i = 0 then 3 else 4) (fun _ => 8) 12 before.live (by decide) (by decide) (by
      constructor <;> intro i bound
      · rw [before.input, Nat.zero_add]
        exact Readable.window inv.inputRead inv.sourceValid (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega)
      · rw [BitVec.ofNat_add, ← BitVec.add_assoc, dest]
        exact Writable.window (fun p hit => inv.stackWrite p (local_inside inv.stackValid .base p hit))
          (local_valid inv.stackValid .base) (8 * i) 8 (by change 8 * i + 8 ≤ 96; omega))
  have memory := copy_prefix s .rdx .rsp 0 192 (fun i => if i = 0 then 3 else 4) (fun _ => 8) 12
    before.live (by decide) (by decide) (by
      intro i hi j
      rw [before.input, dest, Nat.zero_add]
      apply caller_outside_delta _ (local_valid inv.stackValid .base)
      intro capture
      have hit : (source inv.cpu).Contains
          ((source inv.cpu).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ inv.sourceValid _ (by change 8*i + j.val < 96; have := j.isLt; omega)
      exact inv.stackInput _ ⟨local_inside inv.stackValid .base _ capture, hit⟩)
  have m : out.mem = writes s.mem (localRegion inv.cpu .base).base
      (fun i => s.mem.readSize .q ((source inv.cpu).base + BitVec.ofNat 64 (0 + 8 * i))) 12 := by
    rw [show out.mem = _ from memory.memory, before.input, dest]
  have second := fragment_replay capture_decodes before.pc
    (first.keeps_code (inv.code .wrapper) (inv.image .wrapper)) (inv.code .wrapper)
    (scalar_grants (has_no_neg (by decide +kernel)) rights) control.live
  have path := first.append second
  refine ⟨path, ⟨?_, control.live, ?_, ?_, ?_, ?_, ?_, ?_, (Shared.entry inv).progress path⟩⟩
  · rw [show out.rip = _ from control.pc, before.pc, BitVec.add_assoc]
    rfl
  · exact (control.regs _ (by decide)).trans before.rsp
  · exact (control.regs _ (by decide)).trans before.output
  · exact (control.regs _ (by decide)).trans before.scalar
  · exact (control.regs _ (by decide)).trans before.field
  · intro i
    have fromSource := copied_value m (4 * i.val) (by have := i.isLt; omega)
    have bytes : 8 * (4 * i.val) = 32 * i.val := by omega
    rw [bytes, Nat.zero_add] at fromSource
    refine fromSource.trans (Secp256k1PointAdd.X86_64.read_value_agree (m := s.mem) (n := inv.cpu.mem) inv.sourceValid (32 * i.val)
      (by change 32 * i.val + 32 ≤ 96; have := i.isLt; omega) ?_)
    intro p hit
    have apart : ¬(spill inv.cpu).Contains p :=
      fun spilled => inv.stackInput p ⟨spill_inside inv.stackValid p spilled, hit⟩
    have delta := caller_outside_delta _ (spill_valid inv.stackValid) p apart
    rw [spill_base] at delta
    rw [before.memory]
    exact Crypto.P256.ModMul.X86_64.pushed_byte _ _ delta
  · intro p outside
    exact (copied_frame (local_valid inv.stackValid .base) rfl _ m p outside).trans
      (congrArg (fun mem : Mem => mem.read p) before.memory)

end Discv5.Imported.Secp256k1PointMul.X86_64
