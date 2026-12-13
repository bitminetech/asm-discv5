import ImportedProofs.Secp256k1PointAdd.Projective
import ImportedProofs.Secp256k1PointAdd.RISCV64.Platform

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open ARM64 (SlotMap initialMap plan_values)

theorem stack_storage_separate (s : CPU) (h : (stack s).Valid) :
    (childDataStack s).Disjoint (spillRegion s) ∧
    ∀ slot, (slotRegion s slot).Disjoint (spillRegion s) := by
  constructor
  · exact regionSlices_disjoint _ 0 32 480 104 h (by decide) (by decide : 480 + 104 ≤ 592)
  · intro slot
    exact regionSlices_disjoint _ _ 32 480 104 h (slot_fit slot) (by decide : 480 + 104 ≤ 592)

theorem run_sites_platform {base : Addr} {inv : Invocation base} (sites : List (Stage × Nat))
    (included : ∀ q ∈ sites, q ∈ stageSites) {s : CPU} {start stop : Nat}
    (threaded : threads start stop sites = true)
    (state : BodyState inv s (base + BitVec.ofNat 64 start))
    {map next : SlotMap} (view : LocalView inv.cpu s.mem map)
    (plan : ARM64.runPlan map (sites.map Prod.fst) = some next)
    (r : Reg) (known : r = 3#5 ∨ r = 4#5) :
    (runSites sites s).reg r = s.reg r := by
  induction sites generalizing s start map with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨stage, offset⟩ := head
    simp only [threads, Bool.and_eq_true, beq_iff_eq] at threaded
    obtain ⟨rfl, later⟩ := threaded
    change (ARM64.applyMap map stage).bind (fun middle => ARM64.runPlan middle (tail.map Prod.fst)) = some next at plan
    obtain ⟨middle, updated, trailing⟩ := Option.bind_eq_some_iff.mp plan
    have here := included _ List.mem_cons_self
    obtain ⟨_, nextState, nextView, _⟩ := stage_step here state view updated
    change (runSites tail (stageRun stage offset s)).reg r = _
    exact (ih (fun x h => included x (List.mem_cons_of_mem _ h)) later nextState nextView trailing).trans
      (platform_stage here state.pc r known)

def finishedAt (s : CPU) := finish (runSites stageSites (enteredAt s))

def trace (s : CPU) : List (List Access) :=
  observations entry s ++ siteTrace stageSites (enteredAt s) ++
    observations leave (runSites stageSites (enteredAt s))

def stepBound := 6976

structure Output {base : Addr} (inv : Invocation base) (s : CPU) : Prop where
  value : pointAt s.mem (destination inv.cpu).base = calculate (pointAt inv.cpu.mem (source inv.cpu .first).base)
    (pointAt inv.cpu.mem (source inv.cpu .second).base)
  x : ValueAt s.mem (destination inv.cpu).base < prime
  y : ValueAt s.mem ((destination inv.cpu).base + 32#64) < prime
  z : ValueAt s.mem ((destination inv.cpu).base + 64#64) < prime

theorem Output.adds {base : Addr} {inv : Invocation base} {s : CPU} (h : Output inv s) :
    Adds (pointAt inv.cpu.mem (source inv.cpu .first).base)
      (pointAt inv.cpu.mem (source inv.cpu .second).base) (pointAt s.mem (destination inv.cpu).base) := by
  rw [h.value]
  exact calculate_adds _ _ (inv.point .first) (inv.point .second)

structure SerialEffect {base : Addr} (inv : Invocation base) : Prop where
  replay : Replay (familyAt base) inv.cpu (trace inv.cpu) (finishedAt inv.cpu)
  steps : (trace inv.cpu).length = stepBound
  output : Output inv (finishedAt inv.cpu)
  pc : (finishedAt inv.cpu).pc = inv.cpu.reg 1
  sp : (finishedAt inv.cpu).reg 2 = inv.cpu.reg 2
  savedRegs : ∀ slot ∈ frameSlots, (finishedAt inv.cpu).reg slot.register = inv.cpu.reg slot.register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → (finishedAt inv.cpu).reg r = inv.cpu.reg r
  frame : ∀ p, ¬ (stack inv.cpu).Contains p → ¬ (destination inv.cpu).Contains p →
    (finishedAt inv.cpu).mem.cells p = inv.cpu.mem.cells p

attribute [local irreducible] runSites enteredAt finish ValueAt

set_option maxRecDepth 16000 in
set_option maxHeartbeats 750000 in
private theorem publish_output {base : Addr} {inv : Invocation base} {s : CPU} {pc} {map : SlotMap}
    (state : BodyState inv s pc) (bodyView : LocalView inv.cpu s.mem map)
    (x : map .x3 = some (calculate (pointAt inv.cpu.mem (source inv.cpu .first).base)
    (pointAt inv.cpu.mem (source inv.cpu .second).base)).x)
    (y : map .y3 = some (calculate (pointAt inv.cpu.mem (source inv.cpu .first).base)
    (pointAt inv.cpu.mem (source inv.cpu .second).base)).y)
    (z : map .z3 = some (calculate (pointAt inv.cpu.mem (source inv.cpu .first).base)
    (pointAt inv.cpu.mem (source inv.cpu .second).base)).z) :
    Output inv (finish s) := by
  have memory := finish_memory state
  have readAt (i : Nat) (fits : i + 4 ≤ 12) :
      ValueAt (finish s).mem ((destination inv.cpu).base + BitVec.ofNat 64 (8 * i)) =
        ValueAt s.mem ((resultSlots inv.cpu).base + BitVec.ofNat 64 (8 * i)) := by
    have h := copied_value (before := s.mem) (after := (finish s).mem)
      (dst := (destination inv.cpu).base) (src := (resultSlots inv.cpu).base) (offset := 0)
      (by simpa only [Nat.zero_add] using memory) i fits
    simpa only [Nat.zero_add] using h
  have rx := readAt 0 (by decide)
  have ry := readAt 4 (by decide)
  have rz := readAt 8 (by decide)
  change ValueAt (finish s).mem ((destination inv.cpu).base + 0#64) =
    ValueAt s.mem ((resultSlots inv.cpu).base + 0#64) at rx
  rw [BitVec.add_zero, BitVec.add_zero, result_slots_base] at rx
  change ValueAt (finish s).mem (destination inv.cpu).base =
    ValueAt s.mem (inv.cpu.reg 2 - 560#64 + BitVec.ofNat 64 Slot.x3.offset) at rx
  rw [← slot_base inv.cpu .x3] at rx
  change ValueAt (finish s).mem ((destination inv.cpu).base + 32#64) =
    ValueAt s.mem ((resultSlots inv.cpu).base + 32#64) at ry
  rw [result_slots_base, BitVec.add_assoc] at ry
  change ValueAt (finish s).mem ((destination inv.cpu).base + 32#64) =
    ValueAt s.mem (inv.cpu.reg 2 - 560#64 + BitVec.ofNat 64 Slot.y3.offset) at ry
  rw [← slot_base inv.cpu .y3] at ry
  change ValueAt (finish s).mem ((destination inv.cpu).base + 64#64) =
    ValueAt s.mem ((resultSlots inv.cpu).base + 64#64) at rz
  rw [result_slots_base, BitVec.add_assoc] at rz
  change ValueAt (finish s).mem ((destination inv.cpu).base + 64#64) =
    ValueAt s.mem (inv.cpu.reg 2 - 560#64 + BitVec.ofNat 64 Slot.z3.offset) at rz
  rw [← slot_base inv.cpu .z3] at rz
  have vx := bodyView .x3 _ x
  have vy := bodyView .y3 _ y
  have vz := bodyView .z3 _ z
  change ValueAt (finish s).mem (destination inv.cpu).base = slotValue inv.cpu s.mem .x3 at rx
  change ValueAt (finish s).mem ((destination inv.cpu).base + 32#64) = slotValue inv.cpu s.mem .y3 at ry
  change ValueAt (finish s).mem ((destination inv.cpu).base + 64#64) = slotValue inv.cpu s.mem .z3 at rz
  refine ⟨?_, rx.symm ▸ vx.1, ry.symm ▸ vy.1, rz.symm ▸ vz.1⟩
  unfold pointAt montgomeryPoint
  rw [rx, ry, rz, vx.2, vy.2, vz.2]
  rfl

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1500000 in
theorem serial {base : Addr} (inv : Invocation base) : SerialEffect inv := by
  let start := enteredAt inv.cpu
  let body := runSites stageSites start
  have initial := entry_state inv
  let first := pointAt inv.cpu.mem (source inv.cpu .first).base
  let second := pointAt inv.cpu.mem (source inv.cpu .second).base
  obtain ⟨map, plan, x, y, z⟩ := plan_values first second
  have planned : ARM64.runPlan (initialMap first second) (stageSites.map Prod.fst) = some map :=
    (congrArg (ARM64.runPlan (initialMap first second)) stage_order).trans plan
  obtain ⟨bodyRun, bodyCount, bodyState, bodyView, bodyFrame⟩ :=
    run_body inv stageSites (fun _ h => h) complete_sites initial.1 initial.2 planned
  have ended := finish_replay bodyState
  have spill (p : Addr) (hit : (spillRegion inv.cpu).Contains p) :
      body.mem.cells p = (savedMemory inv.cpu).cells p := by
    obtain ⟨scratch, slots⟩ := stack_storage_separate inv.cpu inv.stackRead.extent
    exact (bodyFrame p (fun bad => scratch p ⟨bad, hit⟩)
      (fun i bad => slots i p ⟨bad, hit⟩)).trans (entered_spill inv p hit)
  obtain ⟨stackEval, pc, saved⟩ := finish_abi bodyState spill
  have output : Output inv (finish body) := publish_output bodyState bodyView x y z
  refine ⟨((entry_replay inv).append bodyRun).append ended, ?_, output, pc, stackEval, saved, ?_, ?_⟩
  · simp only [trace, List.length_append, observations_length, bodyCount, body_cost]
    rfl
  · intro r platform
    exact (platform_exit body r platform).trans
      ((run_sites_platform stageSites (fun _ h => h) complete_sites initial.1 initial.2 planned r platform).trans
        (platform_entry inv.cpu r platform))
  · intro p stackOutside outputOutside
    change (finish body).mem.cells p = _
    rw [finish_memory bodyState, writeWords_outside _ _ _ _ _ (caller_outside_delta _ inv.outputWrite.extent _ outputOutside)]
    exact bodyState.frame p stackOutside

end Discv5.Imported.Secp256k1PointAdd.RISCV64
