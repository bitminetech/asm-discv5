import ImportedProofs.Secp256k1PointAdd.Projective
import ImportedProofs.Secp256k1PointAdd.X86_64.Exit

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open ARM64 (plan_values)

def inputPoint {base : Val} (inv : Invocation base) (input : Input) : Point FieldElement :=
  pointAt inv.cpu.mem (source inv.cpu input).base

def outputPoint {base : Val} (inv : Invocation base) (out : Cpu) : Point FieldElement :=
  pointAt out.mem (destination inv.cpu).base

structure Output {base : Val} (inv : Invocation base) (out : Cpu) : Prop where
  value : outputPoint inv out = calculate (inputPoint inv .first) (inputPoint inv .second)
  reducedX : ValueAt out.mem (destination inv.cpu).base < prime
  reducedY : ValueAt out.mem ((destination inv.cpu).base + 32#64) < prime
  reducedZ : ValueAt out.mem ((destination inv.cpu).base + 64#64) < prime

theorem Output.adds {base : Val} {inv : Invocation base} {out : Cpu} (h : Output inv out) :
    Adds (inputPoint inv .first) (inputPoint inv .second) (outputPoint inv out) := by
  rw [h.value]
  exact calculate_adds _ _ (inv.point .first) (inv.point .second)

def instructionCount : Nat := 4814

structure TraceStages {base : Val} (inv : Invocation base) (events : List Event) (out : Cpu) : Prop where
  decompose : ∃ body bodyEvents,
    BodyWalk inv stageSites (enteredAt inv.cpu) bodyEvents body ∧
    BodyState inv body (base + BitVec.ofNat 64 bodyEnd) ∧
    Published inv body (publishedAt body) ∧
    out = returnedAt (publishedAt body) ∧
    events = ((publicEvents entry inv.cpu ++ bodyEvents) ++ publicEvents publish body) ++
      publicEvents unwind (publishedAt body)

structure SerialEffect {base : Val} (inv : Invocation base) (events : List Event) (out : Cpu) : Prop where
  run : LinkedReplay (familyAt base) inv.authority inv.cpu events out
  steps : events.length = instructionCount
  returned : ReturnedToCaller inv.cpu out
  output : Output inv out
  frame : ∀ p, ¬ (stack inv.cpu).Contains p → ¬ (destination inv.cpu).Contains p →
    out.mem.read p = inv.cpu.mem.read p
  phases : TraceStages inv events out

private theorem events_length (code : List Instr) (s : Cpu) :
    (publicEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [publicEvents, List.length_cons, ih]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem execute_serial {base : Val} (inv : Invocation base) : ∃ events out, SerialEffect inv events out := by
  obtain ⟨first, input, view, spilled⟩ := entered inv
  obtain ⟨map, arithmetic, x, y, z⟩ := plan_values (inputPoint inv .first) (inputPoint inv .second)
  rw [← stage_order] at arithmetic
  obtain ⟨body, bodyEvents, run, count, bodyState, values, walk, mem⟩ :=
    run_body inv stageSites (fun _ h => h) complete_sites input
      (fun i => first.keeps_code (inv.code i) (inv.image i)) view arithmetic
  have saved (p : Val) (hp : (spills inv.cpu).Contains p) :
      body.mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory inv.cpu 6).read p := by
    have noNested : ¬ (nested inv.cpu).Contains p :=
      fun hit => regionSlices_disjoint _ 0 56 512 48 inv.stackValid
        (by decide) (by decide : 512 + 48 ≤ 560) p ⟨hit, hp⟩
    have noSlot (slot : Slot) : ¬ (stackSlot inv.cpu slot).Contains p :=
      fun hit => regionSlices_disjoint _ (56 + slot.offset) 32 512 48 inv.stackValid
        ((slot_fits slot).trans (by decide : 504 ≤ 512)) (by decide : 512 + 48 ≤ 560) p ⟨hit, hp⟩
    exact (mem p noNested noSlot).trans (spilled p hp)
  have frontRun := first.append run
  obtain ⟨publishReplay, publishedState⟩ :=
    published inv bodyState (frontRun.keeps_code (inv.code .wrapper) (inv.image .wrapper))
  have written := frontRun.append publishReplay
  obtain ⟨leaveReplay, caller, sameMem⟩ := returned inv bodyState publishedState
    (written.keeps_code (inv.code .wrapper) (inv.image .wrapper)) saved
  let out := returnedAt (publishedAt body)
  have final := written.append leaveReplay
  have readX := values .x3 _ x
  have readY := values .y3 _ y
  have readZ := values .z3 _ z
  have vx : ValueAt out.mem (destination inv.cpu).base = ValueAt body.mem (stackSlot inv.cpu .x3).base := by
    rw [sameMem, slot_base]
    have h := publishedState.values 0
    rw [publication_base] at h
    simpa only [show (BitVec.ofNat 64 (32 * (0 : Fin 3).val)) = 0#64 from rfl, BitVec.add_zero] using h
  have vy : ValueAt out.mem ((destination inv.cpu).base + 32#64) = ValueAt body.mem (stackSlot inv.cpu .y3).base := by
    rw [sameMem, slot_base]
    have h := publishedState.values 1
    rw [publication_base, BitVec.add_assoc] at h
    exact h
  have vz : ValueAt out.mem ((destination inv.cpu).base + 64#64) = ValueAt body.mem (stackSlot inv.cpu .z3).base := by
    rw [sameMem, slot_base]
    have h := publishedState.values 2
    rw [publication_base, BitVec.add_assoc] at h
    exact h
  refine ⟨_, out, ⟨final, ?_, caller, ⟨?_, vx.symm ▸ readX.1, vy.symm ▸ readY.1, vz.symm ▸ readZ.1⟩,
    ?_, ⟨body, bodyEvents, walk, bodyState, publishedState, rfl, rfl⟩⟩⟩
  · rw [List.length_append, List.length_append, List.length_append, count, body_cost,
      events_length, events_length, events_length]
    rfl
  · unfold outputPoint pointAt montgomeryPoint
    rw [vx, vy, vz, readX.2, readY.2, readZ.2]
  · intro p outsideStack outsidePoint
    rw [sameMem]
    exact (publishedState.frame p outsidePoint).trans (bodyState.readonly p outsideStack)

end Discv5.Imported.Secp256k1PointAdd.X86_64
