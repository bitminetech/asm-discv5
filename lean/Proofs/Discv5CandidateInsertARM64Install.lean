import Proofs.Discv5CandidateInsertARM64ShiftRun

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.Model.NodeCount.ARM64 (writeAt write_read write_mem)
open Discv5.Copy.ARM64 (readBytes)

private theorem place_madd {initial s : State} (entry : Entry initial) (ready : Cursor initial 49 s) :
    let value := s.readReg64 (.gpr 19) + s.readReg64 (.gpr 21) * s.readReg64 (.gpr 17)
    let t := writeAt s 23 value (sitePC initial.pc 50)
    Replay initial.pc (returnPC initial) s [event initial.pc 49] t ∧ Cursor initial 50 t := by
  apply ready.write entry 23 _ none
  · change writeAt s 23 _ (s.pc + 4#64) = _
    rw [ready.here, site_add initial.pc 49 50 4#64 rfl]
  · exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) ready.here

def placeArguments (base : Address) : List Access :=
  [event base 48, event base 49, event base 50, event base 51, event base 52, event base 53]

structure PlaceReady (initial before : State) (index : Nat) (current : State) : Prop where
  args : CopyArgs initial current 54 (slot initial index) (node initial) 104
  memory : current.mem = before.mem
  lookupReg : current.readReg64 (.gpr 19) = lookup initial
  slotReg : current.readReg64 (.gpr 23) = slot initial index

set_option maxHeartbeats 650000 in
theorem prepare_place {initial s : State} {index : Nat} (entry : Entry initial)
    (ready : Placement initial s index) (data : DataFrame initial s.mem) (bound : index < capacity) :
    ∃ t, Replay initial.pc (returnPC initial) s (placeArguments initial.pc) t ∧ PlaceReady initial s index t := by
  let t49 := writeAt s 17 112 (sitePC initial.pc 49)
  let t50 := writeAt t49 23 (t49.readReg64 (.gpr 19) +
    t49.readReg64 (.gpr 21) * t49.readReg64 (.gpr 17)) (sitePC initial.pc 50)
  let t51 := writeAt t50 23 (t50.readReg64 (.gpr 23) + 56#64) (sitePC initial.pc 51)
  let t52 := writeAt t51 0 (t51.readReg64 (.gpr 23)) (sitePC initial.pc 52)
  let t53 := writeAt t52 1 (t52.readReg64 (.gpr 20)) (sitePC initial.pc 53)
  let t54 := writeAt t53 2 104 (sitePC initial.pc 54)
  have first := ready.cursor.constant (j := 49) entry 17 112 (by decide) rfl rfl
  have at49 : Cursor initial 49 t49 := first.2
  have scale := place_madd entry at49
  have at50 : Cursor initial 50 t50 := scale.2
  have offset := at50.add (j := 51) entry 23 23 56 (by decide) rfl rfl
  have at51 : Cursor initial 51 t51 := offset.2
  have dst := at51.move (j := 52) entry 0 23 (by decide) rfl rfl
  have at52 : Cursor initial 52 t52 := dst.2
  have src := at52.move (j := 53) entry 1 20 (by decide) rfl rfl
  have at53 : Cursor initial 53 t53 := src.2
  have size := at53.constant (j := 54) entry 2 104 (by decide) rfl rfl
  have value : t51.readReg64 (.gpr 23) = slot initial index := by
    simp [t51, t50, t49, write_read]
    rw [show s.readReg64 (.gpr 19#5) = lookup initial from ready.lookupReg,
      show s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 index from ready.indexReg]
    exact scaled_slot initial index
  have memory : t54.mem = s.mem := by simp only [t54, t53, t52, t51, t50, t49, write_mem]
  have valid : (Region.mk (slot initial index) 104).Valid := by
    have full := slot_valid entry bound
    change (slot initial index).toNat + 112 ≤ 2^64 at full
    change (slot initial index).toNat + 104 ≤ 2^64
    omega
  have inside := fun p h => slot_contains entry bound (by decide : 104 ≤ 112) (p := p) h
  have separate : ∀ p, Discv5.Zero.ARM64.Within (node initial) 104 p →
      ¬Discv5.Zero.ARM64.Within (slot initial index) 104 p := by
    intro p readable written
    obtain ⟨j, hj, source⟩ := readable
    exact (entry.writableSeparate _ (by simp)).2 p
      (source.symm ▸ offset_in entry.nodeValid hj) (inside p written)
  refine ⟨t54, first.1.append (scale.1.append (offset.1.append (dst.1.append (src.1.append size.1)))),
    ⟨⟨size.2, memory.symm ▸ data, ready.stack, ?_, ?_, rfl, entry.nodeValid, valid, entry.nodeRead,
      slot_write entry bound (by decide), inside, separate⟩, memory, ?_, ?_⟩⟩
  · exact value
  · simpa [t54, t53, t52, t51, t50, t49, write_read] using ready.nodeReg
  · simpa [t54, t53, t52, t51, t50, t49, write_read] using ready.lookupReg
  · simpa [t54, t53, t52, write_read] using value

def placeTrace (initial : State) (index : Nat) : List Access :=
  placeArguments initial.pc ++ copyTrace initial.pc 54 (slot initial index) (node initial) 104

structure Placed (initial current : State) (index : Nat) : Prop where
  cursor : Cursor initial 55 current
  frame : DataFrame initial current.mem
  stack : current.sp = (Discv5.CandidateInsert.ARM64.frame initial).base
  lookupReg : current.readReg64 (.gpr 19) = lookup initial
  slotReg : current.readReg64 (.gpr 23) = slot initial index

theorem place_node {initial s : State} {index : Nat} (copy : CheckedCopy) (entry : Entry initial)
    (ready : Placement initial s index) (data : DataFrame initial s.mem) (bound : index < capacity) :
    ∃ t, Replay initial.pc (returnPC initial) s (placeTrace initial index) t ∧ Placed initial t index ∧
      t.mem = s.mem.writeBytes (slot initial index) (readBytes s.mem (node initial) 104) := by
  obtain ⟨u, step, setup⟩ := prepare_place entry ready data bound
  obtain ⟨t, call, copied⟩ := call_copy copy entry setup.args (next := 55) (-11992) rfl rfl
    (linked_targets initial.pc).2.2.2.2
  refine ⟨t, step.append call, ⟨copied.cursor, copied.frame, copied.stack.trans setup.args.stack,
    (copied.kept 19 (by decide) (by decide)).trans setup.lookupReg,
    (copied.kept 23 (by decide) (by decide)).trans setup.slotReg⟩, ?_⟩
  rw [copied.memory, setup.memory]

end Discv5.CandidateInsert.ARM64
