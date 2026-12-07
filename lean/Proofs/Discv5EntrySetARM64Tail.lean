import Proofs.Discv5EntrySetARM64Flow

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt write_other)
open Discv5.Bucket.ARM64 (Access)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def countUpdated (initial : State) (m : Memory) : Memory :=
  m.write64 (countAddress initial) (BitVec.ofNat 64 (count initial + 1))

def outputMemory (s : State) : Outcome → Memory
  | .full => spilled s
  | .replaced i => installMemory s i (spilled s)
  | .inserted i => installMemory s i (countUpdated s (shiftTail s (count s) (count s - i) (spilled s)))

theorem Context.positioned {s u : State} {i : Nat} (context : Context s u i) :
    (positioned s.pc u).readReg64 (.gpr 26) = slotAddress s i := by
  change updateSlot u = _
  unfold updateSlot slotAddress tableAddress
  rw [context.1, context.2.2.2.2.2, BitVec.ofNat_mul, BitVec.mul_comm]
  rfl

theorem install_execution {s u : State} (checked : CheckedCopy) (entry : Entry s)
    {i : Nat} (fit : i < capacity) (context : Context s u i) (pc : u.pc = sitePC s.pc 57)
    (live : u.status = .Running) (sp : u.sp = (stack s).base) (frame : DataFrame s u.mem) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc = sitePC s.pc 71 ∧
      t.status = .Running ∧ t.sp = (stack s).base ∧ t.mem = installMemory s i u.mem ∧ DataFrame s t.mem ∧
      events = ([57,58,59,60].map (marked s)) ++ installTrace s i := by
  let ready := positioned s.pc u
  have aligned : ready.sp.toNat % 16 = 0 := by change u.sp.toNat % 16 = 0; rw [sp]; exact stack_aligned entry
  have pre := position_slot entry (frame.caller_image entry) live pc
  have loan : WriteReady s ready i := ⟨rfl, live, frame, aligned, context.positioned,
    context.2.1, context.2.2.1, context.2.2.2.1, context.2.2.2.2.1⟩
  obtain ⟨t, events, run, here, running, mem, data, rsp, actual⟩ := write_slot checked entry fit loan
  exact ⟨t, _, pre.append run, here, running, rsp.trans sp, mem, data, congrArg _ actual⟩

theorem count_execution {s u : State} (entry : Entry s) {i : Nat}
    (context : Context s u i) (pc : u.pc = sitePC s.pc 55)
    (live : u.status = .Running) (frame : DataFrame s u.mem)
    (countReg : u.readReg64 (.gpr 25) = BitVec.ofNat 64 (count s)) :
    let t := countStored s.pc u
    Replay s.pc (continuation s) u [marked s 55, .caller ⟨sitePC s.pc 56, none, some (countAddress s, 8)⟩] t ∧
      Context s t i ∧ DataFrame s t.mem ∧ t.mem = countUpdated s u.mem := by
  obtain ⟨path, preserves⟩ := increment_count entry frame live pc context.1
  refine ⟨path, context.keep ?_, preserves, ?_⟩
  · intro r lo hi
    have different : r ≠ 25#5 := by intro equal; subst r; contradiction
    exact write_other u 25 r _ (sitePC s.pc 56) different
  · change u.mem.write64 (u.readReg64 (.gpr 19) + BitVec.ofNat 64 countOffset)
      (u.readReg64 (.gpr 25) + 1) = _
    unfold countUpdated
    rw [context.1, countReg, BitVec.ofNat_add]
    rfl

theorem append_to_count {s u : State} (entry : Entry s) {i : Nat}
    (start : u.pc = sitePC s.pc 38) (live : u.status = .Running) (frame : DataFrame s u.mem)
    (context : Context s u i) (countReg : u.readReg64 (.gpr 25) = BitVec.ofNat 64 (count s))
    (room : count s < capacity) :
    ∃ t trace, Replay s.pc (continuation s) u trace t ∧ t.pc = sitePC s.pc 55 ∧ Context s t i ∧
      t.status = .Running ∧ t.mem = u.mem ∧ t.sp = u.sp ∧
      t.readReg64 (.gpr 25) = BitVec.ofNat 64 (count s) ∧ trace = [38,39,40].map (marked s) := by
  let v := capacityState s.pc 40 u
  have fit := entry.countBound
  change count s ≤ 16 at fit
  have under : ¬ capacity ≤ (u.readReg64 (.gpr 25)).toNat := by
    rw [countReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.not_le_of_lt room
  have here : v.pc = sitePC s.pc 40 := by unfold v capacityState capacityTarget compareCapacity; rw [if_neg under]; rfl
  have prefixRun := append_capacity entry frame live start
  have edge := jump_at (s := v) (i:=40) (next:=55) entry (frame.caller_image entry) live here 60 rfl
    (site_add _ _ _ _ (by decide))
  exact ⟨_, _, prefixRun.append edge, rfl, context, live, rfl, rfl, countReg, rfl⟩

theorem insert_to_count {s u : State} (checked : CheckedCopy) (entry : Entry s)
    {i : Nat} (start : u.pc = sitePC s.pc 41) (live : u.status = .Running) (frame : DataFrame s u.mem)
    (context : Context s u i) (countReg : u.readReg64 (.gpr 25) = BitVec.ofNat 64 (count s))
    (sp : u.sp = (stack s).base) (room : count s < capacity) (fits : i ≤ count s) :
    ∃ t trace, Replay s.pc (continuation s) u trace t ∧ t.pc = sitePC s.pc 55 ∧ Context s t i ∧
      t.status = .Running ∧ t.mem = shiftTail s (count s) (count s - i) u.mem ∧ t.sp = u.sp ∧
      t.readReg64 (.gpr 25) = BitVec.ofNat 64 (count s) ∧ DataFrame s t.mem ∧
      trace = ([41,42,43].map (marked s)) ++ shiftRetirement s (count s) (count s - i) := by
  let v := capacityState s.pc 43 u
  have fit := entry.countBound
  change count s ≤ 16 at fit
  have under : ¬ capacity ≤ (u.readReg64 (.gpr 25)).toNat := by
    rw [countReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.not_le_of_lt room
  have here : v.pc = sitePC s.pc 43 := by unfold v capacityState capacityTarget compareCapacity; rw [if_neg under]; rfl
  let w := writeAt v 26 (v.readReg64 (.gpr 25)) (sitePC s.pc 44)
  have move := move_at (s := v) (i:=43) (next:=44) entry
    (frame.caller_image entry) live here 26 25 (by decide) rfl (site_add _ _ _ _ (by decide))
  have split : i + (count s - i) = count s := by omega
  have aligned : w.sp.toNat % 16 = 0 := by change u.sp.toNat % 16 = 0; rw [sp]; exact stack_aligned entry
  have ready : ShiftReady s w (i + (count s - i)) i := by
    rw [split]
    exact ⟨rfl, context.1, countReg, context.2.2.2.2.2, frame, live, aligned⟩
  obtain ⟨t, trace, loop, outPC, outLive, mem, outFrame, outSP, traceEq, kept⟩ :=
    shift_loop checked entry i (count s - i) (by rw [split]; exact room) ready
  rw [split] at mem traceEq
  have unchanged (r : BitVec 5) (lo : 19 ≤ r.toNat) (hi : r.toNat ≤ 25) :
      t.readReg64 (.gpr r) = u.readReg64 (.gpr r) := by
    have different : r ≠ 26#5 := by intro h; subst r; contradiction
    exact (kept r lo hi).trans (write_other v 26 r _ (sitePC s.pc 44) different)
  exact ⟨t, _, (insertion_capacity entry frame live start).append (move.append loop), outPC,
    context.keep (fun r lo hi => unchanged r lo (by omega)), outLive, mem, outSP,
    (unchanged 25 (by decide) (by decide)).trans countReg, outFrame, congrArg (fun a => ([41,42,43].map (marked s)) ++ a) traceEq⟩

end Discv5.EntrySet.ARM64
