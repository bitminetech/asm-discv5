import Proofs.Discv5ShellOpenARM64MacOSSlots

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ENREndpoint.ARM64 (read64_same read32_same allPerm_same)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable [host : Host] {ep : UDPEndpoint} {owner s t u : State} {c : Environment} {op : Operation}

def displacement (op : Operation) : Address :=
  (route .pinned op).stub - linkBase .pinned - BitVec.ofNat 64 ((callSite op).val * 4)

def entered (owner s : State) (op : Operation) : State :=
  (s.writeReg64 .lr (pcAt owner.pc (linkSlot op))).setPC (stub owner.pc op)

def gate (owner s : State) (c : Environment) (op : Operation) :=
  atApi owner (entered owner s op) c op

def finish (owner s : State) (c : Environment) (op : Operation) :=
  resume c op (gate owner s c op)

omit host in
theorem branch_decoded (op : Operation) : decoded (callSite op) = some (.bl (displacement op)) := by
  cases op <;> decide +kernel

omit host in
theorem branch_address (base : Address) (op : Operation) :
    pcAt base (callSite op) + displacement op = stub base op ∧
    pcAt base (callSite op) + 4 = pcAt base (linkSlot op) := by
  simp only [pcAt, BitVec.add_assoc, stub, slide, displacement]
  constructor <;> congr 1 <;> cases op <;> decide +kernel

theorem gate_work {v} (e : Entry ep owner) (w : Working owner s v) (c : Environment) (op : Operation) :
    Working owner (gate owner s c op) v :=
  api_working e (s := entered owner s op) (w.same rfl w.running rfl rfl rfl rfl) c op

theorem gate_entry {v} (e : Entry ep owner) (w : Working owner s v)
    (loan : NativeLoan owner (gate owner s c op) op) : ApiEntry owner (gate owner s c op) op := by
  have work := gate_work e w c op
  refine ⟨work.running, ?_, ?_, work.stack, by rw [work.stack]; exact local_aligned e,
    loan, systemRegion e work.frame (errno_write owner)⟩
  · unfold gate atApi
    split
    · rfl
    · rename_i ready
      change initialTarget owner.pc op = _
      exact if_neg ready
  · unfold gate atApi; split <;> rfl

theorem gate_saved (owner s : State) (c : Environment) (op : Operation) (r : BitVec 5)
    (kept : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 22 ∨ r = 23 ∨ r = 24) :
    (gate owner s c op).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  unfold gate atApi
  rcases kept with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> rfl

theorem gate_memory (e : Entry ep owner) (s : State) (c : Environment) (op : Operation)
    {a : Address} (inside : (frame owner).Contains a) :
    (gate owner s c op).mem.cells a = s.mem.cells a :=
  api_caller e _ c op (by simp [callerWrites]) inside

theorem finish_link (owner s : State) (c : Environment) (op : Operation) :
    (finish owner s c op).pc = pcAt owner.pc (linkSlot op) := by
  unfold finish gate atApi; split <;> rfl

theorem finish_kept (owner s : State) (c : Environment) (op : Operation) (r : BitVec 5)
    (kept : r = 22 ∨ r = 23 ∨ r = 24) :
    (finish owner s c op).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  unfold finish gate atApi
  rcases kept with rfl | rfl | rfl <;> split <;> rfl

theorem finish_result (owner s : State) (c : Environment) (op : Operation) :
    (finish owner s c op).readReg32 .x0 = (returned c.toExchange op).truncate 32 := by
  change (resultReg c op).truncate 32 = _
  unfold resultReg
  split
  · rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and, if_true]

end Discv5.ShellOpen.ARM64.MacOS
