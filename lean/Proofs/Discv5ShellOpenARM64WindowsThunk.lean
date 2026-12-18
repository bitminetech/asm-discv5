import Proofs.Discv5ActionARM64Scalar
import Proofs.Discv5ShellOpenARM64WindowsMemory

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same allPerm_same read32_same)

variable {ep : UDPEndpoint} {owner s : State} {c : Environment} {old : Option UInt32}

theorem stub_region (s : State) (op : Operation) : stubRegion s op ∈ executableRegions s :=
  List.mem_append_right _ (List.mem_map_of_mem (imported op))

theorem iat_region (s : State) (op : Operation) : iatRegion s op ∈ readableRegions s :=
  List.mem_append_right _ (List.mem_map_of_mem (imported op))

theorem slot_read (e : Entry ep owner) (fr : Frame owner s) (op : Operation) :
    ReadLoan owner s (iatSlot op owner.pc) 8 ∧ s.mem.read64 (iatSlot op owner.pc) = api owner op := by
  obtain ⟨valid, _, grant⟩ := e.slots op
  refine ⟨⟨fun i h => ⟨_, iat_region owner op, offset_in valid h⟩, fr.2.2 _ _ grant⟩, ?_⟩
  apply read64_same
  intro i h
  apply fr.1
  rintro ⟨w, granted, inside⟩
  exact e.stableSlots op w granted _ (offset_in valid h) inside

theorem within_stub (e : Entry ep owner) (op : Operation) (i : Fin 3) :
    ∀ j < 4, (stubRegion owner op).Contains (stubPC owner.pc op i + BitVec.ofNat 64 j) :=
  offset_span (e.regions _ (List.mem_append_left _ (List.mem_append_left _ (stub_region owner op))))
    (off := i.val * 4) (by change i.val * 4 + 4 ≤ 12; omega)

theorem stub_loaded (e : Entry ep owner) (fr : Frame owner s) (op : Operation) :
    LoadedStub owner.pc s.mem op := by
  intro i
  obtain ⟨alignment, exec, word⟩ := e.stubs op i
  have same (j : Nat) (fits : j < 4) :
      s.mem.cells (stubPC owner.pc op i + BitVec.ofNat 64 j) =
      owner.mem.cells (stubPC owner.pc op i + BitVec.ofNat 64 j) :=
    frame_immutable e fr (List.mem_append_left _ (stub_region owner op)) (within_stub e op i j fits)
  exact ⟨alignment, (allPerm_same _ _ _ same).trans exec, (read32_same _ same).trans word⟩

theorem stub_fetch (e : Entry ep owner) (fr : Frame owner s) (op : Operation) (i : Fin 3)
    (pc : s.pc = stubPC owner.pc op i) (live : s.status = .Running) :
    StubFetch owner.pc s op i ∧ s.pc ≠ continuation owner := by
  refine ⟨⟨live, pc, ?_⟩, ?_⟩
  · rw [pc]
    exact fetch_stub (stub_loaded e fr op) i
  · intro returned
    apply e.returnOutside _ (stub_region owner op)
    rw [← returned, pc]
    simpa using within_stub e op i 0 (by decide)

private abbrev tmp : Reg := .gpr 16

def pageState (op : Operation) (owner s : State) : State :=
  (s.writeReg64 tmp ((stub op owner.pc &&& 0xfffffffffffff000) + 0x1000)).advancePC

def addressState (op : Operation) (owner s : State) : State :=
  ((pageState op owner s).writeReg64 tmp (api owner op)).advancePC

def apiState (op : Operation) (owner s : State) : State :=
  (addressState op owner s).setPC (api owner op)

theorem thunk (e : Entry ep owner) (fr : Frame owner s) (op : Operation)
    (pc : s.pc = stub op owner.pc) (live : s.status = .Running) :
    ∃ trace, Directed owner c s trace [] (apiState op owner s) old old ∧ trace.length = 3 := by
  let a := pageState op owner s
  let b := addressState op owner s
  have pc0 : s.pc = stubPC owner.pc op 0 := by simpa [stubPC] using pc
  have pc1 : a.pc = stubPC owner.pc op 1 := by
    change s.pc + 4 = _
    rw [pc]
    rfl
  have pc2 : b.pc = stubPC owner.pc op 2 := by
    change s.pc + 4 + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  obtain ⟨f0, run0⟩ := stub_fetch e fr op 0 pc0 live
  obtain ⟨f1, run1⟩ := stub_fetch (s := a) e (frame_same_memory rfl fr) op 1 pc1 live
  obtain ⟨f2, run2⟩ := stub_fetch (s := b) e (frame_same_memory rfl fr) op 2 pc2 live
  obtain ⟨loan, value⟩ := slot_read e (s := a) (frame_same_memory rfl fr) op
  have adrp : (userProgram owner.pc).evalInst (stubInstruction op 0) s = a := by
    change (s.writeReg64 tmp ((s.pc &&& 0xfffffffffffff000#64) + 0x1000#64)).advancePC = _
    rw [pc]
    rfl
  have load : (userProgram owner.pc).evalInst (stubInstruction op 1) a = b := by
    have granted : a.mem.canRead (a.readReg64 tmp + iatOffset op) 8 = true := loan.2
    change (Discv5.Action.ARM64.program owner.pc).evalInst
      (.ldr .W64 .X64 false tmp (.Offset tmp (iatOffset op))) a = _
    have step := Discv5.Action.ARM64.load_gpr owner.pc a 16 16 (iatOffset op) granted
    change _ = (a.writeReg64 tmp (a.mem.read64 (iatSlot op owner.pc))).advancePC at step
    rw [step, value]
    rfl
  refine ⟨_, .stub op 0 f0 run0 trivial (by intro h; exact ((by decide : (0 : Nat) ≠ 1) h).elim) rfl adrp
    (.stub op 1 f1 run1 loan (fun _ => rfl) rfl load
      (.stub op 2 f2 run2 trivial (by intro h; exact ((by decide : (2 : Nat) ≠ 1) h).elim) rfl ?_ (.done _))), rfl⟩
  rfl

end Discv5.ShellOpen.ARM64.Windows
