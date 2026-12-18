import Proofs.Discv5ShellOpenARM64MacOSLoader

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

omit host in
theorem stub_region (owner : State) (op : Operation) :
    stubRegion owner op ∈ executableRegions owner :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (imported op)))

omit host in
theorem helper_region (owner : State) (op : Operation) :
    helperRegion owner op ∈ executableRegions owner :=
  List.mem_append_right _ (List.mem_map_of_mem (imported op))

theorem pointer_read (owner : State) (op : Operation) :
    pointerRegion owner op ∈ readableRegions owner :=
  List.mem_append_right _ (List.mem_map_of_mem (imported op))

theorem pointer_write (owner : State) (op : Operation) :
    pointerRegion owner op ∈ systemWrites owner :=
  List.mem_append_right _ (List.mem_map_of_mem (imported op))

omit host in
def slotOffset (op : Operation) : Address := (route .pinned op).slot - 0x100014000

omit host in
theorem stubDecode (op : Operation) :
    let ws := (route .pinned op).stubCode
    ∃ a : 0 < ws.length, ∃ b : 1 < ws.length, ∃ d : 2 < ws.length,
      decode ws[0] = some (.adr true (.gpr 16) 0x9000) ∧
      decode ws[1] = some (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (slotOffset op))) ∧
      decode ws[2] = some (.br (.gpr 16)) := by
  cases op <;> exact ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem slotAddress (e : Entry ep owner) (op : Operation) :
    page (stub owner.pc op) + 0x9000 + slotOffset op = pointer owner.pc op := by
  rw [stub, slide_page e, slide_add, slide_add, pointer]
  congr 1
  cases op <;> decide +kernel

def stubEnd (owner s : State) (op : Operation) :=
  (s.writeReg64 (.gpr 16) (initialTarget owner.pc op)).setPC (initialTarget owner.pc op)

omit host in
def stubTrace (base : Address) (op : Operation) : List Observation :=
  let a := stub base op
  [.user ⟨a, none, none⟩, .user ⟨a+4, some (pointer base op,8), none⟩, .user ⟨a+8, none, none⟩]

theorem stubRun (e : Entry ep owner) (fr : Frame owner s) (op : Operation)
    (slot : UntouchedSlot owner owner s op) (live : s.status = .Running)
    (pc : s.pc = stub owner.pc op) :
    LoaderRun owner 3 s (stubTrace owner.pc op) (stubEnd owner s op) := by
  obtain ⟨ia, ib, id, a, b, d⟩ := stubDecode op
  let u := (s.writeReg64 (.gpr 16) (page s.pc + 0x9000)).advancePC
  let z := (u.writeReg64 (.gpr 16) (initialTarget owner.pc op)).advancePC
  have uPC : u.pc = sitePC (stub owner.pc op) 1 := congrArg (· + 4#64) pc
  have zPC : z.pc = sitePC (stub owner.pc op) 2 := by
    change s.pc + 4#64 + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have addr : u.readReg64 (.gpr 16) + slotOffset op = pointer owner.pc op := by
    change page s.pc + 0x9000 + slotOffset op = _
    rw [pc, slotAddress e]
  have loan : ReadLoan owner u (u.readReg64 (.gpr 16) + slotOffset op) 8 := by
    rw [addr]
    exact readRegion e (s := u) (frame_same_memory rfl fr) (pointer_read owner op)
  have data : u.mem.read64 (u.readReg64 (.gpr 16) + slotOffset op) = initialTarget owner.pc op := by
    rw [addr]
    exact slot.trans (e.slots op)
  have load : (userProgram owner.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (slotOffset op))) u = z := by
    change (if !(u.mem.canRead (u.readReg64 (.gpr 16) + slotOffset op) 8) then _ else _) = _
    rw [loan.2]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized, State.writeReg]
    rw [data]
  have jump : (userProgram owner.pc).evalInst (.br (.gpr 16)) z = stubEnd owner s op := by
    change z.setPC (initialTarget owner.pc op) = _
    simp [z, u, stubEnd, State.advancePC, State.setPC, State.writeReg64, RegFile.write]
    funext i
    split <;> simp_all
  have one := loaderStep (t := u) e fr (stub_region owner op) (e.stubs op) 0 ia (by decide) a
    (by simpa [sitePC] using pc) live trivial rfl
  have two := loaderStep e (s := u) (frame_same_memory rfl fr) (stub_region owner op) (e.stubs op)
    1 ib (by decide) b uPC live loan load
  have three := loaderStep e (s := z) (frame_same_memory rfl fr) (stub_region owner op) (e.stubs op)
    2 id (by decide) d zPC live trivial jump
  have run := (one.append two).append three
  change LoaderRun owner 3 s [.user ⟨s.pc, none, none⟩,
    .user ⟨u.pc, some (u.readReg64 (.gpr 16) + slotOffset op,8), none⟩,
    .user ⟨z.pc, none, none⟩] _ at run
  rw [pc, uPC, zPC, addr] at run
  exact run

end Discv5.ShellOpen.ARM64.MacOS
