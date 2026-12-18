import Proofs.Discv5ShellOpenARM64MacOSStub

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
def helperDelta (op : Operation) : Address :=
  common .pinned - ((route .pinned op).helper + 4#64)

omit host in
theorem helperDecode (op : Operation) :
    let ws := (route .pinned op).helperCode.take 2
    ∃ a : 0 < ws.length, ∃ b : 1 < ws.length,
      decode ws[0] = some (.ldrLit .W32 false (.gpr 16) 8) ∧
      decode ws[1] = some (.b (helperDelta op)) := by
  cases op <;> exact ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

omit host in
def bindIndex (op : Operation) : BitVec 32 := BitVec.ofNat 32 (route .pinned op).index

def indexed (s : State) (op : Operation) : State :=
  (s.writeReg .W32 (.gpr 16) ((bindIndex op).zeroExtend 64)).advancePC

def helperEnd (owner s : State) (op : Operation) : State :=
  (indexed s op).setPC (resolverCode owner.pc)

def helperTrace (base : Address) (op : Operation) : List Observation :=
  let h := helper base op
  [.user ⟨h, some (h+8,4), none⟩, .user ⟨h+4, none, none⟩]

theorem helperRun (e : Entry ep owner) (fr : Frame owner s) (op : Operation)
    (live : s.status = .Running) (pc : s.pc = helper owner.pc op) :
    LoaderRun owner 2 s (helperTrace owner.pc op) (helperEnd owner s op) := by
  obtain ⟨ia, ib, a, b⟩ := helperDecode op
  have member : indexRegion owner op ∈ protectedData owner :=
    List.mem_append_right _ (List.mem_map_of_mem (imported op))
  have loan : ReadLoan owner s (s.pc + 8) 4 := by
    rw [pc]
    exact readRegion e fr (r := indexRegion owner op) (by simp [readableRegions, member])
  have data : s.mem.read32 (s.pc + 8) = bindIndex op := by
    rw [pc]
    exact (read32_same _ (protectedRead e fr member)).trans (e.indices op)
  have load : (userProgram owner.pc).evalInst (.ldrLit .W32 false (.gpr 16) 8) s = indexed s op := by
    change execLdrLit .W32 .W32 false (.gpr 16) 8 s = _
    unfold execLdrLit
    dsimp only [MemWidth.bytes]
    rw [loan.2]
    change (s.writeReg .W32 (.gpr 16) ((s.mem.read32 (s.pc + 8)).zeroExtend 64)).advancePC = _
    rw [data]; rfl
  have branch : (userProgram owner.pc).evalInst (.b (helperDelta op)) (indexed s op) =
      helperEnd owner s op := by
    change (indexed s op).setPC (s.pc + 4#64 + helperDelta op) = _
    rw [pc, helper, slide_add, slide_add, helperDelta, BitVec.add_comm _ (common .pinned - _),
      BitVec.sub_add_cancel]
    rfl
  have one := loaderStep e fr (helper_region owner op) (e.helpers op) 0 ia (by decide) a
    (by simpa [sitePC] using pc) live loan load
  have two := loaderStep e (s := indexed s op) (frame_same_memory rfl fr) (helper_region owner op)
    (e.helpers op) 1 ib (by decide) b (congrArg (· + 4#64) pc) live trivial branch
  have run := one.append two
  change LoaderRun owner 2 s [.user ⟨s.pc, some (s.pc+8,4), none⟩, .user ⟨s.pc+4, none, none⟩] _ at run
  rw [pc] at run
  exact run

omit host in
theorem indexValue (owner s : State) (op : Operation) :
    (helperEnd owner s op).readReg64 (.gpr 16) = BitVec.ofNat 64 (route .pinned op).index := by
  cases op <;> rfl

end Discv5.ShellOpen.ARM64.MacOS
