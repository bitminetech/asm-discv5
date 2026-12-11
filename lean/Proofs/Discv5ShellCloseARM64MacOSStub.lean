import Proofs.Discv5ShellCloseARM64MacOSBranch
import Proofs.Discv5IPLANARM64Run

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion Binding)
open Discv5.ShellNow.ARM64.System (Loaded sitePC site_succ saved)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same read32_same)

set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

theorem stack_keeps_region {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} {m : Memory} (entry : Entry loader owned table s)
    (writes : Writes [frame s] s.mem m) (r : Region) (member : r ∈ codeRegions s.pc ++ loaderData s.pc)
    {a : Address} (hit : r.Contains a) : m.cells a = s.mem.cells a := by
  apply writes.1 a
  intro target inside address
  simp only [List.mem_singleton] at inside
  subst target
  exact (entry.stable r member).2.1 a hit (frameContains entry address)

theorem load_code {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} {m : Memory} {address : Address} {raw : List (BitVec 32)}
    (entry : Entry loader owned table s) (writes : Writes [frame s] s.mem m)
    (member : Region.mk address (4 * raw.length) ∈ codeRegions s.pc)
    (load : Loaded raw address s.mem) : Loaded raw address m := by
  have separate := entry.stable _ (List.mem_append_left _ member)
  refine loaded_after writes separate.1 ?_ load
  intro r inStack a inCode stack
  simp only [List.mem_singleton] at inStack
  subst r
  exact separate.2.1 a inCode (frameContains entry stack)

theorem executeCode {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u v : State} {address : Address}
    {raw : List (BitVec 32)} {decoded : List Instr}
    (entry : Entry loader owned table s) (writes : Writes [frame s] s.mem u.mem)
    (member : Region.mk address (4 * raw.length) ∈ codeRegions s.pc)
    (load : Loaded raw address s.mem) (decodes : raw.map decode = decoded.map some)
    (site : Fin raw.length) (pc : u.pc = sitePC address site.val) (live : u.status = .Running)
    (effect : (program s.pc).evalInst decoded[site.val]! u = v) :
    Prefix s.pc (continuation s) loader regs c u [observe u decoded[site.val]!] v := by
  refine execute_at entry (load_code entry writes member load) decodes site pc live ?_ effect
  refine ⟨_, member, ?_⟩
  rw [pc]
  exact offset_in (entry.stable _ (List.mem_append_left _ member)).1
    (by change 4 * site.val < 4 * raw.length; have := site.isLt; omega)

theorem unchanged_data64 {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} {m : Memory} (entry : Entry loader owned table s)
    (writes : Writes [frame s] s.mem m) (a : Address) (member : Region.mk a 8 ∈ loaderData s.pc) :
    m.read64 a = s.mem.read64 a := by
  apply read64_same
  intro i fits
  have m := List.mem_append_right (codeRegions s.pc) member
  exact stack_keeps_region entry writes _ m (offset_in (entry.stable _ m).1 fits)

theorem unchanged_data32 {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} {m : Memory} (entry : Entry loader owned table s)
    (writes : Writes [frame s] s.mem m) (a : Address) (member : Region.mk a 4 ∈ loaderData s.pc) :
    m.read32 a = s.mem.read32 a := by
  apply read32_same
  intro i fits
  have m := List.mem_append_right (codeRegions s.pc) member
  exact stack_keeps_region entry writes _ m (offset_in (entry.stable _ m).1 fits)

def lazyTarget (loader : Loader) (s : State) : Address :=
  loader.binding.address (helperPC s.pc) loader.closeAPI

def stubPageFrom (s u : State) : State :=
  (u.writeReg64 (.gpr 16) (imagePage (stubPC s.pc) + 0x9000)).setPC (sitePC (stubPC s.pc) 1)

def stubPointerFrom (loader : Loader) (s u : State) : State :=
  ((stubPageFrom s u).writeReg64 (.gpr 16) (lazyTarget loader s)).setPC (sitePC (stubPC s.pc) 2)

def afterStubFrom (loader : Loader) (s u : State) : State :=
  (stubPointerFrom loader s u).setPC (lazyTarget loader s)

def stubTraceFrom (loader : Loader) (s u : State) : List Observation :=
  [observe u stubInstructions[0]!,
   observe (stubPageFrom s u) stubInstructions[1]!,
   observe (stubPointerFrom loader s u) stubInstructions[2]!]

private theorem executeStubFrom {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u : State} (entry : Entry loader owned table s)
    (writes : Writes [frame s] s.mem u.mem) (pc : u.pc = sitePC (stubPC s.pc) 0)
    (live : u.status = .Running) :
    Prefix s.pc (continuation s) loader regs c u (stubTraceFrom loader s u) (afterStubFrom loader s u) := by
  have member : Region.mk (stubPC s.pc) (4 * stubWords.length) ∈ codeRegions s.pc := by simp [codeRegions, stubWords]
  have readPermission : (stubPageFrom s u).mem.canRead ((stubPageFrom s u).readReg64 (.gpr 16) + 0x30) 8 = true := by
    change u.mem.canRead (imagePage (stubPC s.pc) + 0x9000 + 0x30) 8 = true
    rw [BitVec.add_assoc]
    exact writes.2.2 _ _ entry.slotRead
  have pointer : (program s.pc).evalInst stubInstructions[1]! (stubPageFrom s u) = stubPointerFrom loader s u := by
    have address : (stubPageFrom s u).readReg64 (.gpr 16) + 0x30 = lazySlot s.pc := by
      change imagePage (stubPC s.pc) + 0x9000 + 0x30 = _
      rw [BitVec.add_assoc]
      rfl
    have native := Discv5.IPLAN.ARM64.ldr64_effect s.pc (stubPageFrom s u) 16 16 0x30 readPermission
    have step : (program s.pc).evalInst stubInstructions[1]! (stubPageFrom s u) = _ := native
    rw [step, address]
    change ((stubPageFrom s u).writeReg64 (.gpr 16) (u.mem.read64 (lazySlot s.pc))).setPC
      (sitePC (stubPC s.pc) 1 + 4#64) = _
    rw [unchanged_data64 entry writes _ (by simp [loaderData]), entry.slotBound, site_succ]
    rfl
  have page : (program s.pc).evalInst stubInstructions[0]! u = stubPageFrom s u := by
    have base : u.pc = stubPC s.pc := by simpa [sitePC] using pc
    change ((u.writeReg64 (.gpr 16) (imagePage u.pc + 0x9000)).setPC (u.pc + 4)) = _
    rw [base]
    rfl
  have transfer : (program s.pc).evalInst stubInstructions[2]! (stubPointerFrom loader s u) = afterStubFrom loader s u := rfl
  have a := executeCode (regs := regs) (c := c) (u := u) entry writes member entry.stub stub_decoded
    ⟨0,by decide⟩ pc live page
  have b := executeCode (regs := regs) (c := c) (u := stubPageFrom s u) entry writes member entry.stub stub_decoded
    ⟨1,by decide⟩ rfl live pointer
  have d := executeCode (regs := regs) (c := c) (u := stubPointerFrom loader s u) entry writes member entry.stub stub_decoded
    ⟨2,by decide⟩ rfl live transfer
  exact a.append (b.append d)

abbrev stubPage (s : State) := stubPageFrom s (atStub s)
abbrev stubPointer (loader : Loader) (s : State) := stubPointerFrom loader s (atStub s)
abbrev afterStub (loader : Loader) (s : State) := afterStubFrom loader s (atStub s)
abbrev stubTrace (loader : Loader) (s : State) := stubTraceFrom loader s (atStub s)

theorem executeStub {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader owned table s) :
    Prefix s.pc (continuation s) loader regs c (atStub s) (stubTrace loader s) (afterStub loader s) :=
  executeStubFrom entry (savedWrites s 4 (by decide)) (by simp [atStub, sitePC, State.setPC]) entry.running

def helperEntry (loader : Loader) (s : State) : State := (afterStub loader s).setPC (helperPC s.pc)

def helperIndex (loader : Loader) (s : State) : State :=
  ((helperEntry loader s).writeReg .W32 (.gpr 16) (bindIndex.zeroExtend 64)).setPC (sitePC (helperPC s.pc) 1)

def sharedHelper (loader : Loader) (s : State) : State := (helperIndex loader s).setPC (commonPC s.pc)

def helperTrace (loader : Loader) (s : State) : List Observation :=
  [observe (helperEntry loader s) helperInstructions[0]!, observe (helperIndex loader s) helperInstructions[1]!]

theorem executeHelper {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader owned table s) :
    Prefix s.pc (continuation s) loader regs c (helperEntry loader s) (helperTrace loader s) (sharedHelper loader s) := by
  have writes := savedWrites s 4 (by decide)
  have member : Region.mk (helperPC s.pc) (4 * helperWords.length) ∈ codeRegions s.pc := by
    simp [codeRegions, helperWords]
  have indexLoad : (program s.pc).evalInst helperInstructions[0]! (helperEntry loader s) = helperIndex loader s := by
    change execLdrLit .W32 .W32 false (.gpr 16) 8 (helperEntry loader s) = _
    unfold execLdrLit
    dsimp only [MemWidth.bytes]
    have readPermission : (helperEntry loader s).mem.canRead ((helperEntry loader s).pc + 8) 4 = true :=
      writes.2.2 _ _ entry.indexRead
    rw [readPermission]
    change ((helperEntry loader s).writeReg .W32 (.gpr 16)
      (((saved s 4).mem.read32 (helperPC s.pc + 8)).zeroExtend 64)).advancePC = _
    rw [unchanged_data32 entry writes _ (by simp [loaderData]), entry.indexMatches]
    rfl
  have go : (program s.pc).evalInst helperInstructions[1]! (helperIndex loader s) = sharedHelper loader s := by
    change (helperIndex loader s).setPC ((helperPC s.pc + 4#64) + (-0x64#64)) = _
    rw [BitVec.add_assoc, show (4#64) + (-0x64#64) = -(0x60#64) by decide, ← BitVec.sub_eq_add_neg]
    rfl
  have a := executeCode (regs := regs) (c := c) (u := helperEntry loader s) entry writes member
    entry.helper helper_decoded ⟨0,by decide⟩ (by simp [helperEntry, sitePC, State.setPC]) entry.running indexLoad
  have b := executeCode (regs := regs) (c := c) (u := helperIndex loader s) entry writes member
    entry.helper helper_decoded ⟨1,by decide⟩ rfl entry.running go
  exact a.append b

theorem helperEntry_eq {loader : Loader} {s : State} (mode : loader.binding = .unresolved) :
    helperEntry loader s = afterStub loader s := by
  have target : lazyTarget loader s = helperPC s.pc := by simp [lazyTarget, mode, Binding.address]
  have atHelper : (afterStub loader s).pc = helperPC s.pc :=
    (show (afterStub loader s).pc = lazyTarget loader s from rfl).trans target
  unfold helperEntry
  rw [← atHelper]
  cases afterStub loader s
  rfl

end Discv5.ShellClose.ARM64.MacOS
