import Proofs.Discv5ShellSendARM64MacOSSend
import Proofs.Discv5IPLANARM64Run

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
open Discv5.ShellSockaddr.ARM64 (site_advance)
open Discv5.ENREndpoint.ARM64 (read32_same read64_same allPerm_same)

set_option maxRecDepth 6000

theorem loaderCodeOutside {loader table socket act s} (entry : Entry loader table socket act s)
    {r : Region} (known : r ∈ loaderCode s.pc)
    {p : Address} (inside : r.Contains p) : ¬mutable loader s p :=
  entry.liveOutside (by simp [executableRegions, known]) inside

private theorem stableLoaderMapping {loader table socket act s u} (entry : Entry loader table socket act s)
    (same : MemoryFrame loader s u) {raw : List (BitVec 32)} {address : Address}
    (region : Region.mk address (4 * raw.length) ∈ loaderCode s.pc)
    (loaded : Loaded raw address s.mem) : Loaded raw address u.mem := by
  have member : Region.mk address (4 * raw.length) ∈ executableRegions s := by
    simp [executableRegions, region]
  have valid := entry.valid _ (List.mem_append_left _ (List.mem_append_left _ member))
  intro i
  obtain ⟨aligned, exec, word⟩ := loaded i
  have bytes (j : Nat) (fit : j < 4) :
      u.mem.cells (sitePC address i.val + BitVec.ofNat 64 j) =
        s.mem.cells (sitePC address i.val + BitVec.ofNat 64 j) :=
    same.1 _ (loaderCodeOutside entry region
      (offset_span valid (off := 4 * i.val) (width := 4) (by
        change 4 * i.val + 4 ≤ 4 * raw.length
        have := i.isLt
        omega) j fit))
  exact ⟨aligned, (allPerm_same _ _ _ bytes).trans exec, (read32_same _ bytes).trans word⟩

theorem retireLoader {loader table socket act s u v} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState) {raw : List (BitVec 32)} {decoded : List Instr} {address : Address}
    (mem : MemoryFrame loader s u) (region : Region.mk address (4 * raw.length) ∈ loaderCode s.pc)
    (loaded : Loaded raw address s.mem)
    (decodes : raw.map decode = decoded.map some)
    (i : Fin raw.length) (pc : u.pc = sitePC address i.val) (live : u.status = .Running)
    (effect : (program s.pc).evalInst decoded[i.val]! u = v) :
    Replay env loader s.pc (continuation s) phase u [.ordinary (observe decoded[i.val]! u)] [] phase v := by
  let r := Region.mk address (4 * raw.length)
  have member : r ∈ executableRegions s := by simp [r, executableRegions, region]
  have valid := entry.valid r (List.mem_append_left _ (List.mem_append_left _ member))
  have inside : r.Contains u.pc := by
    rw [pc]
    exact Discv5.Bucket.ARM64.offset_in valid (by change 4 * i.val < 4 * raw.length; have := i.isLt; omega)
  have away : u.pc ≠ continuation s := by
    intro h
    exact (entry.executableReturns (continuation s) (by simp)).2.2 r member (h ▸ inside)
  obtain ⟨aligned, exec, word⟩ := stableLoaderMapping entry mem region loaded i
  change (sitePC address i.val).toNat % 4 = 0 at aligned
  change u.mem.canExec (sitePC address i.val) 4 = true at exec
  change u.mem.read32 (sitePC address i.val) = raw[i.val] at word
  have decodeOne : decode raw[i.val] = some decoded[i.val]! := by
    have found := congrArg (fun a : List (Option Instr) => a[i.val]?) decodes
    have ilt : i.val < decoded.length := by
      have len := congrArg List.length decodes
      simp only [List.length_map] at len
      exact len ▸ i.isLt
    rw [getElem!_pos decoded i.val ilt]
    simpa only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem ilt,
      Option.map_some, Option.some.injEq] using found
  have fetch : (program s.pc).fetchMem u.mem u.pc = some decoded[i.val]! := by
    rw [pc]
    have absent : (program s.pc).externAt? (sitePC address i.val) = none := rfl
    simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
      aligned, ne_self_iff_false, exec, Bool.not_true, word, decodeOne]
  refine .loaderStep r live away region inside fetch ?_
  rw [effect]
  exact .done phase v

def stubPage (base : Address) (name : Import) (u : State) : State :=
  (u.writeReg64 (.gpr 16) (page (stubPC base name) + 0xa000)).setPC (sitePC (stubPC base name) 1)

def stubPointer (base : Address) (name : Import) (target : Address) (u : State) : State :=
  ((stubPage base name u).writeReg64 (.gpr 16) target).setPC (sitePC (stubPC base name) 2)

def afterStub (base : Address) (name : Import) (target : Address) (u : State) : State :=
  (stubPointer base name target u).setPC target

def stubTrace (base : Address) (name : Import) : List Observation :=
  [.ordinary ⟨sitePC (stubPC base name) 0, none, none⟩,
   .ordinary ⟨sitePC (stubPC base name) 1, some (gotSlot base name, 8), none⟩,
   .ordinary ⟨sitePC (stubPC base name) 2, none, none⟩]

theorem executeStub {loader table socket act s u target} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState) (name : Import)
    (stable : MemoryFrame loader s u) (pc : u.pc = stubPC s.pc name)
    (live : u.status = .Running) (bound : u.mem.read64 (gotSlot s.pc name) = target) :
    Replay env loader s.pc (continuation s) phase u (stubTrace s.pc name) [] phase
      (afterStub s.pc name target u) := by
  have region : Region.mk (stubPC s.pc name) (4 * (stubWords name).length) ∈ loaderCode s.pc := by
    cases name <;> simp [loaderCode, stubWords]
  have len : (stubWords name).length = 3 := by cases name <;> rfl
  have start : u.pc = sitePC (stubPC s.pc name) 0 := by simpa [sitePC] using pc
  have grant : (stubPage s.pc name u).mem.canRead ((stubPage s.pc name u).readReg64 (.gpr 16) + slotOffset name) 8 = true :=
    stable.2.2 _ _ (entry.slotRead name)
  have first : (program s.pc).evalInst (stubInstructions name)[0]! u = stubPage s.pc name u := by
    change ((u.writeReg64 (.gpr 16) (page u.pc + 0xa000)).setPC (u.pc + 4#64)) = _
    rw [pc]
    rfl
  have second : (program s.pc).evalInst (stubInstructions name)[1]! (stubPage s.pc name u) =
      stubPointer s.pc name target u := by
    change (program s.pc).evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (slotOffset name))) _ = _
    have retired : (program s.pc).evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (slotOffset name))) _ = _ :=
      Discv5.IPLAN.ARM64.ldr64_effect s.pc (stubPage s.pc name u) 16 16 (slotOffset name) grant
    rw [retired]
    change ((stubPage s.pc name u).writeReg64 (.gpr 16) (u.mem.read64 (gotSlot s.pc name))).setPC
      (sitePC (stubPC s.pc name) 1 + 4#64) = _
    rw [bound, show sitePC (stubPC s.pc name) 1 + 4#64 = sitePC (stubPC s.pc name) 2 from site_advance _ _]
    rfl
  have third : (program s.pc).evalInst (stubInstructions name)[2]! (stubPointer s.pc name target u) =
      afterStub s.pc name target u := rfl
  have a := retireLoader entry env phase stable region (entry.stub name) (stubDecoded name)
    ⟨0, by omega⟩ start live first
  have b := retireLoader entry env phase (u := stubPage s.pc name u) stable region (entry.stub name) (stubDecoded name)
    ⟨1, by omega⟩ rfl live second
  have c := retireLoader entry env phase (u := stubPointer s.pc name target u) stable region (entry.stub name) (stubDecoded name)
    ⟨2, by omega⟩ rfl live third
  change Replay env loader s.pc (continuation s) phase u [.ordinary ⟨u.pc, none, none⟩] [] phase _ at a
  rw [start] at a
  exact a.append (b.append c)

end Discv5.ShellSend.ARM64.MacOS
