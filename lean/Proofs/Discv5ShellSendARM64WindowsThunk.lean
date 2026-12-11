import Proofs.Discv5ShellSendARM64WindowsReplay
import Proofs.Discv5IPLANARM64Run

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same read64_same)

def iatOffset : Import → Address
  | .sendto => 0xba8
  | .getError => 0xb70

private def page (base : Address) (name : Import) : Address :=
  (thunkPC base name &&& 0xfffffffffffff000#64) + 0x1000#64

def thunkSlot (base : Address) (name : Import) : Address := page base name + iatOffset name

theorem thunkSlots (base : Address) :
    thunkSlot base .sendto = sendSlot base ∧ thunkSlot base .getError = errorSlot base := by
  constructor <;> apply BitVec.add_assoc

private def thunkCode (base : Address) (name : Import) : Region := ⟨thunkPC base name, 12⟩
private def slotRegion (base : Address) (name : Import) : Region := ⟨thunkSlot base name, 8⟩

private theorem thunkCode_mem (base : Address) (name : Import) :
    thunkCode base name ∈ imports base := by
  cases name <;> simp [thunkCode, imports, thunkPC]

private theorem slotRegion_mem (base : Address) (name : Import) :
    slotRegion base name ∈ imports base := by
  have ⟨send, error⟩ := thunkSlots base
  cases name <;> simp [slotRegion, imports, send, error]

def apiAddress (sendAPI errorAPI : Address) : Import → Address
  | .sendto => sendAPI
  | .getError => errorAPI

theorem import_stable {sendAPI errorAPI table socket act s u} (entry : Entry sendAPI errorAPI table socket act s)
    (stable : MemoryFrame s u) (name : Import) :
    ImportLoaded (thunkWords name) (thunkPC s.pc name) (thunkSlot s.pc name)
      (apiAddress sendAPI errorAPI name) u.mem := by
  have initial : ImportLoaded (thunkWords name) (thunkPC s.pc name) (thunkSlot s.pc name)
      (apiAddress sendAPI errorAPI name) s.mem := by
    have ⟨send, error⟩ := thunkSlots s.pc
    cases name
    · simpa [thunkWords, thunkPC, apiAddress, send] using entry.sendLoaded
    · simpa [thunkWords, thunkPC, apiAddress, error] using entry.errorLoaded
  have same (r : Region) (member : r ∈ imports s.pc) (a : Address) (inside : r.Contains a) :
      u.mem.cells a = s.mem.cells a := by
    apply stable.1
    rintro (stack | event)
    · exact entry.importStable r member (frame s) (by simp) a inside stack
    · exact entry.importStable r member (eventStorage s) (by simp) a inside event
  have codeIn := thunkCode_mem s.pc name
  have slotIn := slotRegion_mem s.pc name
  obtain ⟨loaded, readable, resolved, aligned, executable⟩ := initial
  refine ⟨?_, stable.2.2 _ _ readable, ?_, aligned, ?_⟩
  · intro i
    obtain ⟨siteAlign, siteExec, word⟩ := loaded i
    have bytes (j : Nat) (fits : j < 4) :
        u.mem.cells (sitePC (thunkPC s.pc name) i.val + BitVec.ofNat 64 j) =
          s.mem.cells (sitePC (thunkPC s.pc name) i.val + BitVec.ofNat 64 j) := by
      apply same _ codeIn
      apply offset_span (entry.importValid _ codeIn) (off := 4 * i.val) (width := 4) _ j fits
      change 4 * i.val + 4 ≤ 12
      have := i.isLt
      omega
    exact ⟨siteAlign, (allPerm_same _ _ _ bytes).trans siteExec, (read32_same _ bytes).trans word⟩
  · refine (read64_same _ (fun j hj => ?_)).trans resolved
    exact same _ slotIn _ (offset_in (entry.importValid _ slotIn) hj)
  · have bytes (j : Nat) (h : j < 4) :
        u.mem.cells (apiAddress sendAPI errorAPI name + BitVec.ofNat 64 j) =
          s.mem.cells (apiAddress sendAPI errorAPI name + BitVec.ofNat 64 j) := by
      apply stable.1
      cases name
      · exact (entry.apiStable j h).1
      · exact (entry.apiStable j h).2
    exact (allPerm_same _ _ _ bytes).trans executable

theorem thunk_decode (name : Import) (i : Fin 3) :
    decode (thunkWords name)[i.val]! = some (importInstructions (iatOffset name))[i.val]! := by
  cases name
  · have h : ∀ j : Fin 3, decode sendWords[j.val]! = some (importInstructions 0xba8)[j.val]! :=
      by decide +kernel
    exact h i
  · have h : ∀ j : Fin 3, decode errorWords[j.val]! = some (importInstructions 0xb70)[j.val]! :=
      by decide +kernel
    exact h i

private theorem retire_thunk {sendAPI errorAPI table socket act s u v}
    (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) (phase : ErrorState)
    (name : Import) (i : Fin 3)
    (loaded : ImportLoaded (thunkWords name) (thunkPC s.pc name) (thunkSlot s.pc name)
      (apiAddress sendAPI errorAPI name) u.mem)
    (live : u.status = .Running) (pos : u.pc = sitePC (thunkPC s.pc name) i.val)
    (retired : (thunkProgram s.pc name).evalInst (importInstructions (iatOffset name))[i.val]! u = v) :
    Replay env s.pc (continuation s) sendAPI errorAPI phase u
      [.ordinary (Discv5.ShellSockaddr.ARM64.observe (importInstructions (iatOffset name))[i.val]! u)]
      [] phase v := by
  obtain ⟨aligned, exec, word⟩ := loaded.1 i
  have away : u.pc ≠ continuation s := by
    intro h
    apply entry.returnImportOutside (thunkCode s.pc name) (thunkCode_mem s.pc name)
    rw [← h, pos]
    apply offset_in (entry.importValid _ (thunkCode_mem s.pc name))
    change 4 * i.val < 12
    have := i.isLt
    omega
  have found : (thunkProgram s.pc name).fetchMem u.mem u.pc =
      some (importInstructions (iatOffset name))[i.val]! := by
    rw [pos]
    have absent : (thunkProgram s.pc name).externAt? (sitePC (thunkPC s.pc name) i.val) = none := rfl
    simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
      aligned, ne_self_iff_false, exec, Bool.not_true, word, thunk_decode name i]
  refine Replay.thunk name i live away pos found ?_
  rw [retired]
  exact .done phase v

def pageLoaded (base : Address) (name : Import) (u : State) : State :=
  (u.writeReg64 (.gpr 16) (page base name)).advancePC

def addressLoaded (base api : Address) (name : Import) (u : State) : State :=
  ((pageLoaded base name u).writeReg64 (.gpr 16) api).advancePC

def atAPI (base api : Address) (name : Import) (u : State) : State :=
  (addressLoaded base api name u).setPC api

def thunkTrace (base : Address) (name : Import) : List Observation :=
  [.ordinary ⟨sitePC (thunkPC base name) 0, none, none⟩,
   .ordinary ⟨sitePC (thunkPC base name) 1, some (thunkSlot base name, 8), none⟩,
   .ordinary ⟨sitePC (thunkPC base name) 2, none, none⟩]

theorem execute_thunk {sendAPI errorAPI table socket act s u} (entry : Entry sendAPI errorAPI table socket act s)
    (env : Environment) (phase : ErrorState) (name : Import) (stable : MemoryFrame s u)
    (live : u.status = .Running) (start : u.pc = thunkPC s.pc name) :
    Replay env s.pc (continuation s) sendAPI errorAPI phase u (thunkTrace s.pc name)
      [] phase (atAPI s.pc (apiAddress sendAPI errorAPI name) name u) := by
  let api := apiAddress sendAPI errorAPI name
  let p := thunkProgram s.pc name
  let instructions := importInstructions (iatOffset name)
  have loaded := import_stable entry stable name
  have p0 : u.pc = sitePC (thunkPC s.pc name) 0 := by simpa [sitePC] using start
  have p1 : (pageLoaded s.pc name u).pc = sitePC (thunkPC s.pc name) 1 := by
    change u.pc + 4#64 = _
    rw [start]
    rfl
  have p2 : (addressLoaded s.pc api name u).pc = sitePC (thunkPC s.pc name) 2 := by
    change u.pc + 4#64 + 4#64 = _
    rw [start, BitVec.add_assoc]
    rfl
  have loadPage : p.evalInst instructions[0]! u = pageLoaded s.pc name u := by
    change (u.writeReg64 (.gpr 16) ((u.pc &&& 0xfffffffffffff000#64) + 0x1000#64)).advancePC = _
    rw [start]
    rfl
  have pointer : p.evalInst instructions[1]! (pageLoaded s.pc name u) = addressLoaded s.pc api name u := by
    have grant : (pageLoaded s.pc name u).mem.canRead
        ((pageLoaded s.pc name u).readReg64 (.gpr 16) + iatOffset name) 8 = true := loaded.2.1
    have effect := Discv5.IPLAN.ARM64.ldr64_effect (thunkPC s.pc name) (pageLoaded s.pc name u)
      16 16 (iatOffset name) grant
    change (Discv5.IPLAN.ARM64.program (thunkPC s.pc name)).evalInst
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (iatOffset name))) (pageLoaded s.pc name u) = _
    rw [effect]
    change ((pageLoaded s.pc name u).writeReg64 (.gpr 16) (u.mem.read64 (thunkSlot s.pc name))).advancePC = _
    rw [loaded.2.2.1]
    rfl
  have jump : p.evalInst instructions[2]! (addressLoaded s.pc api name u) = atAPI s.pc api name u := rfl
  have step0 := retire_thunk entry env phase name ⟨0, by decide⟩ loaded live p0 loadPage
  have step1 := retire_thunk (u := pageLoaded s.pc name u) entry env phase name ⟨1, by decide⟩ loaded live p1 pointer
  have step2 := retire_thunk (u := addressLoaded s.pc api name u) entry env phase name ⟨2, by decide⟩ loaded live p2 jump
  change Replay env s.pc (continuation s) sendAPI errorAPI phase u
    [.ordinary ⟨u.pc, none, none⟩] [] phase _ at step0
  change Replay env s.pc (continuation s) sendAPI errorAPI phase _
    [.ordinary ⟨(pageLoaded s.pc name u).pc, some (thunkSlot s.pc name, 8), none⟩] [] phase _ at step1
  change Replay env s.pc (continuation s) sendAPI errorAPI phase _
    [.ordinary ⟨(addressLoaded s.pc api name u).pc, none, none⟩] [] phase _ at step2
  rw [p0] at step0
  rw [p1] at step1
  rw [p2] at step2
  exact step0.append (step1.append step2)

end Discv5.ShellSend.ARM64.Windows
