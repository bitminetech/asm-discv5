import Proofs.Discv5ShellCloseARM64WindowsMemory
import Proofs.Discv5IPLANARM64Run

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.ARM64.MacOS (Writes)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)

private abbrev CloseContext := Discv5.ShellClose.Windows.Context

inductive NativeImport
  | socket
  | startup

def NativeImport.base (name : NativeImport) (base : Address) : Address :=
  match name with
  | .socket => closePC base
  | .startup => cleanupPC base

def NativeImport.offset (name : NativeImport) : Address :=
  match name with
  | .socket => 0xb90
  | .startup => 0xb68

def NativeImport.code (name : NativeImport) : List (BitVec 32) :=
  match name with
  | .socket => closeThunk
  | .startup => cleanupThunk

def NativeImport.target (name : NativeImport) (targets : ImportTargets) : Address :=
  match name with
  | .socket => targets.close
  | .startup => targets.cleanup

private theorem thunkSize (name : NativeImport) : name.code.length = 3 := by
  cases name <;> rfl

private theorem codeMember (s : State) (name : NativeImport) :
    Region.mk (name.base s.pc) (4 * name.code.length) ∈ codeRegions s := by
  cases name <;> simp [NativeImport.base, NativeImport.code, codeRegions, closeThunk, cleanupThunk]

private theorem slotMember (s : State) (name : NativeImport) :
    Region.mk (iatSlot (name.base s.pc) name.offset) 8 ∈ importRegions s := by
  cases name <;> simp [NativeImport.base, NativeImport.offset, importRegions, closeSlot, cleanupSlot]

private theorem entryThunk {targets : ImportTargets} {c : CloseContext} {s : State}
    (entry : Entry targets c s) (name : NativeImport) : Loaded name.code (name.base s.pc) s.mem := by
  cases name
  · exact entry.closeLoaded
  · exact entry.cleanupLoaded

private theorem entrySlot {targets : ImportTargets} {c : CloseContext} {s : State}
    (entry : Entry targets c s) (name : NativeImport) :
    s.mem.canRead (iatSlot (name.base s.pc) name.offset) 8 = true ∧
      s.mem.read64 (iatSlot (name.base s.pc) name.offset) = name.target targets := by
  cases name
  · exact ⟨entry.closeReadable, entry.closeValue⟩
  · exact ⟨entry.cleanupReadable, entry.cleanupValue⟩

private theorem unchangedSlot {targets : ImportTargets} {c : CloseContext} {s u : State}
    (entry : Entry targets c s) (writes : Writes (allowedWrites s) s.mem u.mem) (name : NativeImport) :
    u.mem.read64 (iatSlot (name.base s.pc) name.offset) = name.target targets := by
  apply Eq.trans (b := s.mem.read64 (iatSlot (name.base s.pc) name.offset))
  · apply read64_same
    intro i bound
    apply writes.1
    intro r member inside
    let slot : Region := ⟨iatSlot (name.base s.pc) name.offset, 8⟩
    have part : slot ∈ codeRegions s ++ importRegions s := List.mem_append_right _ (slotMember s name)
    have valid := entry.valid slot (List.mem_append_left _ part)
    have point := offset_in valid bound
    have apart := entry.stable slot part
    simp only [allowedWrites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | field
    · exact apart.1 _ point (frameContains s (entry.valid _ (by simp)) inside)
    · exact apart.2 _ point (writableContextContains entry field inside)
  · exact (entrySlot entry name).2

private theorem decodeThunk (name : NativeImport) (i : Fin name.code.length) :
    decode name.code[i.val] = some (thunkInstructions name.offset)[i.val]! := by
  cases name
  · have all : ∀ j : Fin closeThunk.length,
        decode closeThunk[j.val] = some (thunkInstructions 0xb90)[j.val]! := by decide +kernel
    exact all i
  · have all : ∀ j : Fin cleanupThunk.length,
        decode cleanupThunk[j.val] = some (thunkInstructions 0xb68)[j.val]! := by decide +kernel
    exact all i

private theorem retireThunk {targets : ImportTargets} {c : CloseContext} {replies : Replies}
    {s u v : State} (entry : Entry targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (name : NativeImport) (i : Fin name.code.length)
    (live : u.status = .Running) (pc : u.pc = sitePC (name.base s.pc) i.val)
    (step : (program s.pc).evalInst (thunkInstructions name.offset)[i.val]! u = v) :
    CertifiedReplay s targets replies u [observe u (thunkInstructions name.offset)[i.val]!] [] v := by
  let region : Region := ⟨name.base s.pc, 4 * name.code.length⟩
  have member : region ∈ codeRegions s := codeMember s name
  have part := List.mem_append_left (importRegions s) member
  have inLayout := List.mem_append_left [frame s, context s] part
  have inside : region.Contains u.pc := by
    rw [pc]
    apply offset_in (entry.valid _ inLayout)
    change 4 * i.val < 4 * name.code.length
    omega
  have outside := entry.targetsOutside region inLayout
  have loaded := keepLoaded entry writes member (entryThunk entry name) i
  have known : (thunkInstructions name.offset)[i.val]! ∈ nativeInstructions := by
    cases name <;> simp only [nativeInstructions, NativeImport.offset, List.mem_append]
    · exact Or.inl (Or.inr (by rw [getElem!_pos (thunkInstructions 0xb90) i.val i.isLt]; exact List.getElem_mem _))
    · exact Or.inr (by rw [getElem!_pos (thunkInstructions 0xb68) i.val i.isLt]; exact List.getElem_mem _)
  refine .native _ known live (fun eq => outside.2.2 (eq ▸ inside))
    ⟨fun eq => outside.1 (eq ▸ inside), fun eq => outside.2.1 (eq ▸ inside)⟩
    ⟨region, member, inside⟩ ?_ ?_ step (.nil _)
  · rw [pc]; exact loaded.2.1
  · rw [pc, loaded.2.2]; exact decodeThunk name i

def pageLoaded (base : Address) (name : NativeImport) (u : State) : State :=
  (u.writeReg64 (.gpr 16) ((name.base base &&& 0xfffffffffffff000) + 0x1000)).advancePC

def pointerLoaded (base : Address) (name : NativeImport) (target : Address) (u : State) : State :=
  ((pageLoaded base name u).writeReg64 (.gpr 16) target).advancePC

def callTarget (base : Address) (name : NativeImport) (target : Address) (u : State) : State :=
  (pointerLoaded base name target u).setPC target

def thunkTrace (base : Address) (name : NativeImport) : List Observation :=
  [⟨sitePC (name.base base) 0, none, none, none⟩,
   ⟨sitePC (name.base base) 1, some (iatSlot (name.base base) name.offset, 8), none, none⟩,
   ⟨sitePC (name.base base) 2, none, none, none⟩]

theorem executeThunk {targets : ImportTargets} {c : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (name : NativeImport) (live : u.status = .Running) (pc : u.pc = name.base s.pc) :
    CertifiedReplay s targets replies u (thunkTrace s.pc name) [] (callTarget s.pc name (name.target targets) u) := by
  let mid := pageLoaded s.pc name u
  let last := pointerLoaded s.pc name (name.target targets) u
  have pc0 : u.pc = sitePC (name.base s.pc) 0 := by rw [pc, sitePC, BitVec.add_zero]
  have pc1 : mid.pc = sitePC (name.base s.pc) 1 := by
    change u.pc + 4#64 = _
    rw [pc]
    rfl
  have pc2 : last.pc = sitePC (name.base s.pc) 2 := by
    change u.pc + 4#64 + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have step0 : (program s.pc).evalInst (thunkInstructions name.offset)[0]! u = mid := by
    change (u.writeReg64 (.gpr 16) ((u.pc &&& 0xfffffffffffff000) + 0x1000)).advancePC = _
    rw [pc]
    rfl
  have step1 : (program s.pc).evalInst (thunkInstructions name.offset)[1]! mid = last := by
    have read : mid.mem.canRead (mid.readReg64 (.gpr 16) + name.offset) 8 = true :=
      writes.2.2 _ _ (entrySlot entry name).1
    have effect := Discv5.IPLAN.ARM64.ldr64_effect s.pc mid 16 16 name.offset read
    change (Discv5.IPLAN.ARM64.program s.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) name.offset)) mid = _
    rw [effect]
    change (mid.writeReg64 (.gpr 16) (u.mem.read64 (iatSlot (name.base s.pc) name.offset))).advancePC = _
    rw [unchangedSlot entry writes name]
    rfl
  have step2 : (program s.pc).evalInst (thunkInstructions name.offset)[2]! last =
      callTarget s.pc name (name.target targets) u := rfl
  have one := retireThunk (replies := replies) entry writes name ⟨0, by rw [thunkSize]; decide⟩ live pc0 step0
  have two := retireThunk (replies := replies) (u := mid) entry writes name ⟨1, by rw [thunkSize]; decide⟩ live pc1 step1
  have three := retireThunk (replies := replies) (u := last) entry writes name ⟨2, by rw [thunkSize]; decide⟩ live pc2 step2
  change CertifiedReplay s targets replies u [⟨u.pc, none, none, none⟩] [] mid at one
  change CertifiedReplay s targets replies mid [⟨mid.pc, some (iatSlot (name.base s.pc) name.offset, 8), none, none⟩] [] last at two
  change CertifiedReplay s targets replies last [⟨last.pc, none, none, none⟩] [] _ at three
  rw [pc0] at one
  rw [pc1] at two
  rw [pc2] at three
  exact one.append (two.append three)

end Discv5.ShellClose.ARM64.Windows
