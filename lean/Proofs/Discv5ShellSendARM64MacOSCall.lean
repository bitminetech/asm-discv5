import Proofs.Discv5ShellSendARM64MacOSSlots

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (site_advance)
open Discv5.Bucket.ARM64 (write64_outside offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

def callSite : Import → Nat
  | .sendto => 29
  | .errno => 31

def atImport (s : State) (name : Import) (u : State) : State :=
  (u.writeReg64 .lr (lazyResume s.pc name)).setPC (stubPC s.pc name)

theorem callerBL {loader table socket act s u} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState) (name : Import)
    (stable : MemoryFrame loader s u) (pc : u.pc = sitePC s.pc (callSite name)) (live : u.status = .Running) :
    Replay env loader s.pc (continuation s) phase u [.ordinary ⟨sitePC s.pc (callSite name), none, none⟩]
      [] phase (atImport s name u) := by
  cases name
  · have step : (program s.pc).evalInst instructions[29]! u = atImport s .sendto u := by
      change (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + 0x48dc#64) = _
      rw [pc, show sitePC s.pc (callSite .sendto) + 4#64 = lazyResume s.pc .sendto from site_advance _ _]
      unfold atImport sitePC callSite stubPC
      rw [BitVec.add_assoc]
      rfl
    have x := retire entry env phase ⟨29, by decide⟩ stable live pc step
    change Replay env loader s.pc (continuation s) phase u [.ordinary ⟨u.pc, none, none⟩] [] phase _ at x
    rw [pc] at x
    exact x
  · have step : (program s.pc).evalInst instructions[31]! u = atImport s .errno u := by
      change (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + 0x479c#64) = _
      rw [pc, show sitePC s.pc (callSite .errno) + 4#64 = lazyResume s.pc .errno from site_advance _ _]
      unfold atImport sitePC callSite stubPC
      rw [BitVec.add_assoc]
      rfl
    have x := retire entry env phase ⟨31, by decide⟩ stable live pc step
    change Replay env loader s.pc (continuation s) phase u [.ordinary ⟨u.pc, none, none⟩] [] phase _ at x
    rw [pc] at x
    exact x

theorem binderBlanks (s u : State) (name : Import) (i : BitVec 5) (kept : i.toNat ≤ 8 ∨ 18 ≤ i.toNat) :
    (atBinder loader s (sharedHelper s.pc name u)).regs.read i = u.regs.read i := by
  have h16 : i ≠ 16#5 := by
    intro eq
    subst i
    simp at kept
  have h17 : i ≠ 17#5 := by
    intro eq
    subst i
    simp at kept
  simp [atBinder, binderPointer, binderPage, helperSaved, cookieReady, cookiePage, sharedHelper, helperIndex,
    Discv5.Bucket.ARM64.savePair, State.setMem, State.setPC, State.writeReg64, RegFile.read, RegFile.write,
    h16, h17]

theorem importRegs (s u : State) (env : Environment) (loader : Loader) (name : Import)
    (i : BitVec 5) (kept : i.toNat ≤ 8 ∨ 18 ≤ i.toNat) :
    (importState loader env s name u).regs.read i = u.regs.read i := by
  have h16 : i ≠ 16#5 := by
    intro eq
    subst i
    simp at kept
  have stubRegs : (afterStub s.pc name (importTarget loader s.pc name) u).regs.read i = u.regs.read i := by
    simp [afterStub, stubPointer, stubPage, State.setPC, State.writeReg64, RegFile.read, RegFile.write, h16]
  unfold importState
  cases h : loader.binding name
  · simp only [boundState, boundReturn, RegFile.read]
    have index : ¬(8 < i.toNat ∧ i.toNat < 18) := by omega
    rw [if_neg index]
    exact (binderBlanks s _ name i kept).trans stubRegs
  · exact stubRegs

theorem importPC (s u : State) (env : Environment) (loader : Loader) (name : Import) :
    (importState loader env s name u).pc = loader.api name := by
  unfold importState
  cases h : loader.binding name
  · rfl
  · change importTarget loader s.pc name = _
    simp [importTarget, h, Binding.address]

theorem importSP (s u : State) (env : Environment) (loader : Loader) (name : Import)
    (sp : u.sp = (frame s).base) :
    (importState loader env s name u).sp = (frame s).base := by
  unfold importState
  cases h : loader.binding name
  · exact boundSP _ _ _ _ _
  · exact sp

theorem importLive (s u : State) (env : Environment) (loader : Loader) (name : Import) :
    (importState loader env s name u).status = u.status := by
  unfold importState
  cases loader.binding name <;> rfl

private theorem frameWithSameMemory {loader s u v} (frame : MemoryFrame loader s u)
    (memory : v.mem = u.mem) : MemoryFrame loader s v := by
  unfold MemoryFrame at *
  rw [memory]
  exact frame

theorem importMemory (s u : State) (env : Environment) (loader : Loader) (name : Import) :
    (importState loader env s name u).mem =
      match loader.binding name with
      | .resolved => u.mem
      | .unresolved =>
        (((u.mem.write64 (helperStack s).base ((bindIndex name).zeroExtend 64)).write64
          ((helperStack s).base + 8#64) (loaderCookie s.pc)).write64
          (lazySlot s.pc name) (loader.api name)) := by
  unfold importState
  cases loader.binding name
  · let stub := afterStub s.pc name (importTarget loader s.pc name) u
    change ((atBinder loader s (sharedHelper s.pc name stub)).mem.write64
      (lazySlot s.pc name) (loader.api name)) = _
    rw [binderMemory]
    rfl
  · rfl

theorem importFrame {loader table socket act s u} (entry : Entry loader table socket act s)
    (env : Environment) (name : Import) (stable : MemoryFrame loader s u) :
    MemoryFrame loader s (importState loader env s name u) := by
  have same := importMemory s u env loader name
  cases h : loader.binding name
  · have helperValid := entry.valid (helperStack s) (by simp)
    have first := frame_write stable (helperStack s).base ((bindIndex name).zeroExtend 64)
      (fun i hi => .inr (.inl ⟨⟨name, h⟩, offset_in helperValid (by change i < 16; omega)⟩))
    have second := frame_write first ((helperStack s).base + 8#64) (loaderCookie s.pc)
      (fun i hi => .inr (.inl ⟨⟨name, h⟩, offset_span helperValid (off := 8) (width := 8)
        (by change 16 ≤ 16; decide) i hi⟩))
    have member : Region.mk (lazySlot s.pc name) 8 ∈ loaderData s.pc := slotMember s name
    have valid := entry.valid _ (List.mem_append_left _ (List.mem_append_right _ member))
    have installed := frame_write second (lazySlot s.pc name) (loader.api name) (fun i hi => by
      have hit := offset_in valid hi
      cases name
      · exact .inr (.inr (.inr (.inl ⟨h, hit⟩)))
      · exact .inr (.inr (.inr (.inr ⟨h, hit⟩))))
    simp only [h] at same
    exact frameWithSameMemory installed same
  · simp only [h] at same
    exact frameWithSameMemory stable same

end Discv5.ShellSend.ARM64.MacOS
