import Proofs.Discv5ShellReceiveX86_64WindowsPrologue

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)

set_option maxRecDepth 4096

inductive Winsock
  | poll
  | receive
  | error

def Winsock.site : Winsock → Site
  | .poll => .pollThunk
  | .receive => .receiveThunk
  | .error => .errorThunk

def Winsock.callSlot : Winsock → Fin chunks.length
  | .poll => ⟨25, by decide⟩
  | .receive => ⟨40, by decide⟩
  | .error => ⟨68, by decide⟩

def Winsock.address (api : APIs) : Winsock → Val
  | .poll => api.poll
  | .receive => api.receive
  | .error => api.error

def Winsock.displacement : Winsock → Val
  | .poll => 0xcdb
  | .receive => 0xc9f
  | .error => 0xbe4

def Winsock.iatDelta : Winsock → Val
  | .poll => 0x13ba
  | .receive => 0x13da
  | .error => 0x13f2

def Winsock.returnOffset : Winsock → Val
  | .poll => 0x65
  | .receive => 0xb1
  | .error => 0x11c

def Winsock.iat (call : Winsock) (base : Val) : Region :=
  ⟨call.site.pc base + 6#64 + call.iatDelta, 8⟩

def Winsock.thunk (call : Winsock) : Instr :=
  ⟨.jmp (.indirect (.mem {ripRel := true, disp := call.iatDelta})), 6⟩

private theorem import_slots (call : Winsock) (owner : Cpu) :
    call.iat owner.rip ∈ iatRegions owner.rip := by
  cases call <;> simp [Winsock.iat, Winsock.site, Site.pc, Winsock.iatDelta, iatRegions]

private theorem import_region (call : Winsock) (owner : Cpu) :
    (⟨call.site.pc owner.rip, call.site.encoding.length⟩ : Region) ∈ linkedCode owner := by
  cases call <;> simp [linkedCode, codeRegions, Winsock.site, Site.pc, Site.encoding,
    pollThunk, receiveThunk, errorThunk]

private theorem import_body {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (call : Winsock) :
    Loaded owner.mem (call.site.pc owner.rip) call.site.encoding := by
  cases call
  · exact entry.pollThunkLoaded
  · exact entry.receiveThunkLoaded
  · exact entry.errorThunkLoaded

private theorem import_value {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (call : Winsock) :
    owner.mem.readSize .q (call.iat owner.rip).base = call.address api := by
  cases call
  · exact entry.pollIAT
  · exact entry.receiveIAT
  · exact entry.errorIAT

private theorem import_api (call : Winsock) (api : APIs) (owner : Cpu) :
    call.address api ∈ [api.clock, api.poll, api.receive, api.error, resume owner] := by
  cases call <;> simp [Winsock.address]

theorem winsock_thunk {g api table socket deadline owner s} {pending : Option UInt32}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (call : Winsock) (live : s.ms = none) (pc : s.rip = call.site.pc owner.rip) :
    Replay g api owner socket s pending [.nativeInstruction (observe s call.thunk)] []
      (s.setRip (call.address api)) pending := by
  let region : Region := ⟨call.site.pc owner.rip, call.site.encoding.length⟩
  let iat := call.iat owner.rip
  have code : region ∈ linkedCode owner := import_region call owner
  have codeSize : 0 < call.site.encoding.length := by cases call <;> decide
  have loads := stable_loaded entry stable code (import_body entry call)
  have valid := entry.regionsValid region (by simp [code])
  have iatStable : iat ∈ stableData owner := by
    unfold stableData
    exact List.mem_append_right _ (import_slots call owner)
  have iatRead : iat ∈ ownerReads owner := by
    unfold ownerReads
    exact List.mem_append_right _ (import_slots call owner)
  have iv := entry.regionsValid iat (by simp [iatStable])
  have slotValue : s.mem.readSize .q iat.base = call.address api := by
    rw [← import_value entry call]
    apply read_word_unchanged
    intro j jf
    exact stable _ (fun out allowed =>
      entry.immutable iat (by simp [iatStable]) out allowed _ (offset_in iv jf))
  have exec := (entry.apiCode _ (import_api call api owner)).1
  have inside : region.Contains s.rip := by
    rw [pc]
    have h := offset_in valid (i := 0) codeSize
    change region.Contains (call.site.pc owner.rip + 0#64) at h
    simpa only [BitVec.add_zero] using h
  have bytes : fetch s call.site.encoding.length = call.site.encoding := by
    have h := fetch_loaded loads 0 call.site.encoding.length (by simp) (by simpa only [BitVec.add_zero] using pc)
    simpa using h
  have decoded : decode call.site.encoding = some call.thunk := by cases call <;> decide +kernel
  have target : s.mem.readSize .q (s.rip + 6#64 + call.iatDelta) = call.address api := by
    rw [pc]
    exact slotValue
  have taken : step call.thunk s = s.setRip (call.address api) := by
    have canon : canonical (s.mem.readSize .q (s.rip + 6#64 + call.iatDelta)) = true := target ▸ exec
    simp [Winsock.thunk, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem,
      Ea.addr, Ea.offset, Cpu.setRipChecked]
    change (if canonical (s.mem.readSize .q (s.rip + 6#64 + call.iatDelta)) then _ else _) = _
    rw [canon]
    simp [target, Cpu.setRip, live]
  have loan : AccessLoan g owner s call.thunk := by
    constructor
    · intro p n seen
      have addr : (observe s call.thunk).read = some (iat.base, 8) := by
        simp [Winsock.thunk, observe, Ea.addr, Ea.offset, pc, iat, Winsock.iat]
      rw [addr, Option.some.injEq, Prod.mk.injEq] at seen
      obtain ⟨rfl, rfl⟩ := seen
      exact ⟨fun j jf => ⟨iat, iatRead, offset_in iv jf⟩,
        fun j jf => entry.reads _ (by simp [iatStable]) _ (offset_in iv jf)⟩
    · intro p n seen
      contradiction
  have run := Replay.instruction (api := api) (socket := socket) call.site call.thunk live
    (fun h => entry.resumeOutside region code (h ▸ inside)) pc bytes decoded loan (.done _ pending)
  rw [taken] at run
  exact run

theorem winsock_call {g api table socket deadline owner s} {pending : Option UInt32}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (call : Winsock) (live : s.ms = none) (sp : s.regs.rsp = localBase owner)
    (pc : s.rip = (Site.wrapper call.callSlot).pc owner.rip) :
    let dest := call.site.pc owner.rip
    let link := owner.rip + call.returnOffset
    let child := enterCallState s dest link
    let out := child.setRip (call.address api)
    Replay g api owner socket s pending
      [.nativeInstruction (observe s ⟨.call (.rel call.displacement), 5⟩),
        .nativeInstruction (observe child call.thunk)] [] out pending ∧
      out.ms = none ∧ out.rip = call.address api ∧ out.regs.rsp = localBase owner - 8#64 ∧
      resume out = link ∧ Frame owner out ∧ homeLoan g owner out ∧
      ∀ a, ¬(⟨localBase owner - 8#64, 8⟩ : Region).Contains a → out.mem.read a = s.mem.read a := by
  let region : Region := ⟨call.site.pc owner.rip, call.site.encoding.length⟩
  have code : region ∈ linkedCode owner := import_region call owner
  have valid := entry.regionsValid region (by simp [code])
  have codeSize : 0 < region.size := by
    change 0 < call.site.encoding.length
    cases call <;> decide
  have inside : region.Contains region.base := by
    have atStart := offset_in valid (i := 0) codeSize
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using atStart
  have canon := (entry.execute region code _ inside).2
  have decoded : decode (Site.wrapper call.callSlot).encoding = some ⟨.call (.rel call.displacement), 5⟩ := by
    cases call <;> decide +kernel
  have ret : s.rip + 5#64 = owner.rip + call.returnOffset := by
    rw [pc]
    cases call <;> simp only [Site.pc, Winsock.callSlot, Winsock.returnOffset, BitVec.add_assoc] <;> rfl
  have target : s.rip + 5#64 + call.displacement = call.site.pc owner.rip := by
    rw [ret]
    cases call <;> simp only [Winsock.returnOffset, Winsock.displacement, Winsock.site, Site.pc,
      pollPC, receivePC, errorPC, BitVec.add_assoc] <;> rfl
  let child := enterCallState s (call.site.pc owner.rip) (owner.rip + call.returnOffset)
  obtain ⟨branch, childLive, childPC, childSP, childLink, childFrame, callMem⟩ :=
    relative_call_replay (pending := pending) entry stable live sp call.callSlot pc
      _ call.displacement _ canon decoded target ret
  have thunk := winsock_thunk (pending := pending) entry childFrame call childLive childPC
  refine ⟨branch.append thunk, childLive, rfl, childSP, childLink, childFrame, ?_, callMem⟩
  change Reads g owner child.regs.rsp 8 ∧ Writes g owner (child.regs.rsp + 8) 32
  rw [childSP]
  have stackRead : stack owner ∈ ownerReads owner := by simp [ownerReads]
  have stackWrite : stack owner ∈ ownerWrites owner := by simp [ownerWrites]
  have home : ∀ j < 32, (stack owner).Contains (localBase owner - 8#64 + 8 + BitVec.ofNat 64 j) := by
    intro j jf
    have address : localBase owner - 8#64 + 8 = (stack owner).base + 56#64 := by
      change localBase owner - 8#64 + 8#64 = _
      rw [BitVec.sub_add_cancel]
      change owner.regs.rsp - 248#64 = owner.regs.rsp - 304#64 + 56#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [address, BitVec.add_assoc, show 56#64 = BitVec.ofNat 64 56 from rfl, ← BitVec.ofNat_add]
    exact stack_offset entry (by omega)
  exact ⟨⟨fun j jf => ⟨stack owner, stackRead, clock_return_word_in_stack entry jf⟩,
      fun j jf => entry.reads _ (by simp) _ (clock_return_word_in_stack entry jf)⟩,
    ⟨fun j jf => ⟨stack owner, stackWrite, home j jf⟩,
      fun j jf => entry.writes _ stackWrite _ (home j jf)⟩⟩

end Discv5.ShellReceive.X86_64.Windows
