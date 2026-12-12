import Proofs.Discv5ShellReceiveARM64WindowsEndpoint
import Proofs.Discv5ShellReceiveARM64WindowsPadding

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within observe)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → Reg := .gpr

theorem zero_keeps (m : Memory) (p a : Address) (n : Nat)
    (apart : ¬Within p n a) : (zeroBytes m p n).cells a = m.cells a := by
  induction n generalizing m p with
  | zero => rfl
  | succ n ih =>
    have head : a ≠ p := by
      intro h
      exact apart ⟨0, by omega, by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h⟩
    have tail : ¬Within (p + 1) n a := by
      rintro ⟨i, fit, h⟩
      apply apart
      refine ⟨1+i, by omega, ?_⟩
      rw [h, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    exact (ih _ _ tail).trans (Discv5.Model.NodeRemove.ARM64.write8_cell_other _ _ _ _ head)

theorem packet_keeps {api table socket deadline owner} {s : State}
    (entry : Entry api table socket deadline owner)
    (length : (s.readReg64 (r 22)).toNat ≤ packetCapacity)
    (mem : Memory) (a : Address) (outside : ¬(event owner).Contains a) :
    let count := (s.readReg64 (r 22)).toNat
    (zeroBytes (packetMemory mem (event owner).base (s.readReg64 (r 22)))
      ((event owner).base + BitVec.ofNat 64 (56+count)) (tailPadding count)).cells a = mem.cells a := by
  have paddingApart : ¬Within ((event owner).base + BitVec.ofNat 64 (56 + (s.readReg64 (r 22)).toNat))
      (tailPadding (s.readReg64 (r 22)).toNat) a := by
    rintro ⟨i, fit, rfl⟩
    exact outside (event_contains entry _ _ (padded_fit length) fit)
  dsimp only
  rw [zero_keeps _ _ _ _ paddingApart]
  have header (mem : Memory) (off : Nat) (fit : off + 8 ≤ eventCapacity) (word : Address) :
      (mem.write64 ((event owner).base + BitVec.ofNat 64 off) word).cells a = mem.cells a := by
    apply Discv5.Bucket.ARM64.write64_outside
    rintro ⟨i, bound, rfl⟩
    exact outside (event_contains entry off 8 fit bound)
  have first (mem : Memory) (word : Address) : (mem.write64 (event owner).base word).cells a = mem.cells a := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using header mem 0 (by decide) word
  simp only [packetMemory]
  change (((mem.write64 ((event owner).base + BitVec.ofNat 64 48) (s.readReg64 (r 22))).write64
    (event owner).base (WindowsWait.roundedPacket (s.readReg64 (r 22)))).write64
    ((event owner).base + BitVec.ofNat 64 8) 1).cells a = _
  rw [header _ 8 (by decide), first, header _ 48 (by decide)]

private theorem saved_from_same_event {api table socket deadline owner s out}
    (entry : Entry api table socket deadline owner) (saved : SavedRegisters owner s)
    (outside : ∀ a, ¬(event owner).Contains a → out.mem.cells a = s.mem.cells a) :
    SavedRegisters owner out := by
  have word (off : Nat) (fit : off+8 ≤ 64) :
      out.mem.read64 (savedBase owner + BitVec.ofNat 64 off) =
        s.mem.read64 (savedBase owner + BitVec.ofNat 64 off) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro j jf
    apply outside
    intro own
    apply entry.separate _ _ own
    have base : savedBase owner = (stack owner).base + BitVec.ofNat 64 240 := by
      simp only [savedBase, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact Discv5.Bucket.ARM64.offset_in (entry.regionsValid (stack owner) (by simp [ownerWrites]))
      (by change _ < 304; omega)
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56⟩ := saved
  have first : out.mem.read64 (savedBase owner) = s.mem.read64 (savedBase owner) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using word 0 (by decide)
  exact ⟨first.trans h0, (word 8 (by decide)).trans h8, (word 16 (by decide)).trans h16,
    (word 24 (by decide)).trans h24, (word 32 (by decide)).trans h32, (word 40 (by decide)).trans h40,
    (word 48 (by decide)).trans h48, (word 56 (by decide)).trans h56⟩

theorem finish_endpoint {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner) (saved : SavedRegisters owner s)
    (pc : s.pc = pcAt owner.pc ⟨43, by decide⟩) (eventPtr : s.readReg64 (r 21) = (event owner).base)
    (size : (s.readReg64 (r 22)).toNat ≤ packetCapacity) :
    ∃ out trace, Replay api owner socket s none trace [] out none ∧ trace.length ≤ 48 ∧ Returned owner out ∧
      (if s.readReg64 .x0 = 0 then
        out.mem = idleMemory s.mem (event owner).base 10047 ∧
          out.mem.read64 (event owner).base = 24 ∧ out.mem.read64 ((event owner).base + 8) = 8 ∧
          out.mem.read64 ((event owner).base + 16) = 10047
       else
        let length := s.readReg64 (r 22)
        out.mem = zeroBytes (packetMemory s.mem (event owner).base length)
          ((event owner).base + BitVec.ofNat 64 (56+length.toNat)) (tailPadding length.toNat)) := by
  let a := (s.writeReg64 (r 23) 10047).advancePC
  let b := if s.readReg64 .x0 = 0 then a.setPC (a.pc + 92) else a.advancePC
  let setError := Instr.moveWide .W64 .MOVZ (r 23) 10047 0
  let reject := Instr.cbz .W64 false .x0 92
  have aPC : a.pc = pcAt owner.pc ⟨44, by decide⟩ := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [pcAt, BitVec.add_assoc]
  have first := branch_step entry stable ⟨43, by decide⟩ live pc setError
    (by decide +kernel) none rfl rfl (show (program owner.pc).evalInst setError s = a from rfl)
  have branch : (program owner.pc).evalInst reject a = b := by
    change (if s.readReg64 .x0 == 0 then a.setPC (a.pc + 92) else a.advancePC) = _
    simp [b]
  have second := branch_step (s := a) entry stable ⟨44, by decide⟩ live aPC reject
    (by decide +kernel) none rfl rfl branch
  by_cases noFamily : s.readReg64 .x0 = 0
  · have same : b = a.setPC (a.pc + 92) := if_pos noFamily
    have bPC : b.pc = pcAt owner.pc ⟨67, by decide⟩ := by
      rw [same]
      change a.pc + 92#64 = _
      rw [aPC]
      simp [pcAt, BitVec.add_assoc]
    have bFrame : Frame owner b := by rw [same]; exact stable
    have bSaved : SavedRegisters owner b := by rw [same]; exact saved
    have bLive : b.status = .Running := by rw [same]; exact live
    have bSP : b.sp = localBase owner := by rw [same]; exact sp
    have bEvent : b.readReg64 (r 21) = (event owner).base := by rw [same]; exact eventPtr
    have bDiag : b.readReg64 (r 23) = 10047 := by rw [same]; rfl
    have bMem : b.mem = s.mem := by rw [same]; rfl
    obtain ⟨out, _, close, len, returned, mem, sz, tag, diag⟩ :=
      publish_idle_and_return entry bFrame bLive bEvent bPC bSaved bSP
    simp only [if_pos noFamily]
    rw [bMem, bEvent, bDiag] at mem
    rw [bEvent] at sz tag
    rw [bEvent, bDiag] at diag
    exact ⟨out, _, (first.append second).append close, by simp [len], returned, mem, sz, tag, diag⟩
  · have same : b = a.advancePC := if_neg noFamily
    have bPC : b.pc = pcAt owner.pc ⟨45, by decide⟩ := by
      rw [same]
      change a.pc + 4#64 = _
      rw [aPC]
      simp [pcAt, BitVec.add_assoc]
    have bFrame : Frame owner b := by rw [same]; exact stable
    have bSaved : SavedRegisters owner b := by rw [same]; exact saved
    have bLive : b.status = .Running := by rw [same]; exact live
    have bSP : b.sp = localBase owner := by rw [same]; exact sp
    have bEvent : b.readReg64 (r 21) = (event owner).base := by rw [same]; exact eventPtr
    have bLen : b.readReg64 (r 22) = s.readReg64 (r 22) := by rw [same]; rfl
    have bMem : b.mem = s.mem := by rw [same]; rfl
    have bSize : (b.readReg64 (r 22)).toNat ≤ packetCapacity := by rw [bLen]; exact size
    obtain ⟨header, _, packet, packetLen, hPC, hSP, hLive, hFrame, hMem⟩ :=
      publish_packet entry bFrame bLive bEvent bPC bSize
    have hSaved := saved_from_same_event entry bSaved (out := header) (fun p away => by
      rw [hMem]
      exact packet_keeps entry bSize _ p away)
    obtain ⟨out, _, close, len, mem, returned⟩ :=
      return_from_status entry hFrame hLive (hSP.trans bSP) hPC hSaved
    simp only [if_neg noFamily]
    refine ⟨out, _, ((first.append second).append packet).append close, ?_, returned, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, len]
      omega
    · rw [mem, hMem, bMem, bLen]

end Discv5.ShellReceive.ARM64.Windows
