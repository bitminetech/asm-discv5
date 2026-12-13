import Proofs.Discv5ShellReceiveARM64WindowsExchange
import Proofs.Discv5ShellNowARM64System
import Proofs.Discv5ShellEndpointARM64
import Proofs.Discv5ShellReceiveARM64LinuxAmbient

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.ARM64.Linux (supportedKind registerSafe supported_kept)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

def Unspilled (r : BitVec 5) : Prop :=
  r = 18 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28

def Ambient (s t : State) : Prop :=
  t.tpidrEl0 = s.tpidrEl0 ∧
  (∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat < 16 →
    (t.vregs.read r).truncate 64 = (s.vregs.read r).truncate 64) ∧
  (∀ r : BitVec 5, Unspilled r → t.readReg64 (.gpr r) = s.readReg64 (.gpr r))

theorem Ambient.refl (s : State) : Ambient s s := ⟨rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
theorem Ambient.trans {s t u : State} (a : Ambient s t) (b : Ambient t u) : Ambient s u :=
  ⟨b.1.trans a.1, fun r low high => (b.2.1 r low high).trans (a.2.1 r low high),
    fun r kept => (b.2.2 r kept).trans (a.2.2 r kept)⟩

private def classified (instr : Instr) : Bool :=
  (supportedKind instr || (match instr with | .br _ => true | _ => false)) &&
    registerSafe 18 instr && registerSafe 25 instr && registerSafe 26 instr &&
    registerSafe 27 instr && registerSafe 28 instr

private theorem wrapper_classified : ∀ slot : Slot,
    ((decode words[slot.val]).map classified).getD false = true := by decide +kernel

private theorem poll_classified : ∀ slot : Fin pollThunk.length,
    ((decode pollThunk[slot.val]).map classified).getD false = true := by decide +kernel

private theorem receive_classified : ∀ slot : Fin receiveThunk.length,
    ((decode receiveThunk[slot.val]).map classified).getD false = true := by decide +kernel

private theorem error_classified : ∀ slot : Fin errorThunk.length,
    ((decode errorThunk[slot.val]).map classified).getD false = true := by decide +kernel

private theorem ImageInstruction.classified {base pc instr} (op : ImageInstruction base pc instr) :
    classified instr = true := by
  obtain ⟨start, text, member, slot, _, decoded⟩ := op
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with h | h | h | h
  · cases h
    simpa only [decoded, Option.map_some, Option.getD_some] using wrapper_classified slot
  · cases h
    simpa only [decoded, Option.map_some, Option.getD_some] using poll_classified slot
  · cases h
    simpa only [decoded, Option.map_some, Option.getD_some] using receive_classified slot
  · cases h
    simpa only [decoded, Option.map_some, Option.getD_some] using error_classified slot

private theorem unspilled_range {r : BitVec 5} (kept : Unspilled r) :
    18 ≤ r.toNat ∧ r ≠ 0 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 30 := by
  rcases kept with rfl | rfl | rfl | rfl | rfl <;> decide

private def scalarView (s : State) := (s.tpidrEl0, s.vregs)

private theorem scalar_view {base : Address} {s : State} {i : Instr}
    (supported : supportedKind i = true) :
    scalarView ((program base).evalInst i s) = scalarView s := by
  cases i <;> simp only [supportedKind] at supported <;> try contradiction
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    execLdr, execStr, execLdp, execStp]
  all_goals repeat' split <;> simp_all [scalarView, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, State.setPState, State.setMem, State.setStatus]
  all_goals rfl

private theorem decoded_ambient {base : Address} {s : State} {i : Instr}
    (decoded : ImageInstruction base s.pc i) : Ambient s ((program base).evalInst i s) := by
  have check := decoded.classified
  simp only [classified, Bool.and_eq_true, Bool.or_eq_true] at check
  obtain ⟨⟨⟨⟨⟨kind, save18⟩, save25⟩, save26⟩, save27⟩, save28⟩ := check
  rcases kind with supported | branch
  · have fields := scalar_view (base := base) (s := s) supported
    simp only [scalarView, Prod.mk.injEq] at fields
    refine ⟨fields.1, fun r _ _ => congrArg (fun v => (VRegFile.read v r).truncate 64) fields.2, ?_⟩
    intro r kept
    have notLink := (unspilled_range kept).2.2.2.2.2.2.2
    have safe : registerSafe r i = true := by
      rcases kept with rfl | rfl | rfl | rfl | rfl <;> assumption
    exact supported_kept base s i supported safe notLink
  · cases i <;> try cases branch
    exact ⟨rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

private theorem native_ambient (c : Discv5.ShellNow.ARM64.System.Completion)
    (status : BitVec 32) (m : Memory) (s : State) :
    Ambient s (nativeReturn c status m s) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r low high
    change (if 8 ≤ r.toNat ∧ r.toNat < 16 then
      (c.vectors r).extractLsb' 64 64 ++ (s.vregs.read r).truncate 64
      else c.vectors r).truncate 64 = _
    rw [if_pos ⟨low, high⟩]
    exact BitVec.setWidth_append_eq_right
  · intro r kept
    rcases kept with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem Replay.ambient {api owner socket s out old final trace effects}
    (run : Replay api owner socket s old trace effects out final) : Ambient s out := by
  induction run with
  | done => exact .refl _
  | instruction instr _ _ _ _ decoded _ _ ih => exact (decoded_ambient decoded).trans ih
  | @clock s next _ _ _ _ _ _ c _ _ _ entry child _ ih =>
      have abi := (Discv5.ShellNow.ARM64.System.prove .windows).abi _ c _ _ _ entry child
      have same := (Discv5.ShellNow.ARM64.System.prove .windows).effects _ c _ _ _ entry child
      have tls := congrArg State.tpidrEl0 same.1
      refine (show Ambient s next from ⟨tls, abi.2.2.2.2, ?_⟩).trans ih
      intro r kept
      simp only [State.readReg64, abi.2.2.2.1 r (unspilled_range kept).1]
  | @endpoint s next _ _ _ _ _ _ _ _ entry _ _ child _ ih =>
      have abi := (Discv5.ShellEndpoint.ARM64.prove .windows).abi _ _ _ entry child
      have same := (Discv5.ShellEndpoint.ARM64.prove .windows).effects _ _ _ entry child
      have tls := congrArg State.tpidrEl0 same
      have low (r : BitVec 5) : (next.vregs.read r).truncate 64 = (s.vregs.read r).truncate 64 := by
        have vectors := congrArg (fun v : State => (v.vregs.read r).truncate 64) same
        exact vectors
      refine (show Ambient s next from ⟨tls, fun r _ _ => low r, ?_⟩).trans ih
      intro r kept
      obtain ⟨_, h0, h9, h10, h11, h12, h13, _⟩ := unspilled_range kept
      simp only [State.readReg64, abi.2.2.2 r h0 h9 h10 h11 h12 h13]
  | poll _ _ _ _ _ _ _ _ _ ih => exact (native_ambient _ _ _ _).trans ih
  | receive _ _ _ _ _ _ _ _ _ _ ih => exact (native_ambient _ _ _ _).trans ih
  | lastError _ _ _ _ _ _ _ _ ih => exact (native_ambient _ _ _ _).trans ih

theorem Refines.abi {api table owner socket deadline result effects out trace actual final}
    (entry : Entry api table socket deadline owner)
    (spec : Refines api owner socket deadline result effects)
    (run : Replay api owner socket owner none trace actual out final)
    (atReturn : out.pc = resume owner)
    (inputs : actual.map Effect.input = effects.map Effect.input) :
    Returned owner out ∧ Ambient owner out := by
  obtain ⟨_, _, _, returned, _, _, _, _, _⟩ := spec.finished entry run atReturn inputs
  exact ⟨returned, run.ambient⟩

end Discv5.ShellReceive.ARM64.Windows
