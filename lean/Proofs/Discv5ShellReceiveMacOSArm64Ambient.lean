import Proofs.Discv5ShellReceiveMacOSArm64FirstUse
import Proofs.Discv5ShellReceiveMacOSArm64Native
import Proofs.Discv5ShellReceiveARM64LinuxAmbient

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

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

theorem unspilled_range {r : BitVec 5} (kept : Unspilled r) :
    18 ≤ r.toNat ∧ r ≠ 0 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 30 := by
  rcases kept with rfl | rfl | rfl | rfl | rfl <;> decide

private def scalarView (s : State) := (s.tpidrEl0, s.vregs)

private theorem scalar_view {base : Address} {s : State} {i : Instr}
    (supported : supportedKind i = true) :
    scalarView ((linkedProgram base).evalInst i s) = scalarView s := by
  cases i <;> simp only [supportedKind] at supported <;> try contradiction
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    execLdr, execStr, execLdp, execStp]
  all_goals repeat' split <;> simp_all [scalarView, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, State.setPState, State.setMem, State.setStatus]
  all_goals rfl

open Discv5.ShellReceive.ARM64.Linux (read_kept_advance read_kept_pc read_kept_pstate
  read_kept_mem read_kept_status read_kept_write read_kept_write_width read_kept_if registerSafe)

variable {kept : BitVec 5}

theorem supported_kept (base : Address) (s : State) (i : Instr)
    (kind : supportedKind i = true) (safe : registerSafe kept i = true) (notLink : kept ≠ 30) :
    ((linkedProgram base).evalInst i s).readReg64 (.gpr kept) = s.readReg64 (.gpr kept) := by
  cases i <;> simp only [supportedKind] at kind <;> try contradiction
  all_goals simp only [registerSafe, decide_eq_true_eq, Bool.and_eq_true] at safe
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    execLdr, execStr, execLdp, execStp]
  all_goals repeat' split <;> simp_all only [read_kept_advance, read_kept_pc, read_kept_pstate, read_kept_mem, read_kept_status,
    read_kept_write, read_kept_write_width]
  all_goals try simp only [read_kept_advance, read_kept_pc, read_kept_pstate, read_kept_mem, read_kept_status]
  all_goals try solve | exact read_kept_write _ _ _ safe | exact read_kept_write_width _ _ _ _ safe
  case bl => exact read_kept_write _ _ _ (by intro h; exact notLink (Reg.gpr.inj h).symm)
  case ldr w sz signed rt addr =>
    obtain ⟨destSafe, baseSafe⟩ := safe
    cases addr <;> simp only [AddrMode.baseReg] at baseSafe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_kept_if, ite_self, read_kept_advance, read_kept_status, read_kept_mem, read_kept_write, read_kept_write_width, true_and, and_true]
    all_goals simp only [read_kept_write_width _ _ _ _ destSafe, read_kept_write _ _ _ baseSafe, read_kept_mem, ite_self]
  case str sz rt addr =>
    cases addr <;> simp only [AddrMode.baseReg] at safe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_kept_if, ite_self, read_kept_advance, read_kept_status, read_kept_mem, read_kept_write, read_kept_write_width, true_and, and_true]
    all_goals simp only [read_kept_write _ _ _ safe, read_kept_mem, ite_self]
  case ldp w signed rt rt2 addr =>
    obtain ⟨⟨destSafe, dest2Safe⟩, baseSafe⟩ := safe
    cases addr <;> simp only [AddrMode.baseReg] at baseSafe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_kept_if, ite_self, read_kept_advance, read_kept_status, read_kept_mem, read_kept_write, read_kept_write_width, true_and, and_true]
    all_goals simp only [read_kept_write_width _ _ _ _ dest2Safe, read_kept_write_width _ _ _ _ destSafe, read_kept_write _ _ _ baseSafe, ite_self]
  case stp w rt rt2 addr =>
    cases addr <;> simp only [AddrMode.baseReg] at safe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_kept_if, ite_self, read_kept_advance, read_kept_status, read_kept_mem, read_kept_write, read_kept_write_width, true_and, and_true]
    all_goals simp only [read_kept_write _ _ _ safe, read_kept_mem, ite_self]


theorem native_ambient (c : ABICompletion) (s : State) (m : Memory) :
    Ambient s (nativeReturn c s m) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r low high
    change (if 8 ≤ r.toNat ∧ r.toNat < 16 then
      (c.vectors r).extractLsb' 64 64 ++ (s.vregs.read r).truncate 64
      else c.vectors r).truncate 64 = _
    rw [if_pos ⟨low, high⟩]
    exact BitVec.setWidth_append_eq_right
  · intro r kept
    rcases kept with rfl | rfl | rfl | rfl | rfl <;> rfl

def classified (i : Instr) : Bool :=
  (supportedKind i && registerSafe 18 i && registerSafe 25 i && registerSafe 26 i &&
    registerSafe 27 i && registerSafe 28 i) || decide (i = .ldrLit .W32 false (.gpr 16) 8)

theorem classified_ambient {base : Address} {s : State} {i : Instr} (check : classified i = true) :
    Ambient s ((linkedProgram base).evalInst i s) := by
  simp only [classified,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with ⟨⟨⟨⟨⟨kind,save18⟩,save25⟩,save26⟩,save27⟩,save28⟩ | rfl
  · have fields := scalar_view (base := base) (s := s) kind
    simp only [scalarView,Prod.mk.injEq] at fields
    refine ⟨fields.1,fun r _ _ => congrArg (fun v => (VRegFile.read v r).truncate 64) fields.2,?_⟩
    intro r kept
    have safe : registerSafe r i = true := by
      rcases kept with rfl | rfl | rfl | rfl | rfl <;> assumption
    exact supported_kept base s i kind safe (unspilled_range kept).2.2.2.2.2.2.2
  · simp only [Program.evalInst,execInstWithSvc,execLdrLit]
    repeat' split
    all_goals
      refine ⟨rfl,fun _ _ _ => rfl,?_⟩
      intro r kept
      rcases kept with rfl | rfl | rfl | rfl | rfl <;> rfl

end Discv5.ShellReceive.MacOS.ARM64
