import Proofs.Discv5ShellReceiveARM64WindowsAmbient
import Proofs.Discv5ShellOpenARM64MacOSTraceSafety

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

open Discv5.ShellReceive.ARM64.Linux (supportedKind registerSafe supported_kept)
open Discv5.ShellReceive.ARM64.Windows (Ambient Unspilled)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

omit host in
private theorem scalar_classified : ∀ i : Slot,
    ((decoded i).map Discv5.ShellReceive.ARM64.Windows.classified).getD false = true := by decide +kernel

omit host in
private theorem unspilled_range {r : BitVec 5} (kept : Unspilled r) :
    18 ≤ r.toNat ∧ r ≠ 0 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 30 := by
  rcases kept with rfl | rfl | rfl | rfl | rfl <;> decide

private def scalarView (s : State) := (s.tpidrEl0, s.vregs)

omit host in
private theorem scalar_view {base : Address} {s : State} {i : Instr}
    (supported : supportedKind i = true) :
    scalarView ((userProgram base).evalInst i s) = scalarView s := by
  cases i <;> simp only [supportedKind] at supported <;> try contradiction
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    execLdr, execStr, execLdp, execStp]
  all_goals repeat' split <;> simp_all [scalarView, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, State.setPState, State.setMem, State.setStatus]
  all_goals rfl

omit host in
private theorem decoded_ambient {base : Address} {s : State} {i : Instr}
    (check : Discv5.ShellReceive.ARM64.Windows.classified i = true) : Ambient s ((userProgram base).evalInst i s) := by
  simp only [Discv5.ShellReceive.ARM64.Windows.classified, Bool.and_eq_true, Bool.or_eq_true] at check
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

private theorem native_ambient (c : Environment) (op : Operation) (s : State) :
    Ambient s (resume c op s) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r low high
    change (if 8 ≤ r.toNat ∧ r.toNat < 16 then
      ((c.volatile op).vectors r).extractLsb' 64 64 ++ (s.vregs.read r).truncate 64
      else (c.volatile op).vectors r).truncate 64 = _
    rw [if_pos ⟨low, high⟩]
    exact BitVec.setWidth_append_eq_right
  · intro r kept
    rcases kept with rfl | rfl | rfl | rfl | rfl <;> rfl

omit host in
private theorem loader_ambient {s : State} {i : Instr} (base : Address)
    (shape : LoaderInstruction i) : Ambient s ((userProgram base).evalInst i s) := by
  cases shape
  case index =>
    change Ambient s (execLdrLit .W32 .W32 false (.gpr 16) 8 s)
    dsimp only [execLdrLit]
    split <;> refine ⟨rfl, fun _ _ _ => rfl, ?_⟩
    all_goals intro r kept; rcases kept with rfl | rfl | rfl | rfl | rfl <;> rfl
  all_goals exact decoded_ambient rfl

theorem LoaderRun.ambient {owner s t n trace} (run : LoaderRun owner n s trace t) : Ambient s t := by
  induction run with
  | done => exact .refl _
  | next i _ _ _ _ shape _ step _ ih =>
    rw [← step] at ih
    exact (loader_ambient _ shape).trans ih

private theorem resolver_ambient (base : Address) (c : Environment) (op : Operation) (s : State) :
    Ambient s (resolved base c op s) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r low high
    change (if 8 ≤ r.toNat ∧ r.toNat < 16 then
      ((c.binding op).vectors r).extractLsb' 64 64 ++ (s.vregs.read r).truncate 64
      else (c.binding op).vectors r).truncate 64 = _
    rw [if_pos ⟨low, high⟩]
    exact BitVec.setWidth_append_eq_right
  · intro r kept
    rcases kept with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem Dispatch.ambient {owner c op s trace t} (run : Dispatch owner c op s trace t) : Ambient s t := by
  cases run with
  | bound _ steps => exact steps.ambient
  | lazy _ steps => exact steps.ambient.trans (resolver_ambient _ _ _ _)

theorem Replay.ambient {owner s t trace effects c} (run : Replay owner c s trace effects t) :
    Ambient s t := by
  induction run with
  | done => exact .refl _
  | ordinary i instr fetched live user loan step tail ih =>
    rw [← step] at ih
    have ok := scalar_classified i
    rw [fetched.2.2.1] at ok
    exact (decoded_ambient ok).trans ih
  | native op _ _ route _ _ ih => exact route.ambient.trans ((native_ambient _ _ _).trans ih)
  | @endpoint s next _ _ _ _ _ _ _ _ entry _ _ child _ ih =>
      have abi := ARM64.MacOS.discv5_shell_endpoint.equal.abi _ _ _ entry child
      have same := ARM64.MacOS.discv5_shell_endpoint.equal.effects _ _ _ entry child
      have tls := congrArg State.tpidrEl0 same
      have low (r : BitVec 5) : (next.vregs.read r).truncate 64 = (s.vregs.read r).truncate 64 := by
        have vectors := congrArg (fun v : State => (v.vregs.read r).truncate 64) same
        exact vectors
      refine (show Ambient s next from ⟨tls, fun r _ _ => low r, ?_⟩).trans ih
      intro r kept
      obtain ⟨_, h0, h9, h10, h11, h12, h13, _⟩ := unspilled_range kept
      simp only [State.readReg64, abi.2.2.2 r h0 h9 h10 h11 h12 h13]
  | @sockaddr s next _ _ _ _ _ _ _ _ entry _ _ child _ ih =>
      have abi := ARM64.MacOS.discv5_shell_sockaddr.equal.abi _ _ _ entry child
      have same := ARM64.MacOS.discv5_shell_sockaddr.equal.effects _ _ _ entry child
      have tls := congrArg State.tpidrEl0 same
      have low (r : BitVec 5) : (next.vregs.read r).truncate 64 = (s.vregs.read r).truncate 64 := by
        have vectors := congrArg (fun v : State => (v.vregs.read r).truncate 64) same
        exact vectors
      refine (show Ambient s next from ⟨tls, fun r _ _ => low r, ?_⟩).trans ih
      intro r kept
      obtain ⟨_, h0, h9, h10, h11, h12, _, _⟩ := unspilled_range kept
      simp only [State.readReg64, abi.2.2.2 r h0 h9 h10 h11 h12]

end Discv5.ShellOpen.ARM64.MacOS
