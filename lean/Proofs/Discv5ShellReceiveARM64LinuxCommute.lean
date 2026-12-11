import Proofs.Discv5ShellReceiveARM64LinuxEntryPatch

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

private theorem owned_instruction {owner s : State} {ins : Instr} {address : Address}
    (away : Peer owner address) (loan : UserLoan owner s ins) :
    (∀ p n, (Discv5.ShellSockaddr.ARM64.observe ins s).read = some (p,n) → Apart address p n) ∧
    (∀ p n, (Discv5.ShellSockaddr.ARM64.observe ins s).write = some (p,n) → Apart address p n) := by
  cases ins <;> constructor <;> intro p n seen <;>
    simp only [Discv5.ShellSockaddr.ARM64.observe] at seen <;> try contradiction
  all_goals obtain ⟨rfl, rfl⟩ := Option.some.inj seen
  all_goals first | exact away.read loan | exact away.write loan

private theorem user_loan_patch {owner s : State} {ins : Instr} {address : Address}
    (away : Peer owner address) (loan : UserLoan owner s ins) (byte : BitVec 8) :
    UserLoan (patch owner address byte) (patch s address byte) ins := by
  cases ins <;> try trivial
  all_goals simp only [UserLoan, patch_addr]
  all_goals first | exact read_loan_patch away loan byte | exact write_loan_patch loan address byte

private theorem wrapper_fetch_patch {table socket deadline owner s i ins peer}
    (e : Entry table socket deadline owner) (away : Peer owner peer)
    (fetched : Fetches owner.pc s i ins) (byte : BitVec 8) :
    Fetches (patch owner peer byte).pc (patch s peer byte) i ins := by
  have instruction : Apart peer s.pc 4 := by
    rw [fetched.2.1]
    exact apart_suffix (code_apart e away (r := code owner) (by simp [executableRegions]))
      (off := i.val * 4) (by change i.val * 4 + 4 ≤ 352; have := i.isLt; omega)
  exact ⟨fetched.1, fetched.2.1, fetched.2.2.1,
    (patch_fetch _ s peer byte instruction).trans fetched.2.2.2⟩

private theorem wrapper_observe_patch {s : State} {i : Slot} {ins : Instr} (a : Address) (b : BitVec 8) :
    observe i ins (patch s a b) = observe i ins s := by
  simp only [observe, patch_observe, patch_readReg64]

theorem Replay.commute {table socket deadline owner s t trace effects peer}
    (e : Entry table socket deadline owner) (away : Peer owner peer) (byte : BitVec 8)
    (run : Replay owner s trace effects t) :
    Replay (patch owner peer byte) (patch s peer byte) trace effects (patch t peer byte) := by
  induction run with
  | done => exact .done _
  | @ordinary start next final trace effects i ins fetched live normal loan step tail ih =>
    have apart := owned_instruction away loan
    have evaluated := supported_patch (userProgram owner.pc) start peer byte ins
      (kind_for fetched.2.2.1 normal) apart.1 apart.2
    rw [step] at evaluated
    have path := Replay.ordinary i ins (wrapper_fetch_patch e away fetched byte) live normal
      (user_loan_patch away loan byte) evaluated ih
    rwa [wrapper_observe_patch] at path
  | @clock start next final trace clockTrace effects c whereAt live link stack checked child tail ih =>
    obtain ⟨code, buffer⟩ := child_clock_apart e away whereAt stack
    exact .clock c whereAt live link stack (clock_entry_patch checked code buffer byte)
      (clock_return_patch e away checked whereAt stack child byte) ih
  | @endpoint start next final trace epTrace effects whereAt live link stack checked source target child tail ih =>
    have code : Apart peer start.pc 136 := by
      rw [whereAt]
      exact code_apart e away (r := endpointCode owner) (by simp [executableRegions])
    rw [← whereAt, ← link] at child
    have commute := endpoint_patch e away checked whereAt source target child byte
    rw [whereAt, link] at commute
    exact .endpoint whereAt live link stack (endpoint_entry_patch checked code (away.read source) byte)
      (read_loan_patch away source byte) (write_loan_patch target peer byte) commute ih
  | @poll start final trace effects c fetched live number loan tail ih =>
    have same := poll_memory_patch away loan byte c
    have current : returnFromTrap (patch start peer byte) c.result (c.memory (patch start peer byte)) =
        patch (returnFromTrap start c.result (c.memory start)) peer byte := by rw [same]; rfl
    have path := Replay.poll c (wrapper_fetch_patch e away fetched byte) live number
      (patch_poll_loan away loan byte) (current.symm ▸ ih)
    rwa [poll_call_patch away loan byte] at path
  | @receive start final trace effects c fetched live number loan tail ih =>
    have same := receive_memory_patch away loan byte c
    have current : returnFromTrap (patch start peer byte) c.result (c.memory (patch start peer byte)) =
        patch (returnFromTrap start c.result (c.memory start)) peer byte := by rw [same]; rfl
    have path := Replay.receive c (wrapper_fetch_patch e away fetched byte) live number
      (patch_receive_loan away loan byte) (current.symm ▸ ih)
    rwa [receive_call_patch away loan byte] at path

theorem Prefix.commute {table socket deadline owner s trace effects peer}
    (e : Entry table socket deadline owner) (away : Peer owner peer) (byte : BitVec 8)
    (run : Prefix owner s trace effects) : Prefix (patch owner peer byte) (patch s peer byte) trace effects := by
  cases run with
  | caller run => exact .caller (run.commute e away byte)
  | @clock entry u events before effects c run address link stack checked inside =>
    obtain ⟨code, buffer⟩ := child_clock_apart e away address stack
    obtain ⟨later, fullTrace, full, _, _⟩ :=
      ARM64.Linux.discv5_shell_now.equal.termination c entry checked
    obtain ⟨suffix, eq⟩ := clock_prefix inside full (fun _ => rfl)
    have safe := (ARM64.Linux.discv5_shell_now.equal.memorySafety c entry later fullTrace checked full).1
    rw [eq] at safe
    have grants := fun o ho => safe o (List.mem_append.mpr (.inl ho))
    exact .clock c (run.commute e away byte) address link stack (clock_entry_patch checked code buffer byte)
      (clock_segment_patch c checked inside checked.imageLoaded grants code buffer byte)
  | @endpoint entry u events before effects run address link stack checked source target inside =>
    have code : Apart peer entry.pc 136 := by
      rw [address]
      exact code_apart e away (r := endpointCode owner) (by simp [executableRegions])
    rw [← address, ← link] at inside
    obtain ⟨later, fullTrace, full, _, _⟩ :=
      ARM64.Linux.discv5_shell_endpoint.equal.termination entry checked
    obtain ⟨suffix, eq⟩ := endpoint_prefix inside full
    have safe := (ARM64.Linux.discv5_shell_endpoint.equal.memorySafety entry later fullTrace checked full).1
    rw [eq] at safe
    have grants := fun o ho => safe o (List.mem_append.mpr (.inl ho))
    have patched := endpoint_segment_patch checked inside checked.imageLoaded grants code
      (away.read source) (away.write target) byte
    rw [address, link] at patched
    exact .endpoint (run.commute e away byte) address link stack
      (endpoint_entry_patch checked code (away.read source) byte)
      (read_loan_patch away source byte) (write_loan_patch target peer byte) patched

end Discv5.ShellReceive.ARM64.Linux
