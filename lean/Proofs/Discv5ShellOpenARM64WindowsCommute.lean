import Proofs.Discv5ShellOpenARM64WindowsPrefix
import Proofs.Discv5ShellOpenARM64WindowsNativePeer

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.ARM64.Linux (Apart patch patch_addr patch_fetch apart_suffix
  patch_observe supported_patch supportedKind patch_allPerm patch_readable)
open Discv5.ShellReceive.ARM64.Windows (endpoint_segment_patch endpoint_segment_of_complete endpoint_loaded_patch)
open Discv5.ShellOpen.Windows (Operation observed)

theorem code_apart {ep owner r peer}
    (e : Entry ep owner) (away : Peer owner peer)
    (member : r ∈ executableRegions owner) : Apart peer r.base r.size := by
  intro i fit same
  apply away.1 r (by simp [member])
  rw [← same]
  exact Discv5.Bucket.ARM64.offset_in (e.regions r (by simp [member])) fit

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

private theorem wrapper_fetch_patch {ep owner s i ins peer}
    (e : Entry ep owner) (away : Peer owner peer)
    (fetched : Fetches owner.pc s i ins) (byte : BitVec 8) :
    Fetches (patch owner peer byte).pc (patch s peer byte) i ins := by
  have instruction : Apart peer s.pc 4 := by
    rw [fetched.2.1]
    exact apart_suffix (code_apart e away (r := code owner) (by simp [executableRegions]))
      (off := i.val * 4) (by change i.val * 4 + 4 ≤ 456; have := i.isLt; omega)
  exact ⟨fetched.1, fetched.2.1, fetched.2.2.1,
    (patch_fetch _ s peer byte instruction).trans fetched.2.2.2⟩

private theorem wrapper_observe_patch {s : State} {i : Slot} {ins : Instr} (a : Address) (b : BitVec 8) :
    observe i ins (patch s a b) = observe i ins s := by
  simp only [observe, patch_observe]

theorem kind_for {i : Slot} {instr : Instr} (decodedInstr : decoded i = some instr) :
    supportedKind instr = true := by
  have kinds : ∀ i : Slot, ((decoded i).map supportedKind).getD false = true := by decide +kernel
  simpa only [decodedInstr, Option.map_some, Option.getD_some] using kinds i

theorem stub_kind (op : Operation) (i : Fin 3) :
    supportedKind (stubInstruction op i) = true ∨ stubInstruction op i = .br (.gpr 16) := by
  revert i
  cases op <;> decide +kernel

private theorem stub_fetch_patch {ep owner s op i peer}
    (e : Entry ep owner) (away : Peer owner peer)
    (fetched : StubFetch owner.pc s op i) (byte : BitVec 8) :
    StubFetch (patch owner peer byte).pc (patch s peer byte) op i := by
  have instruction : Apart peer s.pc 4 := by
    rw [fetched.2.1]
    exact apart_suffix (code_apart e away (r := stubRegion owner op) (stub_member owner op))
      (off := i.val * 4) (by change i.val * 4 + 4 ≤ 12; omega)
  exact ⟨fetched.1, fetched.2.1, (patch_fetch _ s peer byte instruction).trans fetched.2.2⟩

private theorem endpoint_entry_patch {s : State} {peer : Address}
    (checked : Discv5.ShellEndpoint.ARM64.Entry .windows s)
    (codeApart : Apart peer s.pc 136) (sourceApart : Apart peer (s.readReg64 .x0) 24)
    (byte : BitVec 8) : Discv5.ShellEndpoint.ARM64.Entry .windows (patch s peer byte) :=
  { checked with
    imageLoaded := endpoint_loaded_patch checked.imageLoaded codeApart byte
    inputRead := (patch_readable _ _ _ _ _ sourceApart).trans checked.inputRead
    outputWrite := (patch_allPerm _ _ _ _ _ _).trans checked.outputWrite
    returnExecutable := (patch_allPerm _ _ _ _ _ _).trans checked.returnExecutable }

theorem Replay.commute {ep owner s t trace effects peer c old last}
    (e : Entry ep owner) (away : Peer owner peer) (byte : BitVec 8)
    (run : Replay owner c s trace effects t old last) :
    Replay (patch owner peer byte) c (patch s peer byte) trace effects (patch t peer byte) old last := by
  induction run with
  | done => exact .done _
  | @ordinary start next final trace effects old last i ins fetched live normal loan step tail ih =>
    have apart := owned_instruction away loan
    have evaluated := supported_patch (userProgram owner.pc) start peer byte ins
      (kind_for fetched.2.2.1) apart.1 apart.2
    rw [step] at evaluated
    have path := Replay.ordinary i ins (wrapper_fetch_patch e away fetched byte) live normal
      (user_loan_patch away loan byte) evaluated ih
    rwa [wrapper_observe_patch] at path
  | @stub start next final trace effects old last op i fetched live loan step tail ih =>
    have evaluated : (userProgram owner.pc).evalInst (stubInstruction op i) (patch start peer byte) =
        patch next peer byte := by
      rw [← step]
      rcases stub_kind op i with kind | branch
      · have apart := owned_instruction away loan
        exact supported_patch _ _ _ _ _ kind apart.1 apart.2
      · rw [branch]
        rfl
    have path := Replay.stub op i (stub_fetch_patch e away fetched byte) live
      (user_loan_patch away loan byte) evaluated ih
    simpa only [stubObserve, patch_observe] using path
  | @native start final trace effects old last op running whereAt live link stack loan licensed tail ih =>
    rw [← resume_patch away loan byte] at ih
    have pc : (patch start peer byte).pc = api (patch owner peer byte) op := by
      rw [api_patch e away]
      exact whereAt
    have path := Replay.native (s := patch start peer byte) op running pc live link stack (nativeLoan_patch away loan byte) licensed ih
    rwa [arguments_patch away loan byte] at path
  | @endpoint start next final trace events effects old last whereAt live link stack checked source target child tail ih =>
    have code : Apart peer start.pc 136 := by
      rw [whereAt]
      exact code_apart e away (r := endpointCode owner) (by simp [executableRegions])
    have safe := (ARM64.Windows.discv5_shell_endpoint.equal.memorySafety _ _ _ checked child).1
    have commute := endpoint_segment_patch checked (endpoint_segment_of_complete child) checked.imageLoaded
      safe code (away.read source) (away.write target) byte
    exact .endpoint whereAt live link stack (endpoint_entry_patch checked code (away.read source) byte)
      (read_loan_patch away source byte) (write_loan_patch target peer byte)
      (commute.finish (ARM64.Windows.discv5_shell_endpoint.equal.abi _ _ _ checked child).2.1) ih
  | @sockaddr start next final trace events effects old last whereAt live link stack checked source target child tail ih =>
    have code : Apart peer start.pc 148 := by
      rw [whereAt]
      exact code_apart e away (r := sockaddrCode owner) (by simp [executableRegions])
    have safe := (ARM64.Windows.discv5_shell_sockaddr.equal.memorySafety _ _ _ checked child).1
    have commute := sockaddr_segment_patch checked child checked.image
      safe code (away.read source) (away.write target) byte
    exact .sockaddr whereAt live link stack (sockaddr_entry_patch checked code (away.read source) byte)
      (read_loan_patch away source byte) (write_loan_patch target peer byte)
      commute ih


end Discv5.ShellOpen.ARM64.Windows
