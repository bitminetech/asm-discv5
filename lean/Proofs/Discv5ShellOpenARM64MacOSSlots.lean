import Proofs.Discv5ShellOpenARM64MacOSIsolation
import Equal.Discv5ShellSockaddrARM64MacOS
import Equal.Discv5ShellEndpointARM64MacOS

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ENREndpoint.ARM64 (read64_same read32_same allPerm_same)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable [host : Host] {ep : UDPEndpoint} {owner s t u : State} {c : Environment} {op : Operation}

open Discv5.Bucket.ARM64 (write64_outside)

omit host in
theorem store_isolated (base : Address) (s : State) (i : Instr) (a : Address)
    (kind : classified i = true)
    (away : match i with
      | .str size _ mode => ¬ Discv5.ShellSockaddr.ARM64.Within (evalAddrMode s mode).1 size.bytes a
      | .stp w _ _ mode => ¬ Discv5.ShellSockaddr.ARM64.Within (evalAddrMode s mode).1 (w.bits / 4) a
      | _ => True) :
    ((userProgram base).evalInst i s).mem.cells a = s.mem.cells a := by
  cases i <;> try exact congrArg (fun m : Memory => m.cells a) (no_store s kind rfl)
  case str w r mode =>
    cases w <;> try cases kind
    all_goals
      simp only [Program.evalInst, execInstWithSvc, execStr]
      dsimp only at away
      generalize eq : evalAddrMode s mode = pair at *
      obtain ⟨p,wb⟩ := pair
      split <;> try rfl
      dsimp only
      split <;> try rfl
      cases wb <;> first | exact store_word_outside _ _ _ _ away | exact write64_outside _ _ _ _ away
  case stp w r q mode =>
    cases w <;> try cases kind
    simp only [Program.evalInst, execInstWithSvc, execStp]
    dsimp only at away
    generalize eq : evalAddrMode s mode = pair at *
    obtain ⟨p,wb⟩ := pair
    split <;> try rfl
    dsimp only
    split <;> try rfl
    cases wb <;> exact store_pair_outside _ _ _ _ _ away

theorem user_slot (e : Entry ep owner) (k : Operation) {i : Slot} {instr : Instr}
    (fetch : Fetches owner.pc s i instr) (loan : UserLoan owner s instr)
    (step : (userProgram owner.pc).evalInst instr s = t) : UntouchedSlot owner s t k := by
  subst t
  have kind := wrapper_classified i
  rw [fetch.2.2.1] at kind
  apply read64_same
  intro j hj
  apply store_isolated _ _ _ _ kind
  cases instr <;> first | trivial | exact caller_away e k loan.1 hj

def visited (effects : List Receipt) := effects.map fun r => Call.operation r.call

omit host in
theorem args_op (s : State) (op : Operation) : Call.operation (arguments s op) = op := by
  cases op <;> rfl

theorem Guided.unvisited (e : Entry ep owner) {trace effects}
    (run : Guided owner c s trace effects t) (k : Operation) (new : k ∉ visited effects) :
    UntouchedSlot owner s t k := by
  induction run with
  | done => rfl
  | ordinary i instr fetch _ _ loan _ _ step _ ih =>
    exact Eq.trans (ih new) (user_slot e k fetch loan step)
  | native op pc _ route entry _ other _ ih =>
    simp only [visited, List.map_cons, observed, args_op, List.mem_cons, not_or] at new
    exact Eq.trans (ih new.2) (other k new.1)
  | sockaddr _ _ _ _ checked _ target _ child _ ih =>
    have outside := (ARM64.MacOS.discv5_shell_sockaddr.equal.memorySafety _ _ _ checked child).2.1
    exact Eq.trans (ih new) (read64_same _ (fun _ hi => outside _ (caller_away e k target.1 hi)))
  | endpoint _ _ _ _ checked _ target _ child _ ih =>
    have outside := (ARM64.MacOS.discv5_shell_endpoint.equal.memorySafety _ _ _ checked child).2.1
    exact Eq.trans (ih new) (read64_same _ (fun _ hi => outside _ (caller_away e k target.1 hi)))

end Discv5.ShellOpen.ARM64.MacOS
