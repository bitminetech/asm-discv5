import Proofs.Discv5ShellCloseARM64MacOSPeerEval

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ENREndpoint.ARM64 (read64_same canRead_same)

set_option maxRecDepth 7500
set_option maxHeartbeats 4000000

private theorem memberAt (code : List Instr) (site : Nat) (inRange : site < code.length) :
    code[site]! ∈ code := by
  rw [getElem!_pos code site inRange]
  exact List.getElem_mem inRange

private theorem mainMember (base : Address) (site : Nat) (reads writes : List (Address × Nat))
    (inRange : site < instructions.length) (i : Instr)
    (executes : (mainEvent base site reads writes).instruction = some i) : i ∈ allInstructions := by
  have eq : instructions[site]! = i := Option.some.inj executes
  subst i
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (memberAt _ _ inRange)))

private theorem stubMember (base : Address) (site : Nat) (reads writes : List (Address × Nat))
    (inRange : site < stubInstructions.length) (i : Instr)
    (executes : (eventAt (stubPC base) stubInstructions site reads writes).instruction = some i) :
    i ∈ allInstructions := by
  have eq : stubInstructions[site]! = i := Option.some.inj executes
  subst i
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (memberAt _ _ inRange)))

private theorem helperMember (base : Address) (site : Nat) (reads writes : List (Address × Nat))
    (inRange : site < helperInstructions.length) (i : Instr)
    (executes : (eventAt (helperPC base) helperInstructions site reads writes).instruction = some i) :
    i ∈ allInstructions := by
  have eq : helperInstructions[site]! = i := Option.some.inj executes
  subst i
  exact List.mem_append_left _ (List.mem_append_right _ (memberAt _ _ inRange))

private theorem commonMember (base : Address) (site : Nat) (reads writes : List (Address × Nat))
    (inRange : site < commonInstructions.length) (i : Instr)
    (executes : (eventAt (commonPC base) commonInstructions site reads writes).instruction = some i) :
    i ∈ allInstructions := by
  have eq : commonInstructions[site]! = i := Option.some.inj executes
  subst i
  exact List.mem_append_right _ (memberAt _ _ inRange)

private theorem prologueMember (base sp : Address) (e : Observation) (h : e ∈ publicPrologue base sp)
    (i : Instr) (executes : e.instruction = some i) : i ∈ allInstructions := by
  simp only [publicPrologue, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mainMember _ 0 _ _ (by decide) _ executes
  · exact mainMember _ 1 _ _ (by decide) _ executes
  · exact mainMember _ 2 _ _ (by decide) _ executes
  · exact mainMember _ 3 _ _ (by decide) _ executes
  · exact mainMember _ 4 _ _ (by decide) _ executes

private theorem branchMember (base context : Address) (e : Observation) (h : e ∈ publicBranch base context)
    (i : Instr) (executes : e.instruction = some i) : i ∈ allInstructions := by
  simp only [publicBranch, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact mainMember _ 5 _ _ (by decide) _ executes
  · exact mainMember _ 6 _ _ (by decide) _ executes
  · exact mainMember _ 7 _ _ (by decide) _ executes
  · exact mainMember _ 8 _ _ (by decide) _ executes

private theorem stubMembers (base : Address) (e : Observation) (h : e ∈ publicStub base)
    (i : Instr) (executes : e.instruction = some i) : i ∈ allInstructions := by
  simp only [publicStub, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact stubMember _ 0 _ _ (by decide) _ executes
  · exact stubMember _ 1 _ _ (by decide) _ executes
  · exact stubMember _ 2 _ _ (by decide) _ executes

private theorem binderMember (base sp api : Address) (e : Observation) (h : e ∈ publicBinder base sp api)
    (i : Instr) (executes : e.instruction = some i) : i ∈ allInstructions := by
  simp only [publicBinder, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact helperMember _ 0 _ _ (by decide) _ executes
  · exact helperMember _ 1 _ _ (by decide) _ executes
  · exact commonMember _ 0 _ _ (by decide) _ executes
  · exact commonMember _ 1 _ _ (by decide) _ executes
  · exact commonMember _ 2 _ _ (by decide) _ executes
  · exact commonMember _ 3 _ _ (by decide) _ executes
  · exact commonMember _ 4 _ _ (by decide) _ executes
  · exact commonMember _ 5 _ _ (by decide) _ executes
  · contradiction

private theorem returnMember (base sp : Address) (e : Observation) (h : e ∈ publicReturn base sp)
    (i : Instr) (executes : e.instruction = some i) : i ∈ allInstructions := by
  simp only [publicReturn, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mainMember _ 12 _ _ (by decide) _ executes
  · exact mainMember _ 13 _ _ (by decide) _ executes
  · exact mainMember _ 14 _ _ (by decide) _ executes
  · exact mainMember _ 15 _ _ (by decide) _ executes
  · exact mainMember _ 16 _ _ (by decide) _ executes
  · exact mainMember _ 17 _ _ (by decide) _ executes

private theorem pathMember (base sp context fd : Address) (loader : Loader)
    (e : Observation) (h : e ∈ publicPath base sp context fd loader)
    (i : Instr) (executes : e.instruction = some i) : i ∈ allInstructions := by
  unfold publicPath at h
  split at h
  · exact False.elim (List.not_mem_nil h)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((rfl | stub) | binder) | (rfl | rfl | rfl)
    · exact mainMember _ 9 _ _ (by decide) _ executes
    · exact stubMembers base e stub i executes
    · cases mode : loader.binding
      · exact binderMember base sp loader.binderAPI e (by simpa only [mode] using binder) i executes
      · exact False.elim (List.not_mem_nil (by simpa only [mode] using binder))
    · contradiction
    · exact mainMember _ 10 _ _ (by decide) _ executes
    · exact mainMember _ 11 _ _ (by decide) _ executes

theorem traceInstruction {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion)
    (e : Observation) (h : e ∈ trace loader regs c s) (i : Instr) (executes : e.instruction = some i) :
    i ∈ allInstructions := by
  rw [trace_public entry] at h
  simp only [publicTrace, List.mem_append] at h
  rcases h with ((before | branch) | path) | after
  · exact prologueMember _ _ e before i executes
  · exact branchMember _ _ e branch i executes
  · exact pathMember _ _ _ _ loader e path i executes
  · exact returnMember _ _ e after i executes

private theorem argsPatch {base : Address} {s : State} {a : Address} (b : BitVec 8)
    (args : BindArguments base s) (apart : Away s.sp a 16) :
    BindArguments base (patch s a b) := by
  have frame := cellsPatch s a s.sp b 16 apart
  have left := cellsPatch s a s.sp b 8 (awayFirst apart)
  have right := cellsPatch s a (s.sp + 8#64) b 8 (awaySecond apart)
  refine ⟨args.1, (canRead_same s.sp 16 frame).trans args.2.1,
    (read64_same s.sp left).trans args.2.2.1, ?_, (permPatch s a (lazySlot base) b _ _).trans args.2.2.2.2⟩
  change (patch s a b).mem.read64 (s.sp + 8#64) = _
  exact (read64_same (s.sp + 8#64) right).trans args.2.2.2.1

theorem Step.commute {loader : Loader} {regs : Registers} {c : Completion} {initial s t : State}
    {a : Address} {e : Observation} (step : Step initial.pc (continuation initial) loader regs c s e t)
    (peer : PeerByte initial a) (b : BitVec 8) (grant : Granted initial e)
    (all : ∀ i, e.instruction = some i → i ∈ allInstructions) :
    Step initial.pc (continuation initial) loader regs c (patch s a b) e (patch t a b) := by
  cases step with
  | @instruction i live inside code fetched =>
    have ins : (observe s i).instruction = some i := by unfold observe; split <;> rfl
    obtain ⟨r, member, range⟩ := grant.1 (by rw [ins]; rfl)
    have pc : (observe s i).pc = s.pc := by unfold observe; split <;> rfl
    have apart : Away s.pc a 4 := by
      intro j small same
      apply peer.1 r (List.mem_append_left _ member)
      rw [pc] at range
      exact same ▸ range j small
    have fetch := (fetchPatch initial.pc s a b apart).trans fetched
    have eval := evalPatch i (all i ins) initial.pc s a b
      (fun _ _ reading => awayRead peer grant reading) (fun _ _ writing => awayWrite peer grant writing)
    have next := Step.instruction (base := initial.pc) (stop := continuation initial) (loader := loader)
      (regs := regs) (c := c) (s := patch s a b) live inside code fetch
    rw [observePatch] at next
    exact eval ▸ next
  | bind live inside api args =>
    have stack : Away s.sp a 16 := awayRead peer grant (by simp [bindEvent])
    have slot : Away (lazySlot initial.pc) a 8 := awayWrite peer grant (by simp [bindEvent])
    have next := Step.bind (base := initial.pc) (stop := continuation initial) (loader := loader)
      (regs := regs) (c := c) (s := patch s a b) live inside api (argsPatch b args stack)
    have same : bindReturn initial.pc loader.closeAPI regs (patch s a b) =
        patch (bindReturn initial.pc loader.closeAPI regs s) a b := by
      unfold bindReturn patch
      have swapped := storePatch s a (lazySlot initial.pc) b loader.closeAPI slot
      rw [show (s.setMem (s.mem.write8 a b)).mem = s.mem.write8 a b from rfl, swapped]
      rfl
    exact same ▸ next
  | close live inside api link =>
    exact .close live inside api link

theorem Prefix.commute {loader : Loader} {regs : Registers} {c : Completion} {initial s t : State}
    {a : Address} {events : List Observation}
    (run : Prefix initial.pc (continuation initial) loader regs c s events t)
    (peer : PeerByte initial a) (b : BitVec 8)
    (allowed : ∀ e ∈ events, Granted initial e ∧ ∀ i, e.instruction = some i → i ∈ allInstructions) :
    Prefix initial.pc (continuation initial) loader regs c (patch s a b) events (patch t a b) := by
  induction run with
  | empty => exact .empty _
  | next step _ suffix =>
    obtain ⟨grant, all⟩ := allowed _ List.mem_cons_self
    exact .next (step.commute peer b grant all) (suffix fun e member => allowed e (List.mem_cons_of_mem _ member))

end Discv5.ShellClose.ARM64.MacOS
