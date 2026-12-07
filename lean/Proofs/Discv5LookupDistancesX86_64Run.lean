import Proofs.Discv5LogDistanceEthLib
import Proofs.Discv5LookupDistancesX86_64ScalarReplay
import Proofs.Discv5LookupDistancesX86_64Restore
import Requirements.Discv5LookupDistancesX86_64

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spillRegister prologueTrace offset_in read_word_unchanged)

def initialTrace (s : Cpu) : List Access := prologueTrace s 6 ++ invokeTrace s
def finalTrace (s : Cpu) : List Access :=
  [⟨s.rip + 112#64, none, none⟩] ++ popTrace s 6 ++ [⟨s.rip + 126#64, some (s.regs.rsp, 8), none⟩]

def fullTrace (s : Cpu) (log : List Discv5.LogDistance.X86_64.Access) (path : List Nat) : List Access :=
  initialTrace s ++ log.map logAccess ++ scalarTrace s.rip path ++ finalTrace s

def distance (s : Cpu) : Nat := Discv5.LogDistance.reference (targetValue s) (remoteValue s)

theorem id_word_after_call {a : Authority} {s : Cpu} (entry : Entry a s)
    {r : Region} (loan : r = targetId s ∨ r = remoteId s) (i : Nat) (fit : i < 4) :
    Discv5.LogDistance.X86_64.idWord (entered s).mem r.base i =
      Discv5.LogDistance.X86_64.idWord s.mem r.base i := by
  unfold Discv5.LogDistance.X86_64.idWord
  apply congrArg (Value.bswap .q)
  apply read_word_unchanged
  intro j hj
  apply call_memory_outside entry
  intro hit
  have valid : r.Valid := by rcases loan with rfl | rfl; exact entry.targetIdValid; exact entry.remoteIdValid
  have len : r.size = 32 := by rcases loan with rfl | rfl <;> rfl
  have within := offset_in valid (i := 8 * i + j) (by rw [len]; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at within
  rcases loan with rfl | rfl
  · exact (entry.stackSeparate _ hit).2.2.1 within
  · exact (entry.stackSeparate _ hit).2.2.2.1 within

theorem callee_pc {a : Authority} {s : Cpu} {event : Discv5.LogDistance.X86_64.Access}
    (grant : Discv5.LogDistance.X86_64.Granted a.toAuthority (entered s) event) :
    (calleeCode s).Contains event.1 := by
  obtain ⟨site, member, _, span⟩ := grant.1
  have nonzero : 0 < site.2.len := by
    have all : (Discv5.LogDistance.X86_64.instructionSites.all (fun pair => decide (0 < pair.2.len))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all site member)
  have here := (span 0 nonzero).1
  change (calleeCode s).Contains (event.1 + 0#64) at here
  simpa only [BitVec.add_zero] using here

private theorem afterPop_get (s t : Cpu) (n : Nat) (r : GPR) (other : .rsp ≠ r) :
    (afterPop s t (n + 1)).regs.get r =
      if spillRegister (5 - n) = r then s.regs.get r else (afterPop s t n).regs.get r := by
  rw [afterPop]
  dsimp only
  split
  next h => subst r; exact Regs.get_set_same _ _ _
  next h => rw [Regs.get_set_ne _ _ _ _ h, Regs.get_set_ne _ _ _ _ other]

private theorem returnedFrom_get (s u : Cpu) (r : GPR) (other : .rsp ≠ r) :
    (returnedFrom s u).regs.get r = u.regs.get r :=
  Regs.get_set_ne _ _ _ _ other

private theorem returned_get (s t : Cpu) (r : GPR) (other : .rsp ≠ r) :
    (returned s t).regs.get r = (afterPop s t 6).regs.get r :=
  returnedFrom_get s (afterPop s t 6) r other

private theorem returnedFrom_ambient (s u : Cpu) :
    ambient (returnedFrom s u) = ambient u := rfl

private theorem ambient_afterPop (s t : Cpu) (n : Nat) : ambient (afterPop s t n) = ambient t := by
  induction n with
  | zero => rfl
  | succ n previous =>
    exact (show ambient (afterPop s t (n + 1)) = ambient (afterPop s t n) by rfl).trans previous

private theorem frame_of_return (s t : Cpu) (agree : ambient t = ambient s) :
    frameState (returned s t) = frameState s := by
  have ambient_eq : ambient (returned s t) = ambient s :=
    (returnedFrom_ambient s (afterPop s t 6)).trans
      ((ambient_afterPop s t 6).trans agree)
  have regs_eq :
      (frameState (returned s t)).regs = (frameState s).regs := by
    have saved (r : GPR) (hr : r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15]) :
        (returned s t).regs.get r = s.regs.get r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [returned_get _ _ _ (by decide)] <;>
        simp (config := {decide := true}) only [afterPop_get, if_true, if_false]
    simp only [frameState, abiRegisters, saved .rbp (by simp), saved .rbx (by simp),
      saved .r12 (by simp), saved .r13 (by simp), saved .r14 (by simp), saved .r15 (by simp)]
  have combine (u : Cpu) : frameState u = {ambient u with regs := (frameState u).regs} := rfl
  rw [combine (returned s t), combine s, ambient_eq, regs_eq]

private theorem result_after_return (s t : Cpu) : result (returned s t) = result t := by
  change ((returned s t).regs.get .rax, (returned s t).regs.get .rdx) =
    (t.regs.get .rax, t.regs.get .rdx)
  rw [returned_get _ _ _ (by decide), returned_get _ _ _ (by decide)]
  simp (config := {decide := true}) only [afterPop_get, if_false]
  rfl

structure Execution (initial final : Cpu) (trace : List Access) : Prop where
  completed : Completed initial final trace
  answer : result final = reference (targetValue initial) (remoteValue initial)
  running : final.ms = none
  rsp : final.regs.rsp = initial.regs.rsp + 8#64
  frame : frameState final = frameState initial
  memory : final.mem = callMemory initial
  length : trace.length ≤ 103
  decomposition : ∃ child log path, Discv5.LogDistance.X86_64.Completed (entered initial) child log ∧
    (scalarRun 48 (scalarStart (distance initial))).map Prod.snd = some path ∧
    (∀ pc ∈ path, pc ∈ scalarSlots) ∧ trace = fullTrace initial log path

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem execute (callee : Discv5.LogDistance.X86_64.EqualStatement) {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∃ t trace, Execution s t trace := by
  have admitted := callee_entry entry
  obtain ⟨child, log, ran, bound, _⟩ := callee.termination _ _ admitted
  obtain ⟨childPc, childSp, childLive, childFrame⟩ := callee.abi _ _ _ _ admitted ran
  obtain ⟨childGrants, childMemory⟩ := callee.memorySafety _ _ _ _ admitted ran
  have loaded : ImageLoaded s.rip child.mem := by
    change child.mem = callMemory s at childMemory
    rw [childMemory]
    exact caller_image_after entry (fun _ => call_memory_outside entry)
  have childInput := callee.reference _ _ _ _ admitted ran
  change child.regs.rax = BitVec.ofNat 64 (Discv5.LogDistance.reference
    (Discv5.LogDistance.X86_64.readNodeId (entered s).mem (targetId s).base)
    (Discv5.LogDistance.X86_64.readNodeId (entered s).mem (remoteId s).base)) at childInput
  unfold Discv5.LogDistance.X86_64.readNodeId at childInput
  rw [id_word_after_call entry (.inl rfl) 0 (by decide), id_word_after_call entry (.inl rfl) 1 (by decide),
    id_word_after_call entry (.inl rfl) 2 (by decide), id_word_after_call entry (.inl rfl) 3 (by decide),
    id_word_after_call entry (.inr rfl) 0 (by decide), id_word_after_call entry (.inr rfl) 1 (by decide),
    id_word_after_call entry (.inr rfl) 2 (by decide), id_word_after_call entry (.inr rfl) 3 (by decide)] at childInput
  have close : distance s < 257 := Nat.lt_succ_of_le (Discv5.LogDistance.reference_le_256 (targetValue s) (remoteValue s))
  have smallResult := scalar_result_finite ⟨distance s, close⟩
  unfold scalarResult at smallResult
  cases run : scalarRun 48 (scalarStart (distance s)) with
  | none => simp [run] at smallResult
  | some answer =>
    obtain ⟨small, path⟩ := answer
    have reduced : result small = reference (targetValue s) (remoteValue s) := by
      change (scalarRun 48 (scalarStart (distance s))).map (fun (state, _) => result state) =
        some (reference (targetValue s) (remoteValue s)) at smallResult
      rw [run] at smallResult
      exact Option.some.inj smallResult
    have agreement := scalar_start_match (childPc.trans (callee_continuation s)) childInput
    obtain ⟨large, arithmetic, matched, finalPc, framed, mathLength, sites⟩ :=
      scalar_replay entry run loaded childLive rfl agreement
    have largeResult : result large = result small := by
      have observed := matched.2.1
      rw [finalPc] at observed
      change [large.regs.rax, large.regs.rdx] = [small.regs.rax, small.regs.rdx] at observed
      exact Prod.ext (List.cons.inj observed).1 (List.cons.inj (List.cons.inj observed).2).1
    have beforeReturn : BeforeRestore s large :=
      ⟨matched.1.trans (congrArg _ finalPc), framed.2.2.1.trans (childSp.trans (reopened_stack s)),
        (congrArg Cpu.ms framed.2.1).trans childLive, framed.1.trans childMemory⟩
    have outputFinal := result_after_return s large
    have replay := (pushes entry 6 (by decide)).append (invoke entry)
    have replay := replay.append (inline_log_replay entry ran.1 (fun event seen => callee_pc (s := s) (childGrants event seen)))
    have tail := (adjust entry beforeReturn).append ((pops entry beforeReturn 6 (by decide)).append (cleaned_return entry beforeReturn))
    have framedChild := congrArg ambient childFrame.symm
    have context : ambient large = ambient s := framed.2.1.trans framedChild
    have length : (fullTrace s log path).length ≤ 103 := by
      simp only [fullTrace, List.length_append, List.length_map, scalarTrace,
        show (initialTrace s).length = 8 by rfl, show (finalTrace s).length = 8 by rfl]
      omega
    obtain ⟨memory, running⟩ := returned_frame_data beforeReturn
    refine ⟨returned s large, fullTrace s log path, ⟨⟨?_, returned_pc s large⟩,
      outputFinal.trans (largeResult.trans reduced), running, returned_rsp s large,
      frame_of_return s large context, memory, length, ?_⟩⟩
    · simpa only [initialTrace, finalTrace, fullTrace, List.append_assoc] using (replay.append arithmetic).append tail
    · exact ⟨child, log, path, ran, by simp [run], sites, rfl⟩

end Discv5.LookupDistances.X86_64
