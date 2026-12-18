import Requirements.Discv5ShellOpenX86_64MacOS

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS


open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Owns)

variable {g h : Grants} {ep : UDPEndpoint} {owner : Nat} {r : ResourceState} {c : Exchange}
  {s t u z : Cpu} {trace other : List Observation} {effects actual : List Receipt}
  {flags otherFlags : Clobbers}

theorem certified (a : Admissible g ep owner r c s) (done : Finished c flags s t trace effects) :
    Guided ep s c trace effects ∧
    effects = nativeTrace (scratch s) ep c ∧ Preserved s t ∧ Storage s t trace ∧
    inspect s t = resultView ep (reference .macos ep c.replies).output ∧
    ∀ p b, Peer s p → Finished c flags (Discv5.ShellReceive.X86_64.Linux.patch s p b) (Discv5.ShellReceive.X86_64.Linux.patch t p b) trace effects := by
  obtain ⟨entry, env, bytes⟩ := a
  obtain ⟨last, obs, run, _, safe, guide, abi, frame, tail, out⟩ := execute entry env bytes flags
  obtain ⟨rfl, rfl, rfl⟩ := run.unique done
  exact ⟨guide, rfl, ⟨abi, run.1.ambient⟩, ⟨safe, tail, frame⟩, out, fun p b away => run.peer entry away b safe⟩

theorem native (a : Admissible g ep owner r c s) (done : Finished c flags s t trace effects) :
    Native ep owner r c s effects := by
  obtain ⟨corr, safe⟩ := nativeProof (scratch s) a.2.1.ready
  obtain ⟨final, _, published⟩ := safe.issued
  obtain ⟨slot, owns, token⟩ := published.posix (owner := owner) rfl
  rw [(certified a done).2.1]
  refine ⟨rfl, corr, safe, ⟨final, published, slot, owns, token, published.basic⟩, ?_, (bounded ep c.replies).2⟩
  simpa only [nativeTrace, List.length_map] using (bounded ep c.replies).1

theorem paired (pair : Paired g h flags otherFlags ep owner r c s u t z trace other effects actual) :
    trace = other ∧ inspect s t = inspect u z ∧
    t.regs.rax = z.regs.rax ∧ effects = actual := by
  obtain ⟨a, b, same, left, right⟩ := pair
  obtain ⟨one, log, abi, _, result, _⟩ := certified a left
  obtain ⟨two, log', abi', _, result', _⟩ := certified b right
  have sp : s.regs.rsp = u.regs.rsp := congrArg Layout.sp same
  have requests : effects = actual := by rw [log, log', scratch, scratch, localBase, localBase, sp]
  rw [requests] at one
  exact ⟨Guided.public a.1 b.1 same one two, result.trans result'.symm,
    abi.1.2.2.1.trans abi'.1.2.2.1.symm, requests⟩

theorem prefix_safe (a : Admissible g ep owner r c s)
    (run : Replay c flags s.rip (continuation s) s.regs.rsp s trace effects t) :
    TraceWithin s trace := by
  obtain ⟨_, _, done, _, safe, _⟩ := execute a.1 a.2.1 a.2.2 flags
  obtain ⟨_, _, steps, _⟩ := run.extend done.1 done.2
  rw [steps] at safe
  exact fun x h => safe x (List.mem_append.mpr (.inl h))

omit host in
theorem equal : Equal requirements where
  reference := by
    intro machine g ep owner r c flags s t trace effects a done
    obtain ⟨_, _, abi, _, out, _⟩ := certified a done
    obtain ⟨_, _, _, ⟨_, published, _⟩, _⟩ := native a done
    exact ⟨abi.1.2.2.1.trans published.basic.1.symm, published.basic.1, out⟩
  abi := fun _ _ _ _ _ _ _ _ _ _ a done => (certified a done).2.2.1
  memorySafety := fun _ _ _ _ _ _ _ _ _ _ a done => (certified a done).2.2.2.1
  termination := by
    intro machine g ep owner r c flags s a
    obtain ⟨_, _, done, bound, _, _⟩ := execute a.1 a.2.1 a.2.2 flags
    refine ⟨_, _, _, done, bound, fun _ _ _ alt => done.unique alt, ?_⟩
    intro mid pre used path
    obtain ⟨suffix, rest, steps, eff, replay⟩ := path.extend done.1 done.2
    refine ⟨?_, prefix_safe a path, suffix, rest, steps, eff, replay⟩
    rw [steps, List.length_append] at bound
    omega
  concurrency := by
    refine ⟨?_, ?_, ?_⟩
    · intro machine g ep owner r c flags s a mid pre used run addr peer event member
      exact eventApart peer (prefix_safe a run event member)
    · intro machine g ep owner r c flags s t trace effects a done
      exact (certified a done).2.2.2.2.2
    · intro machine g ep owner r c s other a slot token
      exact ⟨a.1, ⟨a.2.1.ready.peer slot token, a.2.1.tls⟩, a.2.2⟩
  publicTrace := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pair => (paired pair).1
  disclosure := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pair => (paired pair).2
  timing := by
    intro machine cost g h flags otherFlags ep owner r c s u t z trace other effects actual pair
    rw [(paired pair).1]
  effects := fun _ _ _ _ _ _ _ _ _ _ a done => native a done

end Discv5.ShellOpen.X86_64.MacOS
