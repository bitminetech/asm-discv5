import Proofs.Discv5ShellNowARM64SystemGrants

namespace Discv5.ShellNow.ARM64.System

open Discv5.Baseline

theorem prove (target : Target) : Equal (requirements target) := by
  constructor
  · intro api c s t events entry run
    obtain ⟨rfl,rfl⟩ := run.unique (execute c entry)
    exact terminal_result target api c s
  · intro api c s t events entry run
    obtain ⟨rfl,rfl⟩ := run.unique (execute c entry)
    exact terminal_abi c entry
  · intro api c s t events entry run
    obtain ⟨rfl,rfl⟩ := run.unique (execute c entry)
    exact ⟨trace_granted entry, terminal_frame target api c s⟩
  · intro api c s entry
    have run := execute c entry
    exact ⟨_, _, run, trace_length target api s, fun _ _ other => other.unique run⟩
  · intro api c s u t events safe peer shared run
    obtain ⟨rfl,rfl⟩ := run.unique (execute c safe)
    refine ⟨epilogueState target api c u, ?_, ?_, terminal_frame target api c u⟩
    · rw [trace_public shared]
      exact execute c peer
    · rw [terminal_result, terminal_result]
  · intro api other c d s u t v events more safe peer shared run runPeer
    obtain ⟨rfl,rfl⟩ := run.unique (execute c safe)
    obtain ⟨rfl,rfl⟩ := runPeer.unique (execute d peer)
    exact trace_public shared
  · intro api other c d s u t v events more safe peer _ sameSample run runPeer
    obtain ⟨rfl,rfl⟩ := run.unique (execute c safe)
    obtain ⟨rfl,rfl⟩ := runPeer.unique (execute d peer)
    rw [terminal_result, terminal_result, sameSample]
  · intro cost divide api other c d s u t v events more safe peer shared sameSample run runPeer
    obtain ⟨rfl,rfl⟩ := run.unique (execute c safe)
    obtain ⟨rfl,rfl⟩ := runPeer.unique (execute d peer)
    rw [trace_public shared, sameSample]
  · intro api c s t events entry run
    obtain ⟨rfl,rfl⟩ := run.unique (execute c entry)
    exact ⟨terminal_effects target api c s, trace_calls target api s⟩

end Discv5.ShellNow.ARM64.System
