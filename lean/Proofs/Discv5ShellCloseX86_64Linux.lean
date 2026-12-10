import Proofs.Discv5ShellCloseX86_64LinuxConcurrent

namespace Discv5.ShellClose.X86_64.Linux

open X86 Discv5.Baseline Discv5.ShellClose.Linux

theorem prove : Equal requirements where
  reference := by
    intro g owned table c s t events entry done
    obtain ⟨rfl, rfl⟩ := complete entry done
    exact ⟨result_status c s, result_slot c s, table_match entry⟩
  abi := by
    intro g owned table c s t events entry done
    rw [(complete entry done).1]
    exact result_abi entry c
  memorySafety := by
    intro g owned table c s t events entry done
    obtain ⟨rfl, rfl⟩ := complete entry done
    refine ⟨all_granted entry, ?_⟩
    intro a outside
    change (finishInput c s).mem.read a = _
    rw [(finish_input_state c s).2.2]
    exact final_outside entry a outside
  termination := by
    intro g owned table c s entry
    have finished := execute entry c
    refine ⟨result c s, trace s, finished, trace_bound s, fun _ _ => complete entry, ?_⟩
    intro mid events head
    obtain ⟨tail, h, _⟩ := finished.1.isPrefix finished.2 head
    have size := trace_bound s
    rw [h, List.length_append] at size
    omega
  concurrency := concurrency_proof
  publicTrace := by
    intro g h owned other table otherTable c d s u t v events trace entry peer same done ran
    rw [(complete entry done).2, (complete peer ran).2, trace_public same]
  disclosure := by
    intro g h owned other table otherTable c d s u t v events trace entry peer _ done ran
    rw [(complete entry done).1, (complete peer ran).1, result_status, result_status]
  timing := by
    intro cost g h owned other table otherTable c d s u t v events trace entry peer same done ran
    rw [(complete entry done).2, (complete peer ran).2, trace_public same]
  effects := by
    intro g owned table c s t events entry done
    obtain ⟨rfl, rfl⟩ := complete entry done
    exact ⟨result_effects entry c, delivered entry c.reply⟩

end Discv5.ShellClose.X86_64.Linux
