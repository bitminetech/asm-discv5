import Proofs.Discv5NodeAddX86_64Reference
import Proofs.Discv5NodeAddX86_64PublicReference
import Proofs.Discv5NodeAddX86_64PeerStep

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

theorem native_termination_equal : requirements.termination := by
  intro g s enr entry
  obtain ⟨finished, trace, replay, rip, _, _, _, _, bound, _⟩ := native_reference_pointer entry
  refine ⟨finished, trace, ⟨replay, rip⟩, bound, ?_⟩
  intro u tracePrefix path
  obtain ⟨post, eq, rest⟩ := path.completion_suffix replay rip
  refine ⟨post, eq, rest, ?_⟩
  simpa only [eq, List.length_append] using bound

theorem native_concurrency_equal : requirements.concurrency := by
  intro g s t u enr pre post entry before after a b outside
  exact native_peer_suffix entry before after outside b

theorem native_disclosure_equal : requirements.disclosure := by
  intro ga gb a b left right ta tb ea eb entryA entryB same runsA runsB
  exact native_disclosure entryA entryB same runsA.1 runsB.1 runsA.2 runsB.2

theorem native_next_granted {g : Grants} {s u : Cpu} {pre : List Access}
    (entry : Entry g s enr) (path : Replay s.rip (continuation s) s pre u)
    (running : u.rip ≠ continuation s) :
    ∃ i, linkedFetch s.rip u = some i ∧
      platformSupported i = true ∧ ByteGranted g s (observe u i) := by
  obtain ⟨finished, suffix, rest, rip, _⟩ := native_reference_prefix entry path
  cases rest with
  | done => exact False.elim (running rip)
  | @next current final instr tail live inside fetched remainder =>
    exact ⟨instr, fetched, linked_fetch_supported _ _ _ fetched,
      native_prefix_granted entry (path.append (.next live inside fetched remainder)) _
        (List.mem_append_right _ List.mem_cons_self)⟩

theorem native_effects_equal : requirements.effects := by
  intro i member
  simp only [List.mem_append] at member
  rcases member with (((((((((((own | endpoint) | equal) | find) | fits) | lan) | tracePrefix) | bucket) |
    distance) | count) | zero) | copy)
  · exact caller_supported i own
  · exact endpoint_supported i endpoint
  · exact equal_supported i equal
  · exact find_supported i find
  · exact fits_supported i fits
  · exact lan_supported i lan
  · exact prefix_supported i tracePrefix
  · exact bucket_supported i bucket
  · exact distance_supported i distance
  · exact count_supported i count
  · exact zero_supported i zero
  · exact copy_supported i copy

end Discv5.NodeAdd.X86_64
