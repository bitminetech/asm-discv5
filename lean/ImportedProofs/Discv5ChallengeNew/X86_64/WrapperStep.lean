import ImportedProofs.Discv5ChallengeNew.X86_64.WrapperReplay
import ImportedProofs.Discv5ChallengeNew.X86_64.Memory
import ImportedProofs.Discv5RandomX86_64.Audit

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)

theorem WrapperReplay.append {base stop : Val} {s u t : Cpu} {before after : List Event}
    (first : WrapperReplay base stop s before u) (last : WrapperReplay base stop u after t) :
    WrapperReplay base stop s (before ++ after) t := by
  induction first with
  | nil => exact last
  | step live forward before allowed fetched observed _ rest =>
    exact .step live forward before allowed fetched observed (rest last)

theorem wrapper_site {s : Cpu} {sha d a} (entry : Entry s sha d a)
    {off : Nat} (fit : off < extent) : (⟨s.rip, extent⟩ : Region).Contains (s.rip + BitVec.ofNat 64 off) :=
  caller_region_contains_offset _ (entry.codeValid _ (by simp [codeRegions])) off fit

theorem wrapper_away {s : Cpu} {sha d a} (entry : Entry s sha d a)
    {off : Nat} (fit : off < extent) : s.rip + BitVec.ofNat 64 off ≠ continuation s := by
  intro coincides
  exact entry.externalReturn ⟨⟨s.rip, extent⟩, by simp [codeRegions], coincides ▸ wrapper_site entry fit⟩

theorem wrapper_fetch_region {s : Cpu} {sha d a} (entry : Entry s sha d a)
    (off : Nat) (op : Instr) (fit : off + op.len ≤ extent) :
    ∀ p, DataByte ⟨false, s.rip + BitVec.ofNat 64 off, op.len⟩ p →
      (scope s sha).shared p := by
  intro p hp
  obtain ⟨i, bound, rfl⟩ := hp
  change i < op.len at bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact shared_code (r := ⟨s.rip, extent⟩) (by simp [codeRegions])
    (wrapper_site entry (by omega))

structure WrapperPlacement {s : Cpu} (sha : Val) (v : Cpu) (off : Nat) : Prop where
  pc : v.rip = s.rip + BitVec.ofNat 64 off
  live : v.ms = none
  forward : v.flags.df = false
  frame : Frame s v.mem

theorem wrapper_step {s v : Cpu} {sha d a} {off : Nat} {op : Instr} {data : List DataAccess}
    (entry : Entry s sha d a) (phase : WrapperPlacement (s := s) sha v off)
    (listed : off ∈ offsets) (fit : off + op.len ≤ extent) (site : off < extent)
    (decoded : fetchAt off = some op) (supported : Random.X86_64.Supported op)
    (reported : Random.X86_64.accesses op v = some data)
    (reads : ∀ p, ObservedByte data false p → (scope s sha).protected p)
    (writes : ∀ p, ObservedByte data true p → Written s p) :
    WrapperReplay s.rip (continuation s) v [(v.rip, op, data)] (step op v) ∧
      Random.X86_64.Audited (scope s sha) [(v.rip, op, data)] ∧ Frame s (step op v).mem := by
  have loaded := phase.frame.wrapperLoaded entry
  have physical := fetch_at loaded phase.pc listed fit decoded
  have notDone : v.rip ≠ continuation s := phase.pc ▸ wrapper_away entry site
  have grant : Random.X86_64.Grant (scope s sha) (v.rip, op, data) := by
    apply Random.X86_64.grant_event
    · intro p code
      rw [phase.pc] at code
      exact .inl (wrapper_fetch_region entry off op fit p code)
    · exact reads
    · exact fun p affected => written_exclusive (writes p affected)
  refine ⟨.step phase.live phase.forward notDone supported physical reported (.nil _), ?_, ?_⟩
  · simpa only [Random.X86_64.Audited, List.mem_singleton, forall_eq] using grant
  · obtain ⟨effect, changes, after, _⟩ := Random.X86_64.effect_of op v v.mem data
      supported phase.live phase.forward reported (fun _ _ => rfl)
    intro p outside
    rw [after]
    exact (effect.frame v.mem p (fun touched => outside (writes p (changes p touched)))).trans
      (phase.frame p outside)

theorem single_read_grant {s : Cpu} {sha d a} (entry : Entry s sha d a)
    {r : Region} (member : r ∈ dataRegions s) {p : Val}
    (read : ObservedByte [⟨false, r.base, r.bytes⟩] false p) :
    (scope s sha).protected p := by
  obtain ⟨access, present, _, i, width, rfl⟩ := read
  have eq := List.mem_singleton.mp present
  subst access
  exact .inl (shared_data member (caller_region_contains_offset r (entry.dataValid r member) i width))

theorem single_write_grant {s : Cpu} {p : Val} {r : Region}
    (valid : r.Valid) (within : ∀ q, r.Contains q → Written s q)
    (write : ObservedByte [⟨true, r.base, r.bytes⟩] true p) : Written s p := by
  obtain ⟨access, present, _, i, width, rfl⟩ := write
  have eq := List.mem_singleton.mp present
  subst access
  exact within _ (caller_region_contains_offset r valid i width)

end Discv5.ChallengeNew.X86_64
