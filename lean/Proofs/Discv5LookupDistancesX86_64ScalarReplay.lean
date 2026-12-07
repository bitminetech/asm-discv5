import Proofs.Discv5LookupDistancesX86_64Frame
import Proofs.Discv5LookupDistancesX86_64Scalar

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 5000 in
private theorem scalar_observe (s : Cpu) {pc : Nat} (site : pc ∈ scalarSlots) :
    observe s (scalarInstruction pc) = ⟨s.rip, none, none⟩ := by
  simp only [scalarSlots, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def scalarTrace (base : Address) (path : List Nat) : List Access :=
  path.map fun pc => ⟨base + BitVec.ofNat 64 pc, none, none⟩

theorem scalar_start_match {base : Address} {s : Cpu} {distance : Nat}
    (here : s.rip = resume base) (input : s.regs.rax = BitVec.ofNat 64 distance) :
    ScalarMatch base s (scalarStart distance) := by
  refine ⟨here, ?_, ?_⟩
  · change [s.regs.rax] = [BitVec.ofNat 64 distance]
    rw [input]
  · change readsFlags 19 → _
    simp [readsFlags]

private theorem relative_canonical (off : Address) (target : off ∈ [37, 71, 101, 106]) :
    canonical (0#64 + off) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at target
  rcases target with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem scalar_replay {a : Authority} {initial : Cpu} (entry : Entry a initial) {fuel : Nat}
    {real relative result : Cpu} {path : List Nat}
    (checked : scalarRun fuel relative = some (result, path))
    (loaded : ImageLoaded initial.rip real.mem) (live : real.ms = none) (relativeLive : relative.ms = none)
    (agreement : ScalarMatch initial.rip real relative) :
    ∃ final, Replay initial.rip (continuation initial) real (scalarTrace initial.rip path) final ∧
      ScalarMatch initial.rip final result ∧ result.rip = 112 ∧ ScalarFrame real final ∧
      path.length < fuel ∧ ∀ pc ∈ path, pc ∈ scalarSlots := by
  induction fuel generalizing real relative path with
  | zero => simp [scalarRun] at checked
  | succ fuel ih =>
    simp only [scalarRun] at checked
    by_cases terminal : relative.rip = 112
    · simp [terminal] at checked
      obtain ⟨rfl, rfl⟩ := checked
      exact ⟨real, .done _, agreement, terminal, ScalarFrame.refl real, by simp, by simp⟩
    · rw [if_neg terminal] at checked
      let pc := relative.rip.toNat
      change (if 19 ≤ pc && pc < 112 && offsets.contains pc then
          match decode (image.drop pc) with
          | some instruction => (scalarRun fuel (step instruction relative)).map fun (final, trace) => (final, pc :: trace)
          | none => none
        else none) = some (result, path) at checked
      split at checked
      · rename_i guard
        have bounds : (19 ≤ pc ∧ pc < 112) ∧ pc ∈ offsets := by
          simpa [Bool.and_eq_true, List.contains_iff_mem, and_assoc] using guard
        have slot := is_scalar_slot bounds.1.1 bounds.1.2 bounds.2
        obtain ⟨inImage, _, decoded⟩ := scalar_site_decoded slot
        rw [decoded] at checked
        let nextRel := step (scalarInstruction pc) relative
        let nextReal := step (scalarInstruction pc) real
        change (scalarRun fuel nextRel).map (fun (final, trace) => (final, pc :: trace)) = some (result, path) at checked
        cases tail : scalarRun fuel nextRel with
        | none => simp [tail] at checked
        | some answer =>
          obtain ⟨endRelative, remaining⟩ := answer
          simp [tail] at checked
          obtain ⟨rfl, rfl⟩ := checked
          have relativePc : relative.rip = BitVec.ofNat 64 pc := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt relative.rip.isLt]
          have here : real.rip = initial.rip + BitVec.ofNat 64 pc := agreement.1.trans (congrArg _ relativePc)
          have relativeHere : relative.rip = 0#64 + BitVec.ofNat 64 pc := by simpa using relativePc
          have away : real.rip ≠ continuation initial := by
            intro equal
            have inCode := Discv5.Bucket.X86_64.offset_in entry.callerCodeValid inImage
            exact entry.returnSeparate.1 (equal ▸ here ▸ inCode)
          have realFrame := scalar_frame slot here live entry.branchCanonical
          have relativeFrame := scalar_frame slot relativeHere relativeLive relative_canonical
          have realLive := (congrArg Cpu.ms realFrame.2.1).trans live
          have nextRelativeLive := (congrArg Cpu.ms relativeFrame.2.1).trans relativeLive
          have nextLoaded : ImageLoaded initial.rip nextReal.mem := realFrame.1.symm ▸ loaded
          have agreementNext := scalar_step_match slot relativePc live relativeLive
            entry.branchCanonical agreement
          obtain ⟨final, rest, finalMatch, returned, frame, length, sites⟩ := ih tail nextLoaded realLive nextRelativeLive agreementNext
          have native : Replay initial.rip (continuation initial) real
              (observe real (scalarInstruction pc) :: scalarTrace initial.rip remaining) final :=
            .next live away (scalar_fetch loaded here slot) rest
          rw [scalar_observe real slot, here] at native
          refine ⟨final, native, finalMatch, returned, realFrame.trans frame, by simp; omega, ?_⟩
          intro off member
          rcases List.mem_cons.mp member with rfl | later
          · exact slot
          · exact sites _ later
      · simp at checked

end Discv5.LookupDistances.X86_64
