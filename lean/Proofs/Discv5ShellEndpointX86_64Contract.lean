import Proofs.Discv5ShellEndpointX86_64Run
import Proofs.Discv5ShellEndpointX86_64Output

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr.X86_64 (sitePC)

set_option maxRecDepth 6500

theorem complete {profile : Profile} {g : Grants} {s t : Cpu} {trace : List Access}
    (entry : Entry profile g s) (done : Completed profile s.rip (continuation s) s trace t) :
    Facts profile s t trace := by
  obtain ⟨u, events, facts⟩ := native_run entry
  obtain ⟨rfl,rfl⟩ := facts.completed.unique done
  exact facts

theorem reference_match {profile : Profile} {s t : Cpu} {trace : List Access}
    (facts : Facts profile s t trace) : Result profile s t := by
  simp only [Result, reference_words, facts.mem, facts.status]
  have port : Discv5.ENREndpoint.nativePort (udpPort (fields profile s)) = byteSwapped s := portValue profile s
  have f4 : (fields profile s).family = 2#16 ↔ direct profile s := family4_iff profile s
  have f6 : (fields profile s).family = 10#16 ↔ isV6 profile s := family6_iff profile s
  by_cases four : direct profile s
  · rw [if_pos (f4.mpr four), nativeStatus, if_pos (Or.inl four : direct profile s ∨ isV6 profile s),
      nativeMemory, if_pos four, output4, port]
    have src := narrow_read s.mem (input s+4#64) .d .d (by decide)
    simp only [src, true_and]
    simp only [fields, ← Discv5.IPLAN.X86_64.low32, src]
  · rw [if_neg (fun h => four (f4.mp h)), nativeMemory, if_neg four]
    by_cases six : isV6 profile s
    · rw [if_pos (f6.mpr six), if_pos six, nativeStatus,
        if_pos (Or.inr six : direct profile s ∨ isV6 profile s), mapped_iff]
      by_cases mapped : (lowPrefix s && mappedTag s) = true
      · simp only [if_pos mapped]
        rw [output4, port, mapped_word, narrow_read _ _ .d .d (by decide)]
        exact ⟨True.intro,rfl⟩
      · simp only [if_neg mapped]
        rw [output6, port]
        exact ⟨True.intro,rfl⟩
    · rw [if_neg (fun h => six (f6.mp h)), if_neg six, nativeStatus,
        if_neg (fun h => h.elim four six), output_rejected, port]
      exact ⟨rfl,rfl⟩

theorem public_decisions {profile : Profile} {s t : Cpu} (same : SamePublic profile s t) :
    (direct profile s ↔ direct profile t) ∧ (isV6 profile s ↔ isV6 profile t) := by
  constructor
  · unfold direct
    rw [← family4_iff profile s, ← family4_iff profile t, same.tag]
  · unfold isV6
    rw [← family6_iff profile s, ← family6_iff profile t, same.tag]

theorem status_public {profile : Profile} {s t : Cpu} (same : SamePublic profile s t) :
    nativeStatus profile s = nativeStatus profile t := by
  obtain ⟨a,b⟩ := public_decisions same
  simp only [nativeStatus, a,b]

theorem trace_public {profile : Profile} {s t : Cpu} (same : SamePublic profile s t) :
    nativeTrace profile s = nativeTrace profile t := by
  obtain ⟨a,b⟩ := public_decisions same
  by_cases four : direct profile s
  · have directT := a.mp four
    simp only [nativeTrace, suffix, if_pos four, if_pos directT, prepareTrace, familyTrace, trace4,
      plain, reading, writing, returning, sitePC, same.pc, same.source, same.dest, same.sp]
  · have notFour : ¬direct profile t := fun x => four (a.mpr x)
    by_cases six : isV6 profile s
    · have sixT := b.mp six
      have tag := (family6_iff profile s).mpr six
      have prefixEqual := same.prefixEq tag
      by_cases low : lowPrefix s = true
      · have marker := same.marker tag low
        simp only [nativeTrace, suffix, if_neg four, if_neg notFour, if_pos six, if_pos sixT,
          prepareTrace, familyTrace, trace4, trace6, plain, reading, writing, returning, sitePC,
          same.pc, same.source, same.dest, same.sp, prefixEqual, marker]
      · have no : lowPrefix s = false := Bool.eq_false_iff.mpr low
        have noT := prefixEqual.symm.trans no
        simp only [nativeTrace, suffix, if_neg four, if_neg notFour, if_pos six, if_pos sixT,
          prepareTrace, familyTrace, trace4, trace6, plain, reading, writing, returning, sitePC,
          same.pc, same.source, same.dest, same.sp, no, noT, Bool.false_eq_true, if_false]
    · have notSix : ¬isV6 profile t := fun x => six (b.mpr x)
      simp only [nativeTrace, suffix, if_neg four, if_neg notFour, if_neg six, if_neg notSix,
        prepareTrace, familyTrace, plain, reading, writing, returning, sitePC,
        same.pc, same.source, same.dest, same.sp]

theorem trace_bound (profile : Profile) (s : Cpu) : (nativeTrace profile s).length ≤ 28 := by
  unfold nativeTrace suffix
  split
  · change 17 ≤ 28
    decide
  · split
    · split
      · split
        · change 24 ≤ 28
          decide
        · change 26 ≤ 28
          decide
      · change 24 ≤ 28
        decide
    · change 15 ≤ 28
      decide

end Discv5.ShellEndpoint.X86_64
