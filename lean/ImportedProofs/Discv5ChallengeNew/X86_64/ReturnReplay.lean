import ImportedProofs.Discv5ChallengeNew.X86_64.Plain

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)

private theorem popAt {s v : Cpu} {sha d a} {off len n : Nat} (r : GPR)
    (entry : Entry s sha d a) (phase : WrapperPlacement (s := s) sha v off)
    (listed : off ∈ offsets) (fits : off + len ≤ extent) (site : off < extent)
    (decode : fetchAt off = some (restoreReg r len)) (positive : 1 ≤ n) (within : n ≤ 6)
    (notSp : GPR.rsp ≠ r)
    (location : v.regs.rsp = s.regs.rsp - BitVec.ofNat 64 (8 * n)) :
    let out := step (restoreReg r len) v
    wrapperFrames s sha v out
      [atOffset s.rip off (restoreReg r len) [⟨false, s.regs.rsp - BitVec.ofNat 64 (8*n), 8⟩]] ∧
      WrapperPlacement (s := s) sha out (off + len) ∧
      out.regs.rsp = s.regs.rsp - BitVec.ofNat 64 (8 * (n - 1)) := by
  let saved : Region := ⟨s.regs.rsp - BitVec.ofNat 64 (8 * n), 8⟩
  have valid := save_region entry positive within
  have effect := step_restore v phase.live r len notSp
  have accesses : Random.X86_64.accesses (restoreReg r len) v =
      some [⟨false, saved.base, 8⟩] := by
    change some ([⟨false, v.regs.rsp, 8⟩] : List DataAccess) = _
    rw [location]
  have readGrant (p : Val) (read : ObservedByte [⟨false, saved.base, 8⟩] false p) :
      (scope s sha).protected p := by
    obtain ⟨access, present, _, i, bound, rfl⟩ := read
    have eq := List.mem_singleton.mp present
    subst access
    exact .inr (written_exclusive (valid.2 _ (caller_region_contains_offset saved valid.1 i bound)))
  have proof := wrapper_linear entry phase listed fits site decode ⟨.pop r, rfl⟩ accesses readGrant ?_
    (by rw [effect]; rfl) (by rw [effect]; exact phase.live) (by rw [effect])
  · refine ⟨?_, proof.2, ?_⟩
    · simpa only [atOffset, ← phase.pc] using proof.1
    · rw [effect]
      change (((v.regs.set .rsp (v.regs.get .rsp + 8#64)).set r
        (v.mem.readSize .q (v.regs.get .rsp))).get .rsp) = _
      rw [Regs.get_set_ne _ _ _ _ (Ne.symm notSp), Regs.get_set_same]
      change v.regs.rsp + 8#64 = _
      have weight : 8 * n = 8 * (n - 1) + 8 := by omega
      rw [location, weight, BitVec.ofNat_add]
      bv_omega
  · rintro p ⟨access, present, mark, _⟩
    have eq := List.mem_singleton.mp present
    subst access
    cases mark

def returnEvents (s : Cpu) : List Event :=
  Plain.events s.rip 209 [.release] ++
  [atOffset s.rip 213 (restoreReg .r15 2) [⟨false, s.regs.rsp - 48#64, 8⟩],
   atOffset s.rip 215 (restoreReg .r14 2) [⟨false, s.regs.rsp - 40#64, 8⟩],
   atOffset s.rip 217 (restoreReg .r13 2) [⟨false, s.regs.rsp - 32#64, 8⟩],
   atOffset s.rip 219 (restoreReg .r12 2) [⟨false, s.regs.rsp - 24#64, 8⟩],
   atOffset s.rip 221 (restoreReg .rbp 1) [⟨false, s.regs.rsp - 16#64, 8⟩],
   atOffset s.rip 222 (restoreReg .rbx 1) [⟨false, s.regs.rsp - 8#64, 8⟩],
   atOffset s.rip 223 returnInst [⟨false, s.regs.rsp, 8⟩]]

theorem return_replay {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (phase : WrapperPlacement (s := s) sha v 209) (stack : v.regs.rsp = s.regs.rsp - 56#64) :
    let popped := executeLinear restore v
    let result := step returnInst popped
    wrapperFrames s sha v result (returnEvents s) ∧ result.rip = continuation s ∧
      result.regs.rsp = s.regs.rsp + 8#64 ∧ result.ms = none ∧ result.mem = v.mem := by
  obtain ⟨releaseRun, atPop⟩ := Plain.precise_block entry [.release] phase (by decide +kernel)
  have released : (step release v).regs.rsp = s.regs.rsp - 48#64 := by
    rw [step_release _ phase.live]
    change v.regs.rsp + 8#64 = _
    rw [stack]
    bv_omega
  obtain ⟨r1, p1, sp1⟩ := popAt (n := 6) .r15 entry atPop (len := 2)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) released
  obtain ⟨r2, p2, sp2⟩ := popAt (n := 5) .r14 entry p1 (len := 2)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) sp1
  obtain ⟨r3, p3, sp3⟩ := popAt (n := 4) .r13 entry p2 (len := 2)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) sp2
  obtain ⟨r4, p4, sp4⟩ := popAt (n := 3) .r12 entry p3 (len := 2)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) sp3
  obtain ⟨r5, p5, sp5⟩ := popAt (n := 2) .rbp entry p4 (len := 1)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) sp4
  obtain ⟨r6, p6, sp6⟩ := popAt (n := 1) .rbx entry p5 (len := 1)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) sp5
  let finish := executeLinear restore v
  have atReturn : WrapperPlacement (s := s) sha finish 223 := p6
  have originalSp : finish.regs.rsp = s.regs.rsp := by simpa using sp6
  have link : finish.mem.readSize .q finish.regs.rsp = continuation s := by
    rw [originalSp]
    exact atReturn.frame.returnWord entry
  have completed := step_return finish atReturn.live (link.symm ▸ entry.returnCanonical)
  have seen : Random.X86_64.accesses returnInst finish = some [⟨false, s.regs.rsp, 8⟩] := by
    change some ([⟨false, finish.regs.rsp, 8⟩] : List DataAccess) = _
    rw [originalSp]
  have last := wrapper_step entry atReturn (by decide : 223 ∈ offsets)
    (by decide : 223 + returnInst.len ≤ extent) (by decide : 223 < extent)
    (by decide +kernel : fetchAt 223 = some returnInst) (.inl (.scalar ⟨.ret, rfl⟩)) seen
    (fun _ read => single_read_grant (r := returnBytes s) entry (by simp [dataRegions]) read) ?_
  · have path := (((((releaseRun.append r1).append r2).append r3).append r4).append r5).append r6
    have final : wrapperFrames s sha finish (step returnInst finish)
        [atOffset s.rip 223 returnInst [⟨false, s.regs.rsp, 8⟩]] := by
      simpa only [atOffset, ← atReturn.pc] using
        (show wrapperFrames s sha finish (step returnInst finish) _ from ⟨last.1, last.2.1⟩)
    refine ⟨path.append final, ?_, ?_, ?_, ?_⟩
    · rw [completed]; exact link
    · rw [completed]
      change finish.regs.rsp + 8#64 = _
      rw [originalSp]
    · rw [completed]; exact atReturn.live
    · rw [completed]
      exact (restore_state v phase.live).2.2.1
  · rintro p ⟨access, present, mark, _⟩
    have eq := List.mem_singleton.mp present
    subst access
    cases mark

end Discv5.ChallengeNew.X86_64
