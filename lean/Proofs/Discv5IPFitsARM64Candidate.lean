import Proofs.Discv5IPFitsARM64CalleeAuthority
import Proofs.Discv5IPFitsARM64Bypass
import Proofs.Discv5IPFitsARM64LANCall

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 5000
set_option maxHeartbeats 1300000

def candidate (s : State) : Endpoint := endpoint s.mem (candidateBase s)

def bypassLAN (s : State) : Bool := !(policy s).limitLAN && (candidate s).isLAN

theorem candidate_spill {s : State} (entry : Entry s) :
    endpoint (spilled s) (candidateBase s) = candidate s := by
  have family := (candidate_word entry 0 (by decide)).2
  have first := (candidate_word entry 8 (by decide)).2
  have last := (candidate_word entry 16 (by decide)).2
  change (spilled s).read64 (candidateBase s + 8#64 + 0#64) =
    s.mem.read64 (candidateBase s + 8#64 + 0#64) at family
  change (spilled s).read64 (candidateBase s + 8#64 + 8#64) =
    s.mem.read64 (candidateBase s + 8#64 + 8#64) at first
  change (spilled s).read64 (candidateBase s + 8#64 + 16#64) =
    s.mem.read64 (candidateBase s + 8#64 + 16#64) at last
  simp only [BitVec.add_zero] at family
  rw [BitVec.add_assoc] at first last
  change (spilled s).read64 (candidateBase s + 16#64) =
    s.mem.read64 (candidateBase s + 16#64) at first
  change (spilled s).read64 (candidateBase s + 24#64) =
    s.mem.read64 (candidateBase s + 24#64) at last
  change (⟨(spilled s).read64 (candidateBase s + 8#64),
      ⟨(spilled s).read64 (candidateBase s + 16#64), (spilled s).read64 (candidateBase s + 24#64)⟩⟩ : Endpoint) =
    ⟨s.mem.read64 (candidateBase s + 8#64),
      ⟨s.mem.read64 (candidateBase s + 16#64), s.mem.read64 (candidateBase s + 24#64)⟩⟩
  rw [family, first, last]

theorem policy_lan_word {initial s : State} (entry : Entry initial) (current : s.mem = spilled initial) :
    let address := stateBase initial + 0x828#64
    s.mem.canRead address 8 = true ∧
      (s.mem.read64 address != 0) = (policy initial).limitLAN := by
  have cell := policy_word entry 32 (by decide)
  have eq : stateBase initial + 0x808#64 + BitVec.ofNat 64 32 = stateBase initial + 0x828#64 := by
    rw [BitVec.add_assoc]
    rfl
  change (spilled initial).canRead (stateBase initial + 0x808#64 + BitVec.ofNat 64 32) 8 = true ∧
    (spilled initial).read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 32) =
      initial.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 32) at cell
  rw [eq] at cell
  rw [current]
  exact ⟨cell.1, congrArg (fun w : Address => w != 0) cell.2⟩

theorem nonzero_test (w : Address) : ((w == 0#64) != true) = (w != 0) := by
  change (!( (w == 0#64) == true)) = !(w == 0#64)
  cases w == 0#64 <;> rfl

noncomputable def lanTrace (s : State) : List Access :=
  [⟨sitePC s.pc 16, some (stateBase s + 0x828#64, 8), none⟩, event s.pc 17] ++
    if (policy s).limitLAN then []
    else [event s.pc 18, event s.pc 19] ++
      LANCall.publicEvents ⟨lanTarget s.pc, candidateBase s, (candidate s).family, (candidate s).address,
        (stack s).base, sitePC s.pc 20⟩ ++ [event s.pc 20]

theorem candidate_lan {initial s : State} (callee : LANCall.Checked) (entry : Entry initial)
    (cursor : Cursor initial 16 s) (args : Arguments initial s) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      Cursor initial (if bypassLAN initial then 65 else 21) t ∧ Arguments initial t ∧
      trace.length ≤ 38 ∧ TraceGranted initial trace ∧ trace = lanTrace initial := by
  let address := stateBase initial + 0x828#64
  have read : ReadGrant initial address 8 := by
    have eq : (policyLoan initial).base + BitVec.ofNat 64 32 = address := by
      change stateBase initial + 0x808#64 + 32#64 = address
      rw [BitVec.add_assoc]
      rfl
    exact eq ▸ grant_policy (off := 32) (width := 8) entry (by decide)
  have readSafe := TraceGranted.one (caller_read_granted entry 16 read)
  have branchSafe := TraceGranted.one (plain_granted entry 17)
  have word := policy_lan_word entry cursor.mem
  obtain ⟨loaded, c17⟩ := cursor.loadWordAt (j := 17) entry 9 27 0x828 address rfl (by decide)
    (by rw [args.base]; rfl) word.1 rfl rfl
  let u := writeAt s 9 (s.mem.read64 address) (sitePC initial.pc 17)
  have argsU : Arguments initial u := args.write_scratch 9 _ _ (by decide)
  have test : ((u.readReg .W64 (.gpr 9) == 0#64) != true) = (policy initial).limitLAN := by
    change ((u.readReg64 (.gpr 9) == 0#64) != true) = _
    unfold u
    rw [write_same _ _ _ _ (by decide), ← word.2]
    exact nonzero_test _
  cases countLAN : (policy initial).limitLAN with
  | true =>
    have take := test.trans countLAN
    obtain ⟨branch, next⟩ := c17.cbnzAt (j := 21) entry .W64 9 16 true rfl take rfl
    have expected : bypassLAN initial = false := by simp [bypassLAN, countLAN]
    rw [expected]
    refine ⟨_, _, loaded.append branch, next, ⟨argsU.candidate, argsU.bucket, argsU.excluded, argsU.base⟩, by change 2 ≤ 38; decide, readSafe.append branchSafe, ?_⟩
    simp [lanTrace, countLAN, address, event]
  | false =>
    have take := test.trans countLAN
    obtain ⟨branch, c18⟩ := c17.cbnzAt (j := 18) entry .W64 9 16 false rfl take rfl
    obtain ⟨arg, c19⟩ := c18.moveAt (j := 19) entry 0 19 rfl (by decide) rfl rfl
    let p := candidateBase initial
    let moved := writeAt (u.setPC (sitePC initial.pc 18)) 0 (u.readReg64 (.gpr 19)) (sitePC initial.pc 19)
    have argP : moved.readReg64 .x0 = p := (write_same _ _ _ _ (by decide)).trans argsU.candidate
    have grant : (spilled initial).canRead (p + 8) 24 = true := by
      have rValid := (loan_valid entry).2.1
      have all := spill_read entry rValid (entry.separateFrame (candidateLoan initial) (by simp))
        entry.candidateRead (off := 0) (width := 24) (by change 0 + 24 ≤ 24; decide)
      simpa [candidateLoan, p] using all
    have family : (spilled initial).read64 (p + 8) = 4 ∨ (spilled initial).read64 (p + 8) = 6 := by
      have same := congrArg Endpoint.family (candidate_spill entry)
      change (spilled initial).read64 (p + 8) = (candidate initial).family at same
      rw [same]
      exact entry.candidateFamily
    have child := LANCall.enter entry .candidateLAN rfl c19 p argP entry.candidateValid grant family
    obtain ⟨v, events, ran, c20, value, kept, bound, safety⟩ := LANCall.run callee entry .candidateLAN rfl c19 child
    have entered : IPLAN.ARM64.endpoint (enterCall initial moved .candidateLAN) = p := by
      unfold IPLAN.ARM64.endpoint enterCall
      exact (Discv5.Model.NodeCount.ARM64.write_other _ _ _ _ _ (by decide)).trans argP
    have resultEq : v.readReg64 .x0 = IPLAN.reference (candidate initial).family (candidate initial).address := by
      have raw : v.readReg64 .x0 = IPLAN.reference (IPLAN.ARM64.family (enterCall initial moved .candidateLAN))
        (IPLAN.ARM64.address (enterCall initial moved .candidateLAN)) := value
      rw [raw]
      have mem : (enterCall initial moved .candidateLAN).mem = spilled initial := c19.mem
      have same := candidate_spill entry
      change (⟨(spilled initial).read64 (p + 8), IPLAN.ARM64.addressBytes (spilled initial) p⟩ : Endpoint) =
        candidate initial at same
      unfold IPLAN.ARM64.family IPLAN.ARM64.address
      rw [mem, entered]
      exact congrArg (fun ep : Endpoint => IPLAN.reference ep.family ep.address) same
    have out : (v.readReg64 .x0 != 0) = bypassLAN initial := by
      rw [resultEq]
      unfold bypassLAN Endpoint.isLAN
      rw [countLAN]
      unfold IPLAN.reference
      split <;> split <;> decide
    have tested : ((v.readReg .W64 .x0 == 0#64) != true) = bypassLAN initial := by
      change ((v.readReg64 .x0 == 0#64) != true) = _
      rw [← out]
      exact nonzero_test _
    have target : BitVec.ofNat 64 (4 * (20 : Site).val) + (if bypassLAN initial then 180#64 else 4#64) =
      BitVec.ofNat 64 (4 * (if bypassLAN initial then (65 : Site) else 21).val) := by
      cases bypassLAN initial <;> rfl
    obtain ⟨next, ending⟩ := c20.cbnzAt entry .W64 0 180 (bypassLAN initial) rfl tested target
    have finishedArgs : Arguments initial (v.setPC (sitePC initial.pc (if bypassLAN initial then 65 else 21))) := by
      exact ⟨(kept 19 (by decide) (by decide)).trans argsU.candidate,
        (kept 20 (by decide) (by decide)).trans argsU.bucket,
        (kept 21 (by decide) (by decide)).trans argsU.excluded,
        (kept 27 (by decide) (by decide)).trans argsU.base⟩
    refine ⟨_, _, loaded.append (branch.append (arg.append (ran.append next))), ending, finishedArgs, ?_,
      readSafe.append (branchSafe.append ((TraceGranted.one (plain_granted entry 18)).append
        ((LANCall.candidate_trace_granted entry c19 argP safety).append
          (TraceGranted.one (plain_granted entry 20))))), ?_⟩
    · simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil]
      omega
    · obtain ⟨childTrace, traceEq, _, viewEq⟩ := safety
      have view : LANCall.publicCall (enterCall initial moved .candidateLAN) =
          ⟨lanTarget initial.pc, p, (candidate initial).family, (candidate initial).address,
            (stack initial).base, sitePC initial.pc 20⟩ := by
        have endpointEq := candidate_spill entry
        have mem : (enterCall initial moved .candidateLAN).mem = spilled initial := c19.mem
        have sp : (enterCall initial moved .candidateLAN).sp = (stack initial).base := c19.sp
        have link : IPLAN.ARM64.link (enterCall initial moved .candidateLAN) = sitePC initial.pc 20 :=
          write_same _ _ _ _ (by decide)
        unfold LANCall.publicCall IPLAN.ARM64.family IPLAN.ARM64.address
        rw [entered, mem, sp, link]
        exact congrArg (fun endpoint : Endpoint =>
          LANCall.PublicCall.mk (lanTarget initial.pc) p endpoint.family endpoint.address (stack initial).base
            (sitePC initial.pc 20)) endpointEq
      change _ = LANCall.publicEvents (LANCall.publicCall (enterCall initial moved .candidateLAN)) at viewEq
      rw [view] at viewEq
      simp [lanTrace, countLAN, traceEq, viewEq, event, address, p, CallSite.site, CallSite.resume]

end Discv5.IPFits.ARM64
