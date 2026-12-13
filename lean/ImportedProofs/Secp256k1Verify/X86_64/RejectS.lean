import ImportedProofs.Secp256k1Verify.X86_64.SGate

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase savedOffset)
open Crypto.P256.ModPow.X86_64 (Readable read_word_of_agreement)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice)
open Crypto.P256.PointLoad.X86_64 (parent_trace_length)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (returnPC maxSteps)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem Entry.frame_link {s u t : Cpu} {a : Authority} (h : Entry s a)
    (same : ∀ p, (link s).Contains p → u.mem.read p = t.mem.read p)
    (held : t.mem.readSize .q (s.regs.get .rsp) = returnPC s) :
    u.mem.readSize .q (s.regs.get .rsp) = returnPC s := by
  have eq := read_word_of_agreement t.mem u.mem (link s) h.linkRead.extent same 0
    (by change 0 + 8 ≤ 8; decide)
  simpa only [link, BitVec.add_zero, held] using eq

theorem Entry.frame_saved {s u t : Cpu} {a : Authority} (h : Entry s a)
    (same : ∀ p, (saveRegion s).Contains p → u.mem.read p = t.mem.read p)
    (held : ∀ i : Fin 6, t.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i))
    (i : Fin 6) : u.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  have rd : Readable (saveRegion s) a := Readable.slice h.stackRead 1760 48 (by decide : 1760 + 48 ≤ 1808)
  have eq := read_word_of_agreement t.mem u.mem (saveRegion s) rd.extent same (savedOffset i)
    (by change savedOffset i + 8 ≤ 48; fin_cases i <;> decide)
  rw [show (saveRegion s).base = savedBase s from save_base s, held i] at eq
  exact eq

theorem Entry.reject_s {s : Cpu} {a : Authority} (h : Entry s a) (curve : CurveConstants s)
    (scopeGrant : ScopedAuthority (scope s) a)
    (validKey : liftX (inputTag s) (inputX s) ≠ none) (rNonzero : rValue s ≠ 0)
    (rBound : rValue s < order) (badS : sValue s = 0 ∨ halfOrder < sValue s) :
    ∃ u out events, LinkedReplay (family s.rip) a s events out ∧ Finished s u out ∧
      out.mem.readSize .q (s.regs.get .rcx) = 0#64 ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.read p = s.mem.read p) ∧
      events.length ≤ maxSteps + 78 := by
  obtain ⟨t, v, lead, lifted, first, r, rCount⟩ := h.r_gate curve scopeGrant validKey rNonzero
  obtain ⟨u, middle, mid, gates, sCount⟩ := h.s_gate curve first lifted r rBound
  have phase := first.append mid
  have atPub : u.rip = s.rip + 0x453#64 := by rw [gates.pc, if_pos badS]
  have fits : 1464 + 32 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have inside := regionSlice_inside (stack s) 1464 32 h.stackRead.extent fits
  have apart := regionSlices_disjoint (stack s) 1464 32 1760 48 h.stackRead.extent (by decide)
    (by change 1760+48 ≤ 1808; decide)
  have keptLink := h.frame_link
    (fun p hit => gates.changes p (fun changed => h.stack_link p ⟨inside p changed,hit⟩))
    (h.lift_return_link lifted)
  have keptSaved := h.frame_saved
    (fun p hit => gates.changes p (fun changed => apart p ⟨changed,hit⟩))
    (h.lift_return_saved lifted)
  obtain ⟨tail, done⟩ := h.publish_and_leave atPub gates.live gates.stack gates.output keptLink keptSaved
    (phase.keeps_code (h.executable .verify) (h.code .verify))
  refine ⟨u, finished u, (lead ++ middle) ++ publishTrace u, phase.append tail, done,
    done.resultWord.trans gates.verdict, ?_, ?_⟩
  · intro p outsideStack outsideOutput
    rw [done.memory p outsideOutput, gates.changes p (fun changed => outsideStack (inside p changed))]
    exact h.lift_return_outside lifted p outsideStack
  · simp only [List.length_append, publishTrace, parent_trace_length]
    change lead.length + middle.length + (2 + 8) ≤ maxSteps + 78
    omega

end Discv5.Imported.Secp256k1Verify.X86_64
