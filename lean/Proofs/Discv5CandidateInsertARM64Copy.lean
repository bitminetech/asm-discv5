import Proofs.Discv5CandidateInsertARM64ShiftMemory
import Proofs.Discv5CopyARM64Replay
import Proofs.Discv5CopyARM64Trace
import Requirements.Discv5CopyARM64

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Copy.ARM64 (readBytes readBytes_length)
open Discv5.Zero.ARM64 (Within)

abbrev CopyObservation := Discv5.Copy.ARM64.Observation

def copyCode (base : Address) : Region := ⟨copyAddress base, 48⟩

theorem copy_in_code (base : Address) : copyCode base ∈ code base := by simp [copyCode, code]

theorem DataFrame.allPerm {initial : State} {m : Memory} (frame : DataFrame initial m)
    (test : Option Perm → Bool) (a : Address) (width : Nat) :
    m.allPerm test a width = initial.mem.allPerm test a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih => simp only [Memory.allPerm, frame.permissions, ih]

theorem DataFrame.code_word {initial : State} {m : Memory} (frame : DataFrame initial m) (entry : Entry initial)
    {region : Region} (member : region ∈ code initial.pc) {site : Nat} (fits : 4*site + 4 ≤ region.size) :
    m.read32 (region.base + BitVec.ofNat 64 (4*site)) =
      initial.mem.read32 (region.base + BitVec.ofNat 64 (4*site)) := by
  have valid := entry.codeValid _ member
  have apart := entry.writableSeparate _ (List.mem_append_left _ member)
  apply read32_agrees
  intro j width
  have inside : region.Contains (region.base + BitVec.ofNat 64 (4*site) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in valid (by omega)
  exact frame.outside _ (fun hit => apart.1 _ inside hit) (fun hit => apart.2 _ inside hit)

theorem DataFrame.caller_image {initial : State} {m : Memory} (frame : DataFrame initial m)
    (entry : Entry initial) : ImageLoaded initial.pc m := by
  intro i
  obtain ⟨aligned, executable, word⟩ := entry.callerImage i
  refine ⟨aligned, ?_, ?_⟩
  · unfold Memory.canExec
    rw [frame.allPerm]
    exact executable
  · have same := frame.code_word entry (caller_in_code initial.pc) (site := i.val) (by
      change 4*i.val + 4 ≤ 292
      have limit := i.isLt
      omega)
    exact same.trans word

theorem DataFrame.copy_image {initial : State} {m : Memory} (frame : DataFrame initial m) (entry : Entry initial) :
    Discv5.Copy.ARM64.ImageLoaded (copyAddress initial.pc) m := by
  have member := copy_in_code initial.pc
  intro i
  obtain ⟨aligned, executable, word⟩ := entry.copyImage i
  refine ⟨aligned, ?_, ?_⟩
  · unfold Memory.canExec
    rw [frame.allPerm]
    exact executable
  · have same := frame.code_word entry member (site := i.val) (by
      change 4*i.val + 4 ≤ 48
      have limit := i.isLt
      omega)
    exact same.trans word

def copyAccess (event : CopyObservation) : Access := ⟨event.pc, event.read, event.write⟩

private theorem copy_observe_fields (s : State) (instruction : Instr) :
    let event := Discv5.Copy.ARM64.observe s instruction
    event.pc = s.pc ∧ event.instruction = instruction := by
  simp only [Discv5.Copy.ARM64.observe]
  split <;> exact ⟨rfl, rfl⟩

private theorem copy_compatible (base : Address) (s : State) {i : Fin 12}
    (atPC : s.pc = copyAddress base + BitVec.ofNat 64 (4*i.val)) :
    let instruction := Discv5.Copy.ARM64.instructions[i.val]!
    (program base).evalInst instruction s =
      (Discv5.Copy.ARM64.program (copyAddress base)).evalInst instruction s ∧
    observe base s instruction = copyAccess (Discv5.Copy.ARM64.observe s instruction) := by
  have sites : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
  dsimp
  rcases sites with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]; refine ⟨rfl, ?_⟩; try rfl
  · have store : storeSite base s.pc = true := by
      rw [atPC, h]
      change storeSite base (copyAddress base + 12#64) = true
      simp [storeSite]
    change (if storeSite base s.pc then Discv5.Bucket.ARM64.Access.mk s.pc none (some (s.readReg64 .x0, 8))
      else Discv5.Bucket.ARM64.Access.mk s.pc none none) = _
    rw [if_pos store]
    rfl
  · have store : storeSite base s.pc = true := by
      rw [atPC, h]
      change storeSite base (copyAddress base + 32#64) = true
      simp [storeSite]
    change (if storeSite base s.pc then Discv5.Bucket.ARM64.Access.mk s.pc none (some (s.readReg64 .x0, 1))
      else Discv5.Bucket.ARM64.Access.mk s.pc none none) = _
    rw [if_pos store]
    rfl

private theorem inline_copy {initial s t : State} {continuation : Address} {trace : List CopyObservation}
    (entry : Entry initial)
    (run : Discv5.Copy.ARM64.Replay (copyAddress initial.pc) continuation s trace t)
    (sites : ∀ e ∈ trace, Discv5.Copy.ARM64.AtSite (copyAddress initial.pc) e) :
    Replay initial.pc (returnPC initial) s (trace.map copyAccess) t := by
  induction run with
  | done => exact .done _
  | @next before after instruction tail running _ fetched _ ih =>
    have fields := copy_observe_fields before instruction
    obtain ⟨i, pc, decoded⟩ := sites _ (List.mem_cons_self ..)
    rw [fields.1] at pc
    rw [fields.2] at decoded
    have internal : (copyCode initial.pc).Contains before.pc := by
      rw [pc]
      exact offset_in (entry.codeValid _ (copy_in_code initial.pc)) (by
        change 4*i.val < 48
        have limit := i.isLt
        omega)
    have allowed : before.pc ≠ returnPC initial := by
      intro same
      apply (entry.returnOutside 0 (by decide)).1 _ (copy_in_code initial.pc)
      simpa [← same] using internal
    obtain ⟨effect, observation⟩ := copy_compatible initial.pc before pc
    rw [← decoded] at effect observation
    simp only [List.map_cons, ← observation]
    exact .next running allowed fetched (effect.symm ▸ ih (fun e mem => sites e (List.mem_cons_of_mem _ mem)))

abbrev CheckedCopy := Discv5.Baseline.Equal Discv5.Copy.ARM64.requirements

def copyTrace (base : Address) (site : Site) (dst src : Address) (width : Nat) : List Access :=
  event base site :: (Discv5.Copy.ARM64.callTrace (copyAddress base) dst src width).map copyAccess

structure CopyArgs (initial current : State) (site : Site) (dst src : Address) (width : Nat) : Prop where
  cursor : Cursor initial site current
  frame : DataFrame initial current.mem
  stack : current.sp = (Discv5.CandidateInsert.ARM64.frame initial).base
  destination : current.readReg64 .x0 = dst
  source : current.readReg64 .x1 = src
  size : (current.readReg64 .x2).toNat = width
  sourceValid : (Region.mk src width).Valid
  outputValid : (Region.mk dst width).Valid
  readable : initial.mem.canRead src width = true
  writable : initial.mem.canWrite dst width = true
  destinationInside : ∀ p, Within dst width p → (tableLoan initial).Contains p
  separate : ∀ p, Within src width p → ¬Within dst width p

structure CopyReturned (initial current after : State) (next : Site) (dst src : Address) (width : Nat) : Prop where
  cursor : Cursor initial next after
  frame : DataFrame initial after.mem
  memory : after.mem = current.mem.writeBytes dst (readBytes current.mem src width)
  stack : after.sp = current.sp
  kept : ∀ register : BitVec 5, 4 ≤ register.toNat → register.toNat < 30 →
    after.readReg64 (.gpr register) = current.readReg64 (.gpr register)

private theorem copy_below {initial : State} (entry : Entry initial) {p : Address}
    (inside : (copyCode initial.pc).Contains p) : p.toNat < initial.pc.toNat := by
  have base : (copyAddress initial.pc).toNat = initial.pc.toNat - 11776 :=
    BitVec.toNat_sub_of_le entry.codeBelow
  change (copyAddress initial.pc).toNat ≤ p.toNat ∧ p.toNat < (copyAddress initial.pc).toNat + 48 at inside
  rw [base] at inside
  have bound := entry.codeBelow
  omega

private theorem copy_saved {s t : State} (known : Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept s)
    (register : BitVec 5) (low : 4 ≤ register.toNat) (high : register.toNat < 30) :
    t.readReg64 (.gpr register) = s.readReg64 (.gpr register) := by
  have visible := congrArg (fun st : State => st.readReg64 (.gpr register)) known
  have normal : register ≠ 31#5 := by intro h; rw [h] at high; contradiction
  have ordinary : ¬(register = 0#5 ∨ register = 1#5 ∨ register = 2#5 ∨ register = 3#5) := by
    rintro (h | h | h | h) <;> rw [h] at low <;> contradiction
  simpa only [Discv5.Copy.ARM64.kept, State.readReg64, beq_eq_false_iff_ne.mpr normal,
    Bool.false_eq_true, if_false, RegFile.read, ordinary] using visible

set_option maxHeartbeats 950000 in
theorem call_copy {initial s : State} {site next : Site} {dst src : Address} {width : Nat}
    (checked : CheckedCopy) (entry : Entry initial) (args : CopyArgs initial s site dst src width)
    (delta : Address) (opcode : instructions[site.val]! = .bl delta)
    (linkOffset : BitVec.ofNat 64 (4*site.val) + 4#64 = BitVec.ofNat 64 (4*next.val))
    (target : sitePC initial.pc site + delta = copyAddress initial.pc) :
    ∃ t, Replay initial.pc (returnPC initial) s (copyTrace initial.pc site dst src width) t ∧
      CopyReturned initial s t next dst src width := by
  let entered := writeAt s 30 (sitePC initial.pc next) (copyAddress initial.pc)
  have stepped : Replay initial.pc (returnPC initial) s [event initial.pc site] entered := by
    have effect : (program initial.pc).evalInst instructions[site.val]! s = entered := by
      rw [opcode]
      change (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + delta) = entered
      rw [args.cursor.here, site_add _ site next _ linkOffset, target]
      rfl
    have step := retire_at entry site args.cursor.loaded args.cursor.live args.cursor.here effect
    have seen : observe initial.pc s instructions[site.val]! = event initial.pc site := by
      rw [opcode]
      exact congrArg (fun p => Discv5.Bucket.ARM64.Access.mk p none none) args.cursor.here
    rwa [seen] at step
  have link : Discv5.Copy.ARM64.continuation entered = sitePC initial.pc next := write_same s 30 _ _ (by decide)
  have enterPC : entered.pc = copyAddress initial.pc := rfl
  have destination : Discv5.Copy.ARM64.destination entered = dst :=
    (write_other s 30 0 _ _ (by decide)).trans args.destination
  have source : Discv5.Copy.ARM64.source entered = src :=
    (write_other s 30 1 _ _ (by decide)).trans args.source
  have size : Discv5.Copy.ARM64.size entered = width :=
    (congrArg BitVec.toNat (write_other s 30 2 _ _ (by decide))).trans args.size
  have disjointCode : ∀ p, Within entered.pc 48 p → ¬Within dst width p := by
    intro p atCopy inOutput
    obtain ⟨i, bound, rfl⟩ := atCopy
    exact (entry.writableSeparate _ (List.mem_append_left _ (copy_in_code initial.pc))).2 _
      (offset_in (entry.codeValid _ (copy_in_code initial.pc)) bound) (args.destinationInside _ inOutput)
  obtain ⟨aligned, executable, _⟩ := args.cursor.loaded next
  have ready : Discv5.Copy.ARM64.Entry entered := by
    refine ⟨⟨⟨args.frame.copy_image entry, args.cursor.live, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩,
      entry.codeValid _ (copy_in_code initial.pc), ?_, ?_, ?_, ?_, ?_⟩
    · rw [link, enterPC]
      rintro ⟨i, bound, pc⟩
      have inside : (copyCode initial.pc).Contains (sitePC initial.pc next) :=
        pc.symm ▸ offset_in (entry.codeValid _ (copy_in_code initial.pc)) bound
      have within := offset_in (caller_valid entry) (i := 4*next.val) (by
        change 4*next.val < 292
        have n := next.isLt
        omega)
      have lower : initial.pc.toNat ≤ (sitePC initial.pc next).toNat := within.1
      exact Nat.not_lt_of_ge lower (copy_below entry inside)
    · change s.mem.canWrite (Discv5.Copy.ARM64.destination entered) (Discv5.Copy.ARM64.size entered) = true
      rw [destination, size]
      unfold Memory.canWrite
      rw [args.frame.allPerm]
      exact args.writable
    · change s.mem.canRead (Discv5.Copy.ARM64.source entered) (Discv5.Copy.ARM64.size entered) = true
      rw [source, size]
      exact args.frame.readable _ _ args.readable
    · change ∀ p, Within entered.pc 48 p → ¬Within (Discv5.Copy.ARM64.destination entered) (Discv5.Copy.ARM64.size entered) p
      rw [destination, size]
      exact disjointCode
    · change ∀ p, Within (Discv5.Copy.ARM64.source entered) (Discv5.Copy.ARM64.size entered) p →
        ¬Within (Discv5.Copy.ARM64.destination entered) (Discv5.Copy.ARM64.size entered) p
      rw [source, destination, size]
      exact args.separate
    · rw [source, size]
      exact args.sourceValid
    · rw [destination, size]
      exact args.outputValid
    · change s.sp.toNat % 16 = 0
      rw [args.stack, frame_base_nat entry]
      have low := entry.stackLower
      have aligned := entry.stackAligned
      omega
    · rwa [link]
    · change s.mem.canExec (Discv5.Copy.ARM64.continuation entered) 4 = true
      rwa [link]
  obtain ⟨t, trace, pc, preserved, memory, _⟩ := Discv5.Copy.ARM64.wholeCall ready.cursor rfl
  have done : Discv5.Copy.ARM64.Completed entered t _ :=
    ⟨trace, pc, (Discv5.Copy.ARM64.kept_status preserved).trans args.cursor.live⟩
  have abi := checked.abi entered t _ ready done
  have finalMem : t.mem = s.mem.writeBytes dst (readBytes s.mem src width) := by
    change t.mem = entered.mem.writeBytes dst (readBytes entered.mem src width)
    change t.mem = entered.mem.writeBytes (Discv5.Copy.ARM64.destination entered)
      (readBytes entered.mem (Discv5.Copy.ARM64.source entered) (Discv5.Copy.ARM64.size entered)) at memory
    rwa [destination, source, size] at memory
  have finalFrame : DataFrame initial t.mem := by
    rw [finalMem]
    apply args.frame.write
    intro p hit
    rw [readBytes_length] at hit
    exact args.destinationInside p hit
  have inner := inline_copy entry trace (fun _ seen => (Discv5.Copy.ARM64.callFacts seen).1)
  change Replay initial.pc (returnPC initial) entered
    ((Discv5.Copy.ARM64.callTrace (copyAddress initial.pc) (Discv5.Copy.ARM64.destination entered)
      (Discv5.Copy.ARM64.source entered) (Discv5.Copy.ARM64.size entered)).map copyAccess) t at inner
  rw [destination, source, size] at inner
  have stack := congrArg (fun st : State => st.sp) (show Discv5.Copy.ARM64.kept t =
    Discv5.Copy.ARM64.kept entered from abi.2)
  have traceKept := congrArg State.trace abi.2
  have oracleKept := congrArg State.oracleIdx abi.2
  have io : IOFrame initial t := args.cursor.io.trans (t := entered) ⟨traceKept, oracleKept⟩
  exact ⟨t, stepped.append inner,
    ⟨⟨finalFrame.caller_image entry, abi.1.trans link, done.2.2, io⟩, finalFrame, finalMem,
      stack,
      fun r low high => (copy_saved abi.2 r low high).trans
        (write_other s 30 r _ _ (by intro same; rw [same] at high; contradiction))⟩⟩

end Discv5.CandidateInsert.ARM64
