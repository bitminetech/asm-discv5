import ImportedProofs.Discv5ChallengeNew.ARM64.Lookup
import ImportedProofs.Discv5ChallengeNew.ARM64.RandomSites

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Baseline (CallAccess)
open Crypto.Poly1305.ARM64
  (decodeAt checkStraightLine checkStraightLine_permitted local_codeLoaded local_running_before linear_pc)

set_option maxRecDepth 12000

inductive Operation : Instr → Prop where
  | localStep {op : Instr} : Crypto.Poly1305.ARM64.localInstruction op = true → Operation op
  | branchLink (delta : Word) : Operation (.bl delta)
  | testBit (w : RegWidth) (set : Bool) (r : Reg) (bit : Nat) (delta : Word) :
      Operation (.tbz w set r bit delta)
  | binary (w : RegWidth) (op : DataProc2Op) (dest lhs rhs : Reg) :
      Operation (.dataProc2 w op dest lhs rhs)

/-- Every observation is derived from the instruction fetched in live machine memory. -/
inductive Replay (base : Word) : State → List InstructionObservation → State → Prop where
  | nil (s : State) : Replay base s [] s
  | retire {s t : State} {op : Instr} {events : List InstructionObservation}
      (operation : Operation op) (running : s.status = .Running) (fetched : (program base).fetchMem s.mem s.pc = some op)
      (rest : Replay base ((program base).evalInst op s) events t) :
      Replay base s (instructionObservation op s :: events) t

theorem Replay.append {base : Word} {s u t : State} {pre suffix : List InstructionObservation}
    (first : Replay base s pre u) (rest : Replay base u suffix t) :
    Replay base s (pre ++ suffix) t := by
  induction first with
  | nil => exact rest
  | retire op running fetched _ ih => exact .retire op running fetched (ih rest)

theorem Replay.until {base stop : Word} {s t : State} {events : List InstructionObservation}
    (actual : Replay base s events t) (before : ∀ event ∈ events, event.pc ≠ stop) :
    StepsUntil (program base) (fun v => v.pc = stop) s t := by
  induction actual with
  | nil => exact .refl _
  | retire _ running fetched _ ih =>
    exact .step (before _ (List.mem_cons_self)) (.exec running fetched)
      (ih (fun event seen => before event (List.mem_cons_of_mem _ seen)))

theorem native_fetch {base : Word} {s : State} {off : Nat} {op : Instr}
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = site base off)
    (fit : off < 2^64) (decoded : decodeAt program off = some op) :
    (program base).fetchMem s.mem s.pc = some op := by
  apply loaded_fetch_of_fetch loaded
  have relative : (s.pc - base).toNat = off := by
    rw [pc, site, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have unhooked : (program base).externAt? s.pc = none := by
    simp [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
  unfold Program.fetch
  rw [unhooked]
  change ((program base).readWordOff (s.pc - base).toNat).bind decode = _
  rw [relative]
  exact decoded

theorem native_live (code : List Instr) (s : State)
    (allowed : code.all Crypto.Poly1305.ARM64.localInstruction = true)
    (live : (runDecoded code s).status = .Running) : s.status = .Running := by
  induction code generalizing s with
  | nil => exact live
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact local_running_before i allowed.1 s (ih (execute i s) allowed.2 live)

def decodedEvents : List Instr → State → List InstructionObservation
  | [], _ => []
  | op :: rest, s => instructionObservation op s :: decodedEvents rest (execute op s)

theorem wrapper_eval (base : Word) (op : Instr) (s : State) :
    (program base).evalInst op s = execute op s := by
  unfold Program.evalInst execute
  have svc : evalSvc (program base).svc = noSyscalls := by
    funext v
    simp [program, Program.ofWords, evalSvc, noSyscalls, State.setStatus]
  rw [svc]

theorem native_fragment {base : Word} {s : State} {off : Nat} {code : List Instr}
    (checked : checkStraightLine program off code = true) (pc : s.pc = site base off)
    (loaded : (program base).CodeLoaded s.mem) (done : (runDecoded code s).status = .Running) :
    Replay base s (decodedEvents code s) (runDecoded code s) := by
  induction code generalizing s off with
  | nil => exact .nil s
  | cons i tail ih =>
    simp only [checkStraightLine, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fit⟩, permitted⟩, linear⟩, rest⟩ := checked
    let next := execute i s
    have live := native_live tail next (checkStraightLine_permitted rest) done
    have fetched := native_fetch loaded pc fit decoded
    have before := local_running_before i permitted s live
    have advance := wrapper_eval base i s
    cases tail with
    | nil =>
      change Replay base s [instructionObservation i s] (execute i s)
      exact .retire (.localStep permitted) before fetched (advance.symm ▸ .nil _)
    | cons j tail =>
      have moved := linear_pc i (by simpa using linear) s live
      change next.pc = _ at moved
      rw [pc, site, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      have later := ih rest moved (local_codeLoaded i permitted s loaded) done
      change Replay base s (instructionObservation i s :: decodedEvents (j :: tail) next) _
      exact .retire (.localStep permitted) before fetched (advance.symm ▸ later)

def linked (t : State) (target : Word) : State :=
  (t.writeReg64 .lr (t.pc + 4#64)).setPC target

theorem native_branch {base target : Word} {s : State} {off : Nat}
    (loaded : (program base).CodeLoaded s.mem) (pc : s.pc = site base off)
    (fit : off < 2^64) (decoded : decodeAt program off = some (.bl (target - s.pc)))
    (live : s.status = .Running) :
    Replay base s [instructionObservation (.bl (target - s.pc)) s] (linked s target) := by
  have advance : (program base).evalInst (.bl (target - s.pc)) s = linked s target := by
    rw [wrapper_eval]
    change (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (target - s.pc)) = linked s target
    rw [show s.pc + (target - s.pc) = target by bv_omega]
    rfl
  exact .retire (.branchLink _) live (native_fetch loaded pc fit decoded) (advance.symm ▸ .nil _)

/-- The last operation of a decoded fragment may return. Its observation
still records the fetched PC in the straight-line interval. -/
theorem decodedEvents_sites {off : Nat} {code : List Instr} {s : State} {base : Word}
    (checked : checkStraightLine program off code = true) (start : s.pc = site base off)
    (done : (runDecoded code s).status = .Running) :
    ∀ e ∈ decodedEvents code s, ∃ j < code.length, e.pc = site base (off + 4*j) := by
  induction code generalizing off s with
  | nil => simp [decodedEvents]
  | cons op rest ih =>
    simp only [checkStraightLine, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, linear⟩, more⟩ := checked
    intro e seen
    simp only [decodedEvents, List.mem_cons] at seen
    rcases seen with atHead | later
    · subst e
      exact ⟨0, by simp, by simpa using start⟩
    cases rest with
    | nil => simp [decodedEvents] at later
    | cons next suffix =>
      have before := native_live (next :: suffix) (execute op s) (checkStraightLine_permitted more) done
      have move := linear_pc op (by simpa using linear) s before
      rw [start, site, BitVec.add_assoc, ← BitVec.ofNat_add] at move
      obtain ⟨j, inRange, pc⟩ := ih more move done e later
      refine ⟨j+1, by simp only [List.length_cons] at inRange ⊢; omega, ?_⟩
      rw [pc, show off + 4 + 4*j = off + 4*(j+1) by omega]

theorem wrapper_sites {s a : State} {sha calls off code} (entry : Entry s sha calls)
    (checked : checkStraightLine program off code = true) (start : a.pc = site s.pc off)
    (done : (runDecoded code a).status = .Running) (size : off + 4*code.length ≤ 252) :
    ∀ e ∈ decodedEvents code a, InRegions (codeRegions s sha) e.pc := by
  intro e seen
  obtain ⟨j, bound, atSite⟩ := decodedEvents_sites checked start done e seen
  have member : (ownCode s) ∈ codeRegions s sha := by simp [ownCode, codeRegions]
  refine ⟨ownCode s, member, ?_⟩
  rw [atSite]
  exact caller_region_contains_offset _ (entry.codeValid _ member) _ (by
    change off + 4*j < 252
    omega)

theorem wrapper_before_return {s a : State} {sha calls off code} (entry : Entry s sha calls)
    (checked : checkStraightLine program off code = true) (start : a.pc = site s.pc off)
    (done : (runDecoded code a).status = .Running) (size : off + 4*code.length ≤ 252) :
    ∀ e ∈ decodedEvents code a, e.pc ≠ s.readReg64 .lr := by
  intro e seen eq
  exact entry.linkOutside (eq ▸ wrapper_sites entry checked start done size e seen)

def TraceGranted (s : State) (sha : Word) (events : List InstructionObservation) : Prop :=
  ∀ e ∈ events, CallAccess (scope s sha) (observedAccessEvent e)

theorem TraceGranted.append {s : State} {sha : Word} {left right : List InstructionObservation}
    (first : TraceGranted s sha left) (last : TraceGranted s sha right) :
    TraceGranted s sha (left ++ right) := by
  intro e seen
  rcases List.mem_append.mp seen with pre | post
  · exact first e pre
  · exact last e post

structure TraceVerified (s : State) (sha : Word) (events : List InstructionObservation) : Prop where
  access : TraceGranted s sha events
  sites : AccessSites (InRegions (codeRegions s sha)) events

theorem TraceVerified.append {s : State} {sha : Word} {first last : List InstructionObservation}
    (left : TraceVerified s sha first) (right : TraceVerified s sha last) :
    TraceVerified s sha (first ++ last) :=
  ⟨left.access.append right.access, left.sites.append right.sites⟩

theorem wrapper_site {s : State} {sha calls off} (entry : Entry s sha calls) (fit : off < 252) :
    InRegions (codeRegions s sha) (site s.pc off) := by
  have own : ownCode s ∈ codeRegions s sha := by simp [ownCode, codeRegions]
  exact ⟨ownCode s, own, caller_region_contains_offset _ (entry.codeValid _ own) off fit⟩

def DataGranted (s : State) (sha : Word) (a : DataAccess) : Prop :=
  ∀ j < a.bytes, let p := a.address + BitVec.ofNat 64 j
    if a.write then (scope s sha).exclusive p else (scope s sha).protected p

theorem wrapper_fragment_granted {s a : State} {sha calls off code} (entry : Entry s sha calls)
    (checked : checkStraightLine program off code = true) (start : a.pc = site s.pc off)
    (done : (runDecoded code a).status = .Running) (size : off + 4*code.length ≤ 252)
    (data : ∀ e ∈ decodedEvents code a, ∀ x ∈ e.accesses, DataGranted s sha x) :
    ∀ e ∈ decodedEvents code a, CallAccess (scope s sha) (observedAccessEvent e) := by
  intro e seen
  have member : (ownCode s) ∈ codeRegions s sha := by simp [ownCode, codeRegions]
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro p (⟨i, fit, rfl⟩ | ⟨x, accessed, isRead, i, fit, rfl⟩)
    · obtain ⟨j, bound, atSite⟩ := decodedEvents_sites checked start done e seen
      apply Or.inl
      apply shared_code member
      rw [atSite, site, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (entry.codeValid _ member) _ (by
        change off + 4*j + i < 252
        omega)
    · simpa [isRead] using data e seen x accessed i fit
  · rintro p ⟨x, accessed, isWrite, i, fit, rfl⟩
    simpa [isWrite] using data e seen x accessed i fit

theorem decodedEvents_no_data {code : List Instr} {a : State}
    (pure : ∀ op ∈ code, ∀ q, dataAccesses op q = []) :
    ∀ e ∈ decodedEvents code a, e.accesses = [] := by
  induction code generalizing a with
  | nil => simp [decodedEvents]
  | cons op tail ih =>
    intro event seen
    simp only [decodedEvents, List.mem_cons] at seen
    rcases seen with rfl | later
    · exact pure op List.mem_cons_self a
    · exact ih (fun i inside => pure i (List.mem_cons_of_mem _ inside)) event later

theorem wrapper_pure_granted {s a : State} {sha calls off code} (entry : Entry s sha calls)
    (checked : checkStraightLine program off code = true) (start : a.pc = site s.pc off)
    (done : (runDecoded code a).status = .Running) (size : off + 4*code.length ≤ 252)
    (pure : ∀ op ∈ code, ∀ q, dataAccesses op q = []) :
    ∀ e ∈ decodedEvents code a, CallAccess (scope s sha) (observedAccessEvent e) := by
  apply wrapper_fragment_granted entry checked start done size
  intro e seen x access
  rw [decodedEvents_no_data pure e seen] at access
  exact (List.not_mem_nil access).elim

theorem wrapper_fragment_verified {s a : State} {sha calls off code} (entry : Entry s sha calls)
    (checked : checkStraightLine program off code = true) (start : a.pc = site s.pc off)
    (done : (runDecoded code a).status = .Running) (size : off + 4*code.length ≤ 252)
    (data : ∀ e ∈ decodedEvents code a, ∀ x ∈ e.accesses, DataGranted s sha x) :
    TraceVerified s sha (decodedEvents code a) :=
  ⟨wrapper_fragment_granted entry checked start done size data, wrapper_sites entry checked start done size⟩

theorem wrapper_pure_verified {s a : State} {sha calls off code} (entry : Entry s sha calls)
    (checked : checkStraightLine program off code = true) (start : a.pc = site s.pc off)
    (done : (runDecoded code a).status = .Running) (size : off + 4*code.length ≤ 252)
    (pure : ∀ op ∈ code, ∀ q, dataAccesses op q = []) :
    TraceVerified s sha (decodedEvents code a) :=
  ⟨wrapper_pure_granted entry checked start done size pure, wrapper_sites entry checked start done size⟩

end Discv5.ChallengeNew.ARM64
