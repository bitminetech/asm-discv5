import ImportedProofs.Discv5ChallengeNew.ARM64.Lookup

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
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

private theorem native_live (code : List Instr) (s : State)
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

end Discv5.ChallengeNew.ARM64
