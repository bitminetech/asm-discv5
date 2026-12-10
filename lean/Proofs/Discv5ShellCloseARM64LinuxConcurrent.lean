import Proofs.Discv5ShellCloseARM64LinuxRun

namespace Discv5.ShellClose.ARM64.Linux

open Arm64 Discv5.Baseline Discv5.ShellClose.Linux
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Bucket.ARM64 (write64_bytes wordBytes)
open Discv5.ENREndpoint.ARM64 (read32_same read64_same canRead_same)
open Discv5.StoreBE.ARM64 (writeBytes_commute_patch write8_perm)

theorem Prefix.finish {base stop : Address} {c : Completion} {s m t : State}
    {xs ys : List Observation} (initialRun : Prefix base stop c s xs m)
    (suffix : Returned base stop c m ys t) : Returned base stop c s (xs ++ ys) t := by
  induction initialRun with
  | empty => exact suffix
  | next live inside fetched _ ih => exact .next live inside fetched (ih suffix)

private theorem cells_patch (s : State) (a p : Address) (b : BitVec 8) (width : Nat)
    (apart : ∀ i < width, p + BitVec.ofNat 64 i ≠ a) :
    ∀ i < width, (patch s a b).mem.cells (p + BitVec.ofNat 64 i) = s.mem.cells (p + BitVec.ofNat 64 i) := by
  intro i fit
  simp [patch, State.setMem, Memory.write8, apart i fit]

private theorem perm_patch (s : State) (a p : Address) (b : BitVec 8)
    (permission : Option Perm → Bool) (width : Nat) :
    (patch s a b).mem.allPerm permission p width = s.mem.allPerm permission p width := by
  induction width generalizing p with
  | zero => rfl
  | succ n ih =>
    change ((s.mem.write8 a b).allPerm permission p (n + 1)) = _
    simp only [Memory.allPerm, write8_perm, ← ih]
    rfl

private theorem fetch_patch (base : Address) (c : Completion) (s : State) (a : Address) (b : BitVec 8)
    (apart : ∀ i < 4, s.pc + BitVec.ofNat 64 i ≠ a) :
    (program base c).fetchMem (patch s a b).mem (patch s a b).pc =
      (program base c).fetchMem s.mem s.pc := by
  have code := read32_same s.pc (cells_patch s a s.pc b 4 apart)
  change (program base c).fetchMem (patch s a b).mem s.pc = _
  simp only [Program.fetchMem, Memory.canExec, perm_patch, code]
  rfl

private theorem observe_patch (i : Instr) (s : State) (a : Address) (b : BitVec 8) :
    observe i (patch s a b) = observe i s := by
  unfold observe
  split <;> rfl

private theorem eval_patch (base : Address) (c : Completion) (s : State) (a : Address) (b : BitVec 8)
    (ins : Instr) (member : ins ∈ instructions)
    (safeRead : ∀ p n, (observe ins s).read = some (p, n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ a)
    (safeWrite : ∀ p n, (observe ins s).write = some (p, n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ a) :
    (program base c).evalInst ins (patch s a b) = patch ((program base c).evalInst ins s) a b := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · let p := s.readReg64 (.gpr 9) + 0#64
    have same := cells_patch s a p b 8 (safeRead p 8 rfl)
    have value := read64_same p same
    have permission := canRead_same p 8 same
    change (if !(patch s a b).mem.canRead p 8 then _ else _) =
      patch (if !s.mem.canRead p 8 then _ else _) a b
    rw [permission]
    split
    · rfl
    · change ((patch s a b).writeReg64 .x0 ((patch s a b).mem.read64 p)).advancePC =
        patch ((s.writeReg64 .x0 (s.mem.read64 p)).advancePC) a b
      rw [value]
      rfl
  · rfl
  · change (if s.pstate.z then _ else _) = patch (if s.pstate.z then _ else _) a b
    split <;> rfl
  · rfl
  · let p := s.readReg64 (.gpr 9) + 0#64
    let v := s.readReg64 (.gpr 10)
    have permission := perm_patch s a p b (fun f => f.w && !f.x) 8
    have memory : (s.mem.write8 a b).write64 p v = (s.mem.write64 p v).write8 a b := by
      rw [write64_bytes, write64_bytes]
      exact writeBytes_commute_patch s.mem p a (wordBytes v) b (fun i fit => (safeWrite p 8 rfl i fit).symm)
    change (if !(patch s a b).mem.canWrite p 8 then _ else _) =
      patch (if !s.mem.canWrite p 8 then _ else _) a b
    simp only [Memory.canWrite, permission]
    split
    · rfl
    · change (s.setMem ((s.mem.write8 a b).write64 p v)).advancePC =
        (s.setMem ((s.mem.write64 p v).write8 a b)).advancePC
      rw [memory]
  · rfl
  · have svc (u : State) : evalSvc (closeBoundary c) u = closeBoundary c u := by
      have keep (m : Memory) :
          (⟨fun i => if (m.perm i).frozen then m.cells i else m.cells i⟩ : Memory) = m := by
        cases m
        congr
        funext i
        simp
      unfold evalSvc closeBoundary
      split
      · let next := (u.writeReg64 .x0 c.status).advancePC
        let memory : Memory := ⟨fun i => if (u.mem.perm i).frozen then u.mem.cells i else u.mem.cells i⟩
        change ({next with mem := memory, tpidrEl0 := u.tpidrEl0, symtab := u.symtab}) = next
        rw [show memory = u.mem from keep _]
        rfl
      · let next := u.setStatus (.Exception "invalid close boundary")
        let memory : Memory := ⟨fun i => if (u.mem.perm i).frozen then u.mem.cells i else u.mem.cells i⟩
        change ({next with mem := memory, tpidrEl0 := u.tpidrEl0, symtab := u.symtab}) = next
        rw [show memory = u.mem from keep _]
        rfl
    change evalSvc (closeBoundary c) (patch s a b) = patch (evalSvc (closeBoundary c) s) a b
    rw [svc, svc]
    unfold closeBoundary
    change (if s.readReg64 (.gpr 8) = 57#64 then _ else _) =
      patch (if s.readReg64 (.gpr 8) = 57#64 then _ else _) a b
    split <;> rfl
  · rfl
  · rfl

private theorem observation_pc (ins : Instr) (s : State) : (observe ins s).pc = s.pc := by
  unfold observe
  split <;> rfl

private theorem observation_instruction (ins : Instr) (s : State) : (observe ins s).instruction = ins := by
  unfold observe
  split <;> rfl

private theorem peer_step {owned : Option Socket} {table : DescriptorTable} {initial s : State}
    {a : Address} (b : BitVec 8) (peer : PeerByte initial a) (c : Completion) (ins : Instr)
    (member : ins ∈ instructions) (grant : Granted initial owned table (observe ins s))
    (fetched : (program initial.pc c).fetchMem s.mem s.pc = some ins) :
    (program initial.pc c).fetchMem (patch s a b).mem (patch s a b).pc = some ins ∧
    (program initial.pc c).evalInst ins (patch s a b) = patch ((program initial.pc c).evalInst ins s) a b := by
  refine ⟨(fetch_patch _ _ _ _ _ ?_).trans fetched, eval_patch _ _ _ _ _ _ member ?_ ?_⟩
  · intro i fit eq
    have inside := grant.1 i fit
    rw [observation_pc] at inside
    exact peer.1 (eq ▸ inside)
  · intro p n reading i fit eq
    have within := (grant.2.2.1 p n reading).1 i fit
    obtain ⟨offset, bound, position⟩ := within
    exact peer.2.1 ⟨offset, by omega, eq.symm.trans position⟩
  · intro p n writing i fit eq
    have within := (grant.2.2.2.1 p n writing).1 i fit
    obtain ⟨offset, bound, position⟩ := within
    exact peer.2.1 ⟨offset, by omega, eq.symm.trans position⟩

theorem Prefix.commute {owned : Option Socket} {table : DescriptorTable} {initial s t : State}
    {a : Address} {c : Completion} {events : List Observation}
    (run : Prefix initial.pc (continuation initial) c s events t)
    (peer : PeerByte initial a) (b : BitVec 8)
    (allowed : ∀ e ∈ events, e.instruction ∈ instructions ∧ Granted initial owned table e) :
    Prefix initial.pc (continuation initial) c (patch s a b) events (patch t a b) := by
  induction run with
  | empty => exact .empty _
  | @next s t ins tail live inside fetched step ih =>
    obtain ⟨member, grant⟩ := allowed _ List.mem_cons_self
    rw [observation_instruction] at member
    obtain ⟨fetch, effect⟩ := peer_step b peer c ins member grant fetched
    rw [← observe_patch ins s a b]
    exact .next live inside fetch (effect ▸ ih (fun e h => allowed e (List.mem_cons_of_mem _ h)))

theorem Returned.commute {owned : Option Socket} {table : DescriptorTable} {initial s t : State}
    {a : Address} {c : Completion} {events : List Observation}
    (run : Returned initial.pc (continuation initial) c s events t)
    (peer : PeerByte initial a) (b : BitVec 8)
    (allowed : ∀ e ∈ events, e.instruction ∈ instructions ∧ Granted initial owned table e) :
    Returned initial.pc (continuation initial) c (patch s a b) events (patch t a b) := by
  induction run with
  | done here => exact .done here
  | @next s t ins tail live inside fetched step ih =>
    obtain ⟨member, grant⟩ := allowed _ List.mem_cons_self
    rw [observation_instruction] at member
    obtain ⟨fetch, effect⟩ := peer_step b peer c ins member grant fetched
    rw [← observe_patch ins s a b]
    exact .next live inside fetch (effect ▸ ih (fun e h => allowed e (List.mem_cons_of_mem _ h)))

end Discv5.ShellClose.ARM64.Linux
