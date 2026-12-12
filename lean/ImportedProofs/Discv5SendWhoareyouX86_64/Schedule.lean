import ImportedProofs.Discv5SendWhoareyouX86_64.Retires
import ImportedProofs.Discv5ReseedX86_64.Schedule

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Discv5.Reseed.X86_64 (wrapperAccesses wrapperAccesses_replace wrapper_effect decoded_wrapper WrapperInstruction)

inductive Scheduled (base : Val) (edges : CallWords) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick s) : Scheduled base edges env tick s [] s
  | next {tick : Nat} {s out : Cpu} {op : Instr} {accesses : List DataAccess} {tail : List Event}
      (live : s.ms = none)
      (decoded : fetch base edges {s with mem := env.memory tick s} = some op)
      (observed : wrapperAccesses op {s with mem := env.memory tick s} = some accesses)
      (frame : ∀ p, ¬ObservedByte accesses true p →
        (X86.step op {s with mem := env.memory tick s}).mem.read p = (env.memory tick s).read p)
      (authorized : CallAccess scope (ReportedAccess s.rip op accesses))
      (raceFree : ¬DataRace (ReportedAccess s.rip op accesses) (env.event tick s))
      (later : Scheduled base edges env (tick + 1) (X86.step op {s with mem := env.memory tick s}) tail out) :
      Scheduled base edges env tick s ((s.rip, op, accesses) :: tail) out

theorem fetch_parts {base : Val} {edges : CallWords} {s : Cpu} {op : Instr}
    (found : fetch base edges s = some op) :
    let offset := (s.rip - base).toNat
    offset ∈ offsets ∧ decode (decodedBytes edges offset) offset = some op ∧
      offset + op.len ≤ extent ∧
      ∀ j < op.len, s.mem.read (s.rip + BitVec.ofNat 64 j) =
        (decodedBytes edges offset)[offset + j]!.toBitVec := by
  unfold fetch at found
  obtain ⟨_, live, rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, decoded, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, within, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, bytes, result⟩ := Option.bind_eq_some_iff.mp rest
  obtain rfl := Option.some.inj result
  refine ⟨?_, decoded, ?_, ?_⟩
  · by_contra absent
    simp only [guard, absent, if_false] at live
    cases live
  · by_contra absent
    simp only [guard, absent, if_false] at within
    cases within
  · intro j inside
    apply beq_iff_eq.mp
    apply List.all_eq_true.mp _ j (List.mem_range.mpr inside)
    by_contra absent
    simp only [guard, absent, if_false] at bytes
    cases bytes

theorem fetch_replace {base : Val} {edges : CallWords} {s : Cpu} {op : Instr} {m : Mem}
    (found : fetch base edges s = some op)
    (agrees : ∀ p, DataByte ⟨false, s.rip, op.len⟩ p → m.read p = s.mem.read p) :
    fetch base edges {s with mem := m} = some op := by
  obtain ⟨present, decoded, fits, bytes⟩ := fetch_parts found
  let off := (s.rip - base).toNat
  have live : (List.range op.len).all (fun j =>
      m.read (s.rip + BitVec.ofNat 64 j) == (decodedBytes edges off)[off + j]!.toBitVec) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have inside := List.mem_range.mp hj
    rw [agrees _ ⟨j, inside, rfl⟩, bytes j inside, beq_self_eq_true]
  unfold fetch
  change (do
    guard (off ∈ offsets)
    let instruction ← decode (decodedBytes edges off) off
    guard (off + instruction.len ≤ extent)
    guard ((List.range instruction.len).all (fun j =>
      m.read (s.rip + BitVec.ofNat 64 j) == (decodedBytes edges off)[off + j]!.toBitVec) = true)
    some instruction) = some op
  change off ∈ offsets at present
  change decode (decodedBytes edges off) off = some op at decoded
  change off + op.len ≤ extent at fits
  simp only [present, guard_true, decoded, pure]
  change (do
    guard (off + op.len ≤ extent)
    guard ((List.range op.len).all (fun j =>
      m.read (s.rip + BitVec.ofNat 64 j) == (decodedBytes edges off)[off + j]!.toBitVec) = true)
    some op) = some op
  simp only [fits, live, guard_true, pure]
  rfl

theorem Retires.stable {base : Val} {edges : CallWords} {s out : Cpu} {trace : List Event}
    (run : Retires base edges s trace out) {scope : BorrowScope} (env : Environment scope)
    (owned : ∀ e ∈ trace, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (tick : Nat) (m : Mem) (initial : KeepsBorrowed scope s.mem.read m.read) :
    ∃ mem, Scheduled base edges env tick {s with mem := m} trace {out with mem := mem} ∧
      KeepsBorrowed scope out.mem.read mem.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, initial⟩
  | @next s out op accesses tail live decoded observed later ih =>
    let current := {s with mem := m}
    let incoming := env.memory tick current
    have cells : KeepsBorrowed scope s.mem.read incoming.read :=
      initial.trans (env.keeps tick current)
    have access := owned _ List.mem_cons_self
    have fetched := fetch_replace decoded (fun p h => cells p (access.1 p (Or.inl h)))
    have supported : WrapperInstruction op := decoded_wrapper (fetch_parts decoded).2.1
    obtain ⟨effect, modifies, changed, replay⟩ := wrapper_effect supported live observed
      (fun p h => cells p (access.1 p (Or.inr h)))
    have nextMem : KeepsBorrowed scope (X86.step op s).mem.read (effect.apply incoming).read := by
      rw [changed]
      exact MemoryEffect.keeps cells
    obtain ⟨finalMem, scheduled, finalCells⟩ :=
      ih (fun e h => owned e (List.mem_cons_of_mem _ h)) (tick + 1) _ nextMem
    refine ⟨finalMem, .next live fetched ?_ ?_ access ?_ ?_, finalCells⟩
    · exact (wrapperAccesses_replace op s incoming).trans observed
    · intro p untouched
      rw [replay]
      exact effect.frame incoming p (fun h => untouched (modifies p h))
    · exact borrow_accesses_race_free scope _ _ access (env.permitted tick current)
    · rw [replay]
      exact scheduled

end Discv5.SendWhoareyou.X86_64
