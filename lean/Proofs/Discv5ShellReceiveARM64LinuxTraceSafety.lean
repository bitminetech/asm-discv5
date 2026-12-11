import Proofs.Discv5ShellReceiveARM64LinuxPublicReplay

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Span)

def ReadWithin (owner : State) (a : Address) (n : Nat) : Prop :=
  InLoan (readableRegions owner) a n

def WriteWithin (owner : State) (a : Address) (n : Nat) : Prop :=
  InLoan (writableRegions owner) a n

def ExecWithin (owner : State) (a : Address) : Prop :=
  InLoan (executableRegions owner) a 4

def UserAccess (owner : State) (access : Discv5.ShellSockaddr.ARM64.Observation) : Prop :=
  ExecWithin owner access.pc ∧
    (∀ a n, access.read = some (a,n) → ReadWithin owner a n) ∧
    (∀ a n, access.write = some (a,n) → WriteWithin owner a n)

def ClockAccess (owner : State) (access : Discv5.ShellNow.ARM64.Linux.Observation) : Prop :=
  ExecWithin owner access.pc ∧
    (∀ a n, access.read = some (a,n) → ReadWithin owner a n) ∧
    (∀ call, access.call = some call → call.number = 113#64 ∧ call.id = 1#64 ∧
      WriteWithin owner call.timespec 16)

def PollAccess (owner : State) (pc : Address) (call : PollCall) : Prop :=
  ExecWithin owner pc ∧ call.number = 73#64 ∧
    ReadWithin owner call.fds 6 ∧ WriteWithin owner (call.fds + 6) 2 ∧
    (call.timeout ≠ 0 → ReadWithin owner call.timeout 16 ∧ WriteWithin owner call.timeout 16)

def ReceiveAccess (owner : State) (pc : Address) (call : ReceiveCall) : Prop :=
  ExecWithin owner pc ∧ call.number = 207#64 ∧
    WriteWithin owner call.buffer packetCapacity ∧ WriteWithin owner call.sender senderCapacity ∧
    ReadWithin owner call.lengthWord 4 ∧ WriteWithin owner call.lengthWord 4

def Observation.Within (owner : State) : Observation → Prop
  | .user access _ | .endpoint access => UserAccess owner access
  | .clock access => ClockAccess owner access
  | .poll pc call => PollAccess owner pc call
  | .receive pc call => ReceiveAccess owner pc call

def TraceWithin (owner : State) (trace : List Observation) : Prop :=
  ∀ o ∈ trace, o.Within owner

private theorem span_loan {regions : List Region} {r : Region} {p : Address} {n}
    (valid : r.Valid) (member : r ∈ regions) (span : Span r.base r.size p n) :
    InLoan regions p n := by
  intro i fits
  obtain ⟨j, bounded, addr⟩ := span i fits
  rw [addr]
  exact ⟨r, member, Discv5.Bucket.ARM64.offset_in valid bounded⟩

private theorem InLoan.trans_span {regions : List Region} {base p : Address} {size n}
    (scope : InLoan regions base size) (inner : Span base size p n) : InLoan regions p n := by
  intro i fits
  obtain ⟨j, inBase, eq⟩ := inner i fits
  rw [eq]
  exact scope j inBase

private theorem slot_exec {owner s : State} {i instr} (e : Entry table socket deadline owner)
    (fetched : Fetches owner.pc s i instr) :
    ExecWithin owner s.pc := by
  refine span_loan (r := code owner) (e.regions _ (by simp [executableRegions])) (by simp [executableRegions]) ?_
  intro j fits
  exact ⟨4 * i.val + j, by have := i.isLt; change 4 * i.val + j < 352; omega, by
    rw [fetched.2.1, pcAt, BitVec.add_assoc, BitVec.ofNat_add, Nat.mul_comm]; rfl⟩

private theorem ordinary_write_loan {owner s ins a n}
    (loan : UserLoan owner s ins)
    (write : (Discv5.ShellSockaddr.ARM64.observe ins s).write = some (a,n)) :
    WriteLoan owner s a n := by
  cases ins <;> simp only [Discv5.ShellSockaddr.ARM64.observe] at write <;> try contradiction
  all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj write)
  all_goals exact loan

theorem Replay.traceWithin {owner s t : State} {trace effects}
    (e : Entry table socket deadline owner)
    (run : Replay owner s trace effects t) : TraceWithin owner trace := by
  induction run with
  | done => simp [TraceWithin]
  | ordinary i ins fetched _ _ loan _ _ ih =>
    intro o member
    simp only [List.mem_cons] at member
    rcases member with rfl | tail
    · exact ⟨by rw [observe_pc]; exact slot_exec e fetched,
        fun _ _ read => (ordinary_read_loan loan read).1,
        fun _ _ write => (ordinary_write_loan loan write).1⟩
    · exact ih o tail
  | @clock current after final trace calls effects c pc _ _ stack checked child _ ih =>
    intro o member
    rw [List.mem_append] at member
    rcases member with childMember | tail
    · obtain ⟨o, mem, rfl⟩ := List.mem_map.mp childMember
      have g := (ARM64.Linux.discv5_shell_now.equal.memorySafety c current after calls checked child).1 o mem
      have buffer : Discv5.ShellNow.ARM64.Linux.buffer current = (frame owner).base := by
        unfold Discv5.ShellNow.ARM64.Linux.buffer frame
        rw [stack]
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      have buf : Span (frame owner).base 240 (Discv5.ShellNow.ARM64.Linux.buffer current) 16 := by
        rw [buffer]
        intro i hi
        exact ⟨i, by omega, rfl⟩
      refine ⟨span_loan (r := clockCode owner) (e.regions _ (by simp [executableRegions])) (by simp [executableRegions]) (by simpa only [clockCode, ← pc] using g.1), ?_, ?_⟩
      · intro a n read
        exact (span_loan (r := frame owner) (e.regions _ (by simp [readableRegions])) (by simp [readableRegions]) buf).trans_span (g.2.2.1 a n read).1
      · intro call matched
        obtain ⟨nr, id, whereAt, _, _⟩ := g.2.2.2 call matched
        exact ⟨nr, id, whereAt ▸ span_loan (r := frame owner) (e.regions _ (by simp [readableRegions])) (by simp [writableRegions]) buf⟩
    · exact ih o tail
  | @endpoint current after final trace calls effects pc _ link _ checked source target child _ ih =>
    intro o member
    rw [List.mem_append] at member
    rcases member with childMember | tail
    · obtain ⟨o, mem, rfl⟩ := List.mem_map.mp childMember
      rw [← pc, ← link] at child
      have g := (ARM64.Linux.discv5_shell_endpoint.equal.memorySafety current after calls checked child).1 o mem
      exact ⟨span_loan (r := endpointCode owner) (e.regions _ (by simp [executableRegions])) (by simp [executableRegions]) (by simpa only [endpointCode, ← pc] using g.1),
        fun a n read => source.1.trans_span (g.2.2.1 a n read).1,
        fun a n write => target.1.trans_span (g.2.2.2 a n write).1⟩
    · exact ih o tail
  | poll _ fetched _ number loan _ ih =>
    intro o member
    simp only [List.mem_cons] at member
    rcases member with rfl | tail
    · exact ⟨slot_exec e fetched, number, loan.1.1, loan.2.1.1,
        fun armed => ⟨(loan.2.2 armed).1.1, (loan.2.2 armed).2.1⟩⟩
    · exact ih o tail
  | receive _ fetched _ number loan _ ih =>
    intro o member
    simp only [List.mem_cons] at member
    rcases member with rfl | tail
    · exact ⟨slot_exec e fetched, number, loan.1.1, loan.2.1.1, loan.2.2.1.1, loan.2.2.2.1.1⟩
    · exact ih o tail

end Discv5.ShellReceive.ARM64.Linux
