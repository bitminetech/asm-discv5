import Proofs.Discv5ShellOpenARM64WindowsDeterminism

namespace Discv5.ShellOpen.ARM64.Windows

open Discv5.ShellOpen.Windows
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

def NativeAccess (owner : State) : Call → Prop
  | .startup _ p => WriteWithin owner p 408
  | .setOption _ _ _ p _ _ => ReadWithin owner p 4
  | .ioctl _ _ p _ => ReadWithin owner p 4 ∧ WriteWithin owner p 4
  | .bind _ p len _ => ReadWithin owner p len.toNat
  | .name _ p len _ => WriteWithin owner p 128 ∧ ReadWithin owner len 4 ∧ WriteWithin owner len 4
  | _ => True

def CallTarget : Call → Operation
  | .startup .. => .startup
  | .socket .. => .socket
  | .setOption .. => .setOption
  | .ioctl .. => .ioctl
  | .bind .. => .bind
  | .name .. => .name
  | .lastError => .lastError
  | .close .. => .close
  | .cleanup => .cleanup

def Observation.Within (owner : State) : Observation → Prop
  | .user access | .endpoint access | .sockaddr access => UserAccess owner access
  | .native pc call => pc = api owner (CallTarget call) ∧ owner.mem.canExec pc 4 = true ∧ NativeAccess owner call

theorem observe_pc (i : Instr) (s : State) :
    (Discv5.ShellSockaddr.ARM64.observe i s).pc = s.pc := by
  cases i <;> rfl

theorem ordinary_read_loan {owner s ins a n}
    (loan : UserLoan owner s ins)
    (read : (Discv5.ShellSockaddr.ARM64.observe ins s).read = some (a,n)) :
    ReadLoan owner s a n := by
  cases ins <;> simp only [Discv5.ShellSockaddr.ARM64.observe] at read <;> try contradiction
  all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
  all_goals exact loan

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

private theorem slot_exec {owner s : State} {i instr} (e : Entry ep owner)
    (fetched : Fetches owner.pc s i instr) :
    ExecWithin owner s.pc := by
  refine span_loan (r := code owner) (e.regions _ (by simp [executableRegions])) (by simp [executableRegions]) ?_
  intro j fits
  exact ⟨4 * i.val + j, by have := i.isLt; change 4 * i.val + j < 456; omega, by
    rw [fetched.2.1, pcAt, BitVec.add_assoc, BitVec.ofNat_add, Nat.mul_comm]; rfl⟩

private theorem ordinary_write_loan {owner s ins a n}
    (loan : UserLoan owner s ins)
    (write : (Discv5.ShellSockaddr.ARM64.observe ins s).write = some (a,n)) :
    WriteLoan owner s a n := by
  cases ins <;> simp only [Discv5.ShellSockaddr.ARM64.observe] at write <;> try contradiction
  all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj write)
  all_goals exact loan

private theorem stub_exec {owner s : State} {op i} (e : Entry ep owner)
    (fetched : StubFetch owner.pc s op i) : ExecWithin owner s.pc := by
  refine span_loan (r := stubRegion owner op) (e.regions _ (by simp [stub_member])) (stub_member owner op) ?_
  intro j fits
  exact ⟨i.val * 4 + j, by change i.val * 4 + j < 12; omega, by
    rw [fetched.2.1, stubPC, BitVec.add_assoc, BitVec.ofNat_add]; rfl⟩

private theorem native_access {owner s op} (loan : NativeLoan owner s op) :
    NativeAccess owner (arguments s op) := by
  cases op
  · exact loan.1
  · trivial
  · exact loan.1
  · exact ⟨loan.1.1, loan.2.1⟩
  · exact loan.1
  · exact ⟨loan.1.1, loan.2.1.1, loan.2.2.1⟩
  all_goals trivial

theorem Replay.traceWithin {owner s t : State} {trace effects c old last}
    (e : Entry ep owner)
    (run : Replay owner c s trace effects t old last) :
    TraceWithin owner trace := by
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
  | @sockaddr current after final trace calls effects old last pc _ link _ checked source target child _ ih =>
    intro o member
    rw [List.mem_append] at member
    rcases member with childMember | tail
    · obtain ⟨o, mem, rfl⟩ := List.mem_map.mp childMember
      have g := (ARM64.Windows.discv5_shell_sockaddr.equal.memorySafety current after calls checked child).1 o mem
      exact ⟨span_loan (r := sockaddrCode owner) (e.regions _ (by simp [executableRegions])) (by simp [executableRegions]) (by simpa only [sockaddrCode, ← pc] using g.1),
        fun a n read => source.1.trans_span (g.2.2.1 a n read).1,
        fun a n write => target.1.trans_span (g.2.2.2 a n write).1⟩
    · exact ih o tail
  | @endpoint current after final trace calls effects old last pc _ link _ checked source target child _ ih =>
    intro o member
    rw [List.mem_append] at member
    rcases member with childMember | tail
    · obtain ⟨o, mem, rfl⟩ := List.mem_map.mp childMember
      have g := (ARM64.Windows.discv5_shell_endpoint.equal.memorySafety current after calls checked child).1 o mem
      exact ⟨span_loan (r := endpointCode owner) (e.regions _ (by simp [executableRegions])) (by simp [executableRegions]) (by simpa only [endpointCode, ← pc] using g.1),
        fun a n read => source.1.trans_span (g.2.2.1 a n read).1,
        fun a n write => target.1.trans_span (g.2.2.2 a n write).1⟩
    · exact ih o tail
  | stub op i fetched _ loan _ _ ih =>
    intro o member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨by rw [observe_pc]; exact stub_exec e fetched,
        fun _ _ read => (ordinary_read_loan loan read).1,
        fun _ _ write => (ordinary_write_loan loan write).1⟩
    · exact ih o tail
  | @native current final trace effects old last op _ pc _ _ _ loan _ _ ih =>
    intro o member
    rcases List.mem_cons.mp member with rfl | tail
    · have target : CallTarget (arguments current op) = op := by cases op <;> rfl
      exact ⟨by rw [target, pc], by rw [pc]; exact (e.targets op).2.1, native_access loan⟩
    · exact ih o tail

end Discv5.ShellOpen.ARM64.Windows
