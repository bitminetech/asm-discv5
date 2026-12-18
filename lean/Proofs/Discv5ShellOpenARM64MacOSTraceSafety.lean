import Proofs.Discv5ShellOpenARM64MacOSDeterminism

namespace Discv5.ShellOpen.ARM64.MacOS

open Discv5.ShellOpen.MacOS
open Arm64 Discv5.Baseline

variable [host : Host]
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
  | .setOption _ _ _ p _ _ => ReadWithin owner p 4
  | .bind _ p len _ => ReadWithin owner p len.toNat
  | .name _ p len _ => WriteWithin owner p 128 ∧ ReadWithin owner len 4 ∧ WriteWithin owner len 4
  | _ => True

def Observation.Within (owner : State) : Observation → Prop
  | .user access | .endpoint access | .sockaddr access => UserAccess owner access
  | .native pc tls call => pc = host.exportPC (Call.operation call) ∧ owner.mem.canExec pc 4 = true ∧
      tls = host.tls ∧ WriteWithin owner tls 4 ∧ NativeAccess owner call
  | .resolve pc sp slot cookie index => pc = host.resolver ∧ owner.mem.canExec pc 4 = true ∧
      sp = localBase owner - 16 ∧ ReadWithin owner sp 16 ∧ WriteWithin owner slot 8 ∧
      cookie = key owner.pc ∧ ∃ op, slot = pointer owner.pc op ∧ index = (route .pinned op).index

omit host in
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

omit host in
private theorem span_loan {regions : List Region} {r : Region} {p : Address} {n}
    (valid : r.Valid) (member : r ∈ regions) (span : Span r.base r.size p n) :
    InLoan regions p n := by
  intro i fits
  obtain ⟨j, bounded, addr⟩ := span i fits
  rw [addr]
  exact ⟨r, member, Discv5.Bucket.ARM64.offset_in valid bounded⟩

omit host in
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
  exact ⟨4 * i.val + j, by have := i.isLt; change 4 * i.val + j < 320; omega, by
    rw [fetched.2.1, pcAt, BitVec.add_assoc, BitVec.ofNat_add, Nat.mul_comm]; rfl⟩

private theorem ordinary_write_loan {owner s ins a n}
    (loan : UserLoan owner s ins)
    (write : (Discv5.ShellSockaddr.ARM64.observe ins s).write = some (a,n)) :
    WriteLoan owner s a n := by
  cases ins <;> simp only [Discv5.ShellSockaddr.ARM64.observe] at write <;> try contradiction
  all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj write)
  all_goals exact loan

private theorem caller_scope {owner : State} {a n} (p : InLoan (callerWrites owner) a n) :
    WriteWithin owner a n := by
  intro i hi
  obtain ⟨r,m,h⟩ := p i hi
  exact ⟨r,List.mem_append_left _ m,h⟩

private theorem system_scope {owner : State} {a n} (p : InLoan (systemWrites owner) a n) :
    WriteWithin owner a n := by
  intro i hi
  obtain ⟨r,m,h⟩ := p i hi
  exact ⟨r,List.mem_append_right _ m,h⟩

private theorem native_access {owner s op} (loan : NativeLoan owner s op) :
    NativeAccess owner (arguments s op) := by
  cases op
  · trivial
  · trivial
  · exact loan.1
  · exact loan.1
  · exact ⟨caller_scope loan.1.1, loan.2.1.1, caller_scope loan.2.2.1⟩
  · trivial

theorem LoaderRun.traceWithin {owner s t n trace} (run : LoaderRun owner n s trace t) :
    TraceWithin owner trace := by
  induction run with
  | done => simp [TraceWithin]
  | next instr _ _ code _ shape loan _ _ ih =>
    intro o member
    rcases List.mem_cons.mp member with rfl | tail
    · refine ⟨?_, ?_, ?_⟩
      · cases shape <;> exact code
      · intro a n seen
        cases shape <;> simp only [loaderAccess, Discv5.ShellSockaddr.ARM64.observe] at seen <;> try contradiction
        all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
        all_goals exact loan.1
      · intro a n seen
        cases shape <;> simp only [loaderAccess, Discv5.ShellSockaddr.ARM64.observe] at seen <;> try contradiction
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
        exact system_scope loan.1
    · exact ih o tail

theorem Dispatch.traceWithin {owner s t c op trace} (e : Entry ep owner)
    (run : Dispatch owner c op s trace t) : TraceWithin owner trace := by
  cases run with
  | bound _ steps => exact steps.traceWithin
  | lazy _ steps entry =>
    intro o member
    rcases List.mem_append.mp member with prev | last
    · exact steps.traceWithin o prev
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨entry.target, (e.targets _ (.inl entry.target)).2.1, entry.stack, entry.read.1,
        system_scope entry.write.1, rfl, op, rfl, rfl⟩

theorem Replay.traceWithin {owner s t : State} {trace effects c}
    (e : Entry ep owner)
    (run : Replay owner c s trace effects t) :
    TraceWithin owner trace := by
  induction run with
  | done => simp [TraceWithin]
  | ordinary i ins fetched _ _ loan _ _ ih =>
    intro o member
    simp only [List.mem_cons] at member
    rcases member with rfl | tail
    · exact ⟨by rw [observe_pc]; exact slot_exec e fetched,
        fun _ _ read => (ordinary_read_loan loan read).1,
        fun _ _ write => caller_scope (ordinary_write_loan loan write).1⟩
    · exact ih o tail
  | @sockaddr current after final trace calls effects pc _ link _ checked source target child _ ih =>
    intro o member
    rw [List.mem_append] at member
    rcases member with childMember | tail
    · obtain ⟨o, mem, rfl⟩ := List.mem_map.mp childMember
      have g := (ARM64.MacOS.discv5_shell_sockaddr.equal.memorySafety current after calls checked child).1 o mem
      exact ⟨span_loan (r := sockaddrCode owner) (e.regions _ (by simp [executableRegions])) (by simp [executableRegions]) (by simpa only [sockaddrCode, ← pc] using g.1),
        fun a n read => source.1.trans_span (g.2.2.1 a n read).1,
        fun a n write => caller_scope (target.1.trans_span (g.2.2.2 a n write).1)⟩
    · exact ih o tail
  | @endpoint current after final trace calls effects pc _ link _ checked source target child _ ih =>
    intro o member
    rw [List.mem_append] at member
    rcases member with childMember | tail
    · obtain ⟨o, mem, rfl⟩ := List.mem_map.mp childMember
      have g := (ARM64.MacOS.discv5_shell_endpoint.equal.memorySafety current after calls checked child).1 o mem
      exact ⟨span_loan (r := endpointCode owner) (e.regions _ (by simp [executableRegions])) (by simp [executableRegions]) (by simpa only [endpointCode, ← pc] using g.1),
        fun a n read => source.1.trans_span (g.2.2.1 a n read).1,
        fun a n write => caller_scope (target.1.trans_span (g.2.2.2 a n write).1)⟩
    · exact ih o tail
  | native op _ _ route entry _ ih =>
    intro o member
    rcases List.mem_append.mp member with prior | later
    · exact route.traceWithin e o prior
    rcases List.mem_cons.mp later with rfl | tail
    · exact ⟨by rw [args_op, entry.target], (e.targets _ (.inr ⟨op, entry.target⟩)).2.1,
        rfl, system_scope entry.errno.1, native_access entry.loan⟩
    · exact ih o tail

end Discv5.ShellOpen.ARM64.MacOS
