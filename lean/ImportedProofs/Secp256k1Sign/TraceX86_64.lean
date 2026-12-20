import ImportedProofs.Secp256k1Sign.PublicWrapperX86_64

namespace Discv5.IDSign.X86_64

open X86
open Crypto.Baseline (AccessEvent Authority BorrowScope CallAccess DataRace)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte Environment Event ReportedAccess)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Discv5.Copy.X86_64 (Observation continuation)
open Discv5.Hash.X86_64 (allEvents instructionBound)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)
open Crypto.X86_64.Linked (LinkedSchedule)
open Discv5.IDVerify.X86_64 (CopyAccess CopySchedule)
open Discv5.Copy.X86_64 (PublicEq)
set_option maxHeartbeats 4500000
set_option maxRecDepth 29000


abbrev InstructionObservation := Event ⊕ Observation

def InstructionObservation.access : InstructionObservation → AccessEvent
  | .inl (pc, i, data) => ReportedAccess pc i data
  | .inr e =>
    { reads := fun a => (∃ i < e.width, a = e.fetch + BitVec.ofNat 64 i) ∨
        ∃ p n, e.read = some (p, n) ∧ ∃ i < n, a = p + BitVec.ofNat 64 i
      writes := fun a => e.write = some a
      releases := fun _ => False
      changesProtection := fun _ => False }

private theorem copy_access {outer : BorrowScope} {e : Observation} (safe : CopyAccess outer e) :
    CallAccess outer (InstructionObservation.access (.inr e)) := by
  refine ⟨?_, safe.2.2, fun _ => id, fun _ => id⟩
  rintro a (⟨i, hi, rfl⟩ | ⟨p, n, read, i, hi, rfl⟩)
  · exact safe.1 i hi
  · exact safe.2.1 p n read i hi

def linkedTrace (events : List Event) : List InstructionObservation := events.map Sum.inl

def copyTrace (events : List Observation) : List InstructionObservation := events.map Sum.inr

theorem linked_trace_access {outer : BorrowScope} {events : List Event}
    (allowed : ∀ e ∈ events, Discv5.Hash.X86_64.AllowedEvent outer e) :
    ∀ e ∈ linkedTrace events, CallAccess outer (InstructionObservation.access e) := by
  intro e member
  obtain ⟨⟨pc, i, data⟩, ordinary, rfl⟩ := List.mem_map.mp member
  exact allowed (pc, i, data) ordinary

theorem copy_trace_access {outer : BorrowScope} {events : List Observation}
    (allowed : ∀ e ∈ events, CopyAccess outer e) :
    ∀ e ∈ copyTrace events, CallAccess outer (InstructionObservation.access e) := by
  intro e member
  obtain ⟨copy, ordinary, rfl⟩ := List.mem_map.mp member
  exact copy_access (allowed copy ordinary)

theorem linked_schedule_access {Image : Type} {family : Crypto.X86_64.Linked.Family Image}
    {a : Authority} {outer : BorrowScope} {env : Environment outer} {tick : Nat}
    {s t : Cpu} {events : List Event}
    (run : LinkedSchedule family a env tick s events t)
    (rights : ScopedAuthority outer a) :
    ∀ e ∈ events, Discv5.Hash.X86_64.AllowedEvent outer e := by
  induction run with
  | nil => simp
  | step _ _ _ _ allowed _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · exact authorized_event rights (fun p hit => (allowed.1 p hit).2)
        (fun a present p hit => (allowed.2 a present p hit).2)
    · exact ih e later

theorem combined_access {outer : BorrowScope} {l r : List InstructionObservation}
    (lSafe : ∀ e ∈ l, CallAccess outer (InstructionObservation.access e))
    (rSafe : ∀ e ∈ r, CallAccess outer (InstructionObservation.access e)) :
    ∀ e ∈ l ++ r, CallAccess outer (InstructionObservation.access e) :=
  fun e h => (List.mem_append.mp h).elim (lSafe e) (rSafe e)

def CopyObserves {outer : BorrowScope} (env : Environment outer) (base : Val) (layout : LinkLayout)
    (authority : Authority) (part : Piece) (tick next : Nat) (s out : Cpu)
    (trace : List InstructionObservation) : Prop :=
  let ready := execute part.setup s
  let child := part.edge.enter layout base ready
  let setup := part.callTrace layout s
  ∃ mem body,
    Crypto.X86_64.Linked.LinkedSchedule (family base layout) authority env tick s setup {child with mem := mem} ∧
    CopySchedule env child.rip (continuation child) (tick + setup.length) {child with mem := mem} body out ∧
    trace = linkedTrace setup ++ copyTrace body ∧
    next = tick + trace.length ∧ trace.length = setup.length + ready.regs.rdx.toNat + 4 ∧
    (∀ e ∈ trace, CallAccess outer (InstructionObservation.access e))

theorem CopyStage.paired {oa ob : BorrowScope} {ea : Environment oa} {eb : Environment ob}
    {base : Val} {layout : LinkLayout} {la ra : Authority} {part : Piece}
    {atick btick anext bnext : Nat} {s t out next : Cpu}
    (left : CopyStage ea base layout la part atick anext s out)
    (right : CopyStage eb base layout ra part btick bnext t next)
    (lar : ScopedAuthority oa la) (rar : ScopedAuthority ob ra)
    (setupEq : part.callTrace layout s = part.callTrace layout t)
    (same : PublicEq (part.edge.enter layout base (execute part.setup s))
      (part.edge.enter layout base (execute part.setup t))) :
    ∃ trace, CopyObserves ea base layout la part atick anext s out trace ∧
      CopyObserves eb base layout ra part btick bnext t next trace := by
  obtain ⟨m, events, prefixRun, ran, tick, counted, safe, g, serial, entry, done⟩ := left.executed
  obtain ⟨n, other, prefixRun', ran', tick', counted', safe', h, serial', entry', done'⟩ := right.executed
  have equal := (_root_.X86_64.discv5_copy.equal.publicTrace g h _ _ serial serial' events other
    entry entry' same done done').1
  subst other
  have reportA : CopyObserves ea base layout la part atick anext s out
      (linkedTrace (part.callTrace layout s) ++ copyTrace events) := by
    refine ⟨m, events, prefixRun, ran, rfl, ?_, ?_, ?_⟩
    · simpa only [linkedTrace, copyTrace, List.length_append, List.length_map, Nat.add_assoc] using tick
    · simp only [linkedTrace, copyTrace, List.length_append, List.length_map, counted, Nat.add_assoc]
    · exact combined_access (linked_trace_access (linked_schedule_access prefixRun lar)) (copy_trace_access safe)
  have reportB : CopyObserves eb base layout ra part btick bnext t next
      (linkedTrace (part.callTrace layout t) ++ copyTrace events) := by
    refine ⟨n, events, prefixRun', ran', rfl, ?_, ?_, ?_⟩
    · simpa only [linkedTrace, copyTrace, List.length_append, List.length_map, Nat.add_assoc] using tick'
    · simp only [linkedTrace, copyTrace, List.length_append, List.length_map, counted', Nat.add_assoc]
    · exact combined_access (linked_trace_access (linked_schedule_access prefixRun' rar)) (copy_trace_access safe')
  rw [← setupEq] at reportB
  exact ⟨_, reportA, reportB⟩


end Discv5.IDSign.X86_64
