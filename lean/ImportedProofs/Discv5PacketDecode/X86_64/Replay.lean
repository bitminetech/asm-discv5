import ImportedProofs.Discv5PacketDecode.X86_64.Fetch
import ImportedProofs.Discv5PacketDecode.X86_64.ScalarEffects
import Proofs.HMACSHA256.X86Scheduling

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ObservedByte ReadsAgree ReportedAccess platformState)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event localAccesses)

inductive Replay (base : Val) (edges : CallWords) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Replay base edges authority s [] s
  | step {s t : Cpu} {i : Instr} {data : List DataAccess} {events : List Event}
      (live : s.ms = none) (fetched : fetch base edges s = some i) (form : DecoderForm i)
      (seen : localAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (later : Replay base edges authority (X86.step i s) events t) :
    Replay base edges authority s ((s.rip, i, data) :: events) t

theorem Replay.append {base : Val} {edges : CallWords} {authority : Authority}
    {s t out : Cpu} {first second : List Event} (head : Replay base edges authority s first t)
    (tail : Replay base edges authority t second out) :
    Replay base edges authority s (first ++ second) out := by
  induction head with
  | nil => exact tail
  | step live fetch form seen grants _ ih => exact .step live fetch form seen grants (ih tail)

theorem Replay.platform {base : Val} {edges : CallWords} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : Replay base edges authority s events t) :
    platformState t = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (form.platform _ live)

theorem Replay.unwritten {base : Val} {edges : CallWords} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : Replay base edges authority s events t)
    (location : Val) (unwritable : ¬authority.writable location) : t.mem.read location = s.mem.read location := by
  induction run with
  | nil => rfl
  | step live _ form seen grants _ ih =>
    obtain ⟨effect, touches, mem, _⟩ :=
      form.memory_effect _ _ _ live seen (fun _ _ => rfl)
    have unchanged : ¬effect.touches location := by
      intro hit
      obtain ⟨a, present, writes, atLocation⟩ := touches location hit
      exact unwritable (by simpa only [writes, if_true] using (grants.2 a present location atLocation).2)
    exact ih.trans (by rw [mem]; exact effect.frame _ _ unchanged)

inductive Schedule (base : Val) (edges : CallWords) (authority : Authority)
    {scope : BorrowScope} (peer : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : Schedule base edges authority peer tick s [] s
  | step {tick : Nat} {s t : Cpu} {i : Instr} {data : List DataAccess} {events : List Event}
      (live : s.ms = none)
      (fetched : fetch base edges {s with mem := peer.memory tick s} = some i)
      (form : DecoderForm i) (seen : localAccesses s i = some data)
      (grants : PermittedAccesses authority s i data)
      (later : Schedule base edges authority peer (tick + 1)
        (X86.step i {s with mem := peer.memory tick s}) events t) :
    Schedule base edges authority peer tick s ((s.rip, i, data) :: events) t

theorem Replay.scheduled {base : Val} {edges : CallWords} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : Replay base edges authority s events t)
    {scope : BorrowScope} (peer : Environment scope) (rights : ScopedAuthority scope authority)
    (code : ∀ j < extent, scope.protected (base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ output, Schedule base edges authority peer tick {s with mem := m} events {t with mem := output} ∧
      KeepsBorrowed scope t.mem.read output.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i data events live fetched form seen grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := peer.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (peer.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a mem p h => (grants.2 a mem p h).2)
    have agree : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, next⟩ := form.memory_effect s incoming data live seen agree
    have kept : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨output, execution, preserved⟩ := ih (tick + 1) (effect.apply incoming) kept
    have atSite := (fetch_agrees code before).trans fetched
    have observed : localAccesses current i = some data := by
      rw [Crypto.HMACSHA256.X86_64.localAccesses_overlay, seen]
    refine ⟨output, .step live atSite form observed grants ?_, preserved⟩
    change Schedule base edges authority peer (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := output}
    rw [next]
    exact execution


theorem Schedule.shared_frame {base : Val} {edges : CallWords} {authority : Authority}
    {scope : BorrowScope} {peer : Environment scope} {tick : Nat} {s t : Cpu} {events : List Event}
    (run : Schedule base edges authority peer tick s events t)
    (rights : ScopedAuthority scope authority)
    (apart : ∀ x, scope.shared x → ¬scope.exclusive x) :
    ∀ x, scope.shared x → t.mem.read x = s.mem.read x := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @step tick s t i data events live _ form seen grants _ ih =>
    intro x owns
    let m := peer.memory tick s
    have accesses := (Crypto.HMACSHA256.X86_64.localAccesses_overlay s m i).trans seen
    obtain ⟨effect, touches, memory, _⟩ :=
      form.memory_effect {s with mem := m} m data live accesses (fun _ _ => rfl)
    have frame : ¬effect.touches x := by
      intro hit
      obtain ⟨acc, present, writes, atX⟩ := touches x hit
      have writable := (grants.2 acc present x atX).2
      rw [writes, if_pos rfl] at writable
      exact apart x owns (rights.write x writable)
    exact (ih x owns).trans ((congrArg (fun mem : Mem => mem.read x) memory).trans
      ((effect.frame _ _ frame).trans (peer.keeps tick s x (.inl owns))))

end Discv5.PacketDecode.X86_64
