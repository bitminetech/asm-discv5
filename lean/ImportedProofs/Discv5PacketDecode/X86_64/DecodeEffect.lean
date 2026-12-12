import ImportedProofs.Discv5PacketDecode.X86_64.DecodePlatform

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

def idle (scope : BorrowScope) : Environment scope where
  memory _ s := s.mem
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Schedule.unwritten {base : Val} {edges : CallWords} {a : Authority}
    {scope : BorrowScope} {peer : Environment scope} {tick : Nat} {s out : Cpu}
    {events : List Event} (run : Schedule base edges a peer tick s events out)
    (rights : ScopedAuthority scope a) (x : Val) (unwritable : ¬scope.exclusive x)
    (stable : ∀ i cpu, (peer.memory i cpu).read x = cpu.mem.read x) :
    out.mem.read x = s.mem.read x := by
  induction run with
  | nil => rfl
  | @step tick s t op data events live _ form seen grants _ ih =>
    let m := peer.memory tick s
    have accesses := (Crypto.HMACSHA256.X86_64.localAccesses_overlay s m op).trans seen
    obtain ⟨effect, touches, memory, _⟩ :=
      form.memory_effect {s with mem := m} m data live accesses (fun _ _ => rfl)
    have frame : ¬effect.touches x := by
      intro hit
      obtain ⟨acc, present, writes, atX⟩ := touches x hit
      have writable := (grants.2 acc present x atX).2
      rw [writes, if_pos rfl] at writable
      exact unwritable (rights.write x writable)
    exact ih.trans ((congrArg (fun mem : Mem => mem.read x) memory).trans
      ((effect.frame _ _ frame).trans (stable tick s)))

theorem CopySchedule.Scheduled.unwritten {base stop : Val}
    {scope : BorrowScope} {peer : Environment scope} {tick : Nat} {s out : Cpu}
    {events : List Discv5.Copy.X86_64.Observation} (run : CopySchedule.Scheduled base stop peer tick s events out)
    (x : Val) (unwritable : ¬scope.exclusive x)
    (stable : ∀ i cpu, (peer.memory i cpu).read x = cpu.mem.read x) :
    out.mem.read x = s.mem.read x := by
  induction run with
  | nil => rfl
  | @next tick s out op tail _ _ _ frame granted _ _ ih =>
    exact ih.trans ((frame x (fun hit => unwritable (granted.2.1 x hit))).trans (stable tick s))

theorem LoadBESchedule.Scheduled.unwritten {base : Val} {scope : BorrowScope} {peer : Environment scope}
    {tick : Nat} {s out : Cpu} {events : List Discv5.LoadBE.X86_64.Access}
    (run : LoadBESchedule.Scheduled base peer tick s events out) (x : Val)
    (stable : ∀ i cpu, (peer.memory i cpu).read x = cpu.mem.read x) :
    out.mem.read x = s.mem.read x := by
  induction run with
  | nil => rfl
  | @next tick s out op tail _ _ _ memory _ _ _ ih =>
    exact ih.trans ((congrArg (fun mem : Mem => mem.read x) memory).trans (stable tick s))

theorem NativeSchedule.unwritten {p : Program} {a : Authority} {scope : BorrowScope}
    {peer : Environment scope} {tick : Nat} {s out : Cpu} {events : List NativeEvent}
    (run : NativeSchedule p a peer tick s events out) (rights : ScopedAuthority scope a)
    (x : Val) (unwritable : ¬scope.exclusive x)
    (stable : ∀ i cpu, (peer.memory i cpu).read x = cpu.mem.read x) :
    out.mem.read x = s.mem.read x := by
  induction run with
  | finish => rfl
  | scalar ran _ ih => exact ih.trans (ran.unwritten rights x unwritable stable)
  | copy ran _ ih => exact ih.trans (ran.unwritten x unwritable stable)
  | loadBE ran _ ih => exact ih.trans (ran.unwritten x stable)
  | ctr call inner cpu auth memory event ran granted _ ih =>
    have stays (i state) (y : Val) (eq : y = x) : (inner.memory i state).read y = state.mem.read y := by
      rw [eq, memory]
      exact stable _ _
    exact ih.trans ((ctr_scope_frame ran granted stays x rfl unwritable).trans
      (congrArg (fun state : Cpu => state.mem.read x) cpu))

end Discv5.PacketDecode.X86_64
