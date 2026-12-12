import ImportedProofs.Discv5PacketDecode.X86_64.DecodeCall

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)

def NativeEvent.accesses (p : Program) : NativeEvent → AccessEvent
  | .scalar e | .ctr e => ReportedAccess e.1 e.2.1 e.2.2
  | .copy e => CopySchedule.Accesses e
  | .loadBE e => LoadBESchedule.Accesses p.loadBE e

theorem Schedule.authorized {base : Val} {edges : CallWords} {a : Authority}
    {scope : BorrowScope} {peer : Environment scope} {tick : Nat} {s out : Cpu}
    {events : List Event} (run : Schedule base edges a peer tick s events out)
    (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ _ granted _ ih =>
    intro e h
    rcases List.mem_cons.mp h with eq | rest
    · subst e
      exact authorized_event rights (fun p hit => (granted.1 p hit).2)
        (fun q member p hit => (granted.2 q member p hit).2)
    · exact ih e rest

theorem CopySchedule.Scheduled.authorized {base stop : Val}
    {scope : BorrowScope} {peer : Environment scope} {tick : Nat} {s out : Cpu}
    {events : List Discv5.Copy.X86_64.Observation} (run : CopySchedule.Scheduled base stop peer tick s events out) :
    ∀ e ∈ events, CallAccess scope (CopySchedule.Accesses e) := by
  induction run with
  | nil => simp
  | next _ _ _ _ rights _ _ ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | rest
    · exact rights
    · exact ih _ rest

theorem LoadBESchedule.Scheduled.authorized {base : Val}
    {scope : BorrowScope} {peer : Environment scope} {tick : Nat} {s out : Cpu}
    {events : List Discv5.LoadBE.X86_64.Access} (run : LoadBESchedule.Scheduled base peer tick s events out) :
    ∀ e ∈ events, CallAccess scope (LoadBESchedule.Accesses base e) := by
  induction run with
  | nil => simp
  | next _ _ _ _ rights _ _ ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | rest
    · exact rights
    · exact ih _ rest

theorem NativeSchedule.authorized {p : Program} {a : Authority} {scope : BorrowScope}
    {peer : Environment scope} {tick : Nat} {s out : Cpu} {events : List NativeEvent}
    (run : NativeSchedule p a peer tick s events out) (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, CallAccess scope (e.accesses p) := by
  induction run with
  | finish => simp
  | scalar ran _ ih | copy ran _ ih | loadBE ran _ ih =>
    intro e h
    rcases List.mem_append.mp h with current | later
    · obtain ⟨event, present, rfl⟩ := List.mem_map.mp current
      first
      | exact ran.authorized rights event present
      | exact ran.authorized event present
    · exact ih e later
  | ctr _ _ _ _ _ _ _ granted _ ih =>
    intro e h
    rcases List.mem_append.mp h with current | later
    · obtain ⟨event, present, rfl⟩ := List.mem_map.mp current
      exact granted event present
    · exact ih e later

theorem NativeSchedule.race_free {p : Program} {a : Authority} {scope : BorrowScope}
    {peer : Environment scope} {tick : Nat} {s out : Cpu} {events : List NativeEvent}
    (run : NativeSchedule p a peer tick s events out) (rights : ScopedAuthority scope a) :
    ∀ e ∈ events, ∀ i cpu, ¬DataRace (e.accesses p) (peer.event i cpu) :=
  fun e present i cpu => borrow_accesses_race_free scope _ _ (run.authorized rights e present) (peer.permitted i cpu)

theorem NativeEvent.no_release_or_protection_change (p : Program) (e : NativeEvent) :
    (∀ x, ¬(e.accesses p).releases x) ∧ (∀ x, ¬(e.accesses p).changesProtection x) := by
  cases e <;> exact ⟨fun _ => id, fun _ => id⟩

end Discv5.PacketDecode.X86_64
