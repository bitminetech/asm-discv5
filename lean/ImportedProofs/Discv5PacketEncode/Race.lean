import ImportedProofs.Discv5PacketEncode.Borrow
import ImportedProofs.Discv5PacketEncode.Touch

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address AccessEvent BorrowScope CallAccess DataRace EnvironmentAccess
  borrow_accesses_race_free)

variable {l : Layout} {f : Frame} {text : Address → Prop} {e : Touch}

def Authorized (scope : BorrowScope) (event : AccessEvent) :=
  CallAccess scope event ∧ ∀ other, EnvironmentAccess scope other → ¬DataRace event other

theorem authorized {scope : BorrowScope} {event : AccessEvent}
    (ok : CallAccess scope event) : Authorized scope event :=
  ⟨ok,fun other => borrow_accesses_race_free scope event other ok⟩

def span (q : Address) (n : Nat) (p : Address) :=
  ∃ j < n, p = q + BitVec.ofNat 64 j

def localEvent (read write : Address → Prop) : AccessEvent :=
  ⟨read,write,fun _ => False,fun _ => False⟩

def Touch.event : Touch → AccessEvent
  | .data false q n => localEvent (span q n) (fun _ => False)
  | .data true q n => localEvent (fun _ => False) (span q n)
  | .unavailable => ⟨fun _ => True,fun _ => True,fun _ => True,fun _ => True⟩

theorem Touch.Allowed.event_safe (ok : e.Allowed l f text) :
    Authorized (packetScope l f text) e.event := by
  apply authorized
  cases e with
  | unavailable => exact False.elim ok
  | data wr q n =>
    cases wr
    · refine ⟨?_,fun _ h => False.elim h,fun _ h => h,fun _ h => h⟩
      rintro _ ⟨j,hj,rfl⟩
      exact ok j hj
    · refine ⟨fun _ h => False.elim h,?_,fun _ h => h,fun _ h => h⟩
      rintro _ ⟨j,hj,rfl⟩
      exact ok j hj

def copyEvent (dst src : Address) (n : Nat) :=
  localEvent (Discv5.Baseline.Region.Contains ⟨src,n⟩) (Discv5.Baseline.Region.Contains ⟨dst,n⟩)

def sequenceEvent (dst : Address) (n : Nat) :=
  localEvent (fun _ => False) (Discv5.Baseline.Region.Contains ⟨dst,n⟩)

theorem Borrow.event_safe {dst src : Address} {n : Nat}
    (b : Borrow l f text dst src n) :
    Authorized (packetScope l f text) (copyEvent dst src n) :=
  authorized ⟨fun q h => (b.read q h).1,fun q h => (b.write q h).1,
    fun _ h => h,fun _ h => h⟩

theorem CopyTarget.event_safe {dst : Address} {n : Nat}
    (b : CopyTarget l f text ⟨dst,n⟩) :
    Authorized (packetScope l f text) (sequenceEvent dst n) :=
  authorized ⟨fun _ h => False.elim h,fun q h => (b q h).1,fun _ h => h,fun _ h => h⟩

theorem link_read {sp : Address} (w : Touch.Allowed l f text (.data true sp 8)) :
    Authorized (packetScope l f text) (Touch.data false sp 8).event := by
  apply Touch.Allowed.event_safe
  intro j hj
  exact .inr (w j hj)

theorem text_safe (l : Layout) (f : Frame) (text : Address → Prop) :
    Authorized (packetScope l f text) (localEvent text (fun _ => False)) :=
  authorized ⟨fun _ h => .inl (.inl h),fun _ h => False.elim h,fun _ h => h,fun _ h => h⟩

end Discv5.PacketEncode
