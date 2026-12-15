import Proofs.Discv5ShellReceiveMacOSArm64TimerArgs

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Changes (Allows)

theorem Access.half {m : Memory} {p : Address} (h : Access c m) (v : BitVec 16)
    (space : WritableSpan c.base p 2) : Access c (m.write16 p v) := by
  have mem := (Changes.refl (fun _ => True) m).half v (a := p) (fun _ _ => trivial)
  exact ⟨(h.loans.byte (space 0 (by decide)) _).byte (space 1 (by decide)) _,
    (mem.writable _ _).trans h.frame⟩

set_option maxHeartbeats 250000 in
theorem receipt_access {m : Memory} {p : Address} (h : Access c m)
    (buf : WritableSpan c.base p 48) (r : Kevent64Receipt) :
    Access c (registrationBytes r m p) := by
  have id := h.store r.ident (p := p) (fun j hj => buf j (by omega))
  have filter := id.half r.filter (buf.subspan 8 2 (by decide))
  have flags := filter.half r.flags (buf.subspan 10 2 (by decide))
  have fflags := flags.word r.fflags (buf.subspan 12 4 (by decide))
  have data := fflags.store r.data (buf.subspan 16 8 (by decide))
  have user := data.store r.userData (buf.subspan 24 8 (by decide))
  have ext := user.store r.ext0 (buf.subspan 32 8 (by decide))
  have last := ext.store r.ext1 (buf.subspan 40 8 (by decide))
  exact last

theorem receipt_changes (m : Memory) (p : Address) (r : Kevent64Receipt) :
    Changes (Within p 48) m (registrationBytes r m p) := by
  have grant : Allows (Within p 48) p 48 := fun i hi => ⟨i,hi,rfl⟩
  have id := quad (Changes.refl (Within p 48) m) r.ident (p := p) (fun i hi => grant i (by omega))
  have filter := id.half r.filter (grant.part 8 2 (by decide))
  have flags := filter.half r.flags (grant.part 10 2 (by decide))
  have fflags := flags.word r.fflags (grant.part 12 4 (by decide))
  have data := quad fflags r.data (grant.part 16 8 (by decide))
  have user := quad data r.userData (grant.part 24 8 (by decide))
  have ext := quad user r.ext0 (grant.part 32 8 (by decide))
  exact quad ext r.ext1 (grant.part 40 8 (by decide))

theorem read_receipt_data (m : Memory) (p : Address) (r : Kevent64Receipt) :
    (registrationBytes r m p).read64 (p+16) = r.data := by
  let first := (((m.write64 p r.ident).write16 (p+8) r.filter).write16 (p+10) r.flags).write32
    (p+12) r.fflags
  let data := first.write64 (atOffset p 16) r.data
  let user := data.write64 (atOffset p 24) r.userData
  let ext := user.write64 (atOffset p 32) r.ext0
  exact (read_saved_slot ext p 16 40 r.ext1 (by decide)).trans
    ((read_saved_slot user p 16 32 r.ext0 (by decide)).trans
    ((read_saved_slot data p 16 24 r.userData (by decide)).trans
      (read64_write64 first (atOffset p 16) r.data)))

theorem receipt_saved (sp : Address) (m : Memory) (r : Kevent64Receipt)
    (n : Nat) (fit : n+8 ≤ 64) :
    (registrationBytes r m (sp+112)).read64 (atOffset sp n) = m.read64 (atOffset sp n) := by
  apply same_word
  intro i hi
  apply (receipt_changes ..).cells
  rintro ⟨j,hj,eq⟩
  exact same_offsets (off := n) (width := 8) (dst := 112) (count := 48) sp
    (by omega) (by decide) (.inl (by omega)) i hi j hj eq.symm

end Timer

end Discv5.ShellReceive.MacOS.ARM64
