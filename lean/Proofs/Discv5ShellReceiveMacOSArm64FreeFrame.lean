import Proofs.Discv5ShellReceiveMacOSArm64SelectRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (armImages Image)

namespace Cleanup

variable {c : Timer.Context} {s t u : State}

open Timer (Access Area)
open Discv5.Bucket.ARM64 (read64_write64)

def freeSite : Service.Site 228 (.common .releaseSet) :=
  ⟨armImages[20],List.getElem_mem (by decide : 20 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length]; decide⟩

structure Scratch (c : Timer.Context) (m : Memory) (sp : Address) : Prop where
  read : m.canRead (sp-16) 16 = true
  write : m.canWrite (sp-16) 16 = true
  site : WritableSpan c.base (sp-16) 16
  tls : ∀ i < 16, Apart (sp-16 + BitVec.ofNat 64 i) c.process.errnoAddress 4

theorem Scratch.keep {allowed : Address → Prop} {m n : Memory} {sp : Address}
    (h : Scratch c m sp) (d : Changes allowed m n) : Scratch c n sp :=
  ⟨d.readable _ _ h.read,(d.writable _ _).trans h.write,h.site,h.tls⟩

theorem Scratch.shift {sp : Address} (h : Scratch c s.mem sp)
    (mem : t.mem = s.mem) (stack : t.sp = sp) : Scratch c t.mem t.sp := by
  rw [mem,stack];exact h

theorem free_aligned (s : State) (entryAligned : s.spAligned = true) :
    (savedCallback s).spAligned = true := by
  have incoming := congrArg BitVec.toNat (beq_iff_eq.mp entryAligned)
  change (s.sp &&& 15#64).toNat = 0 at incoming
  rw [BitVec.toNat_and] at incoming
  change s.sp.toNat &&& (2^4 - 1) = 0 at incoming
  rw [Nat.and_two_pow_sub_one_eq_mod] at incoming
  apply Discv5.Bucket.ARM64.sp_aligned
  change (s.sp - 16#64).toNat % 16 = 0
  rw [BitVec.toNat_sub]
  change ((2^64 - 16 + s.sp.toNat) % 2^64) % 16 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  omega

def spills (m : Memory) (sp fd link : Address) :=
  (m.write64 (sp-16) fd).write64 (sp-16+8) link

theorem spilled (m : Memory) (sp fd link : Address) :
    (spills m sp fd link).read64 (sp-16) = fd ∧
    (spills m sp fd link).read64 (sp-16+8) = link := by
  refine ⟨?_,read64_write64 ..⟩
  have slot := Timer.read_saved_slot (m.write64 (sp-16) fd) (sp-16) 0 8 link (by decide)
  unfold Timer.atOffset at slot
  rw [BitVec.add_zero] at slot
  exact slot.trans (read64_write64 ..)

theorem spill_delta (m : Memory) (sp fd link : Address) :
    Changes (Within (sp-16) 16) m (spills m sp fd link) := by
  have all := Timer.set_allowed (sp-16) 16
  have start := Timer.quad (Changes.refl (Within (sp-16) 16) m) fd (p := sp-16)
    (fun i hi => all i (by omega))
  exact Timer.quad start link (all.part 8 8 (by decide))

theorem spill_access {m : Memory} {sp : Address} (a : Access c m) (h : Scratch c m sp)
    (fd link : Address) : Access c (spills m sp fd link) :=
  a.storePair fd link h.site

theorem from_access (a : Access c s.mem) (h : Entry c t) (live : s.status = .Running) : Entry c s :=
  ⟨a.loans.idle.image,a.loans.imports,h.slide,h.outside,live⟩

end Cleanup

end Discv5.ShellReceive.MacOS.ARM64
