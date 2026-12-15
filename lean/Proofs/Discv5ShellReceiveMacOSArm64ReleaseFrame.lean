import Proofs.Discv5ShellReceiveMacOSArm64ReleaseRun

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

variable {m n : Memory} {old : CancelState} {q : Queue}

/-- Timer registration and the subsequent two-descriptor poll may use
the two records, the pollfds (except the saved queue fd), and errno. -/
def working (c : Context) (a : Address) :=
  Within (atOffset c.sp 64) 144 a ∨ Within (atOffset c.sp 212) 4 a ∨
    Within c.process.errnoAddress 4 a

def protectedField (off width : Nat) :=
  off + width ≤ 272 ∧ (off+width ≤ 64 ∨ 208 ≤ off) ∧ (off+width ≤ 212 ∨ 216 ≤ off)

instance (i j : Nat) : Decidable (protectedField i j) := by unfold protectedField; infer_instance

theorem protects (a : Area c) {off len : Nat} (p : protectedField off len)
    (i : Nat) (hi : i < len) : ¬working c (atOffset c.sp off + BitVec.ofNat 64 i) := by
  rintro (⟨j,hj,eq⟩ | ⟨j,hj,eq⟩ | ⟨j,hj,eq⟩)
  · exact same_offsets (dst := 64) (count := 144) c.sp p.1 (by decide) p.2.1 i hi j hj eq.symm
  · exact same_offsets (dst := 212) (count := 4) c.sp p.1 (by decide) p.2.2 i hi j hj eq.symm
  · unfold atOffset at eq
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
    exact a.tls (off+i) (by have := p.1; omega) j hj eq.symm

theorem working_local {a : Address} (h : working c a) : localWrite c a := by
  rcases h with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | tls
  · exact .inl ⟨64+i,by omega,by rw [BitVec.ofNat_add]; exact BitVec.add_assoc ..⟩
  · exact .inl ⟨212+i,by omega,by rw [BitVec.ofNat_add]; exact BitVec.add_assoc ..⟩
  · exact .inr tls

theorem working_stack (a : Area c) (f : Changes (working c) m n) (off : Nat)
    (fit : protectedField off 8) : n.read64 (atOffset c.sp off) = m.read64 (atOffset c.sp off) :=
  same_word fun i hi => f.cells _ (protects a fit i hi)

theorem working_word (a : Area c) (f : Changes (working c) m n) (off : Nat)
    (fit : protectedField off 4) : n.read32 (atOffset c.sp off) = m.read32 (atOffset c.sp off) :=
  Discv5.ENREndpoint.ARM64.read32_same _ fun i hi => f.cells _ (protects a fit i hi)

theorem ReleaseSpace.preserve (space : ReleaseSpace c m old q) (a : Area c)
    (f : Changes (working c) m n) : ReleaseSpace c n old q := by
  refine ⟨⟨(working_stack a f 256 (by decide)).trans space.pop.thread,
    f.readable _ _ space.pop.readOwner,f.readable _ _ space.pop.readHead,
    (f.writable _ _).trans space.pop.write,space.pop.allowed⟩,
    ⟨f.readable _ _ space.close.queue,f.readable _ _ space.close.bitmap,
      (working_stack a f 264 (by decide)).trans space.close.empty⟩,space.free,space.tls,
    f.readable _ _ space.readable,(working_word a f 224 (by decide)).trans space.mode,
    (working_word a f 208 (by decide)).trans space.fd,
    (working_stack a f 248 (by decide)).trans space.previous,?_⟩
  refine Eq.trans (same_word ?_) space.current
  intro i hi
  apply f.cells
  intro change
  rcases working_local change with ⟨j,hj,eq⟩|⟨j,hj,eq⟩
  · exact space.free j hj i hi eq
  · exact space.tls i hi j hj eq.symm

theorem weaken {p q : Address → Prop} (f : Changes p m n) (maps : ∀ a, p a → q a) : Changes q m n :=
  ⟨fun a h => f.cells a (fun x => h (maps a x)),f.readable,f.perms⟩

theorem record_work (c : Context) (m : Memory) (due : Address) :
    Changes (working c) m (timerRecord m c.sp due) := by
  apply weaken (record_changes ..)
  rintro a ⟨i,hi,eq⟩
  exact .inl ⟨i,by omega,eq⟩

theorem receipt_work (c : Context) (m : Memory) (r : Kevent64Receipt) :
    Changes (working c) m (registrationBytes r m (c.sp+112)) := by
  apply weaken (receipt_changes ..)
  rintro a ⟨i,hi,rfl⟩
  refine .inl ⟨48+i,by omega,?_⟩
  rw [BitVec.ofNat_add,← BitVec.add_assoc (atOffset c.sp 64)]
  unfold atOffset
  rw [BitVec.add_assoc c.sp (BitVec.ofNat 64 64)]
  rfl

theorem register_work {origin due : Nat} (c : Context) (m : Memory) (r : Registration origin due) :
    Changes (working c) m (registerMemory c m r) := by
  cases r with
  | systemError err _ =>
    exact (Changes.refl (working c) m).word (a := c.process.errnoAddress) err.toBitVec
      (fun i hi => .inr (.inr ⟨i,hi,rfl⟩))
  | receiptError err _ => exact receipt_work c m (registrationReceipt (err.toBitVec.zeroExtend 64))
  | queued | active => exact receipt_work c m (registrationReceipt 0)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
