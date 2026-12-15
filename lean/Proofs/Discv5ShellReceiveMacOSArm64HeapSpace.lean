import Proofs.Discv5ShellReceiveMacOSArm64LocalFree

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

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)

structure HeapSpace (c : Context) (m : Memory) (old : CancelState) (q : Queue) (p : Address) : Prop where
  pop : PopSpace c m
  close : HeapClose c m p
  free : ThreadApart c.sp (c.process.thread+8)
  readable : m.canRead (c.sp+224) 4 = true
  mode : m.read32 (c.sp+224) = (cancelWord old).toBitVec
  fd : m.read32 (c.sp+208) = q.fd.toBitVec.truncate 32
  previous : m.read64 (c.sp+248) = q.previousHandler.toBitVec
  current : m.read64 (c.process.thread+8) = q.handler.toBitVec

theorem heap_head (space : SetSpace c m p x y) (r : ReleaseSpace c m old q)
    (i : Nat) (hi : i < 8) : ¬setWrites c p x y (c.process.thread+8+BitVec.ofNat 64 i) := by
  rintro (heap|⟨j,hj,eq⟩|⟨j,hj,eq⟩)
  · exact space.head _ ⟨i,hi,rfl⟩ heap
  · apply r.free (264+j) (by omega) i hi
    rw [eq,BitVec.ofNat_add,BitVec.add_assoc c.sp];rfl
  · exact r.tls i hi j hj eq.symm

theorem AfterSelect.heap (a : Area c) (space : SetSpace c s.mem p x y) (r : ReleaseSpace c s.mem old q)
    (scratch : Scratch c s.mem c.sp) (write : s.mem.canWrite c.sp 272 = true)
    (out : AfterSelect c s t p x y) : HeapSpace c t.mem old q p := by
  have d := out.delta
  exact ⟨set_pop a space d r.pop,
    ⟨d.readable _ _ r.close.queue,d.readable _ _ r.close.bitmap,out.pointer,space.nonnull,
      (d.writable _ _).trans write,scratch.keep d⟩,r.free,d.readable _ _ r.readable,
    (set_frame32 a space d 224 (by decide)).trans r.mode,(set_frame32 a space d 208 (by decide)).trans r.fd,
    (set_frame64 a space d 248 (by decide)).trans r.previous,
    (same_word fun i hi => d.cells _ (heap_head space r i hi)).trans r.current⟩

theorem unlink_effect (c : Context) (m : Memory) :
    Changes (Within (c.process.thread+8) 8) m (unlinked c m) :=
  quad (Changes.refl _ m) _ (set_allowed _ _)

theorem HeapSpace.unlink (r : HeapSpace c m old q p) :
    HeapClose c (unlinked c m) p ∧
    (unlinked c m).read32 (c.sp+208) = q.fd.toBitVec.truncate 32 ∧
    (unlinked c m).read64 (c.process.thread+8) = q.previousHandler.toBitVec := by
  have d := unlink_effect c m
  refine ⟨⟨d.readable _ _ r.close.queue,d.readable _ _ r.close.bitmap,?_,r.close.nonnull,
    (d.writable _ _).trans r.close.frame,r.close.scratch.keep d⟩,?_,?_⟩
  · exact (r.free.stack m 264 _ (by decide)).trans r.close.pointer
  · exact (r.free.slot32 m 208 _ (by decide)).trans r.fd
  · exact (read64_write64 ..).trans r.previous

theorem below_frame (sp : Address) (i : Nat) (hi : i < 272) :
    ¬Within (sp-16) 16 (sp+BitVec.ofNat 64 i) := by
  rintro ⟨j,hj,eq⟩
  have same := congrArg (fun x : Address => x + 16) eq
  dsimp only at same
  rw [BitVec.add_assoc sp,BitVec.add_assoc (sp-16),BitVec.add_comm (BitVec.ofNat 64 j),
    ← BitVec.add_assoc (sp-16),BitVec.sub_add_cancel,BitVec.add_right_inj] at same
  have diff := congrArg BitVec.toNat same
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (16 : Address).toNat = 16 from rfl] at diff
  omega

theorem close_outside (a : Area c) (d : Changes (closeWrites c c.sp) m n)
    (off len : Nat) (fit : off+len ≤ 272) (i : Nat) (hi : i < len) :
    n.cells (atOffset c.sp off+BitVec.ofNat 64 i) = m.cells (atOffset c.sp off+BitVec.ofNat 64 i) := by
  apply d.cells
  unfold atOffset
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  rintro (stack|⟨j,hj,eq⟩)
  · exact below_frame c.sp _ (by omega) stack
  · exact a.tls (off+i) (by omega) j hj eq.symm

end Timer

end Discv5.ShellReceive.MacOS.ARM64
