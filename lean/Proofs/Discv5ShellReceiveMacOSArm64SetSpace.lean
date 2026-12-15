import Proofs.Discv5ShellReceiveMacOSArm64SetWords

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

open Discv5.Zero.ARM64 (fill fill_zero)
open Changes (Allows)

theorem filled_word (m : Memory) (p : Address) (n i : Nat) (inside : i < n) :
    readSet (fill m p (4*n)) p i = 0 := by
  have byte (j : Nat) (hj : j < 4) :
      (fill m p (4*n)).read8 (setAddress p i + BitVec.ofNat 64 j) = 0 := by
    apply fill_zero
    exact ⟨4*i+j,by omega,by unfold setAddress; rw [BitVec.ofNat_add,BitVec.add_assoc]⟩
  unfold readSet Memory.read32
  rw [byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]
  rfl

def bitmapBytes (x y : BitVec 32) := 4*selectWords x.toNat y.toNat

theorem bitmap_limit (x y : BitVec 32) : bitmapBytes x y ≤ 2^64 := by
  have a := x.isLt
  have b := y.isLt
  unfold bitmapBytes selectWords
  omega

structure SetSpace (c : Context) (m : Memory) (p : Address) (x y : BitVec 32) : Prop where
  nonnull : p ≠ 0
  range : p.toNat + bitmapBytes x y ≤ 2^64
  span : WritableSpan c.base p (bitmapBytes x y)
  read : m.canRead p (bitmapBytes x y) = true
  write : m.canWrite p (bitmapBytes x y) = true
  free : ∀ a, Within c.sp 272 a → ¬Within p (bitmapBytes x y) a
  head : ∀ a, Within (c.process.thread+8) 8 a → ¬Within p (bitmapBytes x y) a
  tls : ∀ a, Within c.process.errnoAddress 4 a → ¬Within p (bitmapBytes x y) a

variable {p : Address} {x y : BitVec 32} {m n : Memory}

theorem SetSpace.keep {allowed : Address → Prop} (h : SetSpace c m p x y) (d : Changes allowed m n) :
    SetSpace c n p x y :=
  ⟨h.nonnull,h.range,h.span,d.readable _ _ h.read,(d.writable _ _).trans h.write,h.free,h.head,h.tls⟩

theorem x_fit (x y : BitVec 32) : 4*(x.toNat/32)+4 ≤ bitmapBytes x y := by
  have := Nat.le_max_left x.toNat y.toNat
  unfold bitmapBytes selectWords
  omega

theorem y_fit (x y : BitVec 32) : 4*(y.toNat/32)+4 ≤ bitmapBytes x y := by
  have := Nat.le_max_right x.toNat y.toNat
  unfold bitmapBytes selectWords
  omega

theorem set_allowed (p : Address) (n : Nat) :
    Allows (Within p n) p n := fun i hi => ⟨i,hi,rfl⟩

theorem set_changes (m : Memory) (p : Address) (x y : BitVec 32) :
    Changes (Within p (bitmapBytes x y)) m (setBits m p x.toNat y.toNat) := by
  have all := set_allowed p (bitmapBytes x y)
  have start := Changes.refl (Within p (bitmapBytes x y)) m
  have socket := start.word (maskWord x.toNat) (all.part _ 4 (x_fit x y))
  exact socket.word _ (all.part _ 4 (y_fit x y))

theorem zero_changes (m : Memory) (p : Address) (n : Nat) :
    Changes (Within p n) m (fill m p n) := by
  apply (Changes.refl (Within p n) m).bytes
  rw [List.length_replicate]; exact set_allowed _ _

theorem set_clean (m : Memory) (p : Address) (x y : BitVec 32) :
    SetImage (setBits (fill m p (bitmapBytes x y)) p x.toNat y.toNat) p x.toNat y.toNat :=
  set_image _ _ _ _ (bitmap_limit x y) (filled_word m p _)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
