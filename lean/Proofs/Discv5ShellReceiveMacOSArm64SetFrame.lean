import Proofs.Discv5ShellReceiveMacOSArm64SetStore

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

def setWrites (c : Context) (p : Address) (x y : BitVec 32) (a : Address) :=
  Within p (bitmapBytes x y) a ∨ Within (c.sp+264) 8 a ∨ Within c.process.errnoAddress 4 a

theorem bitmap_change (c : Context) (d : Changes (Within p (bitmapBytes x y)) m n) :
    Changes (setWrites c p x y) m n := weaken d (fun _ => Or.inl)

theorem pointer_change (c : Context) (p : Address) (x y : BitVec 32) (m : Memory) :
    Changes (setWrites c p x y) m (m.write64 (c.sp+264) p) :=
  quad (Changes.refl _ m) p (p := c.sp+264) (fun i hi => .inr (.inl ⟨i,hi,rfl⟩))

theorem set_outside (a : Area c) (space : SetSpace c m p x y) (off len : Nat) (fit : off+len ≤ 264)
    (i : Nat) (hi : i < len) : ¬setWrites c p x y (atOffset c.sp off+BitVec.ofNat 64 i) := by
  rintro (heap|⟨j,hj,eq⟩|⟨j,hj,eq⟩)
  · exact space.free _ ⟨off+i,by omega,by unfold atOffset;rw [BitVec.ofNat_add,BitVec.add_assoc]⟩ heap
  · exact same_offsets (off := off) (width := len) (dst := 264) (count := 8)
      c.sp (by omega) (by decide) (.inl fit) i hi j hj eq.symm
  · unfold atOffset at eq
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
    exact a.tls (off+i) (by omega) j hj eq.symm

theorem set_frame32 (a : Area c) (space : SetSpace c m p x y) (d : Changes (setWrites c p x y) m n)
    (off : Nat) (fit : off+4 ≤ 264) : n.read32 (atOffset c.sp off) = m.read32 (atOffset c.sp off) :=
  Discv5.ENREndpoint.ARM64.read32_same _ fun i hi => d.cells _ (set_outside a space off 4 fit i hi)

theorem set_frame64 (a : Area c) (space : SetSpace c m p x y) (d : Changes (setWrites c p x y) m n)
    (off : Nat) (fit : off+8 ≤ 264) : n.read64 (atOffset c.sp off) = m.read64 (atOffset c.sp off) :=
  same_word fun i hi => d.cells _ (set_outside a space off 8 fit i hi)

theorem set_saved (a : Area c) (h : Active c s) (k : Active c t) (space : SetSpace c s.mem p x y)
    (d : Changes (setWrites c p x y) s.mem t.mem) : SavedFrame s t := by
  refine ⟨k.stack.trans h.stack.symm,?_⟩
  intro i hi
  rw [h.stack]
  exact set_frame64 a space d i (by omega)

theorem heap_stack (space : SetSpace c m p x y) (d : Changes (Within p (bitmapBytes x y)) m n)
    (off : Nat) (fit : off+8 ≤ 272) : n.read64 (atOffset c.sp off) = m.read64 (atOffset c.sp off) := by
  apply same_word
  intro i hi
  apply d.cells
  exact space.free _ ⟨off+i,by omega,by unfold atOffset;rw [BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem set_pop (a : Area c) (space : SetSpace c m p x y) (d : Changes (setWrites c p x y) m n)
    (pop : PopSpace c m) : PopSpace c n :=
  ⟨(set_frame64 a space d 256 (by decide)).trans pop.thread,d.readable _ _ pop.readOwner,
    d.readable _ _ pop.readHead,(d.writable _ _).trans pop.write,pop.allowed⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
