import Proofs.Discv5ShellReceiveMacOSArm64SetAccess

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

structure SetStep (c : Context) (s t : State) (p : Address) (x y : BitVec 32) : Prop where
  live : Active c t
  kept : Kept s t
  ready : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  err : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  high : t.readReg32 (.gpr 24) = s.readReg32 (.gpr 24)
  pointer : t.readReg64 (.gpr 11) = s.readReg64 (.gpr 11)
  delta : Changes (Within p (bitmapBytes x y)) s.mem t.mem

theorem SetStep.trans (a : SetStep c s t p x y) (b : SetStep c t u p x y) : SetStep c s u p x y :=
  ⟨b.live,a.kept.trans b.kept,b.ready.trans a.ready,b.err.trans a.err,b.high.trans a.high,
    b.pointer.trans a.pointer,a.delta.trans b.delta⟩

theorem StableSet.step (a : StableSet s t) (h : Active c t) : SetStep c s t p x y :=
  ⟨h,a.frame.args,a.ready,a.err,a.high,a.pointer,by rw [a.frame.memory]; exact Changes.refl ..⟩

def storeBit (s : State) (p : Address) (i : Nat) (v : BitVec 32) :=
  (s.setMem (putSet s.mem p i v)).advancePC

theorem set_step (h : Active c s) (space : SetSpace c s.mem p x y)
    (i : Nat) (fit : 4*i+4 ≤ bitmapBytes x y) (v : BitVec 32) :
    SetStep c s (storeBit s p i v) p x y := by
  have loans := h.loans.word (space.span.subspan _ 4 fit) v
  exact ⟨h.replace rfl (Kept.of_regs rfl) h.live loans,Kept.of_regs rfl,rfl,rfl,rfl,rfl,
    (Changes.refl _ _).word v ((set_allowed p _).part _ 4 fit)⟩

theorem store_socket (h : Active c s) (pc : s.pc = sitePC c.base 111)
    (space : SetSpace c s.mem p x y) (ptr : s.readReg64 (.gpr 11) = p)
    (read : s.mem.canRead (c.sp+200) 4 = true) (socket : s.mem.read32 (c.sp+200) = x) :
    ∃ tr t, tr.length = 5 ∧ Segment c.base c.stop s tr t ∧ t.pc = sitePC c.base 116 ∧
      SetStep c s t p x y ∧ t.mem = putSet s.mem p (x.toNat/32) (maskWord x.toNat) := by
  obtain ⟨tr,v,n,path,live,site,f,idx,mask⟩ := mask_run socket_mask h pc read
  rw [socket] at idx mask
  have a := space.keep (f.step live (p := p) (x := x) (y := y)).delta
  have last := live.step site (.str .W32 (.gpr 12) setMode) (by decide) (by decide +kernel)
  rw [set_store _ _ (f.pointer.trans ptr) idx (a.word_write (x_fit x y)),mask] at last
  have store := set_step live a _ (x_fit x y) (maskWord x.toNat)
  refine ⟨_,_,by simp [n],path.append last,advance site,(f.step live).trans store,?_⟩
  change putSet v.mem _ _ _ = _
  rw [f.frame.memory]

def insertQueue (m : Memory) (p : Address) (y : Nat) :=
  putSet m p (y/32) (readSet m p (y/32) ||| maskWord y)

theorem store_queue (h : Active c s) (pc : s.pc = sitePC c.base 116)
    (space : SetSpace c s.mem p x y) (ptr : s.readReg64 (.gpr 11) = p)
    (read : s.mem.canRead (c.sp+208) 4 = true) (queue : s.mem.read32 (c.sp+208) = y) :
    ∃ tr t, tr.length = 7 ∧ Segment c.base c.stop s tr t ∧ t.pc = sitePC c.base 123 ∧
      SetStep c s t p x y ∧ t.mem = insertQueue s.mem p y.toNat := by
  obtain ⟨tr,v,n,path,live,site,f,idx,mask⟩ := mask_run queue_mask h pc read
  rw [queue] at idx mask
  have a := space.keep (f.step live (p := p) (x := x) (y := y)).delta
  have load := live.step site (.ldr .W32 .W32 false (.gpr 13) setMode) (by decide) (by decide +kernel)
  rw [set_load _ _ (f.pointer.trans ptr) idx (a.word_read (y_fit x y))] at load
  let word := readSet v.mem p (y.toNat/32)
  let w := put32 v 13 word
  have hw : Active c w := live.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ live.live
  have nw : w.pc = sitePC c.base 121 := advance site
  have combine := hw.step nw combineSet (by decide) (by decide +kernel)
  have bits : w.readReg32 (.gpr 12) = maskWord y.toNat := mask
  rw [combine_word,placed_low v 13 word (by decide),bits] at combine
  let value := word ||| maskWord y.toNat
  let d := put32 w 13 value
  have g : StableSet v d := ⟨⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl⟩
  have hd := live.keep g.frame live.live
  have nd : d.pc = sitePC c.base 122 := advance nw
  have last := hd.step nd (.str .W32 (.gpr 13) setMode) (by decide) (by decide +kernel)
  have pointer : d.readReg64 (.gpr 11) = p := f.pointer.trans ptr
  have index : d.readReg32 (.gpr 10) = y >>> 5 := idx
  rw [set_store _ _ pointer index (a.word_write (y_fit x y)),placed_low w 13 value (by decide)] at last
  have store := set_step hd (show SetSpace c d.mem p x y from a) _ (y_fit x y) value
  refine ⟨_,_,by simp [n],((path.append load).append combine).append last,advance nd,
    ((f.step live).trans (g.step hd)).trans store,?_⟩
  change insertQueue v.mem p y.toNat = _
  rw [f.frame.memory]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
