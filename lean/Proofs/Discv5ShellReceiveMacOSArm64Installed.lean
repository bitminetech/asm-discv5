import Proofs.Discv5ShellReceiveMacOSArm64StackFields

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

def linkMemory (sp thread routine : Address) (m : Memory) :=
  let a := m.write64 (atOffset sp 256) thread
  let b := a.write64 (atOffset sp 264) 0
  let d := b.write64 (atOffset sp 232) routine
  let e := d.write64 (atOffset sp 240) (atOffset sp 208)
  let f := e.write64 (atOffset sp 248) (m.read64 (thread+8))
  f.write64 (thread+8) (atOffset sp 232)

structure LinkedHandler (sp thread routine previous : Address) (m : Memory) : Prop where
  head : m.read64 (thread+8) = atOffset sp 232
  prior : m.read64 (atOffset sp 248) = previous
  argument : m.read64 (atOffset sp 240) = atOffset sp 208
  callback : m.read64 (atOffset sp 232) = routine
  bitmap : m.read64 (atOffset sp 264) = 0
  owner : m.read64 (atOffset sp 256) = thread

theorem linked_handler {sp thread : Address} (free : ThreadApart sp (thread+8))
    (routine : Address) (m : Memory) : LinkedHandler sp thread routine (m.read64 (thread+8))
      (linkMemory sp thread routine m) := by
  constructor <;> unfold linkMemory <;> dsimp only
  · rw [read64_write64]
  · rw [free.stack _ 248 _ (by decide),read64_write64]
  · rw [free.stack _ 240 _ (by decide),
      read_saved_slot _ _ 240 248 _ (by decide),read64_write64]
  · rw [free.stack _ 232 _ (by decide),
      read_saved_slot _ _ 232 248 _ (by decide),
      read_saved_slot _ _ 232 240 _ (by decide),read64_write64]
  · rw [free.stack _ 264 _ (by decide),
      read_saved_slot _ _ 264 248 _ (by decide),
      read_saved_slot _ _ 264 240 _ (by decide),
      read_saved_slot _ _ 264 232 _ (by decide),read64_write64]
  · rw [free.stack _ 256 _ (by decide),
      read_saved_slot _ _ 256 248 _ (by decide),
      read_saved_slot _ _ 256 240 _ (by decide),
      read_saved_slot _ _ 256 232 _ (by decide),
      read_saved_slot _ _ 256 264 _ (by decide),read64_write64]

theorem link_word {sp thread : Address} (free : ThreadApart sp (thread+8)) (routine : Address)
    (m : Memory) (off : Nat) (small : off+8 ≤ 232) :
    (linkMemory sp thread routine m).read32 (atOffset sp off) = m.read32 (atOffset sp off) := by
  unfold linkMemory
  dsimp only
  rw [free.slot32 _ _ _ (by omega),
    preserved_word _ _ off 248 _ (by unfold Apart64; omega),
    preserved_word _ _ off 240 _ (by unfold Apart64; omega),
    preserved_word _ _ off 232 _ (by unfold Apart64; omega),
    preserved_word _ _ off 264 _ (by unfold Apart64; omega),
    preserved_word _ _ off 256 _ (by unfold Apart64; omega)]

theorem link_saved {sp thread : Address} (free : ThreadApart sp (thread+8)) (routine : Address)
    (m : Memory) (off : Nat) (small : off+8 ≤ 232) :
    (linkMemory sp thread routine m).read64 (atOffset sp off) = m.read64 (atOffset sp off) := by
  unfold linkMemory
  dsimp only
  rw [free.stack _ _ _ (by omega),
    read_saved_slot _ _ off 248 _ (by unfold Apart64; omega),
    read_saved_slot _ _ off 240 _ (by unfold Apart64; omega),
    read_saved_slot _ _ off 232 _ (by unfold Apart64; omega),
    read_saved_slot _ _ off 264 _ (by unfold Apart64; omega),
    read_saved_slot _ _ off 256 _ (by unfold Apart64; omega)]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
