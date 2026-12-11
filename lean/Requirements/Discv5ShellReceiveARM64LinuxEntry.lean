import Models.Discv5ShellReceiveARM64LinuxReplay

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

/-- Supply a live exclusively owned UDP socket and its stable context and
deadline. The frame includes the 16 bytes below the parent's 224-byte frame
that the real clock helper borrows. -/
structure Entry (table : DescriptorTable) (socket : Socket) (deadline : UInt64) (s : State) : Prop where
  running : s.status = .Running
  wrapper : ImageLoaded s.pc s.mem
  clock : Discv5.ShellNow.ARM64.Linux.ImageLoaded (clockBase s.pc) s.mem
  endpoint : Discv5.ShellEndpoint.ARM64.ImageLoaded .linux (endpointBase s.pc) s.mem
  codeRoom : 848 ≤ s.pc.toNat
  stackRoom : 240 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  eventAligned : (eventStorage s).base.toNat % 8 = 0
  /-- The one-past output pointer stays in the representable range of a native Linux user address. -/
  eventEnd : (eventStorage s).base.toNat + eventCapacity < 2^64
  regions : ∀ r ∈ executableRegions s ++ readableRegions s ++ writableRegions s, r.Valid
  reads : ∀ r ∈ readableRegions s, s.mem.canRead r.base r.size = true
  writes : ∀ r ∈ writableRegions s, s.mem.canWrite r.base r.size = true
  outputApart : (frame s).Disjoint (eventStorage s)
  immutable : ∀ r ∈ executableRegions s ++ [context s, deadlineWord s], ∀ w ∈ writableRegions s, r.Disjoint w
  returnAligned : (continuation s).toNat % 4 = 0
  returnExec : s.mem.canExec (continuation s) 4 = true
  returnOutside : ∀ r ∈ executableRegions s, ¬ r.Contains (continuation s)
  returnStable : ∀ i < 4, ¬ Writable s (continuation s + BitVec.ofNat 64 i)
  owns : Owns table socket
  descriptorFits : socket.descriptor.toNat < 2 ^ 31
  storedSocket : s.mem.read64 (context s).base = socket.descriptor.toBitVec
  storedDeadline : s.mem.read64 (deadlineWord s).base = deadline.toBitVec

def Frame (s t : State) : Prop :=
  (∀ a, ¬ Writable s a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a) ∧
    ∀ a n, s.mem.canRead a n = true → t.mem.canRead a n = true

theorem Frame.refl (s : State) : Frame s s := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ read => read⟩

theorem Frame.trans {s t u : State} (first : Frame s t)
    (after : ∀ a, ¬ Writable s a → u.mem.cells a = t.mem.cells a)
    (perm : ∀ a, u.mem.perm a = t.mem.perm a)
    (read : ∀ a n, t.mem.canRead a n = true → u.mem.canRead a n = true) :
    Frame s u :=
  ⟨fun a outside => (after a outside).trans (first.1 a outside),
   fun a => (perm a).trans (first.2.1 a), fun a n granted => read a n (first.2.2 a n granted)⟩

end Discv5.ShellReceive.ARM64.Linux
