import Models.Discv5ShellOpenARM64LinuxReplay

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint)

/-- A fresh or released context, its opened event, and the stack are
exclusively leased. The endpoint and executable text remain stable.
Descriptor availability is a separate OS obligation. -/
structure Entry (ep : UDPEndpoint) (s : State) : Prop where
  running : s.status = .Running
  wrapper : ImageLoaded s.pc s.mem
  sockaddr : Discv5.ShellSockaddr.ARM64.ImageLoaded .linux (sockaddrBase s.pc) s.mem
  endpoint : Discv5.ShellEndpoint.ARM64.ImageLoaded .linux (endpointBase s.pc) s.mem
  codeRoom : 480 ≤ s.pc.toNat
  stackRoom : 208 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  inputAligned : (input s).base.toNat % 8 = 0
  contextAligned : (context s).base.toNat % 8 = 0
  eventAligned : (eventStorage s).base.toNat % 8 = 0
  stackApart : (frame s).Disjoint (context s)
  outputsApart : (context s).Disjoint (eventStorage s)
  regions : ∀ r ∈ executableRegions s ++ readableRegions s ++ writableRegions s, r.Valid
  reads : ∀ r ∈ readableRegions s, s.mem.canRead r.base r.size = true
  writes : ∀ r ∈ writableRegions s, s.mem.canWrite r.base r.size = true
  outputApart : (frame s).Disjoint (eventStorage s)
  immutable : ∀ r ∈ executableRegions s ++ [input s], ∀ w ∈ writableRegions s, r.Disjoint w
  returnAligned : (continuation s).toNat % 4 = 0
  returnExec : s.mem.canExec (continuation s) 4 = true
  returnOutside : ∀ r ∈ executableRegions s, ¬ r.Contains (continuation s)
  returnStable : ∀ i < 4, ¬ Writable s (continuation s + BitVec.ofNat 64 i)
  encoded : Discv5.ShellSockaddr.ARM64.Encoded s ep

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

end Discv5.ShellOpen.ARM64.Linux
