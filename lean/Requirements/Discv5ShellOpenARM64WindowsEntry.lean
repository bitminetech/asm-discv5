import Models.Discv5ShellOpenARM64WindowsReplay

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint)

/-- A fresh or released context, its opened event, and the stack are
exclusively leased. The endpoint and executable text remain stable.
Descriptor availability is a separate OS obligation. -/
structure Entry (ep : UDPEndpoint) (s : State) : Prop where
  running : s.status = .Running
  wrapper : ImageLoaded s.pc s.mem
  stubs : ∀ op, LoadedStub s.pc s.mem op
  slots : ∀ op, (iatRegion s op).Valid ∧ (iatSlot op s.pc).toNat % 8 = 0 ∧
    s.mem.canRead (iatSlot op s.pc) 8 = true
  stableSlots : ∀ op, ∀ w ∈ writableRegions s, (iatRegion s op).Disjoint w
  targets : ∀ op, (api s op).toNat % 4 = 0 ∧ s.mem.canExec (api s op) 4 = true ∧
    api s op ≠ continuation s ∧ (∀ r ∈ executableRegions s, ¬r.Contains (api s op)) ∧
    (∀ i < 4, ¬ Writable s (api s op + BitVec.ofNat 64 i))
  distinct : ∀ op other, api s op = api s other → op = other
  sockaddr : Discv5.ShellSockaddr.ARM64.ImageLoaded .windows (sockaddrBase s.pc) s.mem
  endpoint : Discv5.ShellEndpoint.ARM64.ImageLoaded .windows (endpointBase s.pc) s.mem
  codeRoom : 480 ≤ s.pc.toNat
  stackRoom : 624 ≤ s.sp.toNat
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

end Discv5.ShellOpen.ARM64.Windows
