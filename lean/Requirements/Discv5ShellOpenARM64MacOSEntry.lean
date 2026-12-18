import Models.Discv5ShellOpenARM64MacOSReplay

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellSockaddr (UDPEndpoint)

open Discv5.ShellOpen.MacOS
open Discv5.ShellNow.ARM64.System (Loaded)

/-- A fresh or released context, its opened event, and the stack are
exclusively leased. The endpoint and executable text remain stable.
Descriptor availability is a separate OS obligation. -/
structure Entry (ep : UDPEndpoint) (s : State) : Prop where
  running : s.status = .Running
  wrapper : ImageLoaded s.pc s.mem
  slideAligned : (s.pc - linkBase .pinned).toNat % 4096 = 0
  stubs : ∀ op, Loaded (route .pinned op).stubCode (stub s.pc op) s.mem
  helpers : ∀ op, Loaded ((route .pinned op).helperCode.take 2) (helper s.pc op) s.mem
  shared : Loaded (commonCode .pinned) (resolverCode s.pc) s.mem
  indices : ∀ op, s.mem.read32 (helper s.pc op + 8) = BitVec.ofNat 32 (route .pinned op).index
  slots : ∀ op, s.mem.read64 (pointer s.pc op) = initialTarget s.pc op
  bindTarget : s.mem.read64 (resolverSlot s.pc) = host.resolver
  targets : ∀ addr, (addr = host.resolver ∨ ∃ op, addr = host.exportPC op) →
    addr.toNat % 4 = 0 ∧ s.mem.canExec addr 4 = true ∧ addr ≠ continuation s ∧
    (∀ r ∈ executableRegions s, ¬r.Contains addr) ∧ (∀ i < 4, ¬ Writable s (addr + BitVec.ofNat 64 i))
  exportsDistinct : ∀ op other, host.exportPC op = host.exportPC other → op = other
  separateBinder : ∀ op, host.exportPC op ≠ host.resolver
  tlsAligned : host.tls.toNat % 4 = 0
  tlsLive : host.tls ≠ 0
  pointerAligned : ∀ op, (pointer s.pc op).toNat % 8 = 0
  systemApart : ∀ r ∈ systemWrites s, ∀ w ∈ callerWrites s, r.Disjoint w
  loaderApart : ∀ op, (pointerRegion s op).Disjoint (loaderFrame s) ∧
    (pointerRegion s op).Disjoint errnoRegion ∧
    ∀ other, op ≠ other → (pointerRegion s op).Disjoint (pointerRegion s other)
  errnoApart : errnoRegion.Disjoint (loaderFrame s)
  dataApart : ∀ r ∈ protectedData s, ∀ w ∈ writableRegions s, r.Disjoint w
  sockaddr : Discv5.ShellSockaddr.ARM64.ImageLoaded .macos (sockaddrBase s.pc) s.mem
  endpoint : Discv5.ShellEndpoint.ARM64.ImageLoaded .macos (endpointBase s.pc) s.mem
  codeRoom : 496 ≤ s.pc.toNat
  stackRoom : 224 ≤ s.sp.toNat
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

end Discv5.ShellOpen.ARM64.MacOS
